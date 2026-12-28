import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x19d0c40030d03150702048631d95040130c0809070a0309130d02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b0508040c022d5b0101b30230a102d90210505603070709070f020313010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c0309050137a401020402040300,578) else (0x2d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070201bb061a24040333815001901c03110602110e050c140b0d070230a40482020601b433fb01b629120e150808021b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080106010102bd32a52060610607051d0f0a0333ce0637200a0e060333d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e070331b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503378a042503041404081d0705032eab028b3001804f090810031503050c00,545)) else (if page<3 then (0x2f8502bb01c106190504019c2f8503a340180f111008036001900f091820010f080330a402cb0708090e020f30441b110c0402bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c0602019d30d35601a80118300e0e0a0a0201fc030309040201c11628030332c202e901bd02260503028f2d33c60c0401a10604378a09200b040333b101b7071921050401c020020501c11f18030436977309030908010f07090301e118060303338d03d8380319010408080231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b0309030c060101c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e080408050800,509) else (if page<4 then (0x31865b2011353b060331884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050334e24f01190f083007022f8502b3018040202706023192743b1819050303db31ff0c0401ac111f070236e605300f040336eb2b11031c05025a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040431a96806044f2d11070301b5019d32df38030e060308130908040332c6680a4f37050401c03008030401c1300707040336f22d0b041805022d02a5318601830434200704018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a170f0c050b00,591) else (0x3ad0403082d0503601f0908030c21070301c708111c03050201bb061a0304601f06031722060301bb061f1d0218060133d160100309062f0702019d31d3018d09010618120e0e160b0101c0201c030315060101e0130c032d050232fd28580f2005032008781f040301b7180828040232c63740492805032e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080201b532f40801883f05032c02d12f8602832001b7090718200a032d33fb01b7030533fb420273040533f9300186013018060330a302f043082810200f080301c00120030410570a4f270a0e07035b33f93801c004042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b37041806080204872f8503ea0c38050336f60c14240403028e34e80722180304070231d95d2a09120d200e080337820c2c0202140601319e5b200907300643080202a5328804082f2029070201b401b501b42eef03950e10270927111813050e00,571)))) else (if page<8 then (if page<6 then (0x1e32c01cb31a82c0c300f2a16300b0304872ee903f6102005032f8502b301804017050331d908287215050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f0502019d17712dfe02a301982930080301c11e020401ef010701bd2001b61a080712070332c4670a1f30270a070301b5019d32b926013007030e0902019e31e10a1e080a4e38080301da071f0304030702021b050401d6030710080719070332c760020532c530300187040432fd28580827050433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050403860d0102190607110804048631d97b0507370208080302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33d901f0080724060220010232a96e0c0904020801020420020136da28020636fa081904060e1f07012d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a0231e628100b04190603019d5b30e672020c2f180f0a0a0302eb33ec03300c0a071008025b028d432eac02b30180370b2d0903318a018040200f0503328a260e0c171107091b090133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da2503350318050700,598) else (if page<7 then (0x35c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a01019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114009032eef02b33d4308382033080131b87a060859050201f92f8503b337040303db31d45b09082f2a070233ce06084f040333ce010631b87a0640170a060231b86f0b0e1f31093208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a9303008187808025b30fc02a352022c103038090201f730cf018010313706022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060330cf02a3300818300f391f110a0231f32070082b050101805b150c030917070236e6240c14040236da301d032805015b33ae1b027c0f3a0902270a0101f72f8502d318093f06032f8502d308190f306f0702019f2eea1b02d2110806023f0911560c025b01f72f8502b33e423738080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f07022c0101b432a5018067070505270a02019d2f8602d337070921202709032f8502d308193f050501b501e46e2f8502eb090f30301f0a0331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005025b02e72eef02a338352350080302d3083523420e1f07021f014028301824050800,653) else (0x1e102060205051c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e01930601018701e132f6106c0c0b610801048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c67050332d47010370953060102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050236da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090136da15020436e303090318050236e6090310040336e3130903084806015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060101e001b43192473907082830090233d23037203c050600,537))) else (if page<9 then (0x1c01722060f0208070002a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e02080301040101300103101002030133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b07060202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301f008060141050132f32112061a10056328090101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c02060900,470) else (if page<10 then (0x1b22c040e050e060201c0201807040301e0180304030e06012f854702ec40140c14070332f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060130a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a033001a70907180821070401c02117070f02080700,586) else (0x1f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060202d231b850303707041e0f090201b5019d31e17e38030e070201a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c03008050301c031070721050101c31c110f040301c03807031e050132934030080c0502019d172eef01cf5401981003150d320b0333ae2901882718050331bc03f02e11040435ad7e12070920060f080301c001300e0403634f290705090603019d31e10a1e582f0a0608090301a70e231104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030533d50c06018028050534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a76707310819060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020050330a402d218382206480810090201e333c620217f110604019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070220722507231e060204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f10110201895b30fc02cd041a60031c090f290c0333d0180801a1040401f72eac02b301c02018060332f004aa0d070907060201c017240411080600,621))))) else (if page<16 then (if page<13 then (if page<12 then (0x1b7181217040301c0012e030432f004b7020534a80709031d0199060536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f00807030213060202eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010103ad020408474006012d31f11302b4110f121806080a5e0c0340021e030101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e0301380102100808030101c0201008070501400206030120100f0184040501328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070101f81731fa181012250950090130a403cb0f1018050261480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939080700,475) else (0x2d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c03060301e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201fc03030608050130df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b020032dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080132c5421e60310707051a09013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e33807100f0a0700,461)) else (if page<14 then (0x32ce01c01d150c010908080130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202100c040301240c0f0312050301c020100c030501400103019d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603a5010603a00106039d300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c410c080c0800,458) else (if page<15 then (0x3bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a2207105022ed702d207110a0e290711700a0231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a0500201602002021e02400301018001032001031001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f0701018060100e01053c0701018060100e0109060202b770040a0103060702018060100f04040180700e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080101c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e0109080e0700,441) else (0x1d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a080302e902019c2f8503f51f0e09070902120e0a18060806012eac03b357200907060101bd12111f0905060101bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea20200191050132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d90a18071917070330a302cb0e0130181012080230c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a030202ea20203004022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b050101e01f03020438060131f008170a070722271f310a011b0f08693005012eef03aa085e2b050104872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c0350a09040201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b020c100700,556)))) else (if page<19 then (if page<17 then (0x32a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050201f931ea05210a018607070202060202040418030136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e09380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f090233e9601f03112d060202ff2d2eac02cf0c10601f07201a0b0230a1028b01c03f070218070202e932ee3f03020401071713063f0a170e026e2f8502bb685820060302a5328604480f090810080233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e060303996e2eea1b02eb700f2a0707090f0c0132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b060230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012f8603a9043c123608110800,517) else (if page<18 then (0x1862d30d002a32f11100807212b0903151b0908110332ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f080201bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c07162b0602328f201030061d02051e090231a7697720100502402817050518060301c0200117010605070101be1d021c010207070201c020180703021407000180010103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432914f02047032d637370920110700,523) else (0x1cf111e0117050036e1010603a2010603970106038f180601113006014331c7018040380606070201804d022f0404018040380601051c07010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020501c1021d1e040336fc010701be1d030912050301bd12110f0f0109070101c0201e010504060134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a40106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136ee042a030123060136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f020310140c00,427))) else (if page<20 then (0x5b5930a302b3423e3e42080102d81318303f41060101e0180703023c060132c6681810301f31070101e0051a030301e0180711040201e01f03020c30060133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d230401019d2f86028b01a808103f09200901019d2f8603a3030430a3038a1907700502019d329118106705022eac03a3102740050233c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d01019d31d007130e01160b018d09021731fa28085f0806021730fa01800a1e191e2b0607110b0131c940190769050230a303a317086110060130fa01a20204183f0a0710080a0131e120018503023288047c040401329f035d200402329f03372020060602329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201080102024002011030020104a82802014331d9066104024040020238082003010180041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c1003012f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602170400,478) else (if page<21 then (0x31b801b70c1d0f050220722507230e060230a402db01c0030335bc03072a0710060132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f03032020020201b907201908050130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070203f02eef02db0f111f094e01180a0301c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c0050502e930a303a3283f110603019d3191018022021c3f09080903107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b3502070131b2018040271d011907002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c04022eef01042eac03902303022eef1b02b0030b11090404300a0330a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a1019040330a3039a0811077906012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e03012eef03b30203039023020303ad02043d43180600,522) else (0x403e02020180601f030608330702600103201e02023c01031c0402027c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18051a070033ac01a702010180010134af13018703022f33f10273040332f94d450804020233cf019e030301b43386018f030334d8010432d4516e030335bf010434e8010433cf0197020433a567070140050108023e030108043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020234c2087803030851271f2805012ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a060231b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070102e902a531b108282e1107021010190300,440)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x31d007110709013e07022ef102d92018077d0601308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f0915060103980105038d3c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001041b0900,480) else (0x34e8437e0a080d23070201fe01090522111f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff021606260418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101fe0105040810060134b1100f1e04000180010135af7c0606084f060134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f07011010020101cf102003150c06012020040301018061021c03063803080104ac0102338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db01801c0400,468)) else (if page<25 then (0x30a102bb01802f18050330e60180430419050230ff02ce1c01a20403019d31910180404205030180403f030e0502028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30050402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af0107359815019b030634a5047720040601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa08380180040534a3060878370505070301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130cd0199100f300a0e07020180403f140409060130a3028b0198283f090808080901019d31d318267f0a070702070a010a760a37091520090111060b01308501f601f1182711070504200a000180010135d81e384704031e0240030102043c0301200103020838030120010302100202080830030101ff050c0d202206013e02201f0400,539) else (if page<26 then (0x19d309101c0460307700702019d31d1180e2a072101471f0a010180021e0301018001034004020202021c0301018a01020180010340100202020e0202040c0202080810030102eb33ac0604360a3806080f0a0113381070040233840847090847190721090002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b0701018732bb6f110f084907035a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b080101b543319742021c300708020180601f0a08062907010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7601f06031a030912090135f7630c10061d030a11090132e102c908018841050202e933c610121e3810200800,620) else (0x1c03f0307040302ca430607018f05010180010101cf102003072670070132b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01270414180a660601400848030231e407180539050232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020428082f0302102802022f8602ca204712050331f0054a0a040340031518030706032ef002ea371008090126080203c4010325400201020e0202040c0202080830030131d702f21e7a04022f8503b302032eef02f04303032eef039023030332b206020332860104329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c03032eef03b302040204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a24018111126070320202003010701090e02170181070202b126190908701f210800,417)))) else (if page<30 then (if page<28 then (0x3f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780810030104b4010240010308040c0301041ad00202041acf020240010210010230080202020802013b1a9602043d1a95043c040230100202300e0202380802022d01b530cf5f01dd09011706240f580c033801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106038f080601212006010180350b35040501110801373e02493e0504018040380601050c070132c401804027110a060132c601903030080703260800018001015001011801011401010e010108040321019b05022d34a107111020018f07023c01023808020204042503002d3298029c2020390c24080236da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c090101b70a260a040302bc019d31a9380a01ac030e080231c2027701051c1d11080301b70a300707050234c90f053408010605080101c03008070302240700,419) else (if page<29 then (0x33ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911080a1e070231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f0205060903021c20060132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0132cf30100183040233977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a030333c6010532a96e0c030301c0300f0302042807000180270200,468) else (0x31d908780f040234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c030102eb30a202ca20430412071f0902019d172ed41b02bb01800a07021c380b01172ed41b02cd020c5812061f0b2d0c012d35b8020301e334de020334860103358c010433d7018702030101b5019c2f8502db10064a27090335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070135a301020c082b02130801319c435f030208100201203e085a0402020e02010180400f29070509070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050201f81731fa28082f0828080230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050104872f8502cb071809013e094f110b022d34a30711101a070529024f080c022d02d12f8503b3420d1207070901100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da30100189280600,466))) else (if page<31 then (0x42002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c080032f501040220020231d8010502160a01ae04010180010131d7010502203f6f040101e333e60a0e0928016e080102d42046030220172f68040120460203200106160a0e31070a5e070127090111250b305d08012e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e40290800,404) else (if page<32 then (0x30891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f04022f85028b01a818013e060201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e090231fc01f00f09180102130a090101f72f9748585f03060f092a0550090d0235ad023c7f040430e201a404183f050434a50c6f2020030607020180403f03020408070131f32071030235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711083f0b03018041023c04030e0901090e0f0a0702319001a20e103f050507300900018001010e02400301100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00f020401fe010918200501338a01044532c70878082e0600018001010c0440030110010304083803011020202d0400,483) else (0x4040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070230a303a34d1a040234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070133ac010431fb186e03023291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c0a0186060131f3120e78040133d0381921570501018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060235ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d300800,488))))) else (if page<38 then (if page<35 then (if page<34 then (0xa0b05020201070307060603060b06030c09012714161601338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a508020140400202780802020404020103da010303d6010303d3010303cb040333040036d70107038c030919040436f8010503ad04020436fa021d030336fc100d0309050101804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303902b030330a303a3020418181f03023291101018040233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c20030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4510310600,453) else (0x5c33c610111f513507020102070802102107020404020130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c3040878050133b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102bb0a3005070307100a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e10050331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a080101fe01111020360600,552)) else (if page<36 then (0x31f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851060231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e67030202f03310570805010439020032c401800f10021f30070130a102b30180083820060131b8018008391f050132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37281a06380a00018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070132ac245b200819490701081030030130a502c9050379240124080133d72f0a0e390f0822080134a210306921050108200202101020030132f9550657040201fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040301fe0109080d06060333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d090201fe01110d0a19060201fe011117081107070135a4020b013604370700,529) else (if page<37 then (0x1ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a3291041040050138010103ad2d3284241008500702404002023c040201018001034002023d040035af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc030908111f060101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020231b2018d020826062007016a02140504013e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d060235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d338501803a0400,495) else (0x2b126190a040426019a26190703071008023001c00f09180f11010f0902041e1a18040301fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e070202db030608040c0f0306480a012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a0709180903019d2f8602cb0f0907070a2007180901470e011f071909082a060232ee0e01291f1112070240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff0302040830060101e333ce21011621071226210a011f090f08030e1f0a27090201ff0302041820060132ff3f091007361b0701056502144005000180010102043c0301040c300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c0530050135aa083847040401fe01050418050201fe01050c040301fe0109030401ff02070810203e0700,589)))) else (if page<41 then (if page<39 then (0x21e0202041c02021010020232f330660520050134b2101769040201b630a102db180f30391f080101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a1a050133d40104318a0180083804023384500828122e170701318a0180082f040334cc03190c040201ff110b050714060103880c11030d13060135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303018830cf02db183f390603104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b3102009050301c03f020601df20030204087007013302d8272304023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f0a071060400800,500) else (if page<40 then (0x220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a4632080220010208010204100201701008030110100202100c020218080202080103040404030101e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c03014008780301020e0202040c020231a9372907070970070101e301f631d9183867060140200202021e0202041c02021010600301028f33c90e6f040203060a0937284007015b34b60864023e060103105f04040202023c030135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c30030102e930a303a310121e27070103d931d95047040235d80677030331cd02830816401a2020410900,403) else (0x5b34e60204348e010433cf0197020434da3037070110060108020e030132c6681810300f06030804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c6010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07014031060228050101f008020506020703021c060101e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020820470300,445))) else (if page<42 then (0x2d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c0702031107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104100201602004030101f00c0303010c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040232f50878030335b250300f040233cf06027e0905022d35b0020333fe010333cf010432f50187020334bd02730303368237020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e8070110490500,519) else (if page<43 then (0x208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201e0100e0146050301f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a4e0c0003b20102039a010202fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c0410030104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a020109784c0900,436) else (0x34ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040303a6010403a30104039e0104039b01040397010403930104180402621805030c020a03032f3493020533e701800604025406000180010110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c0301200103100103020878030120404003010e0220030110010302081803011e0210030102040c03012008084f0400,372))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x349501042f3493067a065a0600018001013818500301300a0e03050a07070907122e070130a403833037040260200803010180010320020603011c03ed02020180010320040202020204030101b533a567070159060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104011c01010810100301180741370a05011801021e020803010401011e01020602570300349c01022d33f10180030101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101082002011e01011010020103db2eea02e508081150111e09022eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c01020404020102550200349e01022d33f502022d33f3020233f30201800301038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110540600,371) else (0x135a020234b1130617210f0b070234c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0130fc02d3186804023395016118040134c2010333e76d020234f00667130401319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de09680602100601045a20030335ca6e0c020460060001800101040418030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe010504050a095e080001800101040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a05011c01021e020403011e01021c04020202025b03002d31a803f10301349d01022d349b02022d349901805a0400,462)) else (if page<47 then (0x5832f6110e02171948080101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005035b31e746019a031c06090199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040202b0030418070208070401e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108016b4001bf060308102808300a011f03020c121e0109082e0a011f0302043807030e28090138182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f080302d131e017110f1f06045b33d617110f0a1507045b33d6100711200e070418070612190709050a0903011e0a073705045b01f731de0110212707045b31e701f00f09040407090f090d02080a0f0201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c25a26600400,639) else (if page<48 then (0xc01020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a60060108384003012f01cb2ed702cb0711100116071a07380d0102bd019d31d33e181037070132ba20020102021c030102e9019d329118370502280102020e0202040c106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c05015b33ed0110040202e7021c10086906016b01ff0603080f61070108101709600501039159020138010321171849600500,376) else (0x33ce104003025d34b8202004025c31d701f00e061c200739090135ba6020030101e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d108018703010180010102bd32fd0203019c31d908285f050135b208480302019d31d93003032e01e033ac03040328203f040135b2082850040235b23020300f050131d908483609050132fa2b57030231d602d30828071039070302d12f8502d3080f08402107080a011004020202020469040002e979020102e9205968040001b733d4018c0301018001010c010133d901800903010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3010201e333e1018003012d32ab01ff101117500407660a000180010101e333de4031130501081002010e01010801020c0408650400,420)))) else (if page<52 then (if page<50 then (0x31cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040231d101f826022f050235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b0001807702000180010104020675040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b0180030101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad027b10040102020c03012eab02f012400f09710700358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040135b1104039700500,421) else (if page<51 then (0x1c0201e0109050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072107020e012120071a0702018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f0704023721090135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30040235aa061a204605017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060079010035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab01f80d1b2040780700,472) else (0x10e0a0f0807083008032f851a02e10f111f0603018d01c003130a07021608035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f05032d6004018c030c091812060107140d0401b101e2020802ca4603071001030b080301c8070a160a150604309a02b31007201a060502ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e08050302ca21171904041805031807090604029f38070504180807040207200603070509080212200601060b060302b61e122108050302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e0220060233c7070819011f32070135aa01020c0918202a08012eef039d022604012eef02da40080402338627040607070602010202350b0423070101c0010538060121040102cb26190908101a07013f050507110613070101c020180711050102d81a020502d811090f201806022ef002cb2619091806031c110803052d34da120707090f0702013a07071005032eef02d91a2f0907080b080101c020100f0901860600,513))) else (if page<53 then (0x198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100902040503550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201990711100f0504019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e0109071413070630a901b7020801a8280f02080721070202b80107190707212008020a350505070709011709022f8501b301c0172805035b32af019f1f3a050402ac07180238050401b70a020501c0013703042f8501b301d7041d050401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b01b2019804062eea1b516a018f103030090101870b00,516) else (if page<54 then (0x2d90804200c04060402d4042d030305030819010e0f1f060432fb11060a16110e070401830201be140c030e090502080b021001d010080a07063107090201a71a090633050301e0031b0102070603029f06011f120705041d0904038902081a0403050a080102f5090808010e0905031f0a030a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f06032f8502d9220315080a060806200b050703050307080102da10030617210604019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e0100807410101870b00,480) else (0x1b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d0803190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f1904050a072003040a07090f090201c31a020501bd0a160a18050301af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050301af121f0304180217030409100f08110504281703070717060302d90523120e10060302ac2237030402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04080a01870700,485))))) else (if page<60 then (if page<57 then (if page<56 then (0x3012020601d80a02063801073f0307030606070709040301c0330507040201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a04050202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e0602081c0c20040332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09150a01870800,485) else (0x2be0a0e0a040431a701e00e020807060301e00712060403110c070804300602029e1e0a0e121e06022f8502d90109073806031a02b1061207030213080402ca0e01240420060302c910111e040302ca030c0b1d0b15070302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050402c9070829040432a101df1903042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d03050a0e111108050502fa010602ee010602e501063e010601ff030e0b2a070709071201870b00,439)) else (if page<58 then (0x1a80705020a020e28080302b00e010907090f070402b00e0119040602bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062d32f901df0305338701d00205019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f02080903070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e23060202b10e0a1e12110602080d100f2005035b32e001d03304020f07032d32f901df030501af3002050a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f0104170503019d2f872d5d01c048081001180a010c10030503042c1608012d31f00c08029d010f070b06010707090f090d14120101c020020501d7091e010513060101a31e0204040d11030402a718070e040302be01170a07301201870800,501) else (if page<59 then (0x1b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a001c03c3020102e95a020101eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102b6010702af050901211728070101b70a040c040b060300083199010701b530bd02d602080720070231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e060202d22f8502da101818082201870900,499) else (0x1e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906042f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117050302c9102f030402b4102807090711070102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f033506022fd81b2702a303050817201a0a0330881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a0e070201c3041910030c0602018d0401bc04120a04100b0902018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a090231d52707018d018f21090f070213160c030283111e0f0109060302d7021e2103050907010801d80808080a0503360801880b00,576)))) else (if page<63 then (if page<61 then (0x2b13c060510050304020e03010206080301043c020220200202201c020230100202300103100c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e080102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040302c510200c030d0311080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c0700080840030108043c030138082003010804020202021c030120100202380810030140040c03010838020220010308180202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e010020502cb18070302040807080301e010090204033e01880800,416) else (if page<62 then (0x2e0100c03030604019008001e0240030110043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c0301040408030120200202201e0202319601f0080718050230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e0100f040401b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020108180201201010030101c020100f040101bb0c2406040240010320020e018d0400,408) else (0x432eac038a0303202002022010020202a40f05042c0f090310090102bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f080140010320020e030102c03c03090705024001032004020201c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d90818081007060202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060130873602c910100b0d100709021e0802b3112f11010204090202e80b1103030109070101c0201f09040201c03f020501e01f03020408060102c91f010a110504221d020109060c0309090202e80b110303060401900800,494))) else (if page<64 then (0x2d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803016b46019a01021c090808035b30fc6b46019a031c09040416290c0132cd0103018731ca4003022020020230a1010401f72eac038a03033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020430a31a02f0030402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c9270303080403210318060231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103019d31f62a0303100103019d3297020402f70908030233c9071818190706020206020202a430200303040418030131ef0103433196400302103002022f85038a201001910500,394) else (if page<65 then (0x71101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b7031807112d060201b70c1d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040207052b29040302cd1721030301ab110722040402d92018070501940600,417) else (0x2bd10080729050202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e0180711040202bf020407030e060201e01f020501f80703020c30060101d71018110729060133ac2802015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b5180803012001030204040301201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a01050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c1001960800,456)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x2b7010602b2010602aa010602a7010602a33c02010918060102b2024105090212019a080001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b33e6020402ab11070140050120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b53393020402be010502af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f190710060101a007020f0711090f080301c0350a09040201c03f0302040f060102af281904060e0b070131ef400202083802022f85038a20030202a8021e1d0a0e0308080102bc1d020301e107070119050301e1071110380701990700,407) else (0x202004030160019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020101e1010204110709070231e801e103041e033d07015b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d019a0700,432)) else (if page<69 then (0x1c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010202043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d030907019d0700,429) else (if page<70 then (0x1f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b81138030301c0012f01070705070101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c0301200838030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301040c1001a1040001e01f030204083007016b46019a01021c0908161a0a01018b01c31c2003060602018b01c03f060318060104111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f0504081001a00800,425) else (0x28910080704030f0c18030401fc031503090f0419080201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a07070302c42704030307070701010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c030050a09050101c0300f03020401a8070010010208010202400201380810030140010308040c030140010210010202080201300e0202380103080802020806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e0807060201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c032001a50500,421)))) else (if page<74 then (if page<72 then (0x2be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012d34b8020310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b04110702437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd100807190701a90700,420) else (if page<73 then (0x33ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b101084001a90500,395) else (0x1f00f03020438060101f10608050537060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a05030c090304060b060206080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d070101f00f0a1806050201f00f0c18041906012801c80f090304090f03160a01030c0903090c0c1408010503050410080f07020c091305030c0602040809100b0408110801030c0903090c140c080101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe0109182001ae0600,486))) else (if page<75 then (0x31d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c0301100838030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb3007090401020408092703020104060a0101c03e0105040501b10700,431) else (if page<76 then (0x2d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b007110e022101b70700,503) else (0x1fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff030608102001c0070002043c030102f0010202080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f70103432eac039003010202400301040103022020030102f520080e04010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08002d2ff4039103015001fc02014105014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212001ba0600,450))))) else (if page<83 then (if page<80 then (if page<78 then (0x200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e010080704012002060301100c020208080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc030908101b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060103d92f8602cb0304080c0d01160a0101fc0311130414060101ff040810140c01c10700,356) else (if page<79 then (0x10100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7010402b0070903025b01042d34b0020308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac071803035b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0051307040201e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022001c70300,353) else (0x601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b09012001030408020202a103180d03080601041c0401cd0400,351))) else (if page<81 then (0x2041c030102080202040418030103900102021002020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040801d50400,364) else (if page<82 then (0x5b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c03010208020204040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce02030808020234aa010402b70701080401100206030110040401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e102023389010234b10103018934af020302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e00700,309) else (0x35b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018933d401f30300,290)))) else (if page<86 then (if page<84 then (0x1c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c402c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101ce02b7020001e3010101e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a10200,284) else (if page<85 then (0x18f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb0200019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101af010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d90200,286) else (0x6e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a0101018501017e01017603a7020001900101018c010101870101018301017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c0101019701010194038d0200,267))) else (if page<87 then (0x5101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017103b70200,218) else (if page<88 then (0x1804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e10200,224) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c90200,188)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5673 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5673, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5673,0x3dc1ae0b7048818406e029,35,0x243c4648827168e0bf465a88e5257c1e50637032c2c045804b000cdb13441e40350053e0a061d7cb0896142c323230a569628163a584cb078cdd165e1e383cb8c91⟩,
⟨5674,0x2300f807803901c407b83c41c20d70648304140091,15,0x4dac9b31278229649849a693571fd84e907f093fb28224dfca06940a⟩,
⟨1887,0x1ee0d7048818406e029,42,0xb150fbe18383058a2112a32c52288017f86a00f280cb03c78cda2bb03364ac715962b803354b0116012c00336c63314ad2c502c74b09960f19ba2cbc3c805030ebe1e38b0896142c3232303cb8c91⟩,
⟨5673,0x67444942300f807803901c407c03dc1c20d706082a0122072,10,0xb150c2118383ef860b16112c2858646460c91⟩,
⟨1887,0x7b835c122029,27,0x22e83af9442170058a43c80c662c04584cb00960f2b805658ac715d82c00337466d0cd519b2336c3c7078f0f2832303cb8c91⟩,
⟨659,0x6eac4940f807b83801ae0a804300e0060008,14,0x65a89bf257c0a4c95186a028842e00b0896142c3232304d10c91⟩,
⟨659,0x24a07b835c10c029,41,0x13911e04308460e0c251976305884a829318cc5808b0982d42c02583cacb153c07cc58004200cdd19aa336c3ca137f28140cb0b0196062c225850b0c8c8c19163e583af879726781d804d10c91⟩,
⟨1934,0xf807903981c00b704801fc08203701800a4048008,22,0x20e03e7051c26fcb00960f16ee5808b098c5819123228b120c0905483230a68162819163e583b00c91⟩,
⟨1936,0x3e01e40e607003601820b7048021c0fe07602080dc060029,47,0x41d02f38e170c104e344a08ab8181a309449c0c3a0d8026fc36106ea179e3024b0996242c1e067064496092c0458041f3806705a81e383ca032c2c065818b0896142c323230a6815382c50322c7cb076002ae00304620c91⟩,
⟨5673,0x24a07b835c052009,68,0x241c488c6b889d1043e3ba070b8d3c00ce0ba8a05937f20b6580cb03000f11c0218842313a028a84e3455c0938107e2310a9c0bcf2c26583c51001751812589064494d02c500030b0496022c020f9c2160c3a0eb01e4065a92be19164af095188ba1d483a8c149933c1344502863714112c225850b0c8c8c1f2c1d7c3cb8c91⟩,
⟨659,0x12503dc1ae029,76,0x19c80f041db85141ade04dc12005e702aa1b1c3040af30b2625044638c0d055458a455c0a20127005d45e78c092c265890b078c892c125808b0083e710e420fc418067808581d343c808c4196a238095e12be254622e80ab8ea31d480030149876026782688597941118dc4dfca05032c2c065818b0896142c323230a5694ba29a054e0b140c8b1f2c1d7c3cb8c91⟩,
⟨5673,0x12583e01ee0d705b824010e06602080e0060008,45,0xba60a0a41c45bb87ef0b8226fc4a38cb815ce010031a8263083e42381f390610ad25804b0793102c04584c62c0c89191458906048cb525784af89fd940b2822502864614a029bc58a06458f96218800304ed0c91⟩,
⟨5674,0xdebe9b01800b602080e8060029012008003e008,9,0x7ba0c481e7c2fc829b11725340a6f0760⟩,
⟨5675,0x33a20f7070835c14009904381a4082029,26,0xaab0d3c272238786a8878603381e50a05941128145340b140c8b1f2c00303aa02930ebe5844b0a161919181e5c6128c91⟩,
⟨5676,0xf807403601ae0a805002641200870330104060010,24,0x1a8c301470f03b717da0670b01160107ce4feca0896032c0c5844b0a161919185340b140c8b1f2c00302b40c91⟩,
⟨5677,0x19d109403e01d00d806b82a01400990438198082030,13,0xd46180a38786a88bed03384feca0896142c3232300060c91⟩,
⟨5678,0x7b835c1400990438104052008,44,0x1c8002ccaab07871c3c584c0b5960f2c5416cc0201601083e246cb01162d2c581e50a05941128145280a6f09da184a0a94b1482a429a058a06458f9602ae00303aa16112c285864646076005261d7c3cb8c91⟩,
⟨5679,0x33a00f706b82d814209902080a4010005,38,0xa080cb5181226fcb120b791914584cb07962a0b660100b008630210c5808a5002a429a0055c2c406bd29bc58a06458f960ec027683aa075f2c225850b0c8c8c0f2e15c41498c91⟩,
⟨5678,0x3dc1ae0990438104052008,37,0x9470c4832d43dd14100f3c302414d96240c3e22d4644962f0b101af4b1714de0ae22768b1482a429a058a06458f9602ae00303aa16112c285864646076005261d7c3cb8c91⟩,
⟨5679,0x34dd9d10a004a01800b603f81040740300148090040008,7,0x1ee8312079e11880a6c45a8760⟩,
⟨5673,0x1ee0d70438104052008,71,0x575c9ee95c327982e8854205c10fde028002003e7128e18d89c885152c0218c00c901952c0458bc65a9465282027b060486fb2c481dd83c38c8a18cc2960b09858802d6583c34810612c5c58a461282a505480a64a05940d28145818a5014ad29a05378b140c8b1f2c15c4862015700181d804ed075405261d7cb0896142c3232303cb8c91⟩,
⟨5676,0x4960f807b835c150099048021c0cc04101c00c0030010,29,0x9bf16f20f381de162c196a518ca080c0928145818b0896142c323230a6f162819163e584ed16241912584cb0796092c0458041f38c91⟩,
⟨5678,0x1b21d6383f81f00d806b83241800ba04d826410e08102080e0060010,22,0x5d30e1e07d44e4461d0bcf0fde27144df894719704feca0594112c0c5844b0a1619191832d46458c91⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨5680,0x1ee0d70438200082029,53,0x5e71a1617b83e4879e0dce1c00360162b179e1a2831c83ce26fe5028a6814de2c50322c7cb015713b40ba8480930f12345820b09960f2c125808b0083e72c58019cb01960600180b5016b162906581d50b0896142c3232303b002930ebe1e5c3ca0c91⟩,
⟨5675,0x1ee0e106b821c082029,44,0x2c560fa836006ea116a4af8b1716302c26583cb04819c261e2768862140a2c0458041f3962c00ce580cb0302d405ac58a419607940ec0055c00614d02c50322c7cb075405261d7cb0896142c3232303cb8c91⟩,
⟨5673,0xf706b821c082029,73,0x124727ba49dc774120f28ba4e504a50cae0c4826f83438b792c56309461d06df0d801b0837508b525464af8b170cb82c602fe45fe962c2c265890b07819c19125824b01130f2c020f9c03382d405ac0ba8b14875413b41d803ca140b282231b89bf940a0658580cb0316112c28586464614d029ac5378b140c8b1f2c1d7c3cb90c40526055c0060c91⟩,
⟨2261,0x6eaf3a224b07c03dc1e20d706082e81500a004c821c0d2061,48,0x75e23541c988ba158427fc60693b7196a2fb495092fd26a62ae09e79459180a57acaef907927164e345738d462aa234146878e1d1c3c35446108c2527f6502ca08940a29f858a0862160f2c12424494296112c2858646460c91⟩,
⟨5675,0xce883f81ee0d706482e814009904381840aa029,64,0x1266121c4c1875e10e04cd845d0b1712704edc6570ab8279e2fb495092fd26a432e09c69459180a34d8af595df20f238746a30d051a1e321470f0d5127f6502ca088c6e26fe5028a9c162821880a4c0ab90912c26583cb0480f400184a1461d0bd7133a5844b0a1619191858a465a8c8b1f2c1d7c3cb8c91⟩,
⟨5676,0xcbb83dc1ae0c804c821c0c2029,66,0x4b211231e4c43cc8180d4b20dc3ff8687958922804d4899113cc195c2a101be81d21450006816c018c16622880a08940d20b6502819614ec2c50322c0ab8b412816424428b85682c48322407a0af32c26583cb048b562c0c2cbc006128518742f5c7cb075f261e0a4c4ce96112c28586464607972c525808b008c91⟩,
⟨5676,0x65dc1ee0e006b826410e029,37,0x98826a6343cb158d512c584a1461d0bd716f22bccb0985172122583c4ce96092c044c3c5ab160128162cbca08940a2c0c5844b0a161919181e5c7cb075f052658a42b40c91⟩,
⟨5678,0x19d107f83dc1ae0990438184052011,33,0x8d509de217c15500c6181222d4a0812be0f285340b140c8b0526055c006056805a80cb04ce96112c28586464616292c48322461d0bd71f2c1d7c3cb8c91⟩,
⟨5675,0x67441ee0d705d02801320870308168052011,23,0x11500c60a202c562bcc59796142c323230a76162819163e583af800c2c4832243cb96132c1e5824b170c91⟩,
⟨5680,0x1babda76c874dd9d107f03c41b40d805d028013609904b01d80d0067030816c0800290138090036008,30,0x98f0c9520fc57c4af58cae12e421f05ec8cb82490168c3e486fd0dce22d45fc82aa17fa5340a9c16282c1032d4942899d0b4824042cb0700⟩,
⟨2261,0x33a20f706b82e81400990438184052011,39,0x4af060482b52c600ac02cb07562c5623543ca140b18dc416ca0514d02c50322c2b890c40526055c00602d406582674b0896142c323230b149624191230e85eb8f960ebe1e5cb170c91⟩,
⟨2261,0x19d1cbb03dc1ae0ba04c821c0c2029,41,0xe40271a288055c014e04c2557048a906a09e041d083806bd11aa1e50a059411294058a064590c4052600302b402d407ce0cb04ce96112c28586464616292c1e582461d0bd71f2c1d7c3cb8c91⟩,
⟨2261,0x67441ee0e006b826410e029,38,0x60492bc018c4a8c45d04640064217c35510df11aa2de4b0996242c1e3224b0487942c0c5280a68162819163e58862029300180b501f3962c0ebe0cb0b0896142c3232303cb8c91⟩,
⟨5675,0x6b1f4da0f707383801ae09904380dc060029,42,0x9c58e1d212228804ba099e0616102ca05941128140cb0b08961429a058a4b120c8a18742f5c542160f2c32323005d94a02c50322c7cb06ad16f21e5c14988d507ce58b03af800c28c64a8c95e0c91⟩,
⟨5675,0x358fa6d07b83801ae0990438198060029,57,0xa201c8011505738ffb016826783cc88b82c5640a42e085b30102020800c81ca25782fd4604940b28225028a501628191643100ab962905a80f9cb16032c2c044c40afe96112c28586448d9624191403d05798b5711aa3230597800c18742f5c5bc82931f2c1d7c3cb8c91⟩,
⟨5678,0xda76c8b643a6d0a403200c205a02a80a4022005,5,0x45403182880b0a1619⟩,
⟨5675,0x1ac7d3683dc1c00d704c821c060029,57,0x103022c63b4872195562b2e34d89b10c6f271632146a8962e279423c85fc82a417fa58ac542160f281650449bf905b28145340a76015705a80cb0b0896142c322bcc5ab8b2f2c4832286460c3a17ae02eca50162819163e583568b790f2e0a4c46a83e72c581d7c0060c91⟩,
⟨5680,0xd916c8758e0f106c035c1a00c905c0280132087,5,0xe1d190a502ca088c91⟩,
⟨5681,0x6eaf4d824b07883a01ae0cf06682800c2051026010006c011,13,0x126712fe326c5348464117222e8a0594111342266055d845c⟩,
⟨5682,0x1b4ed1f67401ee0e006b81c00c203701800a4022005,14,0x95e0c092546031820594d02c50322c7cb07970d5a0a4c3af8c91⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨5675,0xd6383dc1c00d704c821c060029,66,0x9280aa80f9856ac68786e712fe26001580c091936309495e0a6908c858c445c88ba2c642ae05420a222c602aec22e0ae7212218fc14a0975260a26604d0962b0176502ca08940d28145280a68162819160030b1482d407ce58b019616112c28586498816241914323035688d518742f5c5bc82931f2c1d7c3cb8c91⟩,
⟨201,0x6b1c1ee0e006b826410e029,43,0x38749c58c852c5c2a1084880c9089a13bc21707512c5630e85eb962415e62de4645079428162cbca08940a2c225850b0c8c8c29d858a06458f960f2e0030b14856807ce58b03af8b57123623541498c91⟩,
⟨5675,0x6a6b3a024b08803a01b00d705c02801320900438184060008,9,0xe1d14442b9c31f82940d5a502ca08960f⟩,
⟨5680,0x6f5c0aa04d0120044010005,4,0x32071c04180f4⟩,
⟨5681,0x1e20e806c035c19a0c905c0280132087,4,0x27163874a059411⟩,
⟨5675,0x7b83c41d00e006b826410e029,54,0x60486e725781e7c45c808202be0c2c00f8770144458c454316302c482c2c62c0b3e16ee58ac9fd940b28225028a5014d02c50322c7cb015700180b5019616112c285864646079716ae246c46a8293085c0f9cb16075f12ea42444d0960f2c260324b148c91⟩,
⟨5682,0xd90e9b01f00f2073015409203a014809c022005,18,0x3738c090f3e58900410c58003e2c58b140c8b02ae0b5019616112c2858646460c91⟩,
⟨5683,0x69b33a00f707483801ae04901800a4022005,27,0x18fc3568ae915f858c8597941129402d5c48d829328c60ac061294d02c50322c7cb075f05a80cb0b0896142c3232303cb8c91⟩,
⟨5675,0x3dc1e20e006b826410e029,33,0x107c27482888b1988b905643094b15941128145340b140c8b1f2c003016a032c2c225850b0c8c8c0f2e235421703e72c581d7c4ba960f2c260324b148c91⟩,
⟨201,0x1ee0e006b826410e029,63,0x9482f48ae71a16020868b87cc0f3e41f06a886e714443024b1912bc0e0022e415802b22c482c2c3bb0c58167c2ddc5eb8c3a2c5625d4982842e2c1e584c064891b26202d5c46a82d407ce58b03ca13fb281650449bf940a06585844b0a161919185280a68162819163e583af879705260030b148c91⟩,
⟨2261,0x1f00f7070835c19a0c90540280132087,8,0x1a2e3900aab138a1c3c3544a059411⟩,
⟨201,0xf706b826410e029,52,0x18121b9c95e07a5117002080af830b00341dc051008d5150858c007a162405a82bcc64503e72c262d04b00960f210c2d5cb010751133c26844ce909501921e50a058b2f06585844b0a161919185340b140c8b1f2c1d7c3cb829302ae0030b148c91⟩,
⟨2261,0x6b1f3a00f706b832010e029,38,0x95e0c09117205981fa844d144015001f3855315e61454b0081900d762d5cb010794165e580cb0316112c285864a5694d02c50322c7cb075f052600300649624191432303cb8c91⟩,
⟨5675,0xd6383dc1ae0c804380c0052011,42,0x373879e1812020895e001a168222d4251050209e60ac015902a50242502c59794d02c50322c7cb029302ae019c06496032c0c1d7c0061624191430843ca16111440582446a96142c3232303cb8c91⟩,
⟨5675,0x6b1c1ee0d7064021c052011,34,0x14810f038a154c0780af309e61d58215962b165e52b4b140c8b1f2c0a4c0ab80670192580cb03075f001830843ca16111440582446a96142c3232303cb8c91⟩,
⟨2261,0x358e0f706b832010e029,35,0x1e781b8801f023a0484579851412342d581f3962b14403084b0488d50f282cbca68162819163e58149815700ce0324b0196062c225850b0c8c8c0f2e1d7c0060c91⟩,
⟨2158,0x1bd7ce8892c1f006802b01540740310148064010005,28,0x294a21b810706ea090e03d81358bed13d2279c0e5001906e21ed43cf0049023a5844b0a1619191852b4a68000f02ae15000780c91⟩,
⟨5675,0x1b4ed916a6c49611807883601920c1058026012008702a8114052019,22,0x931134d2bb02f3cacd06a81d42043c5420bf913ce071c0e516062c225850b0c800c190a3e58b098c91⟩,
⟨5676,0x337597712584600b002900c8034010005,8,0x6d615d8087826b0ae243102a000f0⟩,
⟨3885,0x6a6f2ee24b07c03dc1bc0d8064826012008702a8100062029,46,0x93c8f2d2bae2624ae195c12b8056345dd8b8f27224d348a80bcf0abc58b01be80192c56321461d075810c452b4b140c8b1f2c055c4b3079400ce5890645161316ac4c3c07805142c065818b0896142c3232300060c91⟩,
⟨3885,0x6a6f3a397712583e01ee0de06c03241300900438158080029,46,0xaeb95c324f22eec9c8934d22a02f3c2af162c00325194b1592851812309409182a402423cb4078054015e614509878b56295a5340b140c8b1f2c055c4b3079400ce580cb0316112c28586400616241914584c6460c91⟩,
⟨5683,0x358f9d107b835c10e03001600a4032011,39,0x4703cf08b508ea4af05ff8c090df61de415202ee02420cb0a68162819163e582b8829302ae019c06496032c0c5844b0a16190ebe3198b120c8a19181e5c52c08d50a8003c00060c91⟩,
⟨5683,0x1ac7ce883dc1ae087014806402200d,27,0x2783638af30b2424101b30756085658cc0410b2f2c225850b0c8c8c295a58a06458f960ebe1e5c2b8829302ae00302a00c91⟩,
⟨5684,0x6a6f3a224b07c03601920c104c024010e05602280c4052019,18,0xb158af318741d583ac08622c225850b0c94ad2c50322c7cb16241914584c6460c91⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5683,0x6a6f3a20f706b821c052019,41,0x6fb13d81de417701212c680064b1980f00a800cb0a68162819163e580ab89660f28019cb0196062c225850b0c800c18cc323052c03e71e5a2354b0980c92c520a4c3cb940a281a2cbc3af8c91⟩,
⟨5684,0x6b1f3a226612583e01e20e506d036019a0c906082e813009004381fc0b0011,21,0x6a808302de497e934d24c45760af3159a2b2c3a849428c852c0c5844b0a16191918322c7cb0c91⟩,
⟨5685,0x19ba0bf047022009b04c01fc0e206d0338170078030013808003601800a0044018008,8,0xdf20e801d084de15ca0cd81268254⟩,
⟨1294,0x358f9d107b835c19a087014806002200c,76,0x2b1a14388a4934f27142f3c35406bd2c6a32b8924034f01a41f243cf06e705601e1c61d1634196a4af845a88ba11e423b4063016617da2fe44f409e7039400649fd940b28225028a5014ba29a054e0b140c8b1f2c15c4862015712cc1e50b1480672c061d7cb120c8a11aa582021589010a2013cc07a0af30a040324b0316112c2858641498c8c0f2e2cbc0060c91⟩,
⟨5684,0x9400dc06002f014809002200a,3,0xbb8372875e⟩,
⟨1294,0x35379d107b835c10e029,54,0x1c607e00dce17c86048cb525784af845a9634072c13783cf008101041438542163015e610ac28104f32c660f9c7968b2f281a502819614d02c50322c7cb057121880a4c0ab962900ce0324b0196062c225850b0c875f001858906450c8c0f2e2354b098c91⟩,
⟨1064,0xe003e01c20c105e02e014004001d00c4052011,5,0x134d130810a04310c91⟩,
⟨1064,0x1a9b07b835c10e029,67,0x4500941934d024610a08190f1b2b1a5588ae28bb9221644149c505c106fa2a1001400192c600f9c2cf89e70948454457985152c02064035d8192032a246c9880b572c04143846a8c8a2c26502c597940d281452b4a68162819163e582b8829302ae25983ca162900ce0324b0196062c225850b0c8c8c0f2e1d7c0060c91⟩,
⟨1064,0x7b835c10e029,72,0xfa82b4410682122a4a5410a5314c92a245454a8b0a0908cc317c6010b1618b058905168267181232d414a02a405dc048495e12be1174099021708b807ea03c02a003e7260a1454b0081900d764c40b0116092c1e10a003380c902ae003c0060b2f28220cb0b0196062c225850b0c8c8c294052b4a6815382c50322c7cb075f0f2e15c41498c91⟩,
⟨1294,0x1f00d8066831813009004300e8052005,33,0xf022716308461281230a8232ec281879429a058a06458f962a78565866a8c8a2c26583c66e842b2c045804b0003e619b6580cb0316112c2858646460c91⟩,
⟨1522,0xf706b81a4052005,53,0x1634116a1e7895e0082190e00649b109f026ae4e2c6108786184a1e509bf940a29a0565866a842b2c04580448d00f4150858c00ab82d406580f98b018af32c262d58b000cdb2c0c5844b0a0293165e58a06458f960ebe586464607972c1e33742140c91⟩,
⟨1294,0x7b835c052005,67,0x49203e488770dce40c46048ff925781c004790973133c0ad415802b2054a03382f9050e150858c00ab937f20b65028a68162819163e5866e158119b2554466a955a19b00b501960901261e2bcc5ab0b2f2c1010acb0116011234580014983e619b61d7cb0196062c225850b0c96241914584cb078cdd085032303cb8c91⟩,
⟨1522,0x7b835c0d0029,36,0x18124af011e82b505605340b140c8b1f2c0b5021596022c022468b00029307cc336c3af96032c0c589064516132c1e337421400000a1c0cb0b0896142c3232303cb8c91⟩,
⟨2261,0xe403c41d00e506c03341920c6,3,0x4d5c9b1138b⟩,
⟨3885,0x6c882380d805c026412c08602680e4052011,25,0x5c007e240a45c00ff9212a25cc4cf076011da1288b0196062c225850b0c8cdc2aa23354aad0cd82c045804b000cdb⟩,
⟨3275,0xdebec881cc0d805b826412c08603f81b809a03a0148098022007,34,0x7fc903112e622883eb07d9129a0e30665822e0fc41e7836882ee1e5a42383ca032c29745340ac08cd92aa23354aad0cd808565808b00960019b65844b0a1619⟩,
⟨550,0x359011007883a01b00c906302a013009004300c0010007,15,0x89878106ba19760f9866d96032c0c5844b0a153c2b2c3354b078cdd⟩,
⟨3275,0x7b835c16e029,54,0x6658a840df8303446a8c09289a32d495e12be2822416c66c959619aa589064516132c1e33741130c210f0c30942f900000a1c10acb0116011234580014982d407cc336cb01960606585844b0a0428294058a06458f960ebe5864646079728144dfc3ca0c91⟩,
⟨550,0x3dc1ae029,70,0x4c587aa0f1642444b9899e28b225284a687b117f21b7436886d30dac0bb811e075e116a332c1130c210f0c30942f900000a1c5890b05842b19142404b01161305a84c3c48d16012c1e5568ac603e62c00337066e8cd819b2336c214029329ac5340a50162819163e583af960306585818b0896142c3232303cb940a26fe31b83ca0c91⟩,
⟨1064,0x6c8b59011007b03601ae0c604300e806e03000b8044010004,21,0x2610d402ae05c0112d22620020826023609b63368b078cdd2c045804b000cdb00000cb0b089614⟩,
⟨1294,0x9b02d80e4069032015807003701900bc04c016,8,0x163254983eb0be7096a12d025c8c91⟩,
⟨1522,0x7e01f20f607403941b0099,3,0x4b98a2f9092⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨558,0x37afb22d6403941b00d705b026410c06901d00a404c011,57,0x9731eb81f544a6838c197e4dd89bf0008085008d826d850e045c1f883cf00000da2055c36b02ee165e5280a6814d608d65590aa28cd62ab4336016a032c0ebc22d463316132c1e33746108794181a2fb42f90c252bc833641130c0508565808b00960019b65844b0a0c91⟩,
⟨558,0xdebec8b5900e506c035c16c09904301a4052011,30,0x36e88bd10de08b837d8c0e17da1de452985f2180a1e5011314d62bc833643af08b52c225850b0116012c00336c63316132c1e33746128c91⟩,
⟨566,0x998494099,3,0x4254a21133c⟩,
⟨1064,0x3757a6ece884041f80f907082d8132030,3,0x2078a239095⟩,
⟨1294,0xd916c874dc14007b03c81d00e406d036016c0990430190070030,31,0x30bc31c8bd70d402e00214148925cc32e062d1092216a58905f68bf919b45790b0116012c00336c11b12a318cc584cb078cdd1826513466c8c91⟩,
⟨1887,0xdebe9bb3a206501d00dc052011,11,0x314000079e047858d017706d329a00cb03af042b⟩,
⟨558,0x37afb22d6403601ae0b604c8218052011,27,0x1438117140b28220898a6f0f9608d61d783af88b5184a0ad421596022c020b5019614d0123408d895196062c225850b000cdb⟩,
⟨558,0x1bd7d6403601ae0b604c8218052011,51,0x4d4431c8af20d402c585b78bec0850304ca44945025cc32e02f91092216a3230b10022e184a0ad43af842b12342d583af02d4116a0cb0b0316112c28502c5979411044c5340a6f0cda2bc83364b09960f19ba5808b00960019b608d89518c91⟩,
⟨1064,0x1ac907283601ae0b604c8218052011,34,0x8358ee0261c2f4018f8bd7085a32f461893a10be41e50a059411044c11acb000cdb2bc83364a9e0cd52ab4336086203270ae208d89518c6821243230b0c8c91⟩,
⟨1294,0x1ac907483601ae0b604c8218052011,32,0x20d63b809870bd0063e2f5c2168cbd18624e8c3ca140b08d6580066d953c19aa556866c10c4064e15c411b12a318d04248646145008505864a088c91⟩,
⟨1926,0x1b23133092c3f410107e03841b40ba03900c0052011,10,0x21c93000efc3128a23944317c2323065c0c91⟩,
⟨1044,0x6b2737416006c035c16c09904300c0052011,55,0x414482405e716da4de42c006650628118040f0cb528f230bc20a0b1017ae1a805e8078615fe4c3848d0b562c063358af516022c02580066d83270ae208d89518c682c3e51402140cb8216a502c66d1411195c5224973050e2bc83364849022619185880b0c8c91⟩,
⟨1044,0x359216006c035c16c09904300c0052011,9,0x10a528822070b0304140f283230b0c8c91⟩,
⟨558,0xdeb83601ae0b604c8218052011,25,0x91a133810a4617842d0858105085a850e1918587c6341619045c08d8a0594112546544466d16022c02580066d8c91⟩,
⟨1064,0x197706000c4052011,7,0x24684ce04292c0458044d1042c⟩,
⟨1294,0x6b1f37594908c03601ae0b604c00c4052011,38,0x5df8c310ac85864b0a02ec04802bb863216110f360c6421589020a281ae8987091a16ac580c3ca140b165e504423596022c021098212842d05a80c9c2b889a2085810a0b000c91⟩,
⟨1066,0x358f94908c03601ae0b604c00c4052011,29,0xbbf186232301760aff2c321374b0a05840b2c15f46321611085422d0b03050e08500c9c8620571134410b4216079428165044b000c91⟩,
⟨1294,0x66ec3f00f605b00c0052011,14,0x9cf944118943230b0c961405e2584445a081c065658183ca0c91⟩,
⟨1380,0xd6489983f016007b03c81d00d80380080032011,19,0x14c82300cae17a032d499e1478288651e46178cb8282a312864616202c3e31a0b0c8c91⟩,
⟨1905,0x1bd7d3766e84cc0f907403601ae09804301c0052020,20,0xee251085c00c4a26aa4d389a893480ce032e0a0a8794165e0898af20cd92c045804b000cdb⟩,
⟨1905,0xdeb83601ae0b604301c0052011,41,0x75f09202fb43b880f0018c000011c88b52c2258502b2141125465340a8896022c02150061282fb04980b7ca5006ba08d61450b01850e0854584cb078cdd295a579066c82262c00336c1170c91⟩,
⟨558,0x6f5c1b00d705b0218052011,44,0x8ce43c4131091a21884d549a406410ce0585c65c1624282a1df03bc877a0ee2309417d824c05be145035d16030a1c10a811716022c265804b0795ea2bc8580066e8cd919b61e5011312a3294052b47cb046b⟩,
⟨1066,0xdebe7473742660fc03e41d00d806b826010e07103480a4040011,38,0x30404de0cb814c057780b00cda117c5f48cb5195c2f3c3c20c662c264d549a713480f00583c33816090f282cbca0894ba2a2200302b890c41d48315465c1415044c1de83ba8774⟩,
⟨1066,0x6f5f3742660fc03e41d00d806b826010e07103480a4040011,50,0x62d0c5f14fc29a0a1e1049232a3a7ca26145f2bd257a0973130026aa4d3897b134809b61c004b300fa02bc0fec14305400a2a0a549881602085458903be077a0f28502ca0894a0295a53407cb046b1d4801780061603085a32e0a0a8226⟩,
⟨1294,0x337412807c82d813008703400c0052011,19,0x399447b9614116c5844b0402b52c0414402798515019c0ac809087941d484a8c02f000c⟩,
⟨1066,0x1bd7cdd09983f00f906c035c13008703881a4052011,19,0x2f3cb09934e0f00583c4b316090d201aec354141508541e50113046b1d483154612877a⟩,
⟨1905,0x6eaf4dd9d112588303800e106082e81700b105001c40740300170090022005,9,0xcae22920d3892280820f921e784809608⟩,
⟨1905,0x6f5f3740f906c035c16c09803880a4042011,57,0x13cf174629a4542163015e616582cd8771130c4d385f40bcf18cc1e10b0992f60f0058d0b078966116a582435c06900d761aa035e879428162cbca08846b00e8055c02f000c0ae243107520c550ef41dec3ba87742bc45570ac695e52b885790215050e085a534011712a3⟩,
⟨1926,0xdebec8b58f9ba12582600ac03b01b80a4040005,12,0xd8e2bcc087859609e621bc48214ad02ae15c4862075e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1931,0x1b22d6387e42000fd07803601ae0d006082e01500a004d82400c0040,11,0x2e9c4b393fb28165570abe158d2bca5710af20bcf⟩,
⟨1926,0xdebe74737426607c83601ae0c104c021c0e206901b80a4040011,49,0xc9c0f1614585e78cae0136117c233046715ce0d380fe825401041e783c3149617d031984ed12f60f001e5059794a0295a003c02f10c41d4831543bd07750ee810a8b1a042d02ae534003a000c2c2e584cb0796092c481df07cb046b⟩,
⟨1926,0x6f5f3a39ba07c83601ae0b604c01c4052011,26,0x3cf058801a230604cf06700f0c58d03af160a116a58203ca14de00e8055c00605711d484a8c3bd050e085a08b8a680771⟩,
⟨1931,0x37af9d012581c40d204101c00c004001900b8044010005,12,0x73a09642d98ae300800a18a5014de08d615c4b009602⟩,
⟨2076,0xdebe74049606602800c004e02000c8044010005,14,0x10083a30104020012c8257294052b4235800f00e8246cb009602⟩,
⟨755,0x37af9ba07c83601ae0b604c01c4052011,64,0x1bd432d455c09412c1e220026402f3010016cc00c802813ce2c34a930aea18b42f9c62f8ae308cc2b8822e881c04ce136c07d015e01e0150028a819016ae58083c307712bc010a8b1207740eea1df03bd850e0f282cbca088226295a5340a9c0f9608d601d00ab805e001815c4752022e2546580c2168c91⟩,
⟨1066,0x4cc24b08803e013007103480a4022008,15,0xa50b0784662c26317c35d87870eec1de47cb046b18aa10b46460c91⟩,
⟨755,0x1bd7cdd03601ae0b604c01c4052011,20,0x2c0422d428a82b2024210a8b0896142c32323017994a029a03a90951805e001808b82168c91⟩,
⟨1905,0x364412805b02640d006001800a4022005,13,0xbcf212a584c4cf160f117022e406702b200bc5844b0a1619⟩,
⟨1926,0x92c2500f806d036016c09903880a4022005,19,0x26844d2160f212a584c5ba87870ed01dd83b896251918323c7cb046b18aa10b45eb8c91⟩,
⟨2786,0x1b22d4d092c1f20f607803a01b00d704c821c0c0048,11,0x341c9880e421aa225d4b0489a41444583ca0590c4⟩,
⟨1868,0xdebeeaf4d80f907083601ae0b604c80c0052011,12,0xc701d3020f875e134222e4b04846b1d4808b89519095⟩,
⟨2841,0xdebedf7645a9c07c83c01d00d806b82d813206002400c0052011,26,0x78111532b32390470f15e32bc0555897312cd1c843a6c6a88a200e982f3cb0b961315c4502ca0882261d4808b89519092⟩,
⟨3263,0xd4e69b41f20f607403601ae09904381cc0c0048,20,0x1e04454cacc8e411c3c578caf0155625cc4b345bb0e421d363544b098a202c1e502ca089092⟩,
⟨2841,0x1bd706c035c16c09903881a4052011,33,0x41f05282684b048cbf08cc317c3bf0e6416325890b0a07680ef81dec612879428220898a500f9608d6017862a842d17ae1e1875212a3001808b8a68140b⟩,
⟨3275,0x6f5f5939d012588c41c20d806a02e01320490120044010005,7,0x7c0408b0a0b7c4218aff1602⟩,
⟨3885,0x1bd707403601ae0b604c81c4052011,60,0x20e6431c6570a6522620774a1e104717f4465874f945902e0332caae15e32bc0579497313fb044c431062a8ded21241c0015816202c2858440ef0c642c4a584804a8a21214a2f384cf0e640ee22f5ca0887861d484a8ca058794019c22e015904a2054a2c6402f042d29a0055c006022e⟩,
⟨368,0x1bd7d91e7444960f0064030016c06801800a4022005,26,0x47b87d80f661e6c0410019038c2fe8a2c88b602e0582025102a502ae22dc4d016252c2428844cf00ce11700ac8a68005e⟩,
⟨755,0xdebe6e81b00d705b01c4052011,45,0x1446195c42e40fd15e51826332c21381701e5a077851090a52c4a58505e7161218c858444cf0e642c4022e03b880ce05642c64849078617ae0bcc2168c550f284feca059411044c534075212a302ae0178006022e⟩,
⟨1063,0x6f5f4df9d012583e41c20d806b82640e00490120044010005,13,0x144325aa30c46250ccb2c325850632161127f650448490c91⟩,
⟨2841,0x6c8f3a024b07c83d81c20d806b826410e070,21,0x1131208e35542f495e01a0a171871212d725b016fca21946b1894502ca0890c41bda42489881086⟩,
⟨1471,0x674049610007c83d81d00e106c035c132087,18,0x89890471aaa17a4af00d050b8c389096b92d80b7e502ca0890c41bda42489881086⟩,
⟨1063,0x1bd7ce803e41c20d806b82d81320700300124052011,28,0x2c1e584c3a60c431878510c2df8770184a1dc458c8444084e42543ca1411044c53407cb046b02ae0178006131012363a9011712a3⟩,
⟨1471,0x33a024b09403c01c00da05b02640e006002480a4022005,9,0x7710ed610b8b079613179e31287cb046b⟩,
⟨1868,0x364412807002d813206803000a4022005,4,0x85c584c3b88bcf⟩,
⟨3275,0x12807c83c81c00ba05b026410e06803000e8052011,11,0x22e0159099e088839903a600ce0f2801780060bce⟩,
⟨3885,0x1b23d7a69bb3a026608803e41e40870348124052011,18,0x20f82941342583cb09845618ca317c222076a1cc81e50235805e00184c4048d8ea4⟩,
⟨1063,0xdebe7401f20d806b82d81320700300124052011,33,0x79f2c68020845c801f085c583c575161316ee2f3c79687660ece332c59f8bce084e246c9880b5728162cbca0894a029a03a90951807402ae0178006022e⟩,
⟨3885,0x67442500f9079038016c0870300124052011,17,0x75105e00ac83b50e64116a2dd85e78bce0f2811ac03a005e0018584cb079609⟩,
⟨4177,0xdebe7444960c005b015809204001880a4022005,19,0x1b1c0bb84560ebc24302cd886f12081e6c2148425084c4a8c0ab8571133c5828b0409a0⟩,
⟨5397,0x1a42ce882d8076036,3,0x1e6c3ec07b9⟩,
⟨4177,0x6f5f3a224b06002d80ac04902000a4022005,16,0xf681f143d9924b11ee545445b08b7061a41444d0099e00e82960b051608⟩,
⟨5673,0x66e84cc24b08802ec0920410180044018005,8,0xee1a442d390df0b5211ac2b890c4⟩,
⟨5683,0x4001f20f607403841b00d705d026c132087,15,0x41188988d55218a3414814906b1ff44feca088ded2ab84b60a059092⟩,
⟨1063,0x6f5f3740f906c035c16c0990300124052011,34,0x41079e2c522460b199634288622d43b60c2502d803382161051212a3cb4b09960f2c12109c52c0b2f28220898a5014d000e8055c00610c41d4808b895182f3⟩,
⟨3885,0x6b1c1f20e807083601ae0cf063030012c04101800a4040008,9,0x638052441189e993fb281650441130760⟩,
⟨5685,0xce8838016c06001d00a4022005,8,0x19422d45bb0bcf179c584cb079609⟩,
⟨5686,0x1bd7d4d89981f40ce03001680600240100044010005,8,0x15702bfc1299630010629949e794a0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3885,0x37af9d1cdd03e41b00d705d82d812c06002080c0052011,26,0x7968e9d2c6c58d43488b520b4e437c2d4891808d6055c02f05712188584cb07960913b43a909518c25019c5340006022e⟩,
⟨5687,0x67441f20e106c035c1800ba05b026412008703801a4060029,13,0x10a50f06207861e1446288e510cb19822621883a909518c25⟩,
⟨5687,0x1bd7ce8e6e81f20d806b82d813206002080c0052011,34,0x57401a80b2c21bc4820a08116a58d45bb0bce2c6e3cb415200ce13b41d8059794d008d6055c02f000c0ae2431075212a305e637b411704272c26583cb048c91⟩,
⟨5688,0xce883e41e40e0054021c0c0040,7,0x39904ce8bcf179c584cb079609⟩,
⟨5689,0x19d107c83c81500990438180090040,7,0x4294510899e212a58e0b051608⟩,
⟨5687,0x6f5f3a39ba07c83601ae0b604c8180052011,7,0x58dc21616390f2850441170427⟩,
⟨5683,0xd6383e41d00e106c035c1800ba04d826410e04101800a4040008,5,0x638052458cc1130760⟩,
⟨5690,0x1bd7ce803e41b00d705b02640e006002080c0052011,43,0x5780a0a903c19703a7c625063005422f3c5e716332c26583cb15060a0e0016cc61282ee0080107c06709da0ec0504411314a029a05378235807402ae017800610c41bda4c4048d8ea4045c4a8cb009602⟩,
⟨3263,0x1bd7d4e69b81f20d806b830016c09903801a40c004802000c0052011,18,0x3d280c52c681d7850408b8197e03204cf09a1044c534003a0157001808b86128c91⟩,
⟨2786,0x37af9d007c83801b00d705b02640e006002400c0052011,25,0x13471c402b885111613179e42107320cbf184a58506658bce17a01e50a059411044c5340988091b1d4808b8951963a⟩,
⟨2786,0x1bd7ce803e41b00d705b02640e006002400c0052011,16,0x197e58503b89619142e2c64843109515c458e811314d000183a9011712a3⟩,
⟨2841,0x19d007082e815009902400e8062011,4,0x142e11108431095⟩,
⟨1063,0x37af9ba07c83601ae0b604c8180052011,22,0x732099e179e2f3858c87a52c261094213042e08582b8848d93102c6e109c3ca14111d4808b895182f3⟩,
⟨2786,0x1f20d806b83341920c105d026c132087,7,0x4ea469b0df41d363544a059411⟩,
⟨1256,0x1bd7ce803e41b00d706082d813207003080c4052011,36,0x28c42f702740c2f188658b85710a842c602bcc6331614210839907328b2f282253b07cb046b02ae017800610c40ad011343ca1613085c58085ab93101d4808b89518c91⟩,
⟨1256,0xdebe7401f20d806b82d813207003080c4052011,35,0x115018a0a21017851e465a819328d63128b10161915de58506321611088813a018d06ad12364c405ab879428162cbca08846b00e800305f08ea4045c4a8c2130425⟩,
⟨2841,0x37af9d106002d80ac031014806c022005,23,0x30383ae82aa17e806a03af16141218165443789040f36584421489a0133a5340a6b015700bc10b02130425⟩,
⟨1256,0x6f5c1f20d806b82d813207003080c4052011,40,0x12e457889aa1349195c0558579895210de24103af075609de10ac45a961110be58507320e65163213a0b09842e085821883ca140b165e5044113046b02ae00302b890c41d4808b89518568⟩,
⟨1263,0xdebec874dd9d107c83601ae0c104d82640e4070034819808003b01b80c0052027012006c02800a,23,0x25c894295e2185e0c289730bf50df631b424804751230502ca08822629a04248b09960f2c121d786128c91⟩,
⟨1263,0x6f5f4dd9d107c83601ae0c104d82640e407002a810006e030014806c022005,19,0x7c37d80820ebe1e7827780f41f2c11ac159005e018c58d0177075e29a001d00ab8c91⟩,
⟨1263,0x6f5f3a39ba07c83601ae0c105b0264052011,47,0x1a041a3830a08a81bec041075f0f3c16585ab0af309de3094177163405641d7845a961118cc58504ed0e6410361e50a058b2f28225280a68046b00e8055c02f000c0ae24310752022e254613a021382f32c26583cb048c91⟩,
⟨2386,0x1bd7d37674737424b06002d80e006101800a4022005,28,0xec61dbc5358abb137c58bc3af82610c3e02ec2c40687056423c4064099d116a4a8ca5014d029bc11ac0ab805e0ae2584cb079609⟩,
⟨2841,0x6f5f4df9ba12583e41d00d806b826410e06102080c0052011,18,0xaf2159a25cc34dc5428e421d36354405d816c0d0e0898a5014d008d600308491611⟩,
⟨203,0xdebe9bf3a20c005d02d808003a01800a4022005,12,0xf380314b1a075e17e622d806588f729a001d00ab9608⟩,
⟨1263,0x37af9d1cdd03e41b00d705b0264052011,38,0x5428d370176566435e95e31a0e4b987210d751d3635445109051163251ac62516192c2858444a904ef28162cbca088226294011ac00610c421242f84752022e254613a021382f3⟩,
⟨188,0x1a6fce809984960f906c035c13207003080a4022005,24,0x8a80c5051080bc28f232d40c9946b1894588058516192c2858449fd940b282201d05f095fe16ae246c356846b⟩,
⟨403,0x6b240c205a02480a4022005,2,0xc18454⟩,
⟨3036,0x6f5f593a6ece809984960c00308140098030014807c022008,21,0xa6b137e18982c6076015760e801d0899e04be09642088794294053782b88be10d5a11acb101619⟩,
⟨3036,0x37afa9dd3767404cc0f907883a01b00d7060026410e06603080c0052011,42,0x6ab0ed22bc65558a0a92d5193e4f605340ab9157611702320bdc205217042d980810032072807a162017e8302058516192c284fec113015700bc37b48490be12c0457f805d86ad08d65280752000c⟩,
⟨3263,0x37afa6cce8092c16c07003080c0052011,8,0x8164c1445c92a317c24c40356846b⟩,
⟨5687,0x6f5f58fa6ece809984960c003301840ac04901800a4022005,29,0xa3f0ed4317c16100ce14d00860046099e1576538c1a38411017e068822a079429a053b0007805e17c22d5cb00960201761ab423594a0⟩,
⟨5690,0x1f20f607403601ae0c905d026c132087,17,0x10c521ac40a47208ed22bc05570aab0d0725cc4b347210d51281650446f69092⟩,
⟨3036,0x1bd7d36e7404cc0f907403601ae0c004c821c0e006603080c0052011,16,0x189458645ee1614144058e811310c4262058dcb09960f01783a900060b2f⟩,
⟨188,0xdebe7401f20d806b830016c0990380184052011,16,0x1170267815900ce184a2f7006414d000bc02f00060cbf09d03a9011712a3⟩,
⟨188,0x1bd7cdd03e41b00d705b0264052011,41,0x13470a0a310c06a162e14402b885798a842c284210732081b0178584cb078cbf01761ab49880b572c0413bc274042721241e50a058b2f28225280a760f9608d600308620ea4045c4a8c1798568⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨212,0xdebe9b73a00f807883601ae0b604c8184052011,58,0x17708f20e003b4881e102918124314064044421ac387868a8e412ab85558acb0d3618de4e2c6428e9b1aa258b85f087942816504411314d029d83e582358074218837b4b0896142620246cb120c8a150858c0579961316ae3a909518b2f00bc055c006022e2c323230b078c91⟩,
⟨212,0x6f5f4db9d007c03c41b00d705b0264052011,36,0x1a8c38786a88a2028b21dc06128c090ee203202221086212a2f3c06a16241914584cb07879427f65044a680f9608d60030b0896142c323230988091b1d4808b89518c91⟩,
⟨1256,0x37af9d007c03601ae0b604c81c0052011,41,0x5b32c54010020f89a1212a2dd462c162417ea03143cf8cbf2c6803183af044d11720350b00891b2c041e50a05941129405340a6f0ea4254601d00ab805e001808b861d0f9608d658946478c91⟩,
⟨1263,0x6f5f6459d104d81940ac037014806c022005,13,0xaf30350165843789040ebe5844b0a16190ebc584cb079609⟩,
⟨188,0xdebe6e81b00d705b0264052011,30,0x3ae859510de10ac60702aa05482fb4277875e116a13a0b0896142c32323005e0b2f29a053580ab805e001815c48620ea4045c4a8c1798c91⟩,
⟨2786,0xdebe7473480f805b026c130056014806c022005,21,0x75d0b2a21bc2158c0e055405985f684ef0ebc22d4a6814d608d6055c02f16112c2858646460c91⟩,
⟨1061,0x6f5f6459d0125835c16c09801880a4022005,29,0x5b30050279c05c059f15fa1e64b098425084c10b83ca140b165e01782b88b5712361aec0c814ad08d657f4b0896142c3203c028a9602⟩,
⟨3036,0x37afb22ce8092c1ae09801b80a4022005,23,0x2bf44f396130032583c04003f50f28502c597815700bc5844b0a161916ae1aec0c814ad08d603c028a9602⟩,
⟨5687,0x1e107603701b40d0067033411804c,6,0x53b93b12b425670ae095c0⟩,
⟨1772,0x36ec1e20ef07382c415a06903280bc052027,3,0x1bcc91406ec⟩,
⟨1772,0x1e20ef07382c415a06903280bc052027,4,0xde41bb491486ec⟩,
⟨1061,0xdebe6e81f00d806b82d8052011,87,0x1bb093c11972bb0327453c0a69246258d89e7910b06fa1ec810090450b82006454200c5181200a04f39630141058902cf8afd0324319864501951d36584c510160f116c22e45ee0a2d15ce20703800c2505dc0a90063842509b603e807805400a2a57f40c806bb12362d5cb010ae22c225850b0c8c3a191632303ca140b165e0898a5694d01f2c11ac007807402ae0178006057121883a9011712a32c060bcc05e0c91⟩,
⟨1773,0x10007c83d81e20ec07403601a00b0,4,0x2bae578c93c1415⟩,
⟨1778,0xdebe6e81e20e806c035c1740b601780a4042011,20,0x19622d434086900d76502ca08846b1d484a8c05e04250fb058d0213015729a001d0006022e⟩,
⟨1779,0x37af9d107c83d81e20e706c031816c0ad04381a40ca02f014809c040011,34,0x8ca06ec2bc01bb4a0a8cb80c76032c9188e65150a5850b0888b50f28537891594620fb058d00ab94d000e81c003780ae70120020c126842607460178a50000c⟩,
⟨3036,0xd37e7404cc24b0b003d81e20e807383601ae0d0056829813a09804b02300e004c01c0080022008,15,0x29e088590452bc82f389188564057e2a14b0a16112816504428a9602⟩,
⟨4648,0x1f907c83c41ce0d806b834019a0c6056827812c06903280bc052027,12,0x24b2510c37615d720784650af195e0044c48aca310700⟩,
⟨4649,0x1a6ece805002020f907882d815009804800e0060020,4,0x12cc18c09a88cb8⟩,
⟨755,0x1bd7cdd03c41ce0d806b82d815a06501780a404e011,57,0x135814404d9854295992b1e48a0af195e1282a48a45ee04db0c14170407d05b32c041bcc040808306fa2b9c126809007461bac380079427f60898a5014ad29bc54442358ea42546017817994591d3e22e4b1a015700e80030379146224561d9828704260178109411714d0⟩,
⟨1771,0x37ae0f905d02d813008701c80bc052011,17,0x16141036584406588b52c0414543b005400f281f60b1a042602ae534003a000c⟩,
⟨558,0x6f5f3740f107383601ae0b605680bc052011,60,0x1ae259881e04db14f04a0caf215e02bca182807d11920dda50542d99602246248a445a8a840102020c1be8ae717e62fd0126809005e60e8c38002ee0dd61bc8b0788b92c6810983ca140b044c5280a5694ba29a053782358ea4254601d00ab805e001802f09158c131d3e08b8a310425⟩,
⟨755,0x1bd705b019c07c03701900a4048008,5,0xc0e0eba0aa8a6814d6⟩,
⟨1062,0x67441f208701d00c4052011,6,0xb0a0e652c2210a42158794⟩,
⟨1771,0x37500f8,2,0x6480c91⟩,
⟨1778,0x6eab6fa0f8,2,0x6470c91⟩,
⟨1779,0x36fe0f8,2,0x6478c91⟩,
⟨2075,0x30008103f01f00c0040,2,0x4a80c91⟩,
⟨1820,0x2d00690330190090028,2,0x38e0c91⟩,
⟨1274,0x1580300164090018,2,0x27d0c91⟩,
⟨2384,0x30008103f01f00e0060,2,0x5b88c91⟩,
⟨2387,0x30008103f01f00e0040,2,0x4a98c91⟩,
⟨2176,0x17603b81980ac036,2,0x4400c91⟩,
⟨2569,0x2d007003481980c8048,2,0x5048c91⟩,
⟨1821,0x16803801a4090028,2,0x38e8c91⟩,
⟨1277,0x2b006002c81580a8018,2,0x27e8c91⟩,
⟨2567,0x2b006002c81580a8048,2,0x5038c91⟩,
⟨1273,0x2b005902b0150090018,2,0x27c8c91⟩,
⟨2816,0x20403e01d40c8054,2,0x5800c91⟩,
⟨2819,0x21003e01d40c8054,2,0x5818c91⟩,
⟨2820,0x21403e01d40c8054,2,0x5820c91⟩,
⟨2822,0x7c03a81a40cc054,2,0x5830c91⟩,
⟨2845,0xdd56b1c1f0056,2,0x58e8c91⟩,
⟨2929,0xdbe83e01e4072,2,0x62c0c91⟩,
⟨1825,0x2d007003481980c8028,2,0x3908c91⟩,
⟨2817,0x20903e01d40c8054,2,0x5808c91⟩,
⟨2818,0x20d03e01d40c8054,2,0x5810c91⟩,
⟨2937,0x1ac712583e01c0060,2,0x5bc8c91⟩,
⟨3036,0x6eab6420f8,2,0x6458c91⟩,
⟨3130,0xd9083e01e0070,2,0x61d0c91⟩,
⟨3053,0xce883e00cc064,2,0x5f68c91⟩,
⟨2566,0x1c80c005a02c81580a8048,2,0x5030c91⟩,
⟨26,0x35e9ac707c015809202400a0030010005,2,0xd0c91⟩,
⟨2930,0x375410107903040e0060,2,0x5b90c91⟩,
⟨3158,0x1b7d0fe04001f40f207602740f8072,2,0x62b0c91⟩,
⟨2568,0xe407003481980c8048,2,0x5040c91⟩,
⟨3121,0x1b2307903a40e4070,2,0x6188c91⟩,
⟨3159,0x1b2307903a4152072,2,0x62b8c91⟩,
⟨3120,0x3647a6c08083040e4070,2,0x6180c91⟩,
⟨2931,0x34d810107983040e0060,2,0x5b98c91⟩,
⟨2575,0x1a6c079836014c048,2,0x5078c91⟩,
⟨2578,0x1a6c079836016e048,2,0x5090c91⟩,
⟨1824,0xe407003481980c8028,2,0x3900c91⟩,
⟨3160,0x37541f808003cc1b00b8,2,0x6408c91⟩,
⟨3127,0x6dfb64223007903a4152070,2,0x61b8c91⟩,
⟨3200,0x36461f808003cc1b00b8,2,0x6400c91⟩,
⟨2089,0xdd503e01e00da0540168074031,2,0x4148c91⟩,
⟨3201,0xdd56b1c46010007b03d01e20b8,2,0x6410c91⟩,
⟨3202,0x36460f8,2,0x6460c91⟩,
⟨1169,0x6df41f00f205280f0070014,2,0x2488c91⟩,
⟨2573,0x1a6d0708364132048,2,0x5068c91⟩,
⟨3198,0x6c8c3fa10007a03c41b00b8,2,0x63f0c91⟩,
⟨3208,0xdbeeb1c1f00f2,2,0x6440c91⟩,
⟨3076,0x1baad6383a4152065,2,0x6020c91⟩,
⟨2572,0x1a6d06d0364132048,2,0x5060c91⟩,
⟨3195,0xd9183f41e60f006c03041700ac,2,0x63d8c91⟩,
⟨1819,0xe40690330190090028,2,0x38d8c91⟩,
⟨3199,0x358e1f808003cc1b00b8,2,0x63f8c91⟩,
⟨3211,0x6eab6f60f8,2,0x6468c91⟩,
⟨3161,0xdbeeb1c1f0072,2,0x62c8c91⟩,
⟨1764,0x750348120050027,2,0x3720c91⟩,
⟨1766,0x17e0bb01fc0fa05e02b00bc052027,2,0x3730c91⟩,
⟨2936,0xd3783681b2060,2,0x5bc0c91⟩,
⟨2004,0x2fc17604001fc0f405e02b00f806c02f,2,0x3ea0c91⟩,
⟨3209,0x6df73a20f8,2,0x6448c91⟩,
⟨3186,0xdbf84001e60e1050026412c088,2,0x6390c91⟩,
⟨2570,0xe905481c80e0048,2,0x5050c91⟩,
⟨3188,0x69bc3f010007883981b4099,2,0x63a0c91⟩,
⟨2577,0xf306c032016e048,2,0x5088c91⟩,
⟨3126,0x1b200748324152070,2,0x61b0c91⟩,
⟨2844,0x1bd6d6383d40f8056,2,0x58e0c91⟩,
⟨3194,0xda86c8c1d20a9,2,0x63d0c91⟩,
⟨3193,0x1baad9083c81d20a9,2,0x63c8c91⟩,
⟨3189,0x1ac907f83f41e20e806d836017009b,2,0x63a8c91⟩,
⟨3190,0xce883a41920a9,2,0x63b0c91⟩,
⟨3203,0x358e24b07083681b20c9,2,0x6418c91⟩,
⟨2823,0x20903e01d40d2054,2,0x5838c91⟩,
⟨3197,0xd6388c02000da06c03581a80b8,2,0x63e8c91⟩,
⟨2571,0x92c1e00da06c82640e4048,2,0x5058c91⟩,
⟨2928,0x358e0e907001c80e0060,2,0x5b80c91⟩,
⟨3122,0x1ac707c03c00e4070,2,0x6190c91⟩,
⟨1981,0xce883f01f0080033018409a02d,2,0x3de8c91⟩,
⟨1787,0xe40700348190090027,2,0x37d8c91⟩,
⟨3129,0xdbf6c8c1d2070,2,0x61c8c91⟩,
⟨3196,0x1b2308003f41f40f106c03341780b8,2,0x63e0c91⟩,
⟨2574,0xf306c032014c048,2,0x5070c91⟩,
⟨3119,0x369e10107903040e4070,2,0x6178c91⟩,
⟨3187,0x1ac707083681b2099,2,0x6398c91⟩,
⟨499,0x6f582020c103e01c00c2005,2,0xf98c91⟩,
⟨3128,0xdd503a4152070,2,0x61c0c91⟩,
⟨3191,0xdd503a41920a9,2,0x63b8c91⟩,
⟨2576,0xdd503a4152048,2,0x5080c91⟩,
⟨3206,0x1baad90eb1c1d20c9,2,0x6430c91⟩,
⟨3184,0x34de0da05d02a4132087,2,0x6380c91⟩,
⟨2642,0x1a6d07c03c00d2049,2,0x5290c91⟩,
⟨1275,0x1580398164090018,2,0x27d8c91⟩,
⟨208,0xd90eb1c1d20c902080a4022005,2,0x680c91⟩,
⟨447,0x1baa07483981c80a904c0184082005,2,0xdf8c91⟩,
⟨3210,0xdbeec8b58e0f8,2,0x6450c91⟩,
⟨3207,0xd6383e01cc0e4,2,0x6438c91⟩,
⟨3098,0x1b2112583e01e00c806082c40e2069,2,0x60d0c91⟩,
⟨2725,0x6c875360f806c03401920b805802a410e04e,2,0x5528c91⟩,
⟨3204,0xce883c41d20c9,2,0x6420c91⟩,
⟨3205,0x3645b21d6383c41d20c9,2,0x6428c91⟩,
⟨1557,0x1b2107f03e01e004101e00dc060020,2,0x30a8c91⟩,
⟨356,0x37af9d107c01f40e203a01c00c0052005,2,0xb20c91⟩,
⟨853,0x6f5f3a20f807802b8158072033010405c00c,2,0x1aa8c91⟩,
⟨3097,0x36439d012583e01e00e106c82640e2069,2,0x60c8c91⟩,
⟨2641,0x1baa07c02a00d2049,2,0x5288c91⟩,
⟨1919,0x19d107c03c00d2029,2,0x3bf8c91⟩,
⟨1826,0x1ac906082a010e028,2,0x3910c91⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨552,0x19d109403e00d003801800a4010007,2,0x1140c91⟩,
⟨1997,0x358e17007c03c0100068032013406002f,2,0x3e68c91⟩,
⟨3185,0xd648384182087,2,0x6388c91⟩,
⟨3183,0x358e1c807c03a01b00d00668324110087,2,0x6378c91⟩,
⟨3102,0x1baa07c03c0190069,2,0x60f0c91⟩,
⟨3101,0x1baa07c0320150069,2,0x60e8c91⟩,
⟨3192,0x35921f808003681b00a9,2,0x63c0c91⟩,
⟨3212,0x35ef9bb0940264052010,35,0xf9c48a0b950b5416a06188c4c16841d482cb02b311f20b603b010c40ae21e0c510899c2678429484a879406563190b0914812c3e2f8ca208c822c325850b089606⟩,
⟨1450,0xcdd836c13008603400e8052010,32,0x1f7c2ef44158ff528860c00626051207b057001f2960019aa336c3ca032b2c24587c5f185a80b5415c487590ec21883058a208c822c325850b089606⟩,
⟨3094,0x6f5f647a6f08003e41d00e106802e010e0550120050018008,13,0xe95273a2a145fd0a21038e072800f801900185844b129612⟩,
⟨3213,0x6c8c2000f907403841bc0dc06c034016e060,4,0x2b8857905e492c2⟩,
⟨1448,0xdebec8f37424b07c83c41c20db05b8244052024,37,0xaff2c283058b08836b133a15d434d026b04e42cf464682d60a8003d42898b951fea51aca2194ad2c064a9c1938b55285c16a02b890eb21d843100060be11cc850a866a0794⟩,
⟨3094,0x1bd7d91e6e84960f9070836c16e06801d00a4048010,38,0x5308808100c3fc47f98ae717505118a238cb82b8a2e487d10dec1a9842cc1de051302421d3c62505a81cc858803ca14d0285443ac87610c407ce50b00060cd42c1e5824a170be1⟩,
⟨3214,0xcdd04001c20de06e036016e099048821c0c0010,4,0x172437b06a603ea⟩,
⟨3215,0x46010007c83c81b00d006482e0110087,2,0x69993a9⟩,
⟨3216,0x34dd9d106002a0074031,2,0x413899d⟩,
⟨3217,0x37afb23d3784001f40f907903801b80d806a02e816e09c04c824410e05a,33,0x12231d9034e07f612571442075c65710361da4575cacc95ed2b1e3f78aa1954d2aac578caf095e02bca4b086188c4a17ae2f3863212a7001858806a60dec⟩,
⟨4649,0x69bf37424b08c04041f20db06c83580c2029,13,0x147803e431288508c54031c2cf49ff800c19a85864b0a1611⟩,
⟨5691,0x6f5f6a1a9d07883a01b80d8068032819208703e81840b0055,15,0x5684acb8a821d322a145fd09f003c007ac24d16192c2803d00060b17⟩,
⟨5692,0xd3783e41e20e806c034019a0c905b8264110087,13,0x12c422d44b9881810372bc84010acd15972b2c566c69d12a7⟩,
⟨5693,0x6f5f4dd9ba12583e41b60d604c02000c2029,17,0xe642c3819c02b306b0031c144c3ca14ad27fe50a80060cd42c26583cb04942e⟩,
⟨5694,0x34dd9ba12585001b60c0040018405a029,6,0x3078590133a15c4862142e⟩,
⟨5695,0x1ac707c83c01c00da06082f8170099048821c0c2040,13,0xd912aa2260c68a0c4a1a26343c7d50fa4216e42b85eb8d4c⟩,
⟨5696,0xd4e69b41e20e806d02e01600a004c824410e048,3,0x361c5060a20⟩,
⟨5697,0x3e41e20da06482e816e0a004d8264122087,8,0x1a0e51f0a3d93a51ba641f08508d4c⟩,
⟨5698,0x6641f20f707883b81d80de06d02e816e0a004d824410e037,15,0x3ed08bc920b218a37006d288e011c84b10aaa95632aae55447ee9553⟩,
⟨5699,0x23007c83d41b40d6,3,0x4fc8a01947b⟩,
⟨5698,0x4962240fd077833210107c83dc1e20da06b02e816e0a004d8244110087,13,0x164211744f347fb93ea27d63fd09800cef28f0510c7ee948b⟩,
⟨5700,0x125889043a1c006082f81700b00500264122087,3,0x260c6c889da⟩,
⟨5701,0x19d0125889043a1c008083f81e00e507003681b00d506702f81740b8058028013a09b04c8244110087,11,0x426c9c2110f07d04ce4b220cef2b5e57ec682846b⟩,
⟨5702,0x33a024b112087438010107f03c01ca0e006d03601ac0d506702f81740b805b82c814009b04c8244110087,16,0x2024441888793391f5459148628da5279a56fcafd8d052aca55647ff902c⟩,
⟨5703,0x1fc0f907903981b40d806b033818e0be05d02dc14009b04c8244110087,29,0xfaa1d504ce47a0910f218a36949e6909b1a6a364c9d40dd326ea343884915652ab256f4afc8d132b2a4fc8a270fa22aa83b646f60d73⟩,
⟨5704,0x46022c07e83941b00d505c02c813a094,3,0x4048883110f⟩,
⟨5700,0x92c44821d0e0030417c0b80500264122087,2,0xb220faa⟩,
⟨5705,0x8a443a1ee07f03c01cc0c105f02c015e0a60500258122088,10,0x9be13ce043433d47b20d692a96003c0060cd5⟩,
⟨5706,0x32018c06e82c01580a004d824411c088,3,0x3d047578ea8⟩,
⟨5707,0x3e01900c005d82a0132005,15,0x694b0894d02c2858a042f961917b83208b0b16132c1e5824988133c⟩,
⟨5708,0x11803941b20c005d8264122087,41,0xcae263c26f865c06310d38211c45d888a133c5844a6f1614187458a0b0c8bd72c962f706410b79213c42c0639800c2622437086e85ab0ae2436c86f90c42c2c584cb07960926204cf0af8945e⟩,
⟨5709,0xdebeb233a21fc0c806302000fd07d03941c20bc0560280138091044021c0e20680248104074030,18,0x3ee879e15702034514819819be30a85420f43263a4c50006160f2c125490b089614⟩,
⟨5710,0x1a6ece886d817c0b2054826410e036,5,0xe5d114437b045a908d⟩,
⟨5711,0x3f01f00c005d81c406e005,27,0x5102d907c30bf21ea03f609c729bc58a0b030847117624b86570bdc2c2c584cb07960926204cf04cf16112c2858646411311⟩,
⟨5712,0x1f00c005d81f40c2037,22,0x2d905ed0b90187c4df14de2c502f70b0b16132c1e58249881606108e2678b0896142c323208988933c⟩,
⟨5713,0x10007c03c41b00c005d82e016009904a024410e060,28,0x1b90592cabb0b8b1ffe4000687000c1a9816ac2b890c42c2c3224a3f83ea16f2584cb07960926204cf0b0316112c285864641046b⟩,
⟨5713,0x2000fc07c03601800bb04c824410e037,43,0x592c6e9908d1b125944597102c163c4fcc5c30ff507d42de4b280c3a2c9e1fa4657046b00182f70b0b147f2c26583cb049310108e26789888b4116a45818b0896142c32169c2d48c820b5615c4862133c⟩,
⟨5714,0x1fa0f807883601800bb04c824410e060,30,0x70a0dc8211a592c6e98d7f1fea2e68006122b0b56169c2b890c42c2c3224a3f83ea16f2584cb07960926204cf0b0316112c285864641046b⟩,
⟨5709,0x24b11804001fa0f807083601760b8054826412208703881a0092041,58,0x9e78a871ad84a8c10e81e11cbc3a4474f8bf9190e59346f695402afa2c249f915542aa4554498b0e132be2003c00609182456437086e90db21be58a05ee16162c4832244238b4116a4169c2d48d0e0b5615c486203ea2c0c5844b0a161908d651fc64116132c1e58249880d4c⟩,
⟨5715,0x3645ac711883841b40d805c0264122087,12,0x27e640b067490002aac35301f516062c225850b0c846b⟩,
⟨5716,0x1b22d3688c01b40a9048821c0c0048,7,0x2e305100a1e2c285864b09960f⟩,
⟨5709,0x4001f00e106c02ec1700a904c824410e060,35,0x593452696542ca25938abe8c3a2aa237207098e1407d45818235899e212a4c44b0896142c32437486d948619125858b298c822c26583cb0493100b5643102b88ea3⟩,
⟨5709,0x2000f807083601760b804c824410e060,36,0x163c4fec5970b841fd62e2c6e9964b2c9a5714b298d0e001835301f5046b212a52186448b4116a416a42d396062c225850b0c8c820b5643102b896132c1e58249880ea3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3747,0x10007c03841b00bb04c824410e060,39,0x1701aa82a50d84058860e0c3a2ca459440ab88b50e6c423884688f22c9a5340b140bdc2c2c31acb0996242c1e211c6449609133c4c4084a8ea30018492c91593112c225850b0c8c82⟩,
⟨3747,0x8003e01b00bb04c824410e060,13,0x12aa1b184a8c7d5144226784c40b04960f2c262f3c7518c82⟩,
⟨5709,0x12504001c00d805d8264122087,6,0x9550d8c25463ea8a21133c⟩,
⟨5713,0x6df36420f106d03601700a90500264122087,3,0x372070a1486⟩,
⟨5714,0xce883e01e20da06c03001760b80500264122087,12,0x1c3a32107f6164b2ca20030a430c892c2c584cb079609⟩,
⟨5717,0xd6384001fe0fd07d03e01e40f107403601a00c905e02c0110087,5,0x131e2bde321c93d8d31⟩,
⟨5718,0xf806c03001760a80508264122087,68,0x251a4c7c99595ed2be4565cacb0ecf1c86089874d8b1e165c595465a8cae137e26f865c03ce2aac1d806420fec1ba61cd8b25800c1a98492c9158847133c4c4486e10dd21be52185a08b520b52169c2d590c40ae25378b140bdc2c2c30c85eb8bcf07785818b0896142c3211ac2b40c8218d6589064496132c1e5824988133c⟩,
⟨5712,0xf806c03001760b80508264122087,57,0x12791fee51909518c871c524c7865a95d62bda26fc65c0cae2ae855cc30f96501f983720901088a2cac30c85eb8bcf07781af42b4046b2c0c211c4cf13112c225850b0c8c8221b843742d5857121b6437c862148618d6589064494de2c502f70b0b16132c1e5824988133c⟩,
⟨3747,0x7c03601800bb0548264122087,60,0x165c2c7867d13d315701fec65a8bb9289050ccb27964e103255f452695512ca8384cae2965319702de47518bd7187459486871650211a00306a60847133c4c4486e90db2c4852186448b4116a416a42d396062c225850b0c8c820b5643102b895242c502f70b0b16132c1e5824988133c⟩,
⟨5711,0x6bd01e00e106c03001760b10540264122087,12,0x2aa633a4abc8b1e23522cb86a616132c1e5824988133c⟩,
⟨3470,0x7c03c01b00c005d8264122087,69,0x157d2aa2225c686908e116e1b943d8835506a8518c6098bf9190e4dc077e0b8c2b3636246c7164f1fd601705bc86c0054a2f5c60e0c3a1a98583842390dd21b62d045a905a90b4e58182d590c40ae231acb120c8929a058a05ee16162c26583cb0493102c9659580ab800c0ec01cd8751924b267848ac4cf13112c225850b0c8c82⟩,
⟨3470,0x3e01b00c005d8264122087,32,0x163c2cb86888d892aac3fb06e98d8e2cac592c751961316825218b078b52191258242d485ab0b4e4c408620571267800306a616062c225850b0c8c82⟩,
⟨3747,0x1ac707c03681b00bb0540264122087,48,0x219617042f49602217c55540ce14250bda172076c8dd32bd6187894b8dec1f444d489a989d9254622e8423164d2884268889e0d0f00183530b0a161921223e907d5130928fe30c85eb8bcf212a36386330c8229a058a05ee1616⟩,
⟨5711,0x1ac712503e01b00bb0540264122087,28,0x190836340ce06a40c3c4d489a988ba108c5934a2109a200185850b0c8faa18642f5c5e790951b1c319864114d02c502f70b0b0ea3⟩,
⟨3747,0xd6383e01b00bb0540264122087,5,0x5ab218815c4b278ea3⟩,
⟨3593,0x6b1c1f00d805d8264122087,31,0x18749a9135311742118351164d2884268889e0e091d465378619162817ae2f705e78c662c2c3530b0316112c285864641109521223e907d50d8e⟩,
⟨3747,0x19d011607e81fc0fc07002f81780bb048821c0c2021,12,0x21fa50942f485c10d4817b42e4160213444a8ca211310⟩,
⟨5711,0xd4d087439019007f03f01f00f106c02dc1600a0048821c10004101b80c0052020,17,0x618196832b4147016905b028886de948617b81bc830f00740dd6583c0ab800c⟩,
⟨5711,0x353422c10e87e839019008083e01e20e006c03041760b0050024410e029,29,0x14d0061658a05110c2f16e436f45bb8bd3179a3a8cb27935226a6315403a000c19044c2442308ba2546510865c09d913444c40b04960f⟩,
⟨5712,0x7c03c01c006002080c0052005,10,0xa68162802d02f703c10bd3179a26944dd8c82⟩,
⟨5714,0x353412807c03c81e00c801b80c005200a,3,0xc1c3c10a22⟩,
⟨5718,0x1babda669b01b00c105f02dc164099048821c0c204101d00dc060027,23,0x17d42f487ba1bce36103cf8c0b20801b9437507002122582445d873c0a1415a0abe95511db237b06a60fa4⟩,
⟨1290,0x1f00d805d8264122087,71,0x3518a3010870c5217b42fc900a0bd240a46bc05c1028c2a186db8c250db85958b2914d02974312cb140b711916461ca418c6a189e30e85eb96502c9e552cab195552aa85548aa8873c1db257acacd850a252e37b07d108bb13b24a8c45d08462c9a51084d113102c045824b0796131c124c247d50fa4212242546c705681a9801d00060918⟩,
⟨3470,0x37579a206d830417609904b022010006102080f8060020,16,0xb823b582e6130b0c4618a445d88ba252e4aa8951944213b44254a6f1628⟩,
⟨3593,0x1a9ace803e01e00c105d82641220870400104060029,33,0x103e196a17a446205f91b1c1a9050e8a582ca45340b140c8b2906313c61d0bd72ca0353003a000c0a143e9098488ba1bd84a5c95512a32884276884a9602⟩,
⟨1510,0xd3603e01e00c105d82641220870400104060028,37,0xc8b189e36385eb85f90d4826ec2f31042270a55d4816072c2b6a3760a050e041bfc37f472e8e020e783530641050a21223e907d508ba1bd84aa8951944213b44254b011609⟩,
⟨1510,0x69b01f00f006082ec1320910438200082030,10,0xb0b0c3a2c262f5c70496500bcc58240061095⟩,
⟨3593,0x1ac707c03c01c0099,5,0xbd718742f3cb0b0c82⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1510,0xf80780304176099048821c082030,59,0x49009948de7261a18a42fa8c8b2520313c9f7902c17ae50288218d022ca035c86b80d6c2aa657c8ae7957d0e7817a4758158a1dae36046fe0d85227a1a3049789481970179895512971bd822ec95188ba288427680060d4c249648ac28510911f483ea898496092c1e584c7049095⟩,
⟨1510,0x3e01e00c105d8264122087,9,0x5e6108c268898816092c1e584c7049095⟩,
⟨4158,0x33a024a08003e01e20d906082f81780b20560264122087,40,0x1e983d0c93c0efd07bc4e907f61385205850288218d021ae435cc6b815d72a985500ad915982aa655f4758158d2b165630ac4958a1dae36047d5846b1a9842447d20faa1bd84a8ca211095⟩,
⟨5709,0x358d9d010e83f81f80f807b83801b20d405f02dc12c091044021c10006102080dc06001d,27,0x543c33394dc0c06175c3118aba0be817e46b605e304344fd49c188e02814003c00606eb167a22ecab195da0b982f7030f05c8⟩,
⟨5711,0x6b1b4d99d010e86601fc0fc07c03641820be05902641220870400184082030,42,0x31185ff0bf2178c50e8c0e181a294460586dc1cc21c007138dfd2c9a58846458bdc0c3c01b82e405cc205817046810d0a1a9801d000606eb1f483ea845d88ba1bd84a8ca2109da212a5808ab1957d⟩,
⟨5709,0xd63674043a1900c603f81f80f807003641a80be05c02dc1640b00560280138096048822010e080030810406e030,6,0x6b9164d1d5e1704b01157d⟩,
⟨5718,0xd636a683200f107003041600a0048823811008003901840b0037014808003e005,8,0xbd82ae80ba0a221fe82b9c75f0ebc⟩,
⟨5114,0x358da9ace808b044221d0c803e01a80c105d82641220870308104060029,43,0x5014a050d722cac51649fd100a0bd240a46bc164d0018353059e90911f483ea86f60cb82ac655f4aed154018d4461c5ee061e1d4657989a91353207c4aa894b92a32612142891585e6117451084ed1095⟩,
⟨3747,0x358da9ad36674043a0f806082ec1320910438184082030,34,0x80513fe20584fe88c38bdc0c3c1cf0751954b1bfc5554aaa15522c9e57988488fa41f5422e865c135326a440f895512972546510884a89da2612142891585e6⟩,
⟨3747,0x1ac6d4d69b33a00f806082ec1320910438184082030,43,0x543c33394dc0bae188c30185f40bf22ae82f48d6c1ad017202e60eaf0b823428aa8953f2a903a8c6a606eb167a3e907d508bb1174580865c135326a440f895512972546510884a89da2612142891585e6⟩,
⟨5114,0x674043819006082dc158099048821c082021,12,0xbd235a02e10eaf0b823428aa8953f1a983e907d51602⟩,
⟨5709,0x19d010e86601e40d906082f816e099048821c082021,15,0x50209f68da50bc617a42e1102c0b8234086850d4c1f4858086f61563⟩,
⟨990,0x6d3b643a9ace806402500fe07c03c81e20d906082f816e0b2056026412208702080dc060021,35,0x49d8a328ce1280a3bf41ef0d721ae64e907f60ebe21344270511030b0e78575cacc958f1bfc5558aaa15522c9a5768abe93fa08d6353003a000c21223e907d5160f⟩,
⟨990,0x369db21d4d67402500fe07c03c81e20d906082f816e0b2056026412208702080dc060021,5,0x15532c9a5528aa403de⟩,
⟨990,0xd6367401f00c105d8264122087,30,0x1ef14d00c3c58a06178b7216ee2f4c5e68ea32c1e584c6410c55108c268845d135326a440f895512972546510884a93102612142891585e6⟩,
⟨990,0x67401f00c105d8264122087,29,0x6b3219617a42e085ed0b9018785ee0bcf2c2c0f789a91353207c4aa894b92a311742118a2109a2262058089158c820a14425498485e6⟩,
⟨3747,0x1b60d006082dc1600a004f8244110087,5,0x154b2acc3af06d48d68⟩,
⟨3798,0xce036c1820be05e02ec1640a004e826412c088,5,0x1006284e434876b1029⟩,
⟨3798,0xce883f81f00c105b82b0132091043810406e021,53,0xed6252e482467a954b2abc5550aa915511b0017042f38ea32c8032107f6030b13b227600ce073a0b5c1a88b03161129a01720b0a05f52c5058905e7961917b838246448c821a9801d0006109521223e907d516162c26583cb048dec13b422ec33c067c⟩,
⟨5114,0xce883e41e20c90608264122087,4,0x1b1a32108508faa⟩,
⟨5711,0x8003601820b70560264122087,8,0x2aa6486076c8d8c1a983e907d50dec⟩,
⟨5718,0x34dd9d106082fc16e0ac,3,0x483c9551248⟩,
⟨5719,0x337424a08003801320910438184082021,3,0x16b82f685c8⟩,
⟨5720,0xce883e41e20c105b82b01320910438104070021,41,0x2a12086595c9628d72206234086b815532afa3ac0ac50ed71f56595816c0a2027f4055c39d16112c28399435f0d8123c24d446a60074001842447d20faa2c26583cb048dec13b419e0a209095⟩,
⟨5721,0x6b1c1f20f2070030410e060,3,0x39905e08bcf⟩,
⟨3798,0x67441fc0c105b82b0132091043810406e021,41,0x8d212702ae06048db9275836508508a2006101ce8b0896141cca31183510bd72cb254e065a9628216e42e0b2c14411dac353003a000c212a3e907d516162c26583cb0489da11761a3033c067d⟩,
⟨5720,0x33a20fe0780304132091043810406e021,39,0x234849c0ab8181236e49d60d9421422880184073a2c2258507328c460d442f5ca9c1659196a58a0a2090b7217038246a60074001842547d20faa2c2c584cb07960913b41a3033c067d⟩,
⟨5722,0x1ac707c83c4182099048821c082021,7,0x59645e6165726a2510484a89da⟩,
⟨3798,0x33a20fe06082dc132091043810406e021,47,0x557878d15521e6e40a46c005c10bce3a8cb200c841fd80c2c0ce07390d4448e8b03161129a017b42e416142c5058905e7961917b83224641165a2cb048b076b067813b4353003a000c212a42447d20faa2c2c584cb079609⟩,
⟨5720,0x1bd7d646a6c3200f106483041600a0048822010e07f01f00c005e026,6,0x3ef038c15700ebc6dd0ebe⟩,
⟨5723,0x6eaf69db22d4d83c41b20c906082dc15a099048821c0fe06102000dc060029,48,0x181239686068c2e11842bdc24d0cae11be4cd89a90cb813064500ac6154d2a98596003480610d800a643eb06e50f4448b03e20d4c21223e907d516162c2623944d1161c29a054e0b1416112c2858640ab800c0ebc2cf484e109a⟩,
⟨2397,0x33a20fe07c03581920c105d02dc15809c04c824410e040,22,0x94c8e2713065014aed157d1d60338c4ae8d691cbe59589078d4c21223e907d50dec2c225850b0c8c82⟩,
⟨5724,0x6eaf5edac8d4de5d81e20e506e03581a80d006082e81700b0056828011007f030816008003701880bc020005,15,0x78058b8af70f9c2f645420cae07c4262891a91772c2654e0b14122c⟩,
⟨5725,0xfd07883a01b60c906082b4136091,2,0x7d81352⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5723,0x33a20fe07c03c41820ba05b8264122087024010006e029,49,0xaf70f9c07ac5ec8cae2cba2fe4b2e07a22cb61f104ae90eb2858445084d109c167a59006c38c841fd82880235800c1a9842447d20faa21882de44d110952c3858906448cb52a7058a05ee16162c26583cb0496062c225850b0c8c82⟩,
⟨5332,0x34dd9d1038010006202e0160084030010,10,0xa6183b229a816102be83cc0f3c15c486209a2⟩,
⟨5724,0xce883f81f00f106082dc150099048821c06e021,38,0x25306cd00321edc1b894d4038c2fd40b0817506160b6052a965b02ae1ce82b4007400180f1462a8ed61f5411ac848962419125340b140bdc2c2c584cb0796092c225850b0c8c82⟩,
⟨2398,0x67441fc0f8078830416e099048821c06e021,56,0x15082a2c5610f3a157035706dd0fec270c32b88629128242e4d4865c15b51db23428aab895e2ae60f7c7020dfe1c042cec6e40d262cb85844a889614196a58a01e2947f2c322f705bc8c89190411ac6a6109521223e907d516162c26583cb048dec2188268876b0c55⟩,
⟨5724,0x6f5f58e21d0cc06401f20da06c83581820ad04d826412208702480dc052014,18,0x4680780ecc2b9c6318bee19d4388c8588d4c1f483ea8aab8b3d29d805d4a68000c⟩,
⟨5724,0x1bd7d6387c03820fe07c83c41820b7056826c132091043812406e029,31,0x49fc91a92411fe84b109628db325e851a8a15165c244242447d513512b1a573cac415e21b145530ac60ed91bd812a881b8d022aa656286a60fa4⟩,
⟨5725,0xd37674432018c05d02c01580a004e0244110087,3,0x35a4757920f⟩,
⟨1663,0x67441fc0f106082e816e099048821c06e021,46,0x920927f1fe848d46d992c4258a51b464096282cb84884b2e90371a043428aa615402aa6573cac6958c2b125628ac4067f2c26583c8620cf726a2353084889a21dac3e907d50a202c124fe839d16112c2839948f0895e⟩,
⟨965,0x33a20fe078830416e099048821c06e021,22,0x6318e6406120f1433c867f0e742880b0896141cca4fe88f0895e18aa11ac03a000c21223ea8b048ed6⟩,
⟨1657,0x1bd703401940880310168090010005,5,0x4a60d9a00643db8371⟩,
⟨1663,0xd4d83c01820ba04c824410e06802a012408003b01880b8058008,34,0x76380592aa2343851f8aec1a2842c42cb14d1123243102b883cc134411ac0060d4c21223e907d5144129d858a085c161618cc31285eb9659216e382484a9613⟩,
⟨2398,0x1ac70cc83d81e00c104c824410e04902080f8076031,25,0xcae2692193c59e88331b225790aa995552aa23e90b1410b82c2c31285eb9659216e382433c083f254651084ed1095⟩,
⟨1663,0x19d10780304132091043812406e029,50,0x4199033167a340876c895e258a37b0951944213b419fc0d408bd10e4241048c079e0cf207185fa8c0902c205d43b602d80ebc0c200ab8d4c00e800307d214d02c5042e0b0b0c462c225850b0c8c4a17ae596485b8e092c26583cb049095⟩,
⟨2398,0x70036c19807c83a01820bc05802a4140099044021c082037,17,0x10402846276481888dc1a04380472e8dec254651084ed1095212244e8af28e0d⟩,
⟨1663,0xce883c0182099048821c092037,69,0xd6c15703ae83ef0a8411841e780e78af70f8832d40e9165d129a4d5465c0cae222844f048c898312b825f04d1095e2aaa55f46c815762ae455046908d20215042b88550e0c1c1a348c61f913a16781ce833f800c1a9842447d20faa2c145820a2095382c5042e0b0b161c2c225850b0c8c4a17ae596485b8e092c26583cb049095⟩,
⟨3472,0x1ac712586601e00c90608264122087,21,0xf031d783fb487792a31be435b468a0e1b1db235307d20faa18942f5cb2c90b72142382484a90c4⟩,
⟨3472,0xd63892c1e00c90608264122087,36,0x266c4edc87892e61b6e4d509aa96442b185790acc954b2bcc352869a95532aaa5550aa88d902188353084893cf1b7242849d61616188c2f5cb2c90b71c1242547d20faa⟩,
⟨1663,0x67441e00c104c824410e037,41,0x938118832d465c12c818dc4b8c2f90c0928a64a8c6c90d94288426886c80ab81b724eb08508a200cfe42447d20faa2a7058a085c1616188c5850b0c8c4a17ae596485b8e092c26583cb049095⟩,
⟨3474,0x6d3b645ac70a401a00c205a0280124010005,2,0x2b8a3f⟩,
⟨2004,0x67441e00d80608264122087,78,0xa9394c10fa80ec8332879e0b4815fc2c385a10b4416585910d9214641f108788cb526a832e090b932d129a2570b22158c2a9655003b602d82aa65554aaa15522aa257ac39d0ed91f44477c2b4046b1a9801d000610911f485828b0414ec2a2254e0b1410b82c2c31186f608b52c2215c486209da1440364011b08ba0cfe5850b0c8c4a17ae596485b8e092c26583cb049095⟩,
⟨2396,0x67442020f006c83041600a004c821c092036,41,0x530ed80b60579073a03a42238657142328404d5003a000c29d858a085c1616188c22d4b0896142c3231285eb8b3d16aa16ac2b88a3221de42b886202361174596485b8e092c26583cb049095⟩,
⟨1663,0x33a20f00608264122087,44,0xae1db016c073a1cd423d84ae0a3221de24645aa90ae167a1f505100d9013b4431011b08b5117419fcb0896142c3231186250bd729d85964b141441216e42e07048074001842547d20faa2c2c584cb079609⟩,
⟨2004,0x1b4ed646a6c29010007883a01600a0048822010e0680308168092008,15,0x553475e12671ad82ae05420a2a15ce01486c90a3f0018584cb0f9485⟩,
⟨2396,0x1b4ece885201f20c104c824410e061,28,0x268e34508588b550fa81dc0a3714852c3e35307d20faa2c2c584cb07935105b01ce8b088a202c2839948f0960927f419fc03a000c⟩,
⟨3472,0x3645ac707c83c41b40c10500264110087,4,0x268e3450858947f⟩,
⟨3476,0x1ac708003681b00d606a0304132091,10,0xa2112a320f23e88ac68c7d212a42447d20faa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5415,0x6f5f3a224a07c830413209104381a00c205b,33,0x64310e420c841f81b502d0595c4d1000c2882425451013fa0e745844b0a0e6529a02cf46ca1411280439906c80fa41a9847845aa93510cfe584cb079609⟩,
⟨3476,0x37af9d107c830413209104381a00c205b,41,0xcec0b5a16c82c385d613b443102b895271fe42a100290b3d1b285044a010e641b202d546a610911f483ea8b09960f288242549a882d80e74584451016141cca4784b0493fa0cfe01d000614ec⟩,
⟨5415,0x34dd9d112584001b40d006082e81700b00500244110087,13,0xeb12aae35a48629123247c44149160989228033b086209da⟩,
⟨5726,0x34dd9d112584001e60d006082e01600a0048822010e04c,20,0x150e4a8c9e78d721ad83ac02d3913c21ba48aca93957f130c4a6ca3e947c285415c486209da⟩,
⟨5727,0x1c108003e41e40f106803341740b0,4,0x28d44968ac69588⟩,
⟨5726,0xce8892c1f20c104c824410e04c,30,0xa35154d12fa33d491f11402cbe16ac6c80e642cbc3fc854216132c1e5824b0896141cca47842b890c413b433dc6a6109126a219fc7d20faa⟩,
⟨5728,0x358e0f9070030415008703081680b2049,3,0x399051f8a42⟩,
⟨5729,0xd3767443200d006683041740b00500244110087,4,0x241e3ce867a8d5c⟩,
⟨5730,0x46021d08003e41e40f106803341740b0,2,0xa35125a⟩,
⟨3476,0x1babce883e4182099048821c0d0061,53,0xcab01d240cc255147f1da25988aa995ed2a9a5528aa495482cc237b04390830108c4a8c0da81680ec051084d10ff22cbc2a1002916601b28353084a90911f483ea8b09960f26a20b6039d16111440585073291e12c124fe833f807400185340a761628⟩,
⟨5731,0x19d107c83c81e20e806683041740b00500244110087,10,0x92d154d2a9059849a896112c2839948f08ff2⟩,
⟨1563,0x1babce883e4182099048821c0c204c,53,0x61b208055f4ac687001dae44f414c92aa108c4a5c98496631bd84a8c45d07602cae51084d1165e150842447d51441212a4d440ab82d800e80030a681628184a36407320bf10ecc1d9c6ca0a2027f41ce8b0896141cca478433f96132c1e58247d20d4c⟩,
⟨5724,0x1bd7ce8892c1f20c104c824410e069,46,0xb2e165d25685530aa015f22b185624ac408f6254622e82d590ef21d83b3088a091919ee2768862057121223ea8a20909526a230946c80e6417e21d983b38a2027f41ce8b0896141cca478433f96132c1e58247d20d4c⟩,
⟨5732,0x37af9d110e87041f20f206082e816e09c04c824410e044,35,0x3cb0962037d25e8006481b84aa2cba3b44aa615402bc4554cac615892b1435308488fa41f544d440ab82d80e74584451016141cca4784b0493fa0cfe01d00060dec⟩,
⟨5733,0xdd5ec884941c007c83c41d00c105e026412206102c00f8070020,11,0x20cc314933626583eac7d2135113444a8ca211095⟩,
⟨5732,0x37579d110e83e41820ba04c824410e061,49,0x15531a04364481996652cc83094b300b551b2039905f887660ece3e906a616132c1e0710b2b87600bf216b8021061b05b001d00ab873a2c22003051016141cca4784b0493fa288222e84d10d812546510884a965c1b2858a09a8867f⟩,
⟨5734,0x1babd9109284380f907883a018209904b024411006102c00f8070020,8,0x13ae599476b95881f483ea89a889a2⟩,
⟨1563,0xdd5e7441f20c104c824410e061,60,0x9a2082014c8577108c2460b3216661bd80a6c2fc92a311741d802d7165728842688b2e00420c365980a58149516aa2fa03b48d9018cc39905f887660ece30946ca046b1a98003c7d216132c1e510484a935102ae0b6039d16111440585073291e12c124fe833f8074001852fca681628⟩,
⟨3476,0x358e0f9070030410e060,2,0xb2c8bcc⟩,
⟨1454,0x67444940f90608264122087,58,0x30285ae15e619680a301a715082fd4b31817510e420c041f8846117406d40b407602cae51084d1000c1f545858a20935128da1dbc39d161128fe59805aa8d902c403e906a60a202c2839949fd11e10cfe52d4a7394cf29d65438a74895c2c48585c30d8d942c26583cb049095⟩,
⟨1454,0x33a20f90608264122087,49,0x6ce15302fd46568175131c22e80e205ab21de43ac766165e13b443102b885ae299e53aca76095c2c4836403b7946d2c2e588030d8d9402ae1ce851016112c2839949fd11e126a200306a6109521223e90b0f16162c26583cb04867f⟩,
⟨1563,0x33a224b08003a01820ba04c824410e049,44,0xa42cf45420d0f1fe416b4a9385870bac2d543ea02d814aa353003a000c21223e907d50bcf212a589064494ec2c502f70b0b16060ae243104ed073a07be11ac33f947f2c26583cb0496112c28586464105ae⟩,
⟨1563,0x19d112584001d00c105d0264122087,34,0x643922328c8483cb2d8d69254622e893c8ce21d983fb0b200a200c361ce867b83df08d635308488fa41f5419fca3f96132c1e5824b0896142c3232082d709da⟩,
⟨2396,0x1b4ed4d84041f00f107203781940c906082c0140091044021c0c205a02c00dc05e026,30,0x7b58d6c2b4c2ae055d95480fbc30b8b2c08c20f9c2bcc0f58e9c17f2321c0061619190454e0b140cb8195c4d483eb0cb526a62f70b0b1613⟩,
⟨2396,0x19d1cbb099849610106f03641940c906082b4132091043816806e029,43,0x2aec49c0cb111a40f885f69177246a30144ae07d60dca1e8891607c408d635307d20faa179e4254b120c892a7058a0b0896142c32320865c0cb526a632b89a90bdc0b5c5858b09960f2c123fb033f8b3d⟩,
⟨1885,0x33a21cc0e006602020f807883941b80d006503241820b6058028013208802000dc05a029,36,0x20663b444c184db129a12d43ae8875124a234837507c015262fb45418c05212258645e78c82212a5358a991628197032d49a9875e0f7832b89a90bdc2c2c584cb079609⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1885,0x67444960e806082e8132091043812006e029,51,0x3a3874e0c870eba4a7caa995a12bb45528aa48eb01d6233d46b487b1241e2570951965b1a98584cb0789da26a6186c7f6109c1b0e28805aa9114285843ac87610e72188582c48089192c80424433f96091f483ea8b0316112c28586464105ae⟩,
⟨2396,0x369da9b133092c1f40f807203801a00c905b82c0140096048822010e08003f81f40b4058,23,0x2a2c5438ab8279e2c8c6b60af3043207ac7308e9c17f2321c007800c2c322f3c64115112c502f70b0b1613⟩,
⟨2396,0xce8e5d849610107d03581920c105d027013209104381680b0036,42,0x5458ac2157632c454203e222ee48d44ae122c12ba37b045a88ba08d635307d20faa179e4254b120c892a2258a0b0896142c3232084ed0cb8196a4d4c657135217b816b8b0b16132c1e58247f6067f⟩,
⟨1885,0x19d112583a01820ba04c824410e048,48,0x15162b085420ab82cc236e8693073a0eba257059e90ef285844505aa909c1b0e3fb0b200a201a9842447d20faa28fe2f3c84a95112c505818b0896142c3232088620cb8196a4d4c65713520c3619fc5ee05ae2c2c584cb079609⟩,
⟨2396,0xce883e01e20e006803041740b8058028012208804382000fe07d02d012406e01b,39,0x19e40e3079e17da05840ba830b05b0055c52a873a1a4c1664b3088ce16462a1057981cf03a428f403a000c28fe2f3cb120c8929a054e0b140bdc2c2c584cb0796092c225850b0c8c82⟩,
⟨2397,0x33a224b07403401820ba04c824410e037,46,0x3cf07b702c20c2c39d0e0e16b433bc2cb05a40b422d544ae0d4c00e8003084a90911f483ea8a3f962419125340a9916282c225850b0c8c820ae2431065c0cb526a632b89a9061b0cfe2f702d716162c26583cb04875d⟩,
⟨2397,0x19d112583a01820ba04c824410e037,32,0x78a19949518a93158432c45420ab8279e3fc87fa0ae712ba58645e78c82212a5444b140cb8196a4d4c65713520c3619fc5ee05ae2c2c584cb079609⟩,
⟨2446,0x9984960f106882440fe07d,4,0x19624f3c7f90ff4⟩,
⟨3298,0x67441a00c105d026c132096048821c0b2049,16,0x19de554c5aa8ed9147e2cf46a60fa41f542f3c64105ae2c26583cb049095⟩,
⟨1563,0xce8892c1d00c105d0264122087,50,0x6c902d814aa1ce869316611508073c2cf0ce2131c37b051808b5117425743ae8cae196a4d489a98cb80c36353003a000c21223e907d5067f28fe2f3c84a9624191253b0a88962817b85858b09960f2c125844b0a1619190416b82b890c4⟩,
⟨1885,0x33a224b0680304174099048821c100050,44,0x16a440a46860dda2aa62cf4677859e16aa36486a610911f483ea85e7909529d85444b140bdc2c0c15c48620c2505b01ce8901961114404e9830d867f2c2c584cb07962419125824b0a1619190416b803a000c⟩,
⟨965,0x33a224b0680304174099048821c0fe07d,34,0x2c703c512b84a8c45d0a3014581d745ec8cb61a9842447d20faa179e4254a88962817b815c451013a60c3619fcb0b16132c1e589064496092c28586464105ae⟩,
⟨1885,0x33a224b07f83e01e20d006082e81700b005002441100870340184092008,23,0x2a10b3080522a9828f4ac60b551310549c9a9800c29d858a05ee16162c26583cb0496112c28586464109da⟩,
⟨965,0xce8892c1a00c105d0264122087,47,0x2a1002913c6147a43bc8758b551318549c9911352195c0f1465a875d1a9842447d20faa179e4254a76162817b843104ed0c2505b01ce8901961114404e9830d867f2c2c584cb07962419125824b0a1619190416b803a000c⟩,
⟨965,0x67444960c105d0264122087,48,0x1a1e2cf42d680520b0e17585aa8a841b243fc89f40ae7078a0b6039d0a2024064e98612861b1a9801d000610911f483ea833f947f179e4254b120c8929d858a05ee16162c26583cb0496062c225850b0c8c820b5c15c486209da⟩,
⟨965,0x33a224b0608264122087,50,0x1830a2a10be295439d087715703838abe8d701ada35b050e158a2b102cf475810dd0b56169c86d913c0a1448ac48c03c5218815c46a60074001842447d20faa2c1019fca3f8bcf212a58a05ee16162c26583cb0496112c28586464105ae⟩,
⟨1563,0x67441820bb0548264122087,28,0xc3c4d489a986a21c1e35307d2067f17b858585e796132c1e5824b0316112c28586464105ae117421184d112aa254651081e29095⟩,
⟨1885,0x67442020c104c824410e030,19,0x187476b135226a619fca6f162817b816b8b0b16132c1e58244d108ba254651081e29095⟩,
⟨1563,0x33a20c105d8264122087,51,0x338477e92781ab835ccaeb954c2b305640758158b2b18562876b913d1b021d7484d0c841fd8067030d92aa0a142118984922b001835308488fa41f5419fca3f96142c323208a68162817b816b8b0b16132c1e58244d10dec254651081e29095⟩,
⟨2396,0x1a6ece887042000f106482e81600a004e0244110087,10,0x6d9965d2bae5530aa0158b2b1856247f60c84⟩,
⟨2397,0xce887001820be04c824410e030,36,0x1ec249506b48e5f0c3a48f89910fab1dae35307d20faa0cfe5378b140bdc2c2c22e86f612a32884595c3ae8bcf2c26583cb0496062c225850b0c8c820b5c26881e29095⟩,
⟨2397,0x67441820a804c824410e030,52,0x2cb01b94aa6879e2bb2185093c09bf24721f1065a86292cac4ac44a6895d12b832107f6019c0e7400306a60fa41f5419fca6814de2c502f70b0b08bb1174186cb2b8bcf2c26583cb0496062c225850b0c8c820b5c26886c0875d254651081e29095⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1885,0x33a20c104c824410e030,43,0x509c980931b263e48e430f12182bdc57a07290e011b5a383c707120212ba595c3ae8fa41f5419fc5ee161628fe2f3cb09960f2c12589064496062c225850b0c8c820b5c268845d12a328840f1484a861b⟩,
⟨2397,0x33a20c105f8264122087,51,0x19944330b4714582cc45100dbd2a9621c8aaa15512b36209c76c8fa216762cf44198cb511c8275c9588d4c1f483ea833f947f179e5444b140bdc2c2c584cb0796092c225850b0c8c820b5c22e86f612a32884425433c083f10641d744d103c5⟩,
⟨2004,0xce887d82000fe07c03c41b20c105f02f01740b805b82c01500a004e02441100870308168082031,26,0x3ea02d8184228804ae1406281444f441980740018589064494ec2c502f70b0b16132c1e582459e873a2c225850b0c8c82⟩,
⟨2875,0x8741820bd05b8264122087,6,0xaa98d021b2240cc6a60fa4⟩,
⟨2004,0x33a21000608264122087,55,0x5d46048a201bca257047187d4227a20cc59d864310e45768abe88270e742cf476b8dfc1b1836040060d4c21223e907d5067f179e589064494d02c502f70b0b16132c1e5824b0896142c3232082d708ba1bd84a8ca2110950c3619e041f88320eba26881e2895d⟩,
⟨2396,0x6f5f645ac707003041780b705001fc0fa05802a0104076031,11,0x24ec5798c6e0ca220cc5e795380cf020fc4190912⟩,
⟨1885,0x33a20c10540264122087,45,0xd87190828803278b3d12b805584390157104e1ce800610911f483ea8b1416112c28586464112a3117622e8a2110950cf020fc41808320eba27604d103c5196a4d4c65713520fa819fc5ee05ae2c2c584cb079609⟩,
⟨965,0x19d10608264122087,46,0xb308d381fd84e14a2c902c280a50286810e102bbe56d4acd95931bfa380868e0e0d240434983ae93530fa8257430d92a328840f14b0896142c4851fcb0c8c89190416b833f96162c26583cb048d4c212a42447d20faa⟩,
⟨1454,0x1e40f107403241820b70548264122087,17,0xf482412362c6ae0cf507c03fb02358d4c1c0455287018fa41f540f788f083c5⟩,
⟨1563,0x6c841e40f1074030416e0a904c824410e061,42,0x98f923913b24c0430f06a21344486095888e5218821806fe888e1af650289be9385270c16b85ee03de23c24254b0203c51b5a380870095592bd057b870195b51c0838408160d021bfc3ea86a60fa4⟩,
⟨1563,0xd916b1c1820b70548264122087,31,0x22e84af144213443b98704861b186e2f5c62d8bcf18cc51fcb0b1095078a38106d6958a1c0655f47010dbe206034086ff0d4c1f4839747d51091⟩,
⟨1663,0x1b22d90e7401f00f006a03041780b705802a41400990438104078020,17,0x615256221806fe940a270a26ec5eb8c3a2b6a38107080dfe117451084ed1095⟩,
⟨1663,0x1b2207c03c01820b70548264122087,50,0x65701401f4e2bd090483871ad20ebc75d0a8602780518a5f94ba2c50322c6278bd717a619fc2fc85c20bd236681ef000c167436b4701154a1c0640b068105cc0b8234286ff0faa1f483530b0103c5117451084ed09762c1e584c30d9095⟩,
⟨1698,0xce803e41820bc05b82c01520a004c822010e041,30,0x2f485f51c9c218061c141f17ae25788208b911bd8381072e958a1c0655f47010e10206234082e605c11a1437f8b0108bb117451084ed1095⟩,
⟨1885,0x4600f107483801b20a9,3,0x47fc8fd15b5⟩,
⟨1454,0xd9103c81820b70548264122087,42,0x7920f311b66276490c0dfd043450289be93850b5c003c0060dec1c045528aeb0e032b6a40b0ab98dbe2060340872e90910eba19fc35109762c1e584c30d8dad078a35307080dfe1c083e907d51095⟩,
⟨1454,0x6c881820b70548264122087,37,0x5f525622f704301043179a520ca3e05ae0bd236681ef06a2117622e8a2105cc13b425d8b0796130c3642548488dec1c0836b47010e5d0b8234286ff0faa1f483530b0103c5⟩,
⟨1454,0x1820b70548264122087,6,0x5eb8c4a1722478464105ae⟩,
⟨1563,0xd9183c41820b704c824410e040,41,0x13cd265625908940d680bd24f9c7fa05c619d817044c20d0a1a204bc8aa995f72bca56fc98810c4130c25c04d10d4c212a42447d20faa2c040f146f6142a282251eca3e147d1cc816b89a88c82⟩,
⟨1663,0xd91830417c0b704c824410e061,39,0x17d4421911b2b1a56247d58b3b2be456ec76b8d4c1f483ea86f61620280450a8a08947c28fa39902d705e91b0a22ec45d1442212a17302e08d8113b44d446411602078a186c6250bd7⟩,
⟨2004,0x1bab11804001fc0f907983801820bc05c02a00c2041010007c03a005,28,0x19560520b0785c70cce20a059e847725a457c4a01142a282251eca5d15112c5017e4078883f0bea22ec45d144213b417303040cb5⟩,
⟨1663,0x6c8c1820b704c824410e061,60,0x24fa4904aeb95cf1ad857bcaf60ebc24724d305738cae16cc198c2e38667167a48387d1154d0fa8182041f8cb50bea49204eb92b1255419fc2e608bb0b8217a445d0d811b0a1a94a2109da0c364d446250bd70018353084a90911f483ea8b0103c528cc51f47320c820b5c5444b141620⟩,
⟨1563,0x6c8c1e20c105b8264122087,54,0xa830a64292a0554075020808ec11e802100f10af013442e085e910e41d244190830009236046c2868e28841d380b4076013b4186c9a8846b001e58081e294ba297e5340b14162005b001d03b50a1818c6055c39e160f2c262f3033f90951cc832082d7000c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1563,0x36460c105b8264122087,45,0x10c510f4342868815552ab05604abf08a32620431038009a202be0c240bd885b1894186c3b5073c1430583cb098bcc0cfe534094d947c2854318cb140e64190458806a60074001842548488fa41f540f146f605ae⟩,
⟨1663,0x27e12588c043a0fa07c83c81bc0dd06d034419a0c605f8274132096,6,0x81d133627da2a1c8848aa0⟩,
⟨1663,0x24b11808743b81d008083e81f20f207803781ba0da068833818c0c105f8274132096,11,0x4b34a01933627084ed09db867f26a8425484893cf⟩,
⟨2004,0x6c8849623010e87703a010107f03e81e00de06e83681a20ce063030417e0a804e826412c060,17,0x85b10101dd861d0bdc0cfe1cf0b078aba2c262ddc5e98bcd179e425465c0ae7⟩,
⟨2397,0x11204041fc0f807803801ba0bc05802b4118070,6,0x7939187286a30e8a2015f9⟩,
⟨1663,0x78030416e09e04c824410e040,70,0x6838b3d23542b3c76486082a224ed065a962828f851eca33145e280407d033f935412ba2f5c3ea111f26042d986b98d6c1e3a3aa079b8ae7242e32e067796442b185720ad6954b2b6e5578af315bb12e225a4aab15532aaa5550aa91551220a36002e085c60bd200306a6109521223e907d516021bd816b830d90c4262050b84d103c5⟩,
⟨2004,0x92c3320c105f0264122087,7,0x5910ac615532aaa55448488fa4⟩,
⟨2204,0xf9078030416e099048821c0c2040,43,0xc18426889c183e51f0b140e26189228687738e1b0e78583cb09963f00e8003084a85ae0c36340859e8ed91bd855f4ac40ae719d8260c68807d4212244a033f8d4c1f5450b88620fa4262026881e28bd7⟩,
⟨1663,0x3c01820b704c824410e040,29,0xc3a11382f5c59f13f527ee50208160da52ac656204c18ed91a0434403ea11280cfe2d5ca1709a21a9842548488fa41f540f146f6061b⟩,
⟨2204,0x7043300f8078030417c0b704c824410e061,42,0x7f48d5c270a3ce8a0512101ae435a475d0a86028c52e8b0796282c26322c70483de001842548488faa0cfe3b646f605c11a1458081e29031205834086a60fa42afa5620ad9158a2a9856306278bd7⟩,
⟨3298,0x1bab0e086601f20f706082f816e099048821c0c2041,37,0x134c16cc328c65706671196171c30409bf0bc632d485792c818dc51f045d144213b4425459e8ed91bd83e90ac515632b1057b4ac485c80b8234286a61602078a5444a9c1628⟩,
⟨3298,0xdd587043300f906082f816e099048821c0c2041,47,0x1b70b078c2502a84bc87540eb00e0018586b9104010663388a6814ba2c5000308488faa0b5c586430d88ba2884276884a9031206e40cc6810b3d1db237b07d205cc2afa5620af1158a2a9856302e405c11a143530b0103c5⟩,
⟨1509,0x382198078030417c0b704c824410e061,61,0x392299427d40ba8c0b1454180c9628aba1ae435b01d78eba150c01040ab8c4b05b01cf05aa8c5a1444583c2f293f5290631a8b098c49188e33888550e1b11382f5c03a000c21223ea82d708ba2884276833f90951db237b02e08d0a2c040f14818902c1a0435307d215632afa5620aa6158c⟩,
⟨2204,0x1ba9d3607f83f80f906d830417c0b705401c409204101b808003a005,16,0x269850ac9568cad196827104e28cb800dc53400bd885b00e8276845d873c⟩,
⟨2204,0xdbf6c8b643a6cce808943fc1fc07c83c81e00d906082f81780b70540280132049020808003a005,19,0x4b14604884d02ea0c2ca6816281898312444e10af00e822e8a2109da212a2cf4b0f073c⟩,
⟨1509,0x1c10cc03c01820be05b8264122087,35,0x216c61d165011381cf0b078c5b2c9a584c5bb8bd3179a26945e785e52bda57c8ac4958a2b10003084a85ae0c3619fc76c8dec0b823428b0103c5206634086a60fa4⟩,
⟨2204,0xd3603e01e00e00540180082005,5,0x85b187459405e9873c⟩,
⟨3319,0x6601fc0fc07c830416e099048821c1000710300124082030,43,0x3a8c57385e910242f2c2e10cad196858a003714d0030005ec3b40faa117622e8a2109da1db237b07d205c11a143530b0103c5179a58785e99520056c2ddc16c007400181cf0b079613179e186c84a85ae⟩,
⟨3319,0x19808083c01820b704c824410e060,37,0x14d0061658a06260c4919ee20cca11935426aa227039e160f18b6584c5bb8bd3179a26945e78074001816b830d88ba2884276833f90952066340859e8ed91a9837b07d20cb8⟩,
⟨1558,0x6c882020f906c83041780b705001c00c204101e00dc040005,5,0x616106607d0a118b3d⟩,
⟨3467,0x19808083c01820b704c824410e030,51,0x17a47518a1d0bf23fa403306232ca40a3803a0faa117632e0a418c3a29a053780ab873c2c1e584c2d70a86028c52e8b140c8b189e382430b05c817ae33dc2e605c11a1458081e290331a043b646a60dec117451084ed067f0c363e900061095⟩,
⟨3760,0x6c8023c11c030816808203b01b807c03a014,7,0x2bd02b505d30af011d82e605c8⟩,
⟨3319,0xcc04041e00c105b8264122087,48,0x2a903ae86cd8d680bd23ac04140d8b150c051823e14bf2974583cb141613191630e870483de0c2c313c2e40bd719ee32e00060faa0b5c186c45d144213b4425425510331a042cf476c8dec1f4817302e08d0a1a9858081e2867f⟩,
⟨3467,0xcc03fc1e00c105b8264122087,11,0x179489f92b1212a42447d510331a0435307d20cf7⟩,
⟨3788,0x1a9c0cc03f81e00b70540280132087030810407c03c01c00c004001f,23,0x32d04df94d00c4605a00b48c200e78288862d160f1c36520c6351613191658986248c47189e17d45eb800c⟩,
⟨3798,0xdd483f81020710248104052005,4,0x196853404e2817b⟩,
⟨3788,0xd9106601fc0f007002dc1500a004c821c08203c01b80c004001f,27,0x534018596281898312476b062329b40ad816c073c2c1e316cb0f161316ee2f4c5e689a5179e3b3003a000c2c28586445d85f9⟩,
⟨1509,0x6601e00c105b8264122087,31,0x44f42f29336109a3b306c585e91b0a1a3867b85cc167a40cc2e08ed91a0434286a610911f483ea8b0103c51bd816b830d88ba2884276833f9095⟩,
⟨3319,0x1fc0fc04001fc0f607a03c01b00c105e02a0132041018807c03a014,13,0xc8b08ee313c414085b2c1e584c70492ec212a424433c0832⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3467,0x6eab4d80fe078038015007402080f8078037018807c03a005,21,0xeb0121e52f8a5c0cb40adc12105e99626090c122c2bc08721892313c0ab882810b61cf045d80f1⟩,
⟨3467,0x6ea81fc0f007002a013207402080f8078037018807c03a005,5,0x10b82c2c584cb078d8b⟩,
⟨3760,0xd9169b44601f808e04001ec0f20780380132059020807c03a005,9,0x13a91662505409e0e09179e584cb078b3d⟩,
⟨3319,0x10007f03c01820b704c824410e031,45,0x48b02ae20a039e0eb0297458a06c58c6d28f633dc59e883301e24cd82e085e9227a36046c2800c21223e907d51602078a16b830d88bb117451084ed10952aac2cecaa895ed2aa45790ac615550bca20c0419067f⟩,
⟨3467,0x6eab6f610107903040e0005,3,0x7d06458b72⟩,
⟨830,0x69b33a019008083f81e40f007003041600a8050024411008702080c403e01d,27,0x18202b5889c1d504d501be8cae067c170ca5f94ba196a58a06c58578189e20a042d88ba2884276833c08320c141768078800c⟩,
⟨830,0x1fc0f006082dc13209104380c403e01d,51,0x36e455c0b311270171c30415382a2230246570c4c196a58a0962947128464d5049e8bd718b642e07048bcf18cc5858b09960f067c353084a8faa0b5c586430d954b2aa819e041f883228f831b842189d919ee2cecaa8867f2aac17941e28fa4⟩,
⟨3760,0x45222110e84041fc0f907b83c01820be05e02e81700b705902c014c0a004b0250122088,7,0x45e4805164929104b1496215cf⟩,
⟨2397,0xfe078030416e09d04c824410e031,42,0x4ae8f1d1e6e482c42d8d692c1e0868b0993831c123ac08148d4c001e00308488faa1bd816b8aaa15532bb45578aa9084611c6238042189d919ee2cecaa895560bca0f147d208ba2884276833f9095⟩,
⟨830,0x7f03c01820b704c824410e031,13,0x33e0bd21704679895d1a983e907d51602078a276833f85e5⟩,
⟨830,0x3c01820b704c824410e031,59,0x12d837504c917ee2bd062581560bee53585b88cae2c5031a86c588721874313c0ab882810b61cf0b0785e9180a584c6d294491c1250f89630c6e28f84d589aa8843227e4ac419f0832106000308488fa41f540f142d708bb117451084ed10950cfe5558ab18b3b2aa25630aaa85e5⟩,
⟨2397,0xa002000c204101e00dc06001f,4,0xc4617b42fc88bb⟩,
⟨3319,0x3fc1e00c105b8264122087,58,0x84d94491eb6338c7a08f541b3635a02f085e912ba594849714de29a032b8b141483191630e86278bd711381cf0b0796131c120f789ab1355197044fc9588d4c00e800308488fa41f540f146f605ae117451084ed067f212a5548aab156316765544aa595542b1855542f2833e⟩,
⟨3760,0x33a024a0cc83f81e00c105b82c0140096048822010e01e,22,0x9c096491ec608749048d9d21963cdc6798f54225035a02f085e9001e0030aa995632b9e5544aa59554⟩,
⟨3788,0x22910e83c01ce0e005b82c01400960488238110087,11,0x3a789c2021d19c63ae875e000f0018552cad68e61⟩,
⟨4781,0x19a2125089033819a05e02e815c0a004f0274132091,7,0x43502de8f1a1e6e482c2ed1029⟩,
⟨1510,0xf0073830417c0bb05b8264122087,9,0xe2725884a5c2f3157d2aa21794a2c8e61⟩,
⟨5114,0x6ea82020f207803040e0005,2,0x6c58c4f⟩,
⟨1510,0x78039c1820be05b8264122087,54,0x39e160f0622584c4d28bcf17ae4fe8b1414de0c4601b82e105cc0b824ab42f30d691d98519803a000c2c0416b830d88bb2aa8554caab955e2aa40cf830505f91d6033dc6f603c51a9822e8a2109da212a19fc65c113d16765544ac615550bca3ea88488fa4⟩,
⟨1510,0x1bd6078030417c0b704c824410e071,59,0x3ce02e08a861ab817085148ae7051e205049702d802f6055c656873c26a8583c6048bdc2c3c293cb098bcb17a62f344d28bcf17ae01d000616020b5c186caa59554067c17e47580cf71bd80f146a608ba2884276884a867f197044f459d95512b1855542f28faa21223e902f31628⟩,
⟨1510,0xdeb03c01820be05b8264122087,16,0x290a4fe862605e62c4e58a0006113d16765544ac615550bca3ea88488fa4⟩,
⟨3788,0x375410107803040e0005,3,0x520c9fd0c49⟩,
⟨5114,0x1babd9105002020fe07983c01c00c1038010406001f,9,0x61d26a817b461d0bcd290622e8a2109da⟩,
⟨5310,0xdd5ec8b64212808083f81e40f0070030415007002080c003e00a,15,0x1cf0185960f185e584c5bb89a5179e17b430f1354187422e8a2109da⟩,
⟨5114,0x78030417c0b704c824410e070,53,0x12ad07bc1f882e093540f3e1ee82e6061d0c28583c4ae85ed2c262f4cb0b14be27f43b3003a000c2c0416b830d88ba28844254aa995572abc554819f060a1d6033dc4ed067f1bd80f146a60cb8227a2cecaa8958c2aaa17947d510911f485340a6f05e6⟩,
⟨1510,0x3c01820be05b8264122087,19,0x1cf0b0783112c2626945e78bd727f453402f30074001816b830d88ba2884276833f9095⟩,
⟨5114,0x1b2212503f81e00e005402640e2041018008003a005,15,0x1b876b017b0e78583cb0f161317a626945e78bd700e822ec45d1442⟩,
⟨5695,0x36440f007002a00e006002080dc06000a,14,0x18594d00e783130b14160f18b63110b098b7717a62f344d28bcf⟩,
⟨5700,0xdbe04a01e004902080c0052005,2,0xb4076d⟩,
⟨5705,0x19908003e41e40c905c0264110087,4,0x275234d48509556⟩,
⟨830,0x1e00c105b8264122087,50,0x65a09bf29a0188cb2201691444592439e0c5a2c1e520c63516131916312462385f52c7e589862793fa0b981a382e089d91aec17982fc8eb019ee0cf82f288bb117451084ed067f1a9801d0006109521223e907d51602078a37b02d7061b⟩,
⟨1509,0x34d9976078834019a0c105f82dc1600a40500220082010,6,0x1f11231242049204eb92aa⟩,
⟨1510,0x6c834d8100079030416e099048821c092041,50,0x9e51278258851a881f0e271e7435c08188d5c1d743408aeb954c2aa65634ac5958c2b143eac59d957d1b183b5c2f28ff2150c01042e08d8108d635307d20faa2c0258081e28dec067c27680ab82d80e7816b803a000c2c2c461c5e99095⟩,
⟨1663,0x1fc0f8068030417c0b70578264122087,20,0x2062410068113832aa65768abe954a2a90086467a8d691cbe3530007800c21223e907d50dec⟩,
⟨3319,0xd3603f81f00cd06082f81780b70520264122087,14,0x1f11231242019fc7f9046b1a983e907d516012c040cf81ef03c5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1663,0x69b01fc0f8068030417c0b704e8264122087,11,0x3cdc9080d5c0cfe3e907d503de078a552caaa0d80⟩,
⟨1510,0x3641a6c079030416e099048821c092041,37,0x12101f6837009f513eb0cfe3674aa595552aa855446c005c100822a1867b83de26a627649a889d80bcc2f4c8c39616212a3e907d51602078a0cf80ab82d80e7816b803a000c⟩,
⟨3760,0x3755b22d36089443a0f407883a01cc0e507003581a80d10540298148096048822010e05a02c012408201d,24,0x822ddc543014202ce218491a8d6922c808689ae13751fe43fd0573800f14b0055c16c073c00e80030aca1590⟩,
⟨3760,0x6eab4d80f206082f816e099048821c092041,52,0x27943d0c93c0db31ab83ac096292c411c04bd081810371a0451a8aeb954c2a805788aa98b552b1a562cac615892b144fb47d590aa21502cf459d8d8c1dae35308488fa41f5437b02d7061b1174510884a85c11b024d445ee05e6067c2768b0103c5⟩,
⟨5114,0x99c1f20f607a03c41d00d006082f01700b00568280122087,6,0xaeb8db32bc645189791351⟩,
⟨5712,0x1baad90899c1ec0f206803041780b70568264122087,17,0xdb32bae552caaa0d02206e4fe8a31144f244435308488fa41f544d445ee033e⟩,
⟨4290,0x12506642000fe07e03e41e40e8070035019c0cc05d0278138099,16,0x223c4308a0590f926084eb486310b52b6e5798add959c2aae5558aa91551⟩,
⟨4290,0x12503e41e40f107403381980c105f82dc14009e04e0264110087,32,0x218643e4982111e275a4318adb8e232bcc56ecace155c2bc85784af015e525e442a881b8ed91a044308710932c212237b09a892aa25624cd8a211095⟩,
⟨1510,0x3755a6c079030416e099048821c092041,24,0x289e5188a2d90c21fe43fd0b281210266c49204eb92aa1d6036046c2935117b817986a60fa4067c51084ed1095⟩,
⟨3760,0x3753b22ce803e41e20e8070030417e0b705402800c2058020808003e01d,19,0x171ca87860919685370a6f06260be82134996133613ae4ac445d85f9117451084ed05cc⟩,
⟨4290,0x37520fe07e038015006102c010407c038018008003e01d,9,0x5c72a1e182465a14dc29bc18982fa05cc⟩,
⟨5712,0x37adac8d4d87c02000fe07e03c41d00e005802a0100076030816008203e010007c03a005,16,0x24d82a106170146128252d4a99950c2a16171c656860919685878b0b1613⟩,
⟨1510,0x1baa079030416e099048821c092041,63,0x597c7f90a84028c52e8b28083f108c4308a1492c418dc4bc896390371a04575caf695e22aa6562cac4958a1f562cec76b8eb00bf228fc2e085e916aa36046c2946d1b2059680fa0bdc2c3c2f3cb0b16132c1e17980060d4c21223e907d51602078a37b02d716190c36315419f08bb117451084ed1095⟩,
⟨5712,0x80030417a0b704c824410e041,7,0x3b5c59d89d71a983e907d50dec⟩,
⟨5714,0x3753b22ce803f81f80f607003041780b705402800c2058020808003e01d,7,0x213486108bb0bf222e8a2109da⟩,
⟨5719,0x2000f906d03601ac0d406082dc132091,4,0x25a43e888488fa4⟩,
⟨1510,0xdd5030416e099048821c092041,63,0x4c7caf693cc2b1232b489f8626196826fca68062305400a984268b3d2cae594054300410b9817e416c01570b8217a439e0d811b0a1a38b0781f42c262f705e6947f290e520ca3e947c28f65044a1514020bcc5894b138074001842447d20faa2c040f142d7061b18aa0cf845d88ba2884276884a8a58⟩,
⟨4158,0x2000c105b82641220870308124082030,52,0x1fe40f8887b9239247a4e1881f102c206040dc8188ce21a043730af695b72b64554cac595892b14363076b913f256217d4314846b1a9842447d20faa2c0237b019f08bb14b0179834716500bf217a46c288ba288442542e605c11b022768b0103c5⟩,
⟨3298,0x2000c105b82641220870308160092041,24,0x270a40b06710d022b64554cac5140a1f56363099b0833207c59406a60fa41f54186c19f144213b4425452c05e6⟩,
⟨3468,0x1c107c03dc1c00c805f02e016e0a60500264110087,11,0x41089c3140a20583b6468115b22aa65628ac40dec⟩,
⟨4158,0x2c00f807b83641a80c806082f816e0a604c824410e07f03e81840b0020,18,0x2e386080b82178c68510422ad05558ad815b5270a50286a61095212258081e28dec⟩,
⟨5712,0xb004781fc0f807b83601820b704c824410e08003f81840b005402480f806e020,26,0x579858e15740e0c1c386080bd835b01d785e90434360c9c195512bbe3b647d10d4c001e003084a8fa4078a37b030d88e0⟩,
⟨4158,0x1820b704c824410e06102c0124082031,56,0xcc4182057385e91d9635a0a2c821a280a4e0caa5900a2bb45550aa915511a044ff8816103e2814594047008e3106619e06a6000f21223e901e28dec0b5c186c52c14bf2a2232e04ec135113b2231065a9353117451084ed109503a432b89a90ce2067c58a02f3000c⟩,
⟨1700,0xc105b82641220870308160092041,51,0x4df89e6821d1fe836746d28cef2a9656ecab195532aa855446c006b31ad017042f485c80d482574311903e125c23106570cb507bc4d489a989d926a232e06710d4c001e00307d20faa2c040f146f6033e117622e8a2109da212a5378b1405e6⟩,
⟨1715,0xc105b82641220870300124082030,58,0x5330c2802881e7c2bc0485008403c4104092f0b8217a41470d811b0a1a385f486f70dec13446179519292c1d9814c830b056c0ac8235800f2c040f1462a833e117652fc5e68bd316ee05d414d82d800e8055c39e160f2c262f3c30d85ae00185340b1405e6117451084ed1095⟩,
⟨3298,0xfd06082dc1320910438160092041,42,0xb2f8d8c150c3eac021014211c04cd82e088331b024c889a90d4c21223e907d51602078a0cf845d144213b42960b1405e6179a2ddc0ab82d80e78583cb098bcf0c3616b803a000c108c1acc3521095⟩,
⟨2916,0x1bd703e80f807803b01c00dc064024010007c03a005,7,0x2d902b7848b08ec15e007894ba⟩,
⟨4158,0x6c874d824a0a403c81820b704e826412208703901980b0049,19,0xb200e30ae70ee02fd433f8c2f26a64d446c08d761bd8315419f02d80e7816b803a000c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1700,0x6082dc1320910438160092041,43,0x30bc6c28bf50bd203b45b200f10b8240f86570ce210e420a041908300cf01acc0ba81570e78583cb098b7717a62f345e786a4001858081e285ae0c36315419f08bb117451084ed109529a053b0b1405e6⟩,
⟨1475,0x1babd3604041e20c105b82a0082037012007c03a008,12,0xb8620a06570cb5051c4d489a98cb82c5017e42e1073c⟩,
⟨1475,0x1a6c06082dc138099048821c092041,46,0x636847709161e7c3e2113f2c9e170c14d82d802ae1cf003a10910b5c0cf845d94d02c501798af88fa216765544ac6155501e200302fc88ba288442542e105e919e6276876c8b3d0d4837b07d20d4c1f541704b0103c5⟩,
⟨1475,0x6082dc138099048821c092041,25,0x13c147e2f3cb09960f0b8617a467985c1001842547d51602078a186c4ed14ba2c50179876c8b3d0d4835306f60fa4⟩,
⟨1715,0x3757b22d4d84041f80f2070033018207f0380164092041,21,0x93e17ea2d305a38c2f135628fc5e78c662c2c2a10b0996192a7058a065c0cae118822e8a2109da⟩,
⟨1475,0x30416e099048821c092041,45,0x5e11e6e182890492ad1b804fac33f960f0d66410c6ce8cb507bc4d489a993511b3e36046bb05c32a96557859d95572aa65550aa915511db22cf435205e61a9842548488fa41f5458081e28dec0c36315419f09da⟩,
⟨1510,0x125089043a19c0c803041740ae04e8264122087,12,0xbc23cdc3051209255a35307d20faa2c040f148829557⟩,
⟨1510,0x9281820b704e8264122087,23,0x4fac7b08cf51ad217986ce83de2a9655789a895532aa85548aa88d811b0035d86a60fa41f540f146f6033e⟩,
⟨1663,0x1900c602c015e0a004e0244110087,3,0x3abc6b49221⟩,
⟨1700,0xce808c04521f60c803f81f80f8078830417c0bc05b82981400960488238110087024010406e020,11,0x2f70b0b061e2c26210c51113831d7c0874007800c⟩,
⟨3298,0x1b22d4d83f81f80f8070033816e03e01e00e006e02000f807401c005,23,0x1b1c2690af30114171c1c0838408f00ce8a8894bf297432b865a962817b8180c5e796161570584cb0c80f1⟩,
⟨1700,0x87433219006082f816e0a604c824410e041,64,0x21824eb487c911e1e74426884e0d5c1c8036ec9d20fec144433886b603af0d48482433f90c626080f789a9135326a217082fc8fab0bd25630acc95b72a8033ccaab15552aa855480060d4c1f483ea830d833e117622e8a2110950b8617302e085e613b458081e295572b3856ecaed15e61676410c8488dec⟩,
⟨3315,0x43a19008083e01ee0db06b03501820be05b8290132091047821c082020,53,0x15d72b7249d887c8f48218235709d68fec19ee2888b07946519c44c10a02911e280c4d489a9800c1f483ea830d833e1176170c2e605c12c045670add95da2bcc2cec2fc85e31bd822e8a211095075e35b08630da92ac617984ed155724120f781e28d69⟩,
⟨3315,0x10e86401f00c105f02dc14c099048823c10e041,38,0x9118d3824b04e907f615d72b3056406c6158d2b1656287d58cf324120f7884a8faa067c2cec818164d078a4fb4a050e27206255f476c902c1a041a906a60fa4208642446f60d69⟩,
⟨2145,0x8743200c105f02dc14c099048823c10e041,63,0x218491a90c224fe50a4aeb95ed18b82f3c633158b2b12584c9208fab1440288896292c42590507c9a88e1b19e635a46b60faa0b5c5850b0c861b067c22ec2e185c10bcc5808ae78b3b167a59342fc85e327da502871390312afa3b648160d020d4835307d2104321220f14ab18dec117451084ed1095⟩,
⟨1700,0x43a19006082f816e0a604c824410e041,22,0x9ba8ff427043af875e021a10c2502871390311db234083520d4c001e00307d20faa1bd80cf8abe9594⟩,
⟨1700,0x21d06082f816e0a604c824410e041,46,0x918927626cc4834a3294591dfa3fb06b49405280c4e1410d140a27060f78713935326a240b08188fab1db23408aec158c2b645660aa9958f2a985528aa486a416765768abe8d4c001e003084a8fa41f540f146f6033e⟩,
⟨2145,0x7c01ee0f1076039c1a00b0,3,0x49d8a319465⟩,
⟨3315,0x1f007f03e01ee0f107603581920ba058024411e087,11,0x4e806b515d128945770aee95db280a2184a3e0fec⟩,
⟨3298,0xf8066032010106082dc15c099048823c10e041,48,0xc3c2dc85e6884d2ca433cc7a40d5c1c3c3fb09080a222c1e33882e105f90bd235b06b403af00183ea82d7061b18aa22ec45d1442212a170c2e605c10bcc2768b0109d826a64d4859e8ed91a9837b07d206eb07bc4d4419f03c5⟩,
⟨1700,0x6082f816e0a604c824410e041,43,0x466010f8c8728144df4b099162270a28889ae13eb27d03ac875f0eba1d7833888161030206e4d4476c8d020cfe3b5caea15b02b1c5544a9f95480d483530007800c212a3e907d50dec067c170c2f309da⟩,
⟨3298,0x10e030417c0b704c824410e041,32,0x22c4321c9ae1613205840dc51113e81d704d446810eb21d7c3ae875e0eb11dae5638aa8953f2a9035307d20faa1bd80cf82e185e613b435c073086a4⟩,
⟨3315,0xdd56b1c1ec0f207883941820be05e0264122005,11,0x3204ac6945f1f56322c6c5909118aa5884b0e9616⟩,
⟨3315,0x64030417c0b704c824410e041,49,0x135107bc3eac908158c07c455306af93ca1d743fc85420146297458a06799449179e51fcb098a20144411ac0060d4c1f483ea8b008dec2c28586430d833e0b8617042f31602078a238045d144213b442546b80e5f1cc21a9059d8ce2⟩,
⟨990,0x30417c0b704c824410e041,43,0x2dc85e6861e2ca417082f48d9b26a44d4c1ef06eb167a3eac7100ed910865630aa9954d2a98552875f0cf3167633886b808e00d4835307d20dec0b5c186c62a833e1174510884a85c10bcc2768b0103c5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1474,0x1b2007c03c81820b704c824410e041,45,0xd791db22ae859e8a890cb41994a860609138252d4a5d01460ba22a182f28fec1444583cb098bd3230e5858235800c1a983e907d516011bd816b819f05c30b821798b0112b10bd244ac34709d907bc0f1484a89da⟩,
⟨1700,0x7903601920c105b8264122087,7,0x4e906c38fa221223e907d5033e⟩,
⟨1509,0x43a0f807903241820b704c824410e041,58,0x2f28d381d965660ac8154d2baa5758aec927824e24e9cb078b712c262ddc5e792390bea18789f6884d2138426859e86a41fd811ac6a60fa41f5458042d7061b067c22ec45d05cc0b821798b0112b113ae4cd8a2105e922561a384ec83c5212a276890492aa24900f785ee05c2⟩,
⟨340,0x21d07c03c81820b704c824410e041,51,0x15ac7530578167a20a041981540c1017d45e79613144028882f294bf297432d4b140bdc0b8400306a60fa41f5437b02d716142c32186c45d88ba0b8617302e085e62c044ac44eb9336288417a4895868e13b20f1484a89da24124aa892403de⟩,
⟨340,0x10e83e01820b704c824410e041,30,0x59e8a121066583c2fa961317b82f34a3f948302a83e9030d88bb1174170c2e605c10bcc580895889d7266c51082f4912b07bc42544ed03c5⟩,
⟨1387,0x36440f907982dc132048,3,0x584c50c147f⟩,
⟨1509,0x6c8b58f9d007c83c41c00c105f82dc1500a002c010404001d,17,0x146d0bea3ac042688bb1174173095889d7266c51082f4912b13b42f3c62e0c66⟩,
⟨1700,0x2000f907b03c81e20d805b8280132091,4,0x282a51a8af28fa2⟩,
⟨1509,0x36459d007c83c41820bf05b82a0132091024010404001d,13,0x1613144417948508b3d0d4815ac7d209d9266c51084ed1095⟩,
⟨1474,0x3c81820b704c824410e041,49,0xdb31fd848409d38a222c1e2dc4b098b77179e17d45ee05c21f5422ec45d05cc25544ac492405e922565520aea084d167a3b64aa881540bca1a384ec85c10bcc58082e1833e0b5c35306f60fa4266c51084ed109513ae0f7830d83c5⟩,
⟨340,0x1820b704c824410e041,36,0xbea2f705e694830b84213459e8ed92aa205502f2868e0bd24cd84ec89d722564ac41ef05cc0b8217982e188bb117451084ed0d4c212a3e90b0103c51bd816b830d833e⟩,
⟨990,0x4001f00c105b8264122087,34,0xa040964225035a09c285e91fd81718676102c0b82261076c8d021a143440aa995b5130c25c06a6109521223e907d516021bd80cf88621310285c26880aa03c5⟩,
⟨1474,0x3e01820b704f8264122087,29,0x1408270a36947f615b22ac633b0ac515882058260c76c8d021a201f508940d4c212a42447d20faa1bd80cf88621310285c26880aa03c5⟩,
⟨990,0x1f00c105b8264122087,44,0x232650086b993b41e583aa078e8f3727d64fa06cf933611be22e890c0cef2a9656dcaaf07d41a02554caaa15522aa236002e085c60bd217089a903de1a9842547d20faa2c040cf88621310285c26880aa03c5⟩,
⟨340,0xc105b8264122087,38,0x6760142167a17044c0073c18c2388876c8d0a1444583c6c515532c2626186c8164126a20f785a08b57285c4c4086209a202a80cf830d85ae1bd800306a610911f483ea8b0103c5⟩,
⟨830,0x1f20f10608264122087,23,0x3fdc676147d13084fbc7110d101b14554c4c313511a9842447d20faa21884c40a1703c513b408d89518154⟩,
⟨990,0x2250cc04001f20d10608264122087,62,0x547035715f427e04fa01cd03882aeca7b14ec06fa2d049c20a86132658a07540c4a1d7430e07b90b9112a855308d50c252b1856bc978898412e000308488faa13b42d5c6880e201f48425459e8a1a260a583cb0990ae067c4c4057395742b8e5788a2f1466215e50b868a8d4c046c4a8c0aa03c5⟩,
⟨1454,0x2020f907983c018209903401840b005002480dc052005,12,0x38c2fc8164017529d85340b140c4e03b22f5c16c0074⟩,
⟨990,0x11286601f20d10608264122087,35,0x216c15e8b73179a16b816c0c1f0e783830a100cb807bc318c857807400183ea87100fa4212a2cf450d08b92c1e584c8570d151a980cf8a17023625460f140aa0ae7⟩,
⟨1474,0xd91e9b33a010107f03cc1820500278124080018,10,0x404085b09e8292c61816201970318ca2f1466⟩,
⟨1475,0x4041fc0f907003040c20580278134092005,9,0xa8b158454446570cb52c50076465c1354⟩,
⟨990,0x6601f20d10608264122087,46,0x2e10e64167c2f042e18abb276e2a1875d10f11ad64d504c18971130c57a0ac515842a940f785738568001842548488faa21884c404ed0b571a203e9059e90b41434583cb0990ae1a2a353019f142e046c4a8c0aa03c5⟩,
⟨1474,0x3647a6c080830415007202480dc05200a,3,0x216c1848c30⟩,
⟨990,0x3300f90608264122087,42,0x2d70a32167c170860f87261c185080a3e8c63228042c06760cef19f60f7845c960f2c26286885a10ae167a388068a8d101a9801d0006109521223e907d510c4262050b85ab8236254605501e2833e⟩,
⟨1454,0x6c883d010107f03e41e60f006d03301900c105d0280136099044021c09e049,14,0x8d50d0716782cf42e18a86179a42dca3e147b28cc51780061095⟩,
⟨1474,0x1b2208083e419e0cc064030415006803081680b20500278124018005,17,0x9f806ae0b0c16c0a9329ec53b00e2073c195c58a05430b3103b228fc03a1354⟩,
⟨1509,0x1bab07e01c80d005a028013c09a0490120030010005,8,0x13e60b0c0f1801f29d832b8b1401c4⟩,
⟨1509,0x1b2207f03f01e40f0070033016c0a803401800b40500278124018005,17,0x30b1028216c5e58c490bca0b600ab873c1172583c543161316ee2f4c5e78074⟩,
⟨1474,0xd9109fc2020fe07c83c81e00e006603201820b605401a00b405002480f8018005,19,0x24d84fe8af3039a2a180e9153829d8170c6570cb52c5017080ec85e519704d5055d93cf⟩,
⟨1509,0x1bd7d916b1c1f20f007003301820a804382000fe07d03481840b4049,8,0x2c1e2a1039e01cf2cc01db00061619⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1475,0xd9104041fc0f907903c019e0cc06082a013208703481840b4050027812407c00c,25,0x945185e29743b8035714821cf054985c30388583c54316130bca54e0a7b0cae196a58a00ec8bd70018425465c1354⟩,
⟨1454,0x1b220cc83f81f20f006d03301900c105d02d81600a004c822010e05a028012407c00c,32,0x185e1dc03b4073c2c1e584c5bb8bd3179e170c2e10d2c0b5c003084a95752b90555055d93cf276e43c49aa09862aa6276884890c42bcc554411b12a3⟩,
⟨1474,0x6b2353617e0a6033c19807f03e81c80e006902f01700a004f024011007c00c,8,0x181c28204a00a9814ba0d701ad0a84⟩,
⟨1474,0x1babd646a6c1fc0cf06602000fa07203801a40bc05c028013c09003e01c00a4018005,11,0x2b101558a0800d227b02e10157196a53d8a9c1628⟩,
⟨1454,0xd9106641fc0f907803681980c806082e816c0b0050026411008702d014007c00c,47,0x24e04690bf503c617085498ac22a7030bc6570cb52c501d785eb90b80e782f3c633147f2c2c477c45c8a842c2628685100a220b5c5850b0c800c212a32e055d93cf276e43c49aa09862aa6276884890c42bcc554411b12a3⟩,
⟨830,0xf90608264122087,56,0x15322b405430c1f17983990562952417ae13d06570cb52c503128b1005ae15763fb49db837d21e23ae87540ae726a832e06b5894d12e233bc4c30d912a965798ac187d42aa65550aa883de067c15a06a6109521223e907d510c4262050b84ed0b57046c4a8c0aa03c5⟩,
⟨990,0x6d3b643a6cce804a00e204902000dc03000a,4,0x6161cf042d84f4⟩,
⟨1454,0xd106082641220870340180092044,48,0x167a0b1868a82d82aa61cf04c303df19362ae86490ff71fe811ac6a610911f483ea8a1716112c285864a760c4807bc5340b140bdc11725890b079613179e276811b12a302a80f1403a000c0ad02dc45bb8bcd19040cf85e99095⟩,
⟨1454,0xc104c824410e068030014009a049,42,0x59e8d1505900b60aa9873c19de35f02d70c4807bc07102b40d4c00e800307d20faa21884c40a1703c513b408d8951962416e22ddc5e688b92c1e584c5e78c8202a85340a76162817b82f4c84a833e⟩,
⟨1454,0x60826412208703401800a004d,42,0x4008cb80eb62ae861d10790e7836e86e98d0f1f3614106828b9d144416b82b40d4c21223e907d510c4262050b811b12a302a80f14b079613179e58905b88b77179a3208a92162817b82f4c84a833e⟩,
⟨1474,0x324182099048821c0d2060,25,0x78a0e7836347028b9d21223e907d5142e046c4a8c0aa03c517a6583cb098bcf2c482dc45bb8bcd212a320819f0c25⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7400e401c0037006c00d401a1630006600c801880302c6c00bc017002d005800ac40e078b005400a40140027004c58b00128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c8d9200b0015c02b005500a8014c029005100a0013c027004d0098012c02500490cf201200238046008a011002180420082010001f803e007a21b801e003b) else (if page<3 then 0x16802cc05900b1016002bc05700ad015802ac05500a90150029c0530ae2014a13bc05200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c0214042008301040204040007f00fc01f403e007b00f401e403c1629 else (if page<4 then 0x1d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a6034806887860e9858b82df819301a0033c06700cd20a20330b1a80ca02e003204a907710196031c06300c52c64031006180c20182030005f80be017a02ec05d00b9017002dc05b00b5 else 0x25804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101020003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed))) else (if page<8 then (if page<6 then 0x2d405a4b22016802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815302a4054430b0150029e05380a6814c029605280a48148028e05180a28144028605080a08140027e04f809e813c027604e85b20139027004dc09b0135026804cc0990131026004bc097012d else (if page<7 then 0x35606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f02fc05f40be017b1dac05e80bc817802ee05d80ba817402e605c80b8816f02dc05b40b6016b else 0x3d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf113806f80de81bc037606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac)) else (if page<9 then 0x450089c1128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc2c9607ec6c58ecc03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb else (if page<10 then 0x4d209a0133826604ca0990215026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046a08d01198232046208c0117822d045808ac1150229 else 0x54c0a9415202a305440a84150029f053c0a743c7029c05360a6814c8298052e0a5814a8294052458cc1488290051e58bc147028d051858a8145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a)))) else (if page<16 then (if page<13 then (if page<12 then 0x5ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05e60aa415402a7 else 0x6440c84190031f063c0c74b1f831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c181828304297c0c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc1ef02f605ea0bd017902f105e00bbcb1a02ee05da0bb017582ea05d20ba017382e6) else (if page<14 then 0x6c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c941920323 else (if page<15 then 0x7460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b28364 else 0x7c00f7c1ee83dc07b60f681ec83d807ae0f5864703d507a80f4c1e903d107a00f3c1e703cd079832302d503cb07940f241e403c7078c30581e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed4a6a03b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a4))) else (if page<19 then (if page<17 then 0x840107c20f041d0838106c20d04190830105c20b0415082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee15901fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e1 else (if page<18 then 0x8ac115422a045308a41144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a0433086410c421280bc01a810c02740427085e332c3af842e085010b4216042b0852109820a050e197e2c64796822e0848108c2110421 else 0x92c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c0457)) else (if page<20 then 0x9ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497 else (if page<21 then 0xa34146428c05170a2c145428a05130a241444288050f0a1a143028585090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013b827684ec09d613a827484e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d7 else 0xab215602ab85560aaa15502a985520aa215402a7854e0a9a15302a5854a0a9215202a385460a8a15102a185422c5615042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad415a42b405670acc15942b185620ac215802af855e0aba15702ad855a else 0xbc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b8843082e085c00b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5a16b02d585a90b4e16982d285a40b4616882d085a00b3e16782ce859c) else (if page<25 then 0xc48188c31106210c40187c30f061d0c38186830c86180c2e185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa095d0be617c42f805ef0bdc17b42f605eb0bd417a42f405e70bc8178c2f105e1 else (if page<26 then 0xcc41984330065f0cbc197432e065b0cb4196432c06570cac195432a06530ca41944328064f0c9c193432616650c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c76363831d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c3130625 else 0xd4e1a9835286a30d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868d0d181a2c34506890d101a1c34306850d081a0c34106810d0019f833e867c0cf619e833c06770cec19d433a06730ce419c4338066f0cdc19b4336066b0cd419a433406670ccc19943320663))) else (if page<30 then (if page<28 then 0xdcc1b9437206e30dc41b8437006df0dbc1b7436e16580db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b182d406c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681ac835886b00d5e1ab835686ac0d561aa835486a8 else (if page<29 then 0xe521ca039387260e441c9439207230e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037886f00dde1bb837506e90dd01b9c3761228 else 0xed41da43b407670ecc1d943b207630ec41d843b0075e0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e961d283c807492c7c1d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a)) else (if page<31 then 0xf541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e6414987980f2e08983cb07950f281e4c3c907910f1e03243c6878c0f141e243c407870efe1e143c207830f041e043c0077e0efa1df03bd877a0ef21de03bb87760eea1dd0914963d0ee61dc83b8076f0edc1db43b6076b else (if page<32 then 0xfd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab else 0x192020ac41508291050209c41308251048208c41108211040207c40f081d1034206440c0817102c205440a081310242044408080f101c2034406080b101420244040807100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec58b43fa87f40fe61fc83f887f00fde1fb83f687ec)))) else (if page<38 then (if page<35 then (if page<34 then 0x10d621a8434886810ce2198432886410c62188430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b44ae082c else 0x115622a845488a8114e229845288a41146228845088a0113e227844e889b1134226444c0897112c225444a0893112459384488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f621e843c88782a2a21dc43b087510e821cc439087110e021bc436886c) else (if page<36 then 0x11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a08d311a4234446808cf119c2334466095e1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac else (if page<37 then 0x125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec else 0x12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895b12b425644ac095712ac25544aa09532c70254440d894f129c58e44a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c))) else (if page<41 then (if page<39 then 0x135a26b04d589aa135226a04d386b3134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e else (if page<40 then 0x13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e706a2139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae else 0x145228a05138a26144a28905118a221442288050f8a121422284050f0a0f141c283450e8a1c1418286c50d0a190ad6286050b8a16142a2850b200a13141628285048a082ca8281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed)) else (if page<42 then 0x14d429a45340a6714cc29945320a6314c429845300a5f14bc297052d8a5a14b2296052b8a5214ac294452a8a5414a629405278a4e149a29305250a491490291c5230a451488290c5210a41148028fc51f0a3d1478598051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a else (if page<43 then 0x15522aa05538aa615482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d151816b85458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e0b1b8a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b else 0x15d22ba05738ae615ca2b905718ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa5)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x16522ca05938b26164a2c905918b2216422c8058e8b1f163c2c7058d8b1a16302c5c58b0b1516282c4c5890b1116202c3c5870b0d2c762c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea else 0x16d42da45b40b6716cc2d945b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d006488b3f167c2cf459e0b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a) else (if page<47 then 0x17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b921b2859645c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bb8b7616ea2dcc5b90b7412a02dc02e10b6f16dc2db45b60b6b else (if page<48 then 0x17ce2f985f28be417c62f885f08be017be2f785ee8bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2de45e68bcc17962de05e50bc917902f1c5e30bc517882f0c5e10c8d17822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa else 0x1850309c6130c25184830786118c22183a30846100c1f1838306c60d0c191830305c60a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fb45f90bf117e02fbc5f70bec17d62fa85f48be8))) else (if page<52 then (if page<50 then 0x18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062c8c5b18b42dc462b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46187431146220c43187231086208c38188030fc61b8c3e186c30f461e0c3b186a30c86188c34185e30cc6170c2d185830ac6150c29 else (if page<51 then 0x199a33306650cc91990331c6630cc51988330c6610cc1198032f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0131c32bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c6e18da31b06358c6a else 0x1a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c16632cc233d8a938cf51d4633d033f965d19e433c4678164219de33b86768cec19d633a867496472c8c59146740ce719cc33946720ce319c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce)) else (if page<53 then 0x1a8034fc69f0d3d1a7834ec69d0c6f1a7234e069b8d361a6a323c69a0d331a6434c4b2a8d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a96492c7834506898d121a2234406878d0e1a1a36306860d0b1a1434246840d07 else (if page<54 then 0x1b0636086bf8d7e1afa35f06bd8d7a1af235e06bb8d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d41 else 0x1b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db327f436c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d93078a0cf83ea0d910a145930b2981541b1e36286c48d881b0e59446c30d84)))) else (if page<60 then (if page<57 then (if page<56 then 0x1c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea58e86fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc71b8c37146e20dc3 else 0x1c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0c701c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a58c470e0e1b1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438207038e061c0a38107018e02) else (if page<58 then 0x1d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e41 else (if page<59 then 0x1d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d5e3ab8b250ead1d583aac7550ea91d503a9c7530ea51d483a887508ea01d3e3a7874e8e9c1d363a6874c8c711d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e81 else 0x1e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db431c876c8ed81dae3b5476a0ed31da43b447680ecf1d9c3b347658eca1d923b207638ec61d8a3b107618ec2))) else (if page<63 then (if page<61 then 0x1e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f03 else (if page<62 then 0x1f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f44 else 0x1f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f84)) else (if page<64 then 0x2006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc4 else (if page<65 then 0x208641088209040207e40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041648200e40188029004 else 0x2108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c8291050209e4138826904c209641288249048208e41188229044))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x217e42f885e90bc217642e811b10b92170382485b90b6216a31d085a10b3216442c485810af215c42b48560c73215617c885510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c8431085 else 0x2204440488010ff21fc43f487e10fb21f443e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437063a90db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218a431086190c0) else (if page<69 then 0x228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c44148821103 else (if page<70 then 0x230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143 else 0x238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183))) else (if page<74 then (if page<72 then 0x23fc47f48fe11fb0eba47e88fc91f823ee47d88fa91f423e631e08f911f123e031dc8f78c7623dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3 else (if page<73 then 0x247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac9151227244c4894912122324444884910121f243c487490e121b2434486463d96562430485c90b12152428484c90912112420483c907120d2418482c9051209241031e89038c79240c481490212032404480490011ff else 0x24f049dc93b127510c249d0939927224e249c0376926f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b2cc4597c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d)) else (if page<75 then 0x25724ae095b92b6256a4ad095992b225624ac095792ae25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d1279 else (if page<76 then 0x25e64bc897892f025de4bb897692ec18b0320063f92eb18fc4ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a631f496912d125a04b3c96712cd25984b2c96512c918f84b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba else 0x26644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd464092f4)))) else (if page<83 then (if page<80 then (if page<78 then 0x26e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a1333 else (if page<79 then 0x275a32189d613ab27544ea49d413a7274c321464213a527484e8c9d113a127404e7c9cf139d27384e6c9cd139919064e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b988d5 else 0x27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae)) else (if page<81 then 0x285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a590ca02140328045004a0013ff27fc4ff49fe13fb27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee else (if page<82 then 0x28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca291451190e5140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e else 0x29465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a4686eb0de61bc86458c8217b83228644948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f63220a3d147928f051dca3b147528e851cca39147128e051bca37146d))) else (if page<86 then (if page<84 then 0x29ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a4 else (if page<85 then 0x2a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e6 else 0x2ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a949528)) else (if page<87 then 0x2b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab49568 else (if page<88 then 0x2bd257a0af395e62bca5790af195e22bc25780aef95de2bb85768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a8 else 0x58a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 63, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5695) : wantedMask i=outRhs i := by
  by_cases hh44 : i<2816
  · by_cases hh22 : i<1408
    · by_cases hh11 : i<704
      · by_cases hh5 : i<320
        · by_cases hh2 : i<128
          · by_cases hh1 : i<64
            · have h := outPg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · have h := outPg64 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
          · by_cases hh3 : i<192
            · have h := outPg128 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
            · by_cases hh4 : i<256
              · have h := outPg192 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := outPg256 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
        · by_cases hh8 : i<512
          · by_cases hh6 : i<384
            · have h := outPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · by_cases hh7 : i<448
              · have h := outPg384 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
              · have h := outPg448 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
          · by_cases hh9 : i<576
            · have h := outPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · by_cases hh10 : i<640
              · have h := outPg576 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := outPg640 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
      · by_cases hh16 : i<1024
        · by_cases hh13 : i<832
          · by_cases hh12 : i<768
            · have h := outPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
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
        · by_cases hh19 : i<1216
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
    · by_cases hh33 : i<2112
      · by_cases hh27 : i<1728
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
            · by_cases hh26 : i<1664
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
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
      · by_cases hh38 : i<2432
        · by_cases hh35 : i<2240
          · by_cases hh34 : i<2176
            · have h := outPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := outPg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
          · by_cases hh36 : i<2304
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
  · by_cases hh66 : i<4224
    · by_cases hh55 : i<3520
      · by_cases hh49 : i<3136
        · by_cases hh46 : i<2944
          · by_cases hh45 : i<2880
            · have h := outPg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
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
        · by_cases hh52 : i<3328
          · by_cases hh50 : i<3200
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
      · by_cases hh60 : i<3840
        · by_cases hh57 : i<3648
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
    · by_cases hh77 : i<4928
      · by_cases hh71 : i<4544
        · by_cases hh68 : i<4352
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
          · by_cases hh87 : i<5568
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5673, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932) j)) : ∀ i<5695, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
