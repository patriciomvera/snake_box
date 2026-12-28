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
    let pair : Nat × Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x2b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c008241804033782010603c00829130403019d5b2eab02bb552b4020080501c3041910040401f630e601c0160a0907070402bc30b502ec2c6e062a0c040f0a03019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b080304872f8503e5162009070708090304872f8503da08280908100702060b03048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c0303060902432eac02b301c02f100c05080203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf01a20d2505053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b0508040c022d5b0101b30230a102d90210505603070709070f020313010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c0309050137a401020402040300,574) else (0x1b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080106010102bd32a52060610607051d0f0a0333ce0637200a0e060333d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e07032c5b32ff01e007070a070431b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e050236ef03211304091c0702318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503378a042503041404081d0705032eab028b3001804f0908100804019d0c40030d03150702048631d95040130c0809070a0309130d02028d432eac02eb064238080f111f0b0304862f8602d3019012011b0908100a03019c31e128561107020f08210a0401c02018071103050700,568)) else (if page<3 then (0x1af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c060204862d31ac421b03422d0804019d30d35601a8011830070501b502d132b6360f1f0e0e0a090201fc030309040201c11628030332c202e901bd02260503028f2d33c60c0401a10604378a09200b040333b101b7071921050401c020020501c11f18030436977309030908010f07090301e118060303338d03d8380319010408080231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b0309030c060101c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070201bb061a24040333815001901c03110602110e050c140b0d070230a40482020601b433fb01b629120e150808022ed41b02bb557208111f0507050b00,513) else (if page<4 then (0x38c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050334e24f01190f083007022f8502b30180402027060203db31ff0c0401ac111f070236e605300f040336eb2b11031c050202a3301e02221d2848080333fa482a1d31083707032c0101b432a501806707052c09032f8502a3381006241d2910170a0434e807112004035a33de200188040434a601b730030401c027020431e1213807180818070304862f86038b0a600d091708035b019d329b7c040431f12a562611050301b5019d32df38030e060301b402d22f8602db28080a4e38090432c6680a4f37050402e9019d172eef038b0a460f31090433fa721d310830060402e8019e3291060476060a080401c03008030401c1300707040336f22d0b0418050201b532f4060c01910c0f1102160a022d02a5318601830434200704018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106190504019c2f8503a340180f111008036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f103101100e0c050800,640) else (0x2d35b0090718081117080201b532f40801883f05032c02d12f8602832001b7090718200a032d33fb01b7030533fb420273040533f9300186013018060330a302f043082810200f080301c00120030410570a4f270a0e07035b33f93801c004042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b37041806080204872f8503ea0c38050336f60c14240403028e34e80722180304070231d95d2a09120d200e080337820c2c0202140601319e5b200907300643080202a5328804082f2029070201b401b501b42eef03950e1027092711180c0231865b2011353b060331884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090201b434bd0265020c360301230a0236da182904061e0f050800,575)))) else (if page<8 then (if page<6 then (0x32fd28580827050433df01f8020534d43801a7030501c01f020501885b34ed0208070811080330fc019008292f050403860d0102190607110804048631d97b0c370208070302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33d901f0080724060220010232a96e0c0904020801020420020136da28020636fa081904060e1f0701019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060334a1082018050517300f2005050c0331850185241802021c0401170a0231e628100b04190603019d5b30e672020c2f180f0a0a0302eb33ec03300c0a071008025b028d432eac02b30180370b2d0903318a018040200f0503328a260e0c171107091b090133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c03050201bb061a0304601f06031722060301bb061f1d040336da3f02010301050e040102180c0133d160100309062f0702019d31d3018d09010618120e0e160b0101c0201c030315060101e0130c032d050232fd28580f2005032008781f040301b7180828040232c63740492805032e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e14050800,582) else (if page<7 then (0x31b86f0b0e1f31093208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a9303008187808025b30fc02a352022c103038090201f730cf018010313706022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060330cf02a3300818300f391f110a0231f32070082b050101805b150c030917070236e6240c14040236da301d032805015b33ae1b027c0f3a0902270a0101f72f8502d318093f06032f8502d308190f306f07025b01f72f8502b33e423738080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f07022c0101b432a5018067070505270a02019d2f8602d337070921202709032f8502d308193f050501b501e46e2f8502eb090f30301f0a0331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005025b02e72eef02a338352350080302d3083523420e1f07021f014028040401e32c01cb31a82c0c300f2a16300b0304872ee903f6102005032f8502b301804017050331d908287215050301b7010535ab7d102808180602029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f0502019d17712dfe02a301982930080301c11e020401ef010701bd2001b61a080712070332c4670a1f30270a070301b5019d32b926013007030e090201da071f0304030702021b050401d6030710080719070332c760020532c530300187110724050800,636) else (0x2e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090136da15020436e303090318050236e6090310040336e3130903084806015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060101e001b43192473907082830090233d230020435c103023b113720070232f408103848050334a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a01019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114009032eef02b33d4308382033080131b87a060859050201f92f8503b337040303db31d45b09082f2a070233ce06084f040333ce010631b87a0640170a32050800,552))) else (if page<9 then (0x31a930019030080721070231d802d10188011c0c3011080201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b07060202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301f008060141050132f32112061a10056328090101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c070201e102060205051c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c30501300805130f019406012d30fc02b3423e019306012f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d540450c0f5c060132f326020c67050332d47010370953060102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050236da1804090350050700,549) else (if page<10 then (0x1b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c06011b02bb186027084018080230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a033001a70907180821070401c0211707040301c01722060f0208070002a301c11e19072206013e01030e0103060220030101c0032c03041001e1070709071207013001021001021e0103060210030101c02018030401e10e0907050d06013801020801023e01030e02080301040101300103101002030133fe190305074101070800,516) else (0x4e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030533d50c06018028050534a83501aa030603018027030608018720110405180703020c080604060c062927113e0a07070a0301b93709030401e70a080605050201c0300f030401f0080703021c060133a76707310819060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060201e333c620217f050533ce1107090117061f021246110c04019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c0505019d319118680a373e070a090502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d0102eb33ac0a75070a07050401170b01328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070220722507231e060204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f10110201895b30fc02cd041a60031c090f290c0333d0180801a1040401f72eac02b301c02018060332f004aa0d070907060201c017240411050101b22c040e050e060201c0201807040301e0180304030e06012f854702ec40140c14070332f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106050c080900,621))))) else (if page<16 then (if page<13 then (if page<12 then (0x5f01031030020220200202380810030140020e0301380102100808030101c0201008070501400206030120100f0184040501328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070101f81731fa181012250950090130a403cb0f1018050261480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060202d231b850303707041e0f090201b5019d31e17e38030e070201a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c03008050301c031070721050101c31c110f040301c03807031e050132934030080c0502019d172eef01cf5401981003150d320b0333ae2901882718050331bc03f02e11040435ad7e12070920060f080301c001300e040336a10108634f290705090603019d31e10a1e582f0a0608090301a70e231107051c080800,491) else (0x32dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a090231f32071030334b2103838101f0a0726090103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080132c5421e60310707051a09013192740c1f10311016080101890133f927030c02101f19382f1111150f0133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020534a80709031d0199060536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012d01b5019c31a801b72809091f0e0a012f8602b27709404406024330df7a064f1101170c090201c12e0907040301e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f107010605050301f00807030213060202eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010103ad020408474006012d31f11302b4110f121806080a5e0c0340021e030101cb2fa1018801b63a0107019710090a00,539)) else (if page<14 then (0x1c020100c030501400103019d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d90842023a0c2513220a0136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603a5010603a00106039d300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c4105032d30db1f1c04019c210c08025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c03060301e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201fc03030608050130df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b0200,479) else (if page<15 then (0x8180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f0701018060100e01053c0701018060100e0109060202b770040a0103060702018060100f04040180700e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080101c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010908080130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202100c040301240c0f03120c030d0800,421) else (0x2f8502d90a18071917070330a302cb0e013018101208022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a030202ea20203004022eac03ad022b040202ea202011040303ad020c1f61050131ba1f030204211e080a27500b012eef02ea404604022eef03aa083e4b050101e01f03020438060131f008170a070722271f310a011b0f08693005012eef03aa085e2b050104872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c060102bc3193018f70040231e043121e2e11190701019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c0350a09040201c03f03020418060101b402e92eef02d21806244f2e1105140c0131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a2207105022ed702d207110a0e290711700a0231db40026f04022eef03aa1b030330a302f32f090c0e6e0702019d32e1300f03020b09080201c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a0500201602002021e02400301018001032001031001030208020201f00f0438040140010210010202200f0300,513)))) else (if page<19 then (if page<17 then (0x32a2374003022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e09380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f090233e9601f03112d060230a1028b01c03f070218070202e932ee3f03020401071713063f0a170e026e2f8502bb685820060302a5328604480f090810080233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e060303996e2eea1b02eb700f2a0707090f0c0132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b060230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b03034001032008020230e36e01986a040a1068500903019d5a2eac02bb019f21161a080302e902019c2f8503f51f0e09070902120e0a18060806012eac03b357200907060101bd12111f0905060101bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea20200191050132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182277100800,569) else (if page<18 then (0x1b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c0301049d31c2200121018d0602049d31e2020602ea019d31d8071901211d7009022f8502b36120105e0602048731d82001211d29470802049d31c12101211d3937080233fe10201804022f071226041d121f0826110b0202e9019d32ec2b030e060234e9010331b7018f0203400103100103019d3397020432910186020431d8724d0908050232e9018801211d1356070331922f431e111f38070302eb019c2f850395460f31070302e801b52eef02d21110013e1226200b0404861731c121011c0520361f11070c02049d31c90a0f0121097e06180a0136d830020636f018110e01091507012f8503ea02032eef02f07a4010110600,496) else (0x39c01060399010603950106039018040311050236e313090308093007013585064d690424060136ee042a030123060136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0101862d30d002a32f11100807212b0903151b0908110332ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f080201bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c07162b0602328f201030061d02051e090231a7697720100502402817050518060301c0200117010605070101be1d021c010207070201c020180703021407000180010103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f38110a00,530))) else (if page<20 then (0x4a82802014331d9066104024040020238082003010180041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c1003012f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a2010603970106038f180601113006014331c7018040380606070201804d022f0404018040380601051c07010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020501c1021d1e040336fc010701be1d030912050301bd12110f0f0109070101c0201e010504060134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a41804031130140700,400) else (if page<21 then (0x180601f060b3502070131b2018040271d011907002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c04022eef01042eac039023030230a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04012eef038a2010040230a3038a1019040330a3039a0811077906012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e03012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101f80703023c050132c6681810301f31070101e51a020301f80711030201ff03020c30050133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d230401019d2f86028b01a808103f09200901019d2f8603a307700502019d329118106705022eac03a3102740050233c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d011731fa28085f0806021730fa01800a1e191e2b0607110b0131c940190769050230a303a317086110060130fa01a20204183f0a0710080a0131e120018503023288047c040401329f035d200402329f03372020060602329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201080102024002011030170300,525) else (0x348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020234c2087803030851271f2805012ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a060231b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e111707012c018730d002b327190f081118080932101c0f0202e902a531b108282e11070210010231b801b70c1d0f050220722507230e060230a402db01c0030335bc03072a0710060132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f03032020020201b907201908050130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070203f02eef02db0f111f094e01180a0301c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c0050502e930a303a3283f110603019d3191018022021c3f09080903107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a180204190700,533)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x40010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f030608330702600103201e02023c01031c0402027c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd010503920105038f0105038b3c030918050101bd0a160a18051a070033ac01a702010180010134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e8010433cf0197020433a567070140050108023e030108043c03015b30fc02f1423e01053b190900,416) else (0x1e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101fe0105040810060134b1100f1e04000180010135af7c0606084f060134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f07011010020101cf102003150c06012020040301018061021c03063803080104ac0102338f6030072a0502038d02420418050235ab021c384709170306081001021d0e00328601022d31db018003012ef102d92018077d0601308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f0915060103980105038d3c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b02710502019d172ffa01c03f0908106022021c0c0003af0102202002021c0402021e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101fc0309191f211b0700,463)) else (if page<25 then (0x1807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070334a3060801af0505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130cd0199100f300a0e07020180403f140409060130a3028b0198283f090808080901019d31d318267f0a070702070a010a760a37091520090111060b01308501f601f1182711070504200a000180010135d81e384704031e0240030102043c0301200103020838030120010302100202080830030101ff050c0d202206013e0220030134e8437e0a080d23070201fe01090522111f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff021606260418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b20050408080201c01f200505071107011b01cd01ff0c271d060202100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d319101804048050401c03f06030810011f080032b2010232870102173285018003012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f050401691e0900,539) else (if page<26 then (0x180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b080101b543319742021c300708020180601f0a08062907010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f0502018931d8018a01c708092705230830091a060e02432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7601f06031a030912090135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050230ff02ce1c01a20403019d31910180404205030180403f0304048931c71a0622030e081f20030e0c02028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30050402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af0107359815019b030634a5047720040601c31c20030605030180403f05040810200800,620) else (0x28082f0302102802022f8602ca204712050340031518030726070203c4010325400201020e0202040c0202080830030131d702f21e7a04022f8503b302032eef02f04303032eef039023030332b206020332860104329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c03032eef03b302040204084f040232b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a24018111126070320202003010701090e02170181070202b126190908700602019d31d1180e2a072101471f0a010180021e0301018001034004020202021c03010180010340100202020e0202040c0202080810030102eb33ac0604360a3806080f0a0113381070040233840847090847190721090002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b0701018732bb6f110f084907035a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f0908030180601f03060830200800,466)))) else (if page<30 then (if page<28 then (0x801f7021f0827060308060203010c21200127050036e1050a180623060136e1010603a20106038f080601212006010180350b35040501110801373e02493e0504018040380601050c070132c401804027110a0601028f2d328b019f280811100f090108410e0109100132c601903030080703260800018001015001011801011401010e010108040321019b05022d34a107111020018f07023c01023808020204042503002d3298029c2020390c24080236da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c090101b402e92eef02d20810062426680a0201b70a260a040302bc019d31a9380a01ac030e080231c2027701051c1d11080301b70a300707050234c90f053408010605080101c0300807030224070001c03f0307040302ca430607018f05010180010101cf102003072670070132b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01270414180a660601400848030232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3082f40210600,489) else (if page<29 then (0x31ab01cf2911080a1e070231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013488010434aa0731192105023288380401050203190c015f0b0133c6225e030101f80105020703023c05015a33a026182f1029070101cb30a901c0032e303f070201f80721030201ff01050903021c20050132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0132cf30100183040233977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002010207051c2105012020020101fe0118092017060140400202780810030104b4010240010308040c03014001021001023008020202080201300e0202380802022d01b530cf5f01dd09011706240f580c03380103020836044405050280080a0f01070307190f082d04360602271100,451) else (0x35b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070135a301020c082b02130801319c435f030208100201020e020131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050201f81731fa28082f0828080230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f07090805012d34a30711101a070529024f080c022d02d12f8503b3420d120703060c0608170a27090809350a07070e01100206030101b42eef028b651b401f34080233d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69070130bc018801b1030531db019a47030431c401c3350a1e60280700,438))) else (if page<31 then (0x19d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c080002d3010332f5010402010320010231d8010502160a01ae04010180010131d7010502203f6f040101e333e60a0e0928016e080120172f680401203e120302200106160a0e31070a5e07012e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c030101b52eef02b317081e020375090202e901b42eef02d21e053e18080302eb30a202ca20430412071f0902019d172ed41b02bb01800a07021c380b012d35b8020301e334de020334860103358c010433d7018702030101b5019c2f8502db10064a272020290c00,443) else (if page<32 then (0x31f32071030235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711083f0b03018041023c04030e0901090e0f0a0702319001a20e103f050507300900018001010e02400301100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d77808701804171d012f0a003390010232d301024332d102024332cf0180030101f00f020401fe010918200501338a01044532c70878082e0600018001010c044003011001030408380301100103042002020818020231d504781a0514200701400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02132c0600,375) else (0x19d3291020431fb186e03023291183737040235b20816324e20060233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c0a01860601018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060235ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f04022f85028b01a818013e060231a9301010012f08071221250b0201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e090231fc01f00f09180102130a090101f72f9748585f03060f092a0550090d0235ad023c7f040430e201a404183f050434a50c6f2020030607020180403f03020408300800,568))))) else (if page<38 then (if page<35 then (if page<34 then (0x3cb040333040036d70107038c030919040436f8010503ad04020436fa021d030336fc100d0309050101804f20030501805f1009060105320800018001012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303902b030330a303a3020418181f03023291101018040233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c20030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070230a303a34d1a040234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070101b55b33e71f0505172102250413060a0e0133ac186e09310500,441) else (0x32f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080102bb0a3005070307100a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e0404019d309b01f80c0910060331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a080101ff11102004010a0b05020201070307060603060b06030c09012714161601338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b0171329b7b050401712fb2019501f5030c0c105c04360b00018001014201014001010a010101a508020140400202780802020404020103d6010303d30403330400,570)) else (if page<36 then (0x30a102b30180083820060131b8018008391f050132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37281a06380a00018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07500a01071a210707234f070132ac245b200819490701081030030130a502c9050379240124080133d72f0a0e390f0822080134a210306921050108200202101020030132f955065704020a1e019f1127050c0709071101460d0201fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040301fe0109080d06060333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d090201fe01110d0a19060201fe011117081107070135a4020b013605025c33c610111f513507020102070802102107020404020130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c3040878050133b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a071063360800,511) else (if page<37 then (0x35af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc030908111f060101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020231b2018d020826062007016a02140504013e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d060235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851060231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e67030202f03310570805010439020032c401800f10021f30380800,505) else (0x33bd01042e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df2907114809011f031d0a071111070802019d31d1180e200a0709180903019d2f8602cb0f0907070a2007180901470e011f071909082a060232ee0e01291f1112070240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b070105650214040131d8074a0f122718084009000180010102043c0301040c300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c0530050135aa083847040401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a3291041040050138010103ad2d3284241008500702404002023c040201018001034002023d0400,545)))) else (if page<41 then (if page<39 then (0x35af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c0101890187339a050a12140b420f17100c022f8502b30180400f08060134b21001800303018830cf02db183f390603104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b3102009050301c03f020601df20030204087007013302d8272304023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b6509010d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f0902041e1a18040301fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f111851400c00,532) else (if page<40 then (0x42002010f0c0411040131a701cf0809110a4632080220010208010204100201701008030110100202100c020218080202080103040404030101e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c03014008780301020e0202040c020231a9372907070970070101e301f631d9183867060140200202021e0202041c0202101060030131d7380505070709071101460b01028f33c90e6f040203060a0937284007015b34b60864023e060103105f04040202023c030135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c30030102e930a303a310121e27070103d931d95047040235d80677030331cd02830816401a200702021e0202041c02021010020232f330660520050134b2101769040201b630a102db180f30391f080101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a1a050133d40104318a0180083804023384500828122e170701318a0180082f040334cc03190c040201ff110b050714060103880c11030d13410700,453) else (0x20010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a040232f91b2103021b10116f040135c1010301b530bd02c74061050132f91b3203021b10225e0401338c08020334c6010401b501053393010432f41f020409160140040232ef07110e020837070234a9010533a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f06032f32fc090e22081007080a0a0201b5338c290807090f03073f0a0102db160140272a060140370228040101f80105020703021c050101b530bd02d631180a2718080101f807020412060103020c060132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b2408011001020820450300,420))) else (if page<42 then (0x1e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d2205010410020101f00c0303010c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020332f5010431d9080187030235b20104019d31d9503f04025b01b333c6030434aa50221d040233cf06027e0905022d35b0020333fe010333cf010432f501870203368237020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037030433ce191f192126070110090108020e030132c6681810300f06030804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206490400,426) else (if page<43 then (0x31cf01e01e0601380a070201e0100e0146050301f00e01054102390701020c090a0f0247384e090003b20102039a010202fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c0410030104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802101004030128080a1f0810030701018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c0702031107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c1010801f510020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02304c0700,492) else (0x2f3493020533e701800604025406000180010110021e03011004020202021c030110080202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c0301200103100103020878030120404003010e0220030110010302081803011e0210030102040c03012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b093503400801018633a320080711080722394e0b00,411))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x180731030302f62d104104011c01010810100301180741370a05011801021e020803010401011e0102060257030001e333cf01a20301349c01022d33f101800301028f33d27926040135c838020335e818361c56050001800101082002011e01011010020103db2eea02e508081150111e09022eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c010204040201018701b333ac090c04080601420a1c09030e0102550200349e01022d33f502022d33f3020233f30201800301038d070c150401070c0312040101e134e4110301039801040394010403910104038d01040388071110040134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040303a6010403a30104039e0104039b01040397010403930104180402621805030c020a0402540600,378) else (0x2d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe010504050a095e0800018001010408180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a05011c01021e020403011e01021c04020202025b03002d31a803f10301349d01022d349b02022d34990180030101b401b432ef060107120404041a031b03080a2d1101349501042f3493067a065a06000180010138185003010a07070907122e070130a403833037040260200803010180010320020603011c03ed02020180010320040202020204030101b533a567070159060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f101103141570800,444)) else (if page<47 then (0x1e01f060b040401ff0603083005035b31e746019a031c06090199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040202b0030418070208070401e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108016b4001bf060308102808300a011f03020c121e0109082e0a011f0302043807030e28090133ce19020433ce07121f3a050238182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f080302d131e017110f1f06045b33d617110f0a1507045b33d6100711200e070418070612190709050a0903011e0a073705045b01f731de0110212707045b31e701f00f09040407090f090d02080a0f0201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234b1130617210f0b070234c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0134c2010333e76d020234f0066713040132eb0e32030335a90f31510402319902be1811380a17070201ff03020c040233de096e021005010828080a1e090601045a20030335ca6e0c020460060001800101040418030103f1172ed902ea1f025e025f0900,607) else (if page<48 then (0x3970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030102bd019d31d33e181037070132ba20020102021c030102e9019d329118370502280102020e0202040c106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010230fc02d318030234af010333d41302025b34dd12018004013395010333d01f0179040101e01f020603011107030204087009011802e702316c05015b33ed0110040202e7021c10086906016b01ff0603080f61070108101709600501039159020134a30711070302040819570a013801032117184904015832f6110e02171948080101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338053b600800,466) else (0x408080301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b20848030235b20104019d31d93003032e01e033ac03040328203f040131d908483609050132fa2b57030231d602d30828071040070202d12f8502d3080f0840280809011004020202020469040002e9205968040001b733d4018c0301018001010c010133d901800903010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3010201e333e1018003012d32ab01ff101117500407660a000180010101e333de40440401081002010e01010801020c040803010c01020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050235b1010303a6010303a20103039f0103039b0c02640400,363)))) else (if page<52 then (if page<50 then (0x34ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b10940370401338101fc0608064f210a7209000180010132f620402804012e01b42eef02bb170719490a150a0135ad027b10040102020c03012eab02f012400f09710700358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a90802022d358b0203018934af0203018833d502018004015b34ba79030134af020a0274050131c21f0169040135c1010335b1010433ce1002035d31f102be094005025d34b8020434b7202003025c31d701f00e061c200739090135ba6020030101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f040231ff01d8081003050741011502700c000180010102040c030133d40240160402020e026f04000180010104020e6d0400,388) else (if page<51 then (0x10202350b0423070101c038060121050102cb26190908101a07013f050507110613070101c020180711050102d81a020502d811090f201806022ef002cb2619091806031c110803052d34da120707090f0702013a07071005032eef02d91a2f0907080b080101c020100f09050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072107020e012120071a0702018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b02da20401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f0704023721090135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30040235aa061a204605017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060001807702000180010104020675040035db010135ad730200,490) else (0x33ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008032f851a02e10f111f0603018d01c003130a07021608035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d050531d80701091b0508019d30c101c0030c070a07056a01e13f090406019d2f8602cb260a0f070208100a0401c00f120f0f05030b0f0a0710010e07032d6004018c030c091812060107140d040401dc010f0405019d30c10401d20a040c04080402ca4603071001030b080301c8070a160a150604309a02b31007201a0605272a1c45019808020617041c03170d0502ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e040405070c0c02020807090403170c062f8527075d01bf030e0b0506020201071004020105120515052f8527075d01bf030e0b0506020307100402081003020208160302ca21171904041805031807090604029f38070504180807040207200603070509080212200601060b060302b61e122108060602550401d205051404070438050b020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e0220060233c7070819011f32070135aa01020c0918202a08012eef039d022604012eef02da40080402338627040607072301860800,592))) else (if page<53 then (0x2d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0020731ff01d010100803060401e0100902040503550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201990711100f050402b00109019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f080719070333c7010203020601091008070d0c0d035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e0109071413070630a901b7020801a8280f02080721070202b80107190707212008020a350505070709011709022f8501b301c0172805030199070729111f060332f6080910080304121e09035b32af019f1f3a050402ac07180238050401b70a020501c0013703042f8501b301d7041d050401cf0108019f1802201805045b32af01b7072317060401c90117180a06011106070a0301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e1a0502110101870c00,517) else (if page<54 then (0x12200703040b1d100106050302d90804200c04060402d4042d030305030819010e0f1f060432fb11060a16110e070401830201be140c030e090502080b021001d010080a07063107090201a71a090633050301e0031b0102070603029f06011f120705041d03050a0c0102f5090808010e0905031f0a030a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f06032f8502d9220315080a060806200b050703050307080102da10030617210604019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a07410101870a00,473) else (0x1b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820060502ee03020309180f050408030d0c03190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f1904050a072003040a07090f090201c31a020501bd0a160a18050301af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202b707110711300603329001043828020301b201d8032504030702dc04240403201d020402cb0c19052205035b319602d00702201f07030a1e020301af121f17040302ac2237030402d9082003050708090729050609100f11081006045b34b01702200f060502e1200709070503100f3906080a01870700,497))))) else (if page<60 then (if page<57 then (if page<56 then (0x3e010601ff030e0b2a05063012020601d80a02063801073f0307030606070709040301c0330507040201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a040502030e10010e0f060402b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e0602081c0c20040332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c0300807180a01870900,482) else (0x2be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c070804300602029e1e0a0e121e06022f8502d90109073806031a02b1061207030213080402ca0e01240420060302c910111e040302ca030c0b1d0b15070333952011030302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050402c9070829040432a101df1903042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e02080705050910010a041106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd01061001c0020601a618022804051001db0d03050a0e111108050502fa010602ee010602e5070709071201870700,443)) else (if page<58 then (0x2d22f8502da10181808070201a80705020a020e28080302b00e010907090f070402b00e0119040602bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062d32f901df0305338701d00205019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f02080903070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e23060202b10e0a1e12110602080d100f2005035b32e001d03304020f07032d32f901df030501af3002050a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f0104170503019d2f872d5d01c048081001180a010c10030503042c1608012d31f00c08029d010f070b06010707090f090d14120101c020020501d7091e010513060101a31e0204040d11030402a718070e301201870700,505) else (if page<59 then (0x2d7021e2103050907010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d1004050401dc040c040b060301d6070d130a1506040401af2d040c050a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a001c03c3020101eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e8010302e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102b6010702af050901211728070101b70a040c040b060300083199010701b530bd02d602080720070231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e2201870800,509) else (0x1e010020502cb18070302040807080301e010090204033e070101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906042f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117050302c9102f030402b4102807090711070102c9102f030501a201b20e310e050502c42807030d050334ff0d1241040401c038020418070804290504029c3f030e1007030e0801380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f033506022fd81b2702a303050817201a0a03019101ac142803050f0702318e0d1a0a0e0a0e070201c3041910030c0602018d0401bc04120a04100b0902018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a090231d52707018d018f21090f070213160c030283111e0f0109050901880900,566)))) else (if page<63 then (if page<61 then (0x1c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040302c510200c030d0311080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c0700080840030108043c030138082003010804020202021c030120100202380810030140040c03010838020220010308180202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a0807033e01880800,403) else (if page<62 then (0x1e01f03020408060102c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030110043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c0301040408030120200202201e0202319601f0080718050230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e0100f040401b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020108180201201010018d0400,420) else (0x31ef0103433196400302103002022f850104432eac038a0303202002022010020202a40f05042c0f090310090102bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f080140010320020e030102c03c03090705024001032004020201c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d90818081007060202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060130873602c910100b0d100709021e0802b3112f11010204090202e80b1103030109070101c0201f09040201c03f0302040801900700,478))) else (if page<64 then (0x7052b29040302cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803016b46019a01021c090808035b30fc6b46019a031c09040416290c0132cd0103018731ca4003022020020230a1010401f72eac038a03033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020430a31a02f0030402dc070920040101f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c9270303080403210318060231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103019d31f62a0303100103019d3297020402f70908030233c9071818190706020206020202a43020030304041801910400,395) else (if page<65 then (0x2aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38090701029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b7031807112d060201b70c1d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b08020402af180d031d0615080201bb14200d0309060101c020020501cf111c030306060102d90f121e0501940600,425) else (0x2f85038a20030202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e0180711040202bf020407030e060201e01f020501f80703020c30060101d71018110729060133ac2802015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c010020133b5180803012001030204040301201e020238080202180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a01050901060901082908024201b607031e1a07111001960a00,462)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x2b7010602b2010602aa010602a7010602a33c02010918060102b2024105090212019a08001c03b1020101f80703021348060101895a33d7030333cf08020333d4031047040131d101f807050c050302b007070a0e050230f701f80f0b0c41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b010533e6010402ab11070140050101ff030e030d3f060120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b53393020402be010502af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f190710060101a007020f0711090f080301c0350a09040201c03f0302040f060102af281904060e0b070131ef40020208380801990400,398) else (0x1bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020101e1010204110709070231e801e103041e033d07015b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101b001c01d22040101fc03041e1f21060140010201fc0309182105020401020220020133ca020c090d03201d08010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301c0201c0201019b060003b1010102b31c02011130060102b2024101041d019a0700,448)) else (if page<69 then (0x18b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010202043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310019d0900,428) else (if page<70 then (0x2bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b81138030301c0012f01070705070101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c0301200838030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301040c1001a1040001e01f030204083007016b46019a01021c0908161a0a01018b01c31c2003060602018b01c03f060318060104111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c09081001a00800,415) else (0x7240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f0419080201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a07070302c42704030307070701010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c030050a09050101c0300f03020401a8070010010208010202400201380810030140010308040c030140010210010202080201300e0202380103080802020806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e0807060201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc0311103701a50600,421)))) else (if page<74 then (if page<72 then (0x10010308023e030110010308043c030102bf010501e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d040231d101f82603030f04029d071f050331d101f807110e022f070131d101f80721012e060135c101032d34b8020331e8010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b04110702437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e190701a90500,411) else (if page<73 then (0x6f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01013c010201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a033405021001ec03030109072d080202b30a17101010060134a60a031817090c0701019d3290020402e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010402be01084001a90500,390) else (0x1f00f020501f10e05030401ff03020418050201f00f020501f906050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a05030c090304060b0602070305050410060306080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d070101f00f0a1806050201f00f0c18041906012801c80f090304090f03160a01030c0903090c0c1408010503050410080f07020c091305030c0602040809100b0408110801030c0903090c140c080101a90e01090714060313029d020801c107070121050413029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e01ae0900,480))) else (if page<75 then (0x2130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c0301100838030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb3007090401020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306182001b00700,442) else (if page<76 then (0x2501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c050233b2010532ab010531cf01f80d1b0402319902b10608040332a601fd0c031905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d0601319702b026030502b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b11070134a3030309190b110401b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c10012001b70700,486) else (0x40c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f70103432eac039003010202400301040103022020030102f520080e04010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08002d2ff4039103015001fc02014105014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e02021010200301380802010401b9020001e3319702b00a020306022501f807030202013901b80900,464))))) else (if page<83 then (if page<80 then (if page<78 then (0x1001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e010080704012002060301100c020208080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc030908101b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060103d92f8602cb0304080c0d01160a0101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff030608102001c0070002043c030102f0010202080202040438030102103001bf0400,376) else (if page<79 then (0x1fc020101cb040001895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b01042d34b00203015a33d6030331e0010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac071803035b33e6020430fc02ea070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0051307040201e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e010504070101d709030d0b040301c60800,344) else (0x2ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b09012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e0101cb0400,376))) else (if page<81 then (0x1892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f806011110050102b7041b0401d60500080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af18040201d40500,340) else (if page<82 then (0x808020234aa010402b70701080401100206030110040401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e102023389010233cf12020234b10103018934af020302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c030102080202040418030103900102021002020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f8502f001db0300,334) else (0x1f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f9040035b00101358701012d358502012f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c03010208020204040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce080801e90500,315)))) else (if page<86 then (if page<84 then (0x1d1010101ca010101c6010101c1010101be02c7020001d0010101c402c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101ce02b7020001e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f902970200,284) else (if page<85 then (0x1910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101af010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c90200,284) else (0x18e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb0200019d0101019902f70200,282))) else (if page<87 then (0x5101014e03cf02006301016001015c01015701015401014f03cd02006501015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a0101018501017e01017603a7020001900101018c010101870101018301017b03a102000192039f0200,231) else (if page<88 then (0x2d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501012e01012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015503cf0200,218) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013103fb0200,272)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5695 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5695, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨2949,0x182099048821c0d2060,44,0x191c32147f983fe18bc1cf03a903110f0a28e05c28c3c0b1a12506a5807c00183e80861131d2880363c4f690b92554589cb15162f2c7431b85c68be5119a5894b148be829483620a75963e29462fb08480d8e⟩,
⟨2722,0x1980c104c824410e060,50,0x9e4930a15a4317851e831114702ecc4cb0d111a1455acb008ce019c633d057e8aa2153816346a5807c001842307d00fa621844c74a200d8f13da42e4955163a18dc2e345f288cd2c4a58a45f414a41b1053acb1f14a317d842406c70b85⟩,
⟨785,0x182099048821c0c0049,43,0x13c0ed87b4181a05d4191818905e405ac3a90d7a1fdc3178188858d00f80030861131d288027b449790b92554363cb1d0c6e171a2f9446696252c522fa0a520d8829d658f8a518bec212036385c28aa2⟩,
⟨785,0xc104c824410e060,20,0xa562ecc6da8a3806222a88b148be80b1a352c8480fa01f4c510085c92aa1b10363ca520d8e⟩,
⟨2722,0xd9168f849622c0cd03cc1b40d9064830417e0bc05d02a013202e,12,0x204c430c80691220fb21f843db908c2184589cb15162f⟩,
⟨2722,0x69b019a0c90608264122087,53,0xd5e080237a091a11150f8e1fd83e48aa21ad44d807d40995132c316c6851099145a55acacd956f19c014acab295642ac455807f28db50b1a12506a5909021183e807d316172c304308a2009ed294836385f8031114dc5880989131d1b1e42e49550d88⟩,
⟨2949,0x3641980c90608264122087,48,0x28f83d906e60e9a1ad643849b013e1132a26589e493731a145244a3893c02ad64264aeb95c32b6e56ccad58ce019c633d07f40c5b212e42545168d4b212042307d00fa621844c74a200d8f13da42e49550d881b1c2fc01888a6e⟩,
⟨2722,0x34d80c90608264122087,48,0x20861ea874d8dea28121d488410b591ce84610a290c5b21c0260c4cc0d8c1d844a606db96112bae3634ab5956d2ad214ac67f0972170a2a882c68d4b212042307d00fa621844c74a2009ed16da42e49550d881b1e36385f80311⟩,
⟨2722,0xc90608264122087,21,0xdd0216c524c67f1629213458945510d4b212042307d010c2263a510085c92aa1b10363ca520d8e⟩,
⟨1323,0xd80608264122087,63,0x410c5c10d7515cc3a746f50aa514b05024590908214704e48a958b5923082a70b148eb82c7c514862d90b61ad4084067d0cac15fa260c4cc0d8c1d864a60acd8d8d2ad655b4ab496112b8e14ac6888cfe0b1a00306a5909021183e807d310c2263a51004f68b6d21724aa86c40d8f1b1c2fc01888aa2⟩,
⟨2949,0x46019908083c01820bf05e0264122087,75,0x2b0c72e8ad90ea42b981ae922604642a940ee01071d824e2ca0d0dea07322a709c913c016424e4c7538eb815fa42086b50ce32ac64a60acd956b2ada55b0ab48d4b001e00308460fa01f4c430898e8aa216a456dcae395cd190046105ac8b6d145a316ca2010b9255436206c7852b2c4a58a485b152b2c7c32b065494a518ca2fc01889452267458446c71090⟩,
⟨3445,0x8c03301900c603f81e00d40678330182099048823810e080,53,0xf6328d82b486748c1315b240985960ae61d9c0798552938b283437a859093930018352c8460fa01f4c2d485ac8b6d18c231b864013952b9a2a88a95963e1952529463293c02b6e28f854e10b6212028b462d8bf006223638a2010b9255436206c7852b⟩,
⟨3445,0x11808903300fe07803301820bf04c824410e080,58,0x4a50f6709ce31146f7850411ac238c59c8ece21c22c48814940c165e35d49c90d6a19c65670aac95621a9642307d00fa621844c745510b520a56570cae395d716b2316c5b688cd2c4a58a485b10902aa058f84b08ca9294a31945f803111b1c4f00a2010b9255436206c795b7⟩,
⟨3700,0x11283641aa0bc05c02c8148099,3,0x4020a079029⟩,
⟨3445,0x46010107803301820bf05e0264122087,61,0xf632244359c568946c15a418186098ad90b4c2cb0573067e03cc2a949c5941a16424e4c73a129a1aea28f854e13c0001842302ca931d16a456dc85b118416b22db4516944021724aa86c40d8f18c231b86400c5b272a5734848052b154454acb1f0cac19524ce8a528c6517e00c446c70b85⟩,
⟨2301,0x7603300fd078035019a0c105f8264122087,52,0x11fa3e8c60792131658241089101e60c0c17c82f285e1204c3b380ed0dea16424e4c0060d4b21183e80b0c131d16a42d645b68a2d288042e49550d881b1e5894b1490b618c231b86400c5b272a42402958aa229d65418b1f14a518ca2fc01888d8e⟩,
⟨2763,0x23008083c01820bf05e0264122087,57,0xacb2ac0281c75c04e7188a37bc6b6050411ac238c59c8ece21c22c48814940c165e23f46ba8b8528a432a499d0cac1a9642307d00fa621842d48ae695d72c222d645b68a2d18b6510085c92aa1b1e14ac46696252c5242d88480d882aa058f8a528c6517e00c446c70961⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2301,0x11803c01820bf05e0264122087,64,0x188227c46b393570be42a7086190f50bc223f4813103419423b380ed01e71bd42c84a0195642ade39d0ad215a0253425ec89e8998159600306a5908c1f403e98b0c10c2263a27b45a915d22c0e4e54ae68aa2216c42408c20b5916da28b462d944021724aa86c40d8f0a565440b1f14a518ca2fc01888d8e⟩,
⟨2301,0x8c01e00c105e0264122087,38,0x7ac0d6721864098767141a1bd44e4c73a12982ade55ecad115a0132a363447e8d4b212042307d00fa621844c74a200d8f13da42e49550d88154414acae6918418b62fc01888d8e⟩,
⟨2763,0xc105e8264122087,10,0x6c6156b2ad234286a58fa01b1e42e49550d88⟩,
⟨2427,0xce8099849619907883041780b80500244110087,4,0x19f425ec98e89ed⟩,
⟨2949,0x11288743e01ce0e503e81e20da06c835c1a00bf05d02d81600a804c8238110087,19,0x4f847b413c9278048d093e91a223464658906119d04684e2c6f5000f001842e49551586⟩,
⟨2949,0x4601010608264122087,63,0x3d909f093c0194a49447d68ca11952445486194a31bd037bc8c20ece1ce840a48709393170a35a84ca95a42aec4a60acd956f1fe63488ab215622ac255809850cf926be4d807d310c2263a51004f695b72b86575caf89601272a57348480d8e0a562a884bd88fd159642e49550d881b1e3e808460d4b⟩,
⟨3322,0x8c01aa0c105f8264122087,51,0x494090610ef1d6c4ca06b6116e1d9c39d0a06940f20525804b03897b07fc1250b13962a2c5e52909ca95cd212036382958aa2253426604f695a02b425590ad20ff319c044f45c2908c1a963e98861131d1f4051006c790b911fa2b2c9550d88⟩,
⟨3322,0x4600c105f8264122087,46,0x99410ef1d60449c6b390f52186409881a0ece1bd44e4c67d10901b1c2a8829595cd2ba45804b03897b2ade5680aac15a12ac856907f70ff319c044f45c2908c1a963e98861131d1f4051006c790b911fa2b2c9550d88⟩,
⟨3322,0x4600d70608264122087,28,0x1eb0359c86190261d9c50686f510c2263a5100295897b11fa363c6a5957b2ade568089e8b85159642e49550d881f4042307d30cfa⟩,
⟨2301,0x2300608264122087,54,0x4bb920c21de3ad89940ded1ad845b87670e74281a503c814939319f43fccab20ce02b485684ad0129a227a26601ff0b8512f623f49ca96072c02573424a0d4b212042307d00fa621844c74a200d8f13da42e49550d882c4e58a8b1794a41b1c2a882958acb⟩,
⟨2427,0x1b21133092c2020f80688304122070,5,0xc8e190a3fcc62d94a3⟩,
⟨2666,0x1f60f10608264122087,49,0x2f200b254183a90a6a1926382464715fe26be4fe86428cf900f80030a540b52145a51002958a9c1d7035a899d09952b4a2b2cacf931d2aca5894b14962c12f626084f6908c19e823f47d30fa01a96363c5f803111b1c42e49550d88⟩,
⟨861,0x1babd7969b334423108083ec1c00bc05c02d81640b0052028013209104702200fe07b03901840b0050026812408803e,33,0x6f60e2c2e0444409041f44168825d87521d5e1784590835d204c40a4269900b293c3284646059521724aa8ac7955b19580e647539565119a53c0a95963e⟩,
⟨861,0xfb0608264122087,60,0x154a2c845730e7415b257f85690c8819120d74a958ca92c7c084053510902c302d4894e8afd19582584640118416b22db4b12962903b22a70b160eb81ad44ce84ca95a51596567c98e9565145a25ec4c109ed211833d047e8fa61f40352c5f803111b1c510085c92aa1b10363c295800c⟩,
⟨861,0x608264122087,56,0x281e402c5909026154a178457305a22a562b64654963e15a408409e48ff306ba2a705ac91842c5825ec75c0d6a267432b057e8995253a260867a15a52b3e559447e8acb16a414ac5f803111b1c2db44f6931d0b2a42e49550d882c30363c7d30fa0211842400060d4b⟩,
⟨2301,0xd3705001b60c005402000c2037,10,0x2da063a107e26b8a20092d0b2a43089a4961c⟩,
⟨2666,0x358e0f007003681b2099,2,0x85590b6⟩,
⟨2763,0x34d814006002a0100061,8,0xcc81dd4353092f0ea426c8b0f9349⟩,
⟨2949,0x6c8b58e16007002000fe06102c014009a020,4,0x154e2ce433f0680⟩,
⟨3322,0x3f81ec0ce03f41f40f407803701aa0cc062828013a091,6,0x910937e1e664c9c78e9103⟩,
⟨3338,0x6c8b53616007c83801700b0054828012208804382000fe070030816009a020,12,0x1d742bf468e0d6b170a3148a498acf2c5258bc56c8677⟩,
⟨3445,0xd3603000c2021,4,0xd4c26c8b0f9349⟩,
⟨3464,0x1a6e07c83c81800b805802a4140099044021c0c2021,15,0x16d04d70e121dc634747050c520b2a43089a48bf02c3858a4b128d75⟩,
⟨3468,0xd63e5201f20f007003681740b00548280132070,5,0x107118a429a8a498c60⟩,
⟨3469,0xd3767442800c005402000fe020,9,0x7ed0cae1ecc41f89180c5819bc3a809ae⟩,
⟨3777,0x49623007f03e81f20f407903601920b805b0244110087,11,0x4a9474d8e9c25dc3bfc7f493ba2b6657d4afd92aa⟩,
⟨3944,0x6d3b645a6d09403c01900c005401840b200a,16,0x65620fc3a809ae0b742db45a38a360b2a43089a496272c5458bcb149625⟩,
⟨3291,0x19d0125889043a1c008083f81e00e507003681b00d606a833817c0b805b82c814009b04c8244110087,2,0x98e8cdb⟩,
⟨3290,0xce804041fc0f007283801b00d606a833817c0b805b8264122087,45,0x119c046a46947a10f2c1f483c6066d110c2540430c66d8da119b8003c00610c21bd24c74ab5957b2ade55a4abb156a2b2455b0ad2156d1dbe352c9a313452c224f7caeb8f9e08141250a20134906ba504c814946c⟩,
⟨3291,0x27e12588c044210107f03e41e80da06c03541980bf05d02e016e0b30500264110087,14,0x809130f26d64f2468012d4119c4a7c47b10c22b565804a099029⟩,
⟨3290,0x67402020fe07803941c00d806b035419c0b805b8264122087,30,0x803923222ec483089090c32008336c66d10a121844c74a20156a2ada55bcab48edf2692352ca4e9346268a0d74b088f9e081412509f09029⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3290,0x33a010107f03c01c00d806b035419c0b805b8264122087,34,0x80b136a22183e6c8618d7f271c398068012d428b64b2866d10292826430898e94402b5655bcab495762ad43b7c9a48d4b293a4d189a2835d2c223e782050494⟩,
⟨3290,0x19d008083f81e00e006c035819c0b805b8264122087,37,0xf6e04763e908d3938314dc4c4851316252c52340085a949028f251c4a020cda001e0030861131d288056b4af1158d2ad83b7c9a48d4b293a4d189a2835d2c223e782050494⟩,
⟨3292,0x67403501900c603f41f20f307803801b00b704c824411c087,26,0x90f0ead1d7036f86fc8fa4234e29b851316291a0042d4a48147928e2352c861131d28804d241ae95e21f3c102824a149d⟩,
⟨4249,0x114839c19e0b704b0238110087,5,0x2351cc03a78007800c⟩,
⟨2787,0x67402020fe07e83e41ca0d806a833c1700b70538264122087,40,0x15c635f06d08ad221864f24886130f20244df44670d0011e446808cf9082246445d89060e5e21844c74a20156d2ad658047cf157b2ade55a4a4e9029214255a876f840a09284d241ae8d4b⟩,
⟨4281,0x67402020fe07e83e41d20e506c035419e0b805b8264122087,40,0x24644830803912119b63924569138915bc35f0861910c20244df48c090c2263a51007cf156b2af655bcab4949d20524284ab5023515c635ac6f4956c1dbe102824a134906ba003c0060d4b⟩,
⟨4321,0x114889043a10107e83d01d00e506e83681aa0cf066031c1740b70500264122087,16,0x224237789c491761af84588861937b2218511c861134906ba37a4abd956f⟩,
⟨3452,0x33a010107f03f41f20f706c035419e0cc06382e016e0a404e0264122087,28,0x26644f24803934319b63924569138915bc35f086190c2263a51007cf156a2ad655ecab795691dbe102824a134906ba352ca4e9029⟩,
⟨3895,0x4580d1067831c17c0af053024411c08d,3,0x3d8479b938a⟩,
⟨2787,0xce804041fc0f007003601ac0b805b8264122087,66,0x9250acc19c63cdc9070ae51e66336c984111d19f43c6080211030b9435f08bf90162036438497710b9046a2b8c9e010a128b64264814940419b835ac66d000f001816548610de9263a5100ab4956d2ad656dcae195d72bcc57ecb0395582aec55a8ab1958d2ad83b7c9a48d4b293a4d189a2835d2c223e782050494⟩,
⟨3290,0xa0030010007f02080dc06001d,4,0x1000236046785eb⟩,
⟨801,0x1a6d13388742500f007083601ae09f04c821c060029,13,0x79606423a7c72010430f5444b803e08ce1bd24aa80b5800c⟩,
⟨3291,0x6f5f4db9d00cc84041e00e106b03001620a804c80dc052005,30,0xef86e70f2830106508b0f18f21b64a2c108518c05290b1b0a3616ae58a8599941928802db4b0a0b44269205ac19314eb00f858a4b128876⟩,
⟨981,0x1ac7ce807801e00e106c035c1920b10540264122087,15,0x52905cc0fe707aa16346a590c22c30102824a0bf926920d74a061423⟩,
⟨801,0x1bd7d36e7404ce10107803841620a804c824410e029,37,0xca120dc5290b1b00792c5e58a851b03d521860c8466d87742bba33f898e90c22ade55a476f8a2b064c53ac03e000c2c52589443b08ce28804224955040a09284d241ae8d4b⟩,
⟨3291,0xdd505041e004902080c0052005,5,0x19018be539c0bf14f4⟩,
⟨3292,0x1baa09403c009204101c00c0052005,9,0xc5a057206400be963b2c7a05ac179007c⟩,
⟨1742,0xd3609281f20f0070036419a0c8058828013e09804b024410e021,46,0x75a12431aa44cd481e8e90283850686459109220e417864a8f1b1f5a558cacb90bc2aec55f8abe957c2c1a5804af595cd1aec432094f06ce1fb04a587e80fd226061aa089292aa28a8440882e0f340d6226ccb0c161f⟩,
⟨3211,0x67403820f206c833417c0bc05b828013e09d04b024410e01e,10,0xa0d14011f5a368430115762af65684ad115a0⟩,
⟨1742,0x1bd6d6303e41e40f0070026010e07102480dc060029,68,0x11b82e0c57f8b1203e22cb86500ca826c24d8889d0c8b0d9c2a7025601b2220413ec89285040d301a9c35892aa0aec0704085804c034a0a381881454136615e83b1014102d629b8179007c260641702b2810329cc552ca7295042a72539c5f18b8d2c6c58d05f6019d298e53a409a053a2c3029843d3963e2c3e5894b14800c⟩,
⟨1742,0xdeb6b181f20f207803801300870388124060029,22,0xfd819916da510475188ce0d9c2fa80ce94c729d204d029d16182c3e5894b14800c2c6c29843d3963e⟩,
⟨1890,0xd63e9b049611804c021c0c2029,18,0x7318584161e04840d382060ac800303d3905c2c281b28a200b6d0aca14e8b0c161f⟩,
⟨2657,0xdd56b1f4d812807800a4032005,6,0x438013618ba1e9cb16162d⟩,
⟨2815,0x6eab58fa6c12583d81e20c105b82a00b0031,16,0x26624c0443109821f78101823b09ed255a585cb0c161f2c6c4d78a51962c⟩,
⟨1890,0xd63e9b01c0098043818406c029,55,0x2c9c2eb0388002c13000dd89ff182e1f2450e0784042e0af415f0aff18d629842c087a61626416ca518c7d2c6c21fcb1f14c8298c5310a6194c90ec40a2408182f00aca14e84f6892f16da51003651618119a4170b0f800f00f81e9c0b5800c2c58165475188ce⟩,
⟨535,0x8c81d00c2055022010006c030014806c032005,16,0x164e17581c407c9097a005024e82172988003c0b5856505e001f00818581⟩,
⟨2657,0xd648304150087,3,0x5290732162f⟩,
⟨2815,0x1ac8d4d85801fe0f807403981c00c906082c014009104382000e40700308164040019,13,0x1267153457c033b13601b72518c2c20c4a2c522b3c6db0b52⟩,
⟨1783,0xdd5e7441820b705802a014009104381c00d206102c8120082019,53,0xcf522844bbc967136215fe1bdc654894c1856287064184b9096812e027d85031074211c42288540e0809e808f855a05e0040c956807c02d600306a687750ea0589c74b88ce1d4627b4a6494f02a565540b1f0acf1b6c2d4861e0a362c545894b0f8a61⟩,
⟨2815,0x1640a804800f006002e006,5,0x151a297a14801118501⟩,
⟨2173,0x1babd6467441c00ce06082a014009d04c024411c08803801a40c2059024010406e0310100078030005,46,0x8848ea419423f94088887a10fa0de8581808e09a65470a8d84b913fe305c2900a1c166e309863a04dc15fe1b7c442883a108e211442a07042c4a003c51b161f2c3258700b587750ea0589cb1514d629e05440b1f1102⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2947,0x3757ac806703241780b00500274130094048821c0c205b022010407c03b019007c03000c,21,0xd5622123f94650811106f4185043d000c2c325870b13962a29ac5440b1f16252c3e586029d060a⟩,
⟨3322,0xd6388141820a804381680ac054,5,0xc791cc652905810b09⟩,
⟨2845,0xdd583041600a8050024410e069030816409004101e00ec030017,45,0xb83020c023826984b022042c742850614029c33e8a8d151b0a402bfc280800f2c325870a6b16292c4a36d851b161f18782d4846886df110a3a5c46788ce1d4627b40b587502c3014e81ae96272c542984006163e⟩,
⟨2947,0x11e03081780b604101f00ec03e016,3,0x169c26a860a⟩,
⟨3452,0x3591a9b0cf85801c00c105f02f01700b0050024411c088030816c09e020,9,0x67619582a6889d0eb82b48558cabf957e⟩,
⟨3895,0x1babd63892833c0d8060828013e09d048821c0b603b,27,0x443496d16071b304d8c8978ca1195224884918c960b2617386d08f50255a58f84428e9711a223385b58d67224a37ac9550ea3⟩,
⟨940,0x6eaf5919a30a3043819c0c1058028013a091044021c0c205e02d81640ac04802080ec052016,40,0x45e136c1d606950d6e35f079b91251ace08683020b83001e5870b13962a09284ab495514da2a2c54ac5a9016b001858a43f60879110a3a5c46888ce1d4627b4b1f0acf2c4a587cb0c1102⟩,
⟨940,0xdd583381920c105802a014009d048821c0c205902b0104076018,64,0x2b46558c89e0cef15fa4d8c1bd0682195201c403208541246328402806d70c3418503050b1d15fe13dc1d61102001e4ab495514eb2a2054ac4960d4d29fc52cca8e887b2a3821e867d151a0a4029b836f88cf02d61d40b13962a14c2003048c16292c4a587cb0c053a06ba23444670ea32c7c221474b89ed⟩,
⟨1556,0xdebe690138098030816c08203e01d80c8030005,4,0x9461a8c2850108⟩,
⟨940,0x37560c906082c01500a0048821c0c205902b0104076018,50,0x1cf85a70c14181079b957b2ac008706db8ae50758185043d8cfa29665470a8d151d0a4029b800796192c381250b0914da16a458a4b12961f0fd8234436f88851d2e233c4670ea313da05ac3a816180a740d74b13962a14c20030b1f0918⟩,
⟨1312,0xdebeeaf5399d107003201820b705802a014006102f01700b204101f00e0040005,18,0x8a212b7187832a40c0064402f8274442a0682148428d83a8161f2c4e53aca958b52⟩,
⟨1312,0xdebeeac1900c105802a014009d048821c0c205b02c8104076020,53,0xc4a26c04b382e882c5184a2160ad20a1c2b0055fc42a04b91e6e4494186811f05e0064c0b5818600f41d4851b0146020614e8b0c05202c52075403e000c2c5429845b094c929d60d742fc9102119e4ab4955087c10f423444670ea3110a3a5c4f68b52⟩,
⟨1447,0x1bd7dd5edf04940fc07c03c01cc0d605f02a0140096048821c10006102d80ec062020,49,0x158022c830f07a8092126e2061803d07522c3e28e0b128c410b9c58a4a34940723082dc42c98c831894318462f092210fc1978650807c001826cc955035d16c22daca6d14eb14841a0843e152b10f4197c44288d1119c3a8c74b9349⟩,
⟨1447,0x1bd712504041fe0f70540280122087030816c076020,25,0x162510e058a41080b350b4e195400612b719584d809b192cc258823b846712aa1d462ce06370b6129204d889a494f8⟩,
⟨2169,0xdebeea84ce10107c03c01820a80308158082005,7,0x1d48b1281932c52084059a89d4⟩,
⟨1447,0x1bd7d3609282020ff054021c0c205b,44,0x2aca3ae842c0afd0b4e19b441d88471a9a047c6b381d50a741b2803d035d1f2458a462d8c4a032658603a9161f00f83a5c46712b7255432b04f2129613d62d84650887916704d889b00ea3136600309b19349⟩,
⟨1621,0xdeb89282020ff07001f40e206102d80ec06e020,4,0xcbc195446894f8⟩,
⟨1621,0x1bd7ce8099c49410107f838015009803881840b6005,29,0x36b0e3201b403207e9050c191041a8655020614e836501932c30233c4670cac2c4e58a8b1794a4194221e459c136226c026cc9b19349⟩,
⟨1447,0xdeb89282020ff054021c0c205b,33,0x6d90ed205ac3a80655181a2d7cb1d10b6189431c4b1616292c4a169c43c94eb001826cc74b88ce1d4632b09b013632c4e58a8b1794a426c44d245b08b38⟩,
⟨1447,0x9282020ff054021c0c205b,34,0xa7a063e29ce04780c308700ea41b28b12853a17e058a4b0c094204202cd44ea0c38194058f82d38b3800184aa846788ce1d4626cc656136026c652a09b11349⟩,
⟨1390,0xdd509282020f8078021c0c205a,39,0x3d682b7158a161439706b385040e7c04a410301c0092a04882bc0586020614e836516182c3e3534b1281d52c522fc07c91184292e58b010814a300184d2495508cf119c3a8c4d99296⟩,
⟨730,0x37afb2004c01f40c205a02b0104032005,7,0x130c0388b0a0b0c0b68a648103⟩,
⟨1621,0x1babd90e74049410107f8324152098048821c0c2058,37,0x11d023cc3684a338c6e28a04b30a4808620c8813fc25c01c0092a0c5403e08cf119c4adc9550ea313c827aca521362299258f84a10ca126c64d244d986ca020614e8b0c000c⟩,
⟨1645,0x6eaf643ac612503f01f00f206482f81600a9050027c12208704001840a0020,24,0x23a030448f68da12c742e086370682137a26fc5550a9c1d70359c4d98e9726923284a95963e1ddc4aa87518d4d⟩,
⟨1645,0x1babd9089281f80f805f02c014009104382000e206102d0164040019,35,0x2a705550eb80d0415b031006160c0c19b456a0ad11b6e3bb86a687522c3e0754b1296290b18161074b9349119c4aa8a520ca129b454ac5f80120001858f84d98ea3⟩,
⟨730,0x334424a08083fc10e07103081680ac020,38,0x32a87522c3e0754b1296291612130c03880400cda048016d01030a74072800608cf119c4adc9550ea31958279094b14a4299253e0b1f0942194215b89b1136026c64d244d98bf0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨202,0x24a08083fc10e07103081680ac020,63,0x3b1c203050a0a7212707770d530aaa16ec38d085f106e1da43f286440f7a2a683ec0a36137627040f40b2e164e041c58496292934589406514a12c3e586016d000c1d2e4aa846788ce1d4632b04f212962c485864b0e16272c5458bca5214d62a565528b1f0942194215b89b1136026c64d244d98bf0⟩,
⟨202,0x12504041fe08703881840b4056,35,0x22140b50b0902f005acb1487502c4a1a78b0f853a0d2a1b282ad00ca00183a5c46788ce1d465870b13962a2c5e5290b1f0942194215b89b1136026c64d244d98bf0⟩,
⟨730,0x24a07c82f015209f048821c0c2021,12,0x292034487280d4c0d783f1836a0d67224a4d249550ea3⟩,
⟨1621,0x3f010007c83cc1920b8,3,0x4b60a48148f⟩,
⟨1645,0x9284600f907a83c81ac0c904f8244110087,15,0x8d4abf0e9c1cc03694a30141628e4003c00613491ace37ac9550ea3⟩,
⟨2169,0x9282fc10007c832410e07103301840ae021,52,0x1d342b3c11a094d2afa32a46d28c1f275423d096592ce19084bbc97f066d277419546cc06cd001e003074b88ce255a2d1436a06a30d324d246b386a01bd61810305053a25543a8cb1496252c3e1b285f803d4087615684d996192c38589cb150b46⟩,
⟨2495,0x1a6ece8892833e0fe07e03d01e40f007403981b00c905f02f01640b0053028013e09d04b024411c087,33,0x1002287250dc81690be2190459090912231ec03ccc9b313e01d4e3ae86d995e92ac608d0ad8145c2bfa5790abb15802afe55f8abe957c1a9a003c0060db6⟩,
⟨2845,0xd916b1f4dd9d112504041fc0fc07b83d01e40f007403981c00d806b03241820b805b828013e09d04b024411c087,26,0x756917f1d6c5174aad9565200e5750aea95d720584f7ca028f501b4236944df88f711e836d846712961d4644088928d4d⟩,
⟨2947,0x92c13e09d,3,0x17288610595⟩,
⟨3346,0x1b230790360182087,3,0x477073194a4⟩,
⟨2495,0xce884041fc0fc07b83d01e40f007403981b00c906082dc13e09d04b024411c087,22,0xa0f8da1163a26fc95691021f5c449494b0e9711e823dc4670ea31706589cb15162f1a2458a4b12961f⟩,
⟨2495,0x67442020fe07b83d01e40f007403981b00c906082dc13e09d04b024411c087,27,0x253446c1550195258f862d94a3228826fc89289b319082338751962c17d03a5cb148acf2c5e34486db0fae252c2e0cb12961f⟩,
⟨2845,0xf207883a01b00c906082dc1600a004f824411c087,6,0xab28d3b19d63af07f40d4d⟩,
⟨3452,0x67404620fe07a03c81d00d8064830416e0b2058029813e09d04b024411c087,30,0xa00917f22da5750aea900b27be3ce479e8f331d363d406d086020c0008dc8c495802aca4ab48810627224a353474b8b83001e00306db0fae⟩,
⟨3507,0x23008083f81ee0f407903b81cc0da06c035819c0c906082dc13e09d048823811a087,31,0x484085e0f3d1ec050dc80b157f2afc55f09b0937120583684a0b940427be44087d71125252c3a5c47a08f7119c3a8c5c195d72bea5804a300f33⟩,
⟨3766,0x1ee0d706082f814c09f04b0244110087,3,0x33609c6941f⟩,
⟨3507,0x46010107f03dc1e80f207303681b00d6064830416e09f04e824411c087,21,0x157b2ac0368475393df1b6644946a68e972bae4f806db13b028c03eb894b0b832bd64d78a0b95f5⟩,
⟨3507,0x23008083f81ee0f407903981b00c906082dc13e09d04b024411c087,48,0x200450e481690be22c848409118f330c004d987b01563046855d87f2957f2afc55f4abe0ceb219236946d993e0137e36d89b0935e2760505ca3015f52bd657988810fae0c4e4a58007800c11ee3ad847a08ce1d462e0c6a69125⟩,
⟨2495,0x8083f81ee0f407903981b00c906082dc13e09d04b024411c087,18,0x6be09bf270c3ae875e02372aca36cc7d712961a9a003c00608f411ee23387518b83⟩,
⟨2495,0x4041fc0f707a03c81cc0c906082dc13e09d04b024411c087,19,0x4e1475d02372aca57d4a0b9435137e3eb894b000f00183ad847a08ce1d462e0c6a69125⟩,
⟨3452,0x10107f83dc17c0bc05b828013e09d0488238110087,18,0x799920d1d4e43e87b015632afe55f8abe0da128a05280a44929611e823387518b83⟩,
⟨2495,0x10107b83d01e40c906082dc13e09d04b024411c087,28,0x27be3694aeb157e1af05720ad70cd8046a51d866a12cb1d3826fc6be0eb611e823380078e971d4635341ae800c22043eb88928b83⟩,
⟨3507,0x6401920b0050024411c08c,3,0x3c2c7538f14⟩,
⟨3766,0x8b01ee0e705f02c015e08e,3,0x3d84a3c11a4⟩,
⟨2495,0x8083dc1e80f2064830416e09f04e825812208e,30,0x80b143526e2505ca2f8eb624203cf47998db320585010864941f28a03d407ac0f542af85580afa0ccc1990331c66589bf1f5c449494b0b83⟩,
⟨4050,0x6601b00d505c0280132096,2,0x8148ff5⟩,
⟨4100,0x92c17609f,3,0x17308610595⟩,
⟨4229,0x6c884941180700218092019,9,0x31a0d7423385ca14540692589cb15162f⟩,
⟨4249,0x9282020f80640304130086,21,0xc39185a4d68842852a146c589ca64962a2c7c58bca5194a42c30585cb0b0ccd2c5858a4b128ccf⟩,
⟨4281,0x6c88494118070032010c019,5,0xa362c544214b178ccf⟩,
⟨4321,0x11807c830415208601b8064014008,4,0xd7409545eb8b51⟩,
⟨4346,0x1b23d3689281c00c8014808403200a,7,0xca02ad069513664d244671454⟩,
⟨4346,0xdebea704940f9070032010c019,30,0x9640c4916a42e305f20255063443e89af0c60065a1ce087082f1069228d8b1389b3269257e866596292c4a333c46712aa28a853ac85c94c9⟩,
⟨4511,0x6c8c4940e106c021810005c,26,0x60b0c04139430ac49d89421906518065092ef2a944bac9aa92fd26b64c0cb1f14a42c6c26cc66615fa199630f06169349⟩,
⟨4512,0x364424a07c838410c059,26,0x2c58bed28284aa897792dd25582d4866615fa199630f06169632292658a4b128ccf0a54589cb15162f21204c0c9ad9349⟩,
⟨4516,0x364424a07c83841b0086,57,0x128010ec4e7c51b06340f2653d83bf0ca8194058f8a6394c42992095435d147828f42fb4a3008c925544bac9aa9427255826cc66615fa2be0332cb0c16172c2c3334b1a162c187830b4a498c7c2c525894667930326b60bc039c11dd069214a8b13962a2c5e42409a491a0⟩,
⟨4367,0x1b2212503e41c2086,53,0xff117a61b442ad028809a64008864910f220444c02e905e00c080a5812a14c40f021df851b13ac25f246908d002f00e7047749ad9303199855d4aec0cc72c2e58586668c3c185a31f0b149625199e0d24b0c961c0ae214a8b13962a2c5e42409a489b3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨4400,0x6c8849410007082dc10c021,28,0x18663f1836986d6224a18102a386d11366569066596182c2e58586668c2d18f858a4b128ccf2c3814a8b13962a2c5e42409a4910f⟩,
⟨4512,0x6c8849410007082180c0058,37,0xfc6080a1ce018002ed05e0095489812aa119c2f645f68ccc2b1c332cb0c16172c2c3334a4983490a5442409a496192c38589cb15162f299258f8a51910f2c5858a4b128ccf⟩,
⟨4516,0x353826612504602000f2074036416e0b005482180b0019,20,0xc08449412a1259060033004d98ccc2b1c569066596182c2e5858666961c0692589c8eb9349⟩,
⟨881,0x1b2212504001c20d9054824410c058,66,0x31e85eb0fd21f9462d85e006e230ac65690ff245c4938a300eba1dd432b89d40cb705ec0c1051b0255063423248d20fc61998563866595602aea331cb0c16172c2c333461e0c2d292631f01a496192c3815c429516272c5458bc84809b3299253e0b1f14a3221e58b0b149625199e1ae85fd0bf517ee46808eb9349⟩,
⟨881,0xd9109282000e106c82a410c058,41,0x11c723483128464800604aa029c176840506e25860b0b9616199a30f0616949318f80d24b0c961c0ae214a8b13962a2c5e42409a489b329785324b1f14a3221e58b0b149625199e1ae85fd11a0⟩,
⟨793,0x6c88494100070836410c058,35,0x13185868288274a4e8c18c82f0186c1ce01b896182c2e58586668c2d2c640d242b8852a2c4e58a8b179090269226cca64963e2946443cb1616292c4a333c35d11a0⟩,
⟨660,0x34dc24a094046020008602c00a4040019,31,0x21d889d02b1255a4408892824c119217482f0000800000a5012a829604a8048817813492b48332cb0c16172c2c3334b0c961c0ae226cc18a8349⟩,
⟨881,0x34dc24a08c040015208602c0080032008,32,0x21903dec8d691c21f8c44e8881112509a623242e905e00c080a2012a829604a8331c66495a419965860b0b9616199a0d24b0c961c0ae226cc8eb9349⟩,
⟨793,0x364424a080038410c058,31,0x32e42028a3605da0bc41b8873805280c6435d11a0199a524c1a4852a21204d24b0c961c2c4e58a8b1794c929d658f8a51910f2c5858a4b128ccf⟩,
⟨881,0x364424a080838410c009,36,0x17f02fb465c92aa080a0c001768ccc2b1c332ca4983490a545864b0e16272c5458bc94b1099212027a44d98c3326b4443cb0c16172c2c3334616934918f858a4b128ccf⟩,
⟨2537,0x364424a07082180c2058,38,0x2028006197201005fc06ba29265864b0e05710a54589cb15162f136652f0a64963e294642648480c5b2c5830cc9ad110f2c30585cb0b0ccd185a4d2463e16292c4a333c1b88319⟩,
⟨793,0x1b22125038410c058,41,0xf0a0da23bc412a92aa119c2fb44f4837118664d6884c92960632563866596182c2e58586668c3c185a31f0b0e03490a54589cb15162f21204d24b1d14a2299258f8a51910f2c5858a4b128ccf⟩,
⟨881,0x1b2212504041c2086,56,0x104230283ec093615d81ecc5a58bed0fda247c467063e0c6411b820286d1128432e46508ca91866316c9ae135d26b4426465616182c2e58586668c2d292631f0b0c961c0ae214a8b13962a2c5e42409a489b329f054f4aa5163e2946443cb1616292c4a333c5a90319⟩,
⟨1561,0x1b2212503841780a904300fc07602e,23,0x447c89d06040e3818643e709b32b48332cb0c16172c2c3334b12161c2c4e58a8b1783710f4e475c9a48961⟩,
⟨1820,0x19bacbb89282380e105081840b6019,9,0x5420c08178088f90fc13664d24b0b9619⟩,
⟨2335,0x1a6ecbb847023011004e01840b60500208080032011,17,0x26e048c119800004a40bd602e413d05e0098e5860b0b96192c3815c41768349⟩,
⟨2537,0x13f04001c20da06c035c19e0c9050027411c086,13,0x13c022103d948a4138427ca4e68aec0cc72b7e3320adb0cc9⟩,
⟨1561,0xd9109281c20bc05482180c2030,58,0x31f061912300df41da8acf13d2501478f0399079609a413716122aea331cb0c16170ae253e01b88b4e16d60bb41a4871c123e101465c8a360afa2d48a4996192c38161057603190d745358a6494bc2c7c528c887962c2c525894667852a21204d24b13962a2c5e585866689b3⟩,
⟨1561,0x6c884940e105e02a410c061,52,0x241c494465f928024fe4e7c4960c4a2274119823708760c3226cc66495a42be0332cb0c1617187830b463e037123ae101465c8a360afa2d48a4996190e38161018c94d62c7c528c887962c2c525894667852a21204d24b0e16272c5458bcb0b0ccd⟩,
⟨1561,0x364424a07082a410c061,34,0x8810619123e101465c8a360b082bb02be86ba1366585866694930a5442409a496192c38589cb15162f29785324a6b163e2946443cb1616292c4a333c5a90319⟩,
⟨2891,0x49422c07402f416e0a9,5,0x11b213ce4c584d99349⟩,
⟨3061,0x1c008003841820bc05c02dc16009f,3,0x44e8892911f⟩,
⟨3063,0xcdd65dc23c11804f02600e406002c8120082037010006402200a,14,0x50c839c07440910263000004f4185805204fe0c08585c2b882ed⟩,
⟨659,0x334811805e02ec1620a004f824010c038010006402c008,9,0xf7c2190134c2f0027a05263324b0b0ccd⟩,
⟨3063,0x6c884940e106482a410c011,70,0x78d8f31222643205e085e001460000323024b09fe0a4c4960c5b238421d889a8bf5223e189c5fb8a6e19923330ac715a42aae55d4aec0cc72c30585cb0b0ccd18f85864b0e057113665324a6d163e2946443cb1616292c4a333c5a9031923ae2338898037116964aa85f68619187830b4665849405da14a884813490692589cb15162f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3063,0x364424a07082a410c011,28,0x1de2471c6580c3917ee1250ac70ccb2aa8331cb0c16172c2c3334b161090187830b49a4963a2944443cb149625199e4aa85f68619⟩,
⟨1561,0x1b221250384152086,33,0xc39226a32e47dd040517ee2fb430c91d719923330ac715a419965860b0b9616199a30b49a494932c52589466796192c38589cb15162f221e2d4818c8371⟩,
⟨3061,0x37579ba08003841820bc05c02dc1600a004302000dc05e01f00ec06e020,16,0x9aa16f027f060419522fd489c15a41996585cb0b0ccd21205368aa8163e⟩,
⟨1770,0x6c884940e105c024410c060,62,0x1870b09098e246c8810bf50dbe2208375083a108e211442a031822602e0895508ce17a22fb4aec0cc706925864b0e05710a5442404d994c92c7c528cb160b5206321ce07dd0c4525003f741b88c3c273e30d8b13962a2c5e57c06658c330c32443cb0c16172c2c3334616934918f858a4b128ccf⟩,
⟨1180,0x6eaf34997706082f410006c02e016c040019,10,0x24e05c80bc0131c5b89102265e251ca6b163e⟩,
⟨3061,0xdd5e9b81e20ed070830417e0bc05b82c014008604001b80bc05b,16,0x19422d8891e0956243832a489c15a419965860b0b9616199a5540b1f0961⟩,
⟨3063,0x3757a6ece883f015008003601840b805b02080f8070020,5,0x83a124419105b88ca1⟩,
⟨1180,0x364424a07082e0122086,68,0xb8227c026a89ff09fc18106089120153451c091e127017ee23245fa8961227412702c20b4e15d82d345a506ba0dd45690b0c961c0ae214a884809b32c745288a6d15102c7c528cb1603191f74310493f8c4525003f741b88c3c273e30d8b13962a2c5e57c06658c330c32443cb0c16172c2c3334616934918f858a4b128ccf⟩,
⟨1770,0x6d3b59014c07e83c81e20ef076838416008603481700b6050,19,0x29c44f80acf13fe4fa86089460153451c09380ccc2be0332cb1616292c4a333c61e0c41⟩,
⟨1180,0x1b221250384122086,62,0x38882b118361bc4423893512842fdc65086ea0b082d385760b4a0d742f6424e0c41250049fc7ee95f0199630f0a498571136658e8a5114eb2a205528b1f14a32c580c641b88a6705e00d2429510900f1e1ce09cf8c3318f858a4b128ccf186c18646169349221e589cb15162f2c30585cb0b0ccd⟩,
⟨581,0xd9109281c2086,71,0xdb824518422b3c9c389e9280a3c7888103990796247c38e0b6b04d209b82c20aec17da0c6077f84050da232bc42a849c273e0bc06198c360e7018641b88b52063253aca6b14c9297858f8b1d14a32944443cb0c852a06925870b13962a18f858bcb0909b32aa855d4ad70cc72c30585cb0b0ccd2c5858a4b128ccf212030f06169349⟩,
⟨793,0x24a07082180c2059,5,0x119f169c2d285a90245⟩,
⟨793,0x1a6e125038410c061,19,0xa5039c135b23ba5324a75963e2c6c1ae829c961917f652901229616199a42409a48319⟩,
⟨881,0xd91e9bc1c20c104301a40c2029,40,0x98c126c4ff8b1e19422dac609141426aa33109a512d525a44eb03ca0798199858a4b128ccf2c7c58d897e935b260657e86658c3c0a7258645fd94a42c2c33348480c7a2c54589cb1d9628⟩,
⟨1180,0x1b50d91eb244941f808003600d2061,17,0x93a182c2dd44e809421952304865092f125d64d544d98c3c2c6c4c0ca521349⟩,
⟨793,0x125038410c061,29,0xa3705e24eb014c849c068a0dc4b1d962a2c50589c18c85710a7258645fd86ba1366585866695fa19964240616935b23ba52901229349⟩,
⟨881,0x34de24a0708218032014,39,0x27a036986d104ae0a20630074e068a0bfc5320798146e3334ad2109023ba5324b1f1636119e23384d992ab16a44ab09550bed0632333097e935b2bf4332c61e0c2d260652901229349⟩,
⟨881,0x1ac9125038410c019,42,0x4f406d30da2095c3ca029405e01ce01a4961c06e213184d98ccd2b4842408ee94c929d658f8b1b08ce16a431f858f141b281c4ab09550bed0632333097e935b2bf4332c61e0c2d26064d24a520245⟩,
⟨1180,0x1900a804c02180d2018,7,0x1d383cc16190a5414e4b0b0ccd⟩,
⟨581,0x9281c2086,45,0x9e80da61b4412b82940f020bfc39c03492c3828d8b13962a06e212705a912ab25584aa84670bed063253aca6491dd25fa4d6c981963e294858d81228c3c185a42404d99349199a3330afd15a4199658a4b128ccf⟩,
⟨767,0xd4e69b84940c804301a4052019,14,0xb1f078421f428d861b16292c4a333cb0c16172c2c333412287a7⟩,
⟨793,0x3647a6e12504602000f904301a4052019,26,0x3ca0fdd17181b442ad025504ae2d4896409b326923334afd0ccb2c52589466788ce255451501228c3c0b1a58701780349⟩,
⟨660,0x6f5f4dc24a08003e41e40c904301a4052019,19,0x518095e92eb16a40a5035d0b9406323330afd0ccb255a4aa8a2a0245269230f0a6494eb⟩,
⟨881,0x1babd9169b849410107c8218052019,39,0x9e827e84cf12a221f858488850b04160441d025506301ae85ca16292c4a333cb0c16172c2c333495508cf0f4e0bc01a494c92c7c32b0650936111b032a49b11349119c515012289b3⟩,
⟨1180,0x1babd3709282020f904301a4052019,16,0xeee31801b888d8128432a4650936226c24d7865609b326922338a2a0245⟩,
⟨1180,0x1babd3709281f20c904301a4052019,11,0xa5032a849c2c7c57e866592ad255451501229349⟩,
⟨1277,0x4601f808003e41e40e806c03241700b7,3,0x518095e92eb⟩,
⟨1426,0x125083040a17c03f81f40dc06c03080f8076032,9,0x5fc0b9c2dc030f0592124c552c4e809b3⟩,
⟨1532,0x45810007f83e41e40f107783241700b7,6,0xa39145f25b051dc96715fa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1426,0x1bd6d9169b849420c10285f028012807c83c41d00c904301f4052008,42,0x2c90ca8108e17f06208c45110a49fc940083a10ec1a2415489d0136657c0b0c16172c2c3334b1a162c119c1e9c35d0b9416a413f49af14932c52589466792ad26924aa8a2a02452bf4332c6661527⟩,
⟨660,0xd3709281f20c904301a4052019,45,0x1460259650ec95d8ca00b2453d8a741545298a531ca6314c4298609549d50b5209fa0a509af06ba0f262e50a498c7d2c6c127066615fa2c0c332cb1a162c2c52589466788ce255a4aa8a2a0245269230f01780349⟩,
⟨1180,0x3757a6ece888c03e010007903c41d00d005802a010006102f01700b604101f00ec070020,12,0x28c051dca380ca917ee24686208c4524fe4a00aa8163e⟩,
⟨660,0x6b234dc24a04301a4052019,49,0xc0a182c30985fb891d26be127043d087c110a1a2c41d084710a821d82b183182a56532435d163e1728524c3cd94a329480a5017f962a26923330af80ccb2c30585cb0b0ccd2c5858a4b128ccf119e2338a2a0245136630f01a487a7⟩,
⟨660,0x34dc24a04301a4052019,13,0x14c9063258f862394a42c6c58d43c88c7e292a58bc14a1349⟩,
⟨767,0xd91e6904940e8054821803200a,35,0x216c907065d233045c097e8eec1dd43bc07e3040505da0c1087086ba18c053245eb91de2c7c5290b1b09b3199a332466615fa2b1c332c46712ad255451501229349⟩,
⟨793,0xd4e69b82300f907903241820b7054821806e019,18,0x2028fc706000bb49d510e123b83330ac70ccb2c30585cb0b0ccd255a0d24b0c961c⟩,
⟨659,0x337411805e02ec1620a0048021807002000c803c010007,9,0x2930c08091812216172c2c1014b0c8ccd⟩,
⟨659,0xd37092823811808803e01780b105482180c2019,42,0x7aa05040c0809e8052010300000a4c1e5891f04dc0a7424402ed080a316c8e10fc6238e27a04f0887626923324abe0cc82c2e5858666962c2c52589466788cf119c515012289b306925864b0e06ba⟩,
⟨1180,0x4ce1a80cf06701d00c105d82c01520a004f827411c08c,9,0x102d22ae3c5482910c81ea84ab495892aa⟩,
⟨1379,0x46006e01f00c804401e00a,3,0x12200a4⟩,
⟨1180,0x1bd7d3709281d00bb05482180a0019,53,0x49c0ba418102b185f907320f2c48f826904dc55d4663957c19901ae814e8300255a5860b0b9616080a3c287780293063258a8b1788ce29ac52f05ca0b4b1998524cb149625199e563866592aa28a842e4a6482ff06925864b0e0ccd10b609144d99349⟩,
⟨1180,0xdebe9b84940e805d82a410c019,54,0x31c135f26c049b06250a9a0910120c24e0acf04ec216c49609b318f81ae8a7c14a32c580c0095696182c2e58582028f0a1de00a4c18c962a2c5e23389a494d629782e505a58ccc292658a4b128ccf2b1c332c95514542172532412282ff06925864b0e0ccd⟩,
⟨1532,0xd6409282fc0f807902c010c07203481840b60590288120050011,36,0xfb825485bf07e716c42360a9b0639194232a4a96135f26c049b0567873318942a682428aea15d6122024189b3269233304671454048a30f035d14a32c5858a4b128ccf⟩,
⟨1561,0x1bd7d37092810c06102d8140062011,16,0xd0421e843e088508cc211c42a09b326925860b0b9616199a091435d152b⟩,
⟨1747,0x6d3b3fc24a0bf05002020f807402c0152086030816c07c030,32,0x184246b046f0b5d0f8c316c65487cf26be4d8c31f06442692563866596182c2e585866692aa119e2338a2a024513661ae8a51962c2c5258946678cac⟩,
⟨1532,0x37afa6e12502180d2019,79,0x3d8492a119819521f7846c07e90da65884567891504ec18f0656113a225017483020563079609b830c85f9123e17f024e0405053a095478503001de00a4cb1d14a329440c6485c90852aa053e0a6b14c929783330ac715a42c585878b0c16172c2c333446788ce13664ab49a48b4b25545150665949318f858a4b128ccf2c5458bc35d0b9405fe1ce014a16192c380d2461e0245⟩,
⟨1770,0x69bb3a21700b605000e206e03081740a004101b80c004000d,9,0x6410f7a1f081c783971054202046789cf⟩,
⟨793,0x34dc24a04301a4032011,64,0xc7c23603e787dd0f6630941e106ea04ec18f0134826e0cfc11b824402ed2c30585cb0b0ccd119e1ae85a889cf18bc58b44d98b942a6c530ca9894c42a7452e4a6314f6298e549ca62831918764778a51963e0bf858b0b15162f29260bfcb0c961c069230f0b149625199e1ce014a12aa119c51501229349⟩,
⟨660,0x1a6e12502180d2019,30,0x7780f0a1f8c101418c8c3b23bc528cb1f05fc29260bfc39c02942c320d24b0e1349199a3330ac70ccb2c5858a4b128ccf255451501228c3c⟩,
⟨793,0x69bc4940e804302000b2019,20,0x16b6328447312c826aa16145a913492bf4332c46712aa28a82f9c1229636294858bcb151627⟩,
⟨1532,0xd648380100071030816009a020,7,0x19f85518aac2a5658f8b1b162f⟩,
⟨1820,0x9281e009104301a403200a,53,0xf1b220e433c9d504fd0e884a587638f3415360c102fe0fae2204178012a83140632273c3ca0c6013663330b0b0ccd2bf4332cab01575198e4ab49551349187831e8a4a961928a6529051b831a119c515035d0be7048a5324b1f16362c5e58a8b138294⟩,
⟨1820,0x49409104301a403200a,47,0x44e888111280ba4178027f04ea062813505a90b6b09fa3f749a5135e0e3828dc18d0ccc2c2c3334afd15a41996233c46709b3255a4aa8a2a13491878163435d0be7292a5324b1f16362c32514ca52162f2c54589c14a0245⟩,
⟨833,0x1a6f12502fc10c00b,22,0x302039f170044a04b093492c2e585866686ba17ce514ca52024529b458f8b1b162f2c54589c1a20341⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1911,0x34de0c105882440d200b,8,0xf280d147ee8fc618f458bcb151627⟩,
⟨2013,0x6b2449410103901a40c2020,18,0x49d0b7510c821146548ca10cba311c9b11361195826cc9a494952c6a58d8a52162f⟩,
⟨599,0x4940b004301a403200a,30,0x176840504ae1c704d99349199a2338a64963e2c6c5864a298b5225901f7435d0be718f44aa8a2a0245187857e866594a42c5e58a8b138294⟩,
⟨834,0x19ba1250478142098043008003800b,14,0x1a1061609fc174887c89b326922338a2a02450bc05864b0b0ccd⟩,
⟨599,0x24a05802180d2019,32,0x227417541a1034106860d181a382572c2c3334ad20ccb255a4aa8a2a13490b1a514ca5214d629b458f8b1b162f0fba1ae8b15162717ce091463d0294⟩,
⟨599,0x24a04301a403200b,38,0x1a291df05f231801308006080a1ddc03e09b326923334ac714bc299258f8b1b161928a62d4896407dd0d742f9c63d12aa28a8091461e15fa19965290b17962a2c4e0a5043b0257⟩,
⟨599,0x12502180d2019,29,0x2ed080a095438e025716a44b203ee96192992514cb1f14a42c6c58bc35d162a17ce31e8b138294199a57e866588ce255451501228c3c⟩,
⟨609,0x19e06d82f81760b7050027c13208e,3,0x3d4082610d4⟩,
⟨609,0x19ba12504a02200f106d83201620a804c82180a00280100044014008,26,0x45871800000ec8122060404c20f2c496026904dc27984f409e110ec26cc9a4957c19905860b0b9616199a4aa8a2a0245⟩,
⟨660,0x4381f80e004001f20e806082f816e0b00500264110037,6,0x97f08ee26623b4c89d12ad⟩,
⟨1650,0x34de24a074036c1420990430140092020,29,0x12b90c24196442a05eb0c2c19c82f0060420d641bc9a496172c2c333495508cf119c51504d98be72c6c5864a2994a42c5e58a8b138245⟩,
⟨609,0x34de24a08003a013209004300a004000a,47,0x328433f933917000a50339026108fa0bcc65884052b48555066396172c2c33344670b52297853aca95963e2c6c5864a2990b3292a333051b909c25904aa8a2a15fa23be31805f80be7048a4d24ac70ccb294858bcb151627⟩,
⟨1650,0xdd589281f20f107402fc13209104301840b0020,26,0x2f305e019423e64654933924364adc5c0112826923324aba8cc72ae43328b0b9616199a4aa8a2a152b2c7c5864a298245⟩,
⟨1820,0x34de24a04301a404000a,49,0x9f6098219f82640b2e16ea27402f00ca122044cbc7d3867204c22c786300798146e42945f810a3213814e4b0c952b16a4514cb1f12c8294858d83ee962f2c542f9c63d162713664d24b0b0ccd2bf4569066592aa28a8091461e0257⟩,
⟨1911,0x3757a6e12504001f80f907883a017c09904882180c2020,49,0xc4124fe2dc457e89260cfc32a441d05f6259c0aa42f012fe06082d488811331052823c47d38fa01fba331cafd15a42be05860b0b9616199a233895692aa28a80914b0c961c29d653e0a95963e13a032844d9873823be4d24ac70ccb⟩,
⟨2278,0x3757a6e12504001f80f907883a017c099043018404000a,26,0x17702a9080a21543bb873823be4d24ac70ccb2c30585cb0b0ccd119c4aa8a2a02452c325870a7594f82c7c274065089b3⟩,
⟨2330,0x6f5f4dd9d105b8200082037014808002200a,5,0x2a905dc1134a7594f8⟩,
⟨2357,0xdebe9b849410007e03e41e00e805f026410c07d030808002200a,38,0x95a9319170418cc21c075410ec427021911dc16961ce048d160c2c52589466796182c2e585866688ce16d642cc97e92ad2554515012293492bf4332c666152b13a026cc6300bf0⟩,
⟨2278,0x6eac49410007e03e417c086034818404000a,39,0x1e1439c0a361e0e427014a08f11f403e9820289352c5458bc62e0c6011cc32849a48ccd198e57e8ad20ccb2c5858a4b128ccf119c4aa8a2a024518785864b0e0bf00a541c7012b963e⟩,
⟨2357,0x34dc10007e83e41820b704c82180d2037,26,0x7860ee9201445c839c07962876517c47a12cb11ee427095d949d26aa4cbc66796062b1c42cc97e92ad2bf4332c61e0ccc⟩,
⟨2534,0x2300fc04001f20e806482e016e099,3,0x427027e92fd⟩,
⟨2537,0x1ac912504001f20be04301a404000a,13,0x8e62c6c2fa4b1789350a54095c38e12aa119c51501229349⟩,
⟨2664,0x1baad3703e41c00c104c82180d2049,10,0x8ef8a68216e58b4ac70ccb2c5858a4b128ccf⟩,
⟨2278,0x12504001f20be04301a404000a,28,0xe701dfc5eb8b8c172823985340a362c5427a4b149625199e24d446709e60a541c7012b8c3c255a4d249551454048a57e86658ccc⟩,
⟨2357,0x1a6e12503e41c80bf04882180d206602c0124052020,13,0xb840ce41dec3c08a68269258a4b128ccf048a30f02950257⟩,
⟨2278,0x9282000f904301a404000a,50,0x33907942c6c2fa463f162f2c5428d849a8c2b19621ce0a300ece22ae51c881a118316a423c047688f320ec27a84f409e311cc279897e89b31994333066795fa2b1c569066595542ad2331c46712ad255451501229349187814a838e0257⟩,
⟨2357,0x359224a08083800d2020,3,0x1f745f48c7e⟩,
⟨2537,0x6c8849410107c82dc152031,8,0x286a21208ee0b5113d627904d99349⟩,
⟨2664,0x3539a6e07c83c01700b70540280132086034810406e031,19,0x4bb847710341daa3b40784109c146c1e0442a87382bf4332cab48cc72c5258946678c3c⟩,
⟨2278,0x4940f904301a404000a,28,0x18c02fc04f48bd714d058a849a8639216e4d889b0935e13c823984d9962c2c52589466788ce255a4aa8a2a0245269214a838e0257⟩,
⟨2357,0x1bd7d9169b84940f107402f01600a9050026410c08003f81f4062020,34,0x33f0b2708fa21043360a3608cc3c382028cae196a5860b0b9616199a4ab495516192c38524cb149625199e2e50b15162f2a562360467145410b609144d99349⟩,
⟨2664,0x4940fe07c03c41a00bc058028010c07d02c00ec062029,26,0x62089c1164e49eca0b87ad108221204d993492be057d066592aa28a82e50a5202452a9458f865494a32c5858a4b128ccf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2357,0x69b849410107c02180d2020,54,0x2f00357204c134c7680b5214d00e647560fe81e1030d842a883a0e7024d4650863919524d7c9b009e413d64a5865609b32ac055a466396182c2e585866688ce255a4aa8a2a134918785864b0e10b60a54095c5ca14a4048a5358b1f14a32c5858a4b128ccf⟩,
⟨2796,0x34dd9d10f8070032010007883a01920c105b8280132091,13,0x113a243849047a20f781d5849fc9400ebc1fd03c207ee92ad⟩,
⟨2796,0xd3709282000f807403241500a004c821804000a,48,0x18224cac228931a12584a3089e132f195219084e8895c123421542028aec2c0c5690af80ccb2ac0331cb0c16172c2c333446788ce13664ab4955145426925864b0e10b617280914b1d14a2294858f8a51962c2c5258946678738⟩,
⟨2890,0x4940a804301a404000a,48,0x24d82a68567827204ec0bb82108855080a17803020fa013c241ac8378aec186c1ce04d9934919985860b0b9616199a2338a2a0c3c2c32587085b052a04ae58bca498b9429480914a5e163e294658b0b149625199e24d4473071c⟩,
⟨626,0x24a04301a404000a,59,0x49b054d0acf04e409d842a0421086417802028604060841ac65a8cbc1de244d48ea11c716962d2849a94bc2c7c58e85ca14932c5e42d8a5194a229482398b0c852a2c381c704d98cc919985638ad20ccb2c30585cb0b0ccd2c5858a4b128ccf119c4ab49551454048a4d2461e0257⟩,
⟨626,0x12502180d200a,31,0x427027e935e06501e5039c0bd7294814a85c60be417282f9c35d869504e426cc66615fa199658a4b128ccf119c4ab49551454048a4d2461e0257⟩,
⟨599,0x92810c069,32,0x68a477c3cc0c6013cc52905f807dd2c5e14e435d162a2c322f9c63d162706900d24139025718783330b0b0ccd2bf4563866592ad255451501229349⟩,
⟨626,0xcd265244381f80e004001f20f1074030417c0b704c812406e009,6,0x14a0fa01fba101417d0304⟩,
⟨660,0x24a08003e41e209904300a404000b,50,0x2fb835f0baa3e9c202844d108a0b301390a3713cc26cc6638ccc2c2c3334afd15a41996233895692aa28a84d2412b961928a60d1c1a2034606800d045f3824529ac53acb1f0001048601f0a3f162f2c54589c1a49494069458a4b128ccf⟩,
⟨660,0x12504001f20f104300a404000b,35,0xbe420282cc1fba21d889d05d506840d0c29c82942c2c3334ad20ccb119c4ab495514542692095cb0c9453048a0d1c1a3034106925358a6d14eb2c7c0004121807c⟩,
⟨7,0x9282000f9054021804000b,69,0xf1b220e3cd054d90cf241c17f051d0fd006324b2089d13ba1f6817541a105e0146e1014003854d0a72114c3b489cf17e0318014a0345136633246661616199a57e8ad20ccb2aea331c46712ad255451509a482572c32514c1a3834606822f9c1229494069458a4b128ccf29925358a6d14eb2c7c0004121807c2c5e58a8b138349⟩,
⟨6,0x49410007c821804000b,45,0xfc6227410141a10006068614e45f80c6016a247785a59207000e58bca6d14d6299252f0b15163e29282f9cb13800106820d281a4824300f826ccb0b0ccd2b48332cb149625199e4ab4955145426925864a298245⟩,
⟨7,0xe004001820be05c02c013a091,3,0x44e87d71102⟩,
⟨3,0x19ba12503c01520a104c024410c06102c008003a014,53,0x41000628d841b8f0a0c20589c77803002410273cb15115518ba31f426a14f6295a5344b1f0496298e5310a6486160a8213f83020fb11998563866596182c2e58b0b149625199e233c46712ad2554515012285392c2c3334b0c84941f8c4d242f589b3⟩,
⟨3,0x49410007c83c017c0a904c024410c020,31,0x51948fe91ff06262d2c997913a0006178026380071f8c2f5c5a889b32b48332cb149625199e4ab495514542692001829c9616199a5864a298245⟩,
⟨660,0xdd509281e00e9054021803200a,24,0x64c1ce0a740a362c4e5318b1510b92c5e4ef842d163613665860b0b9616199a58b0b149625199e2338a2a0245⟩,
⟨761,0x1fc0fc0780380150086030010406e020,6,0x434063918c058d85ca0be7⟩,
⟨832,0x375424a07802a010c061010007403200a,29,0x2480000531c03b14e905980bc039c16272c54273cb17885a18ba58d8b149625199e5860b0b9616199a233c4671454048a26cc12b84c5⟩,
⟨833,0xdeb892810c029010006402800a,12,0x92009b89b3269223389551454048a095ca6494eb⟩,
⟨832,0x49410007c83c0150086030808003a019,27,0x2d4896413ba062858bc32a962a146e589c39c034106345324b1f034013663330afd0ccb119c4ab49551454048a4d2400304c5⟩,
⟨832,0x24a08003e41e00a8043008003a019,10,0xb1f03412c6c1ce05ca0be7068013141228006⟩,
⟨793,0x37ae24a08003e41e00be04c024410c020,52,0x1e363cd088390cf153628e82fe031909fa273c9dd0c60146e5254b17831a2c542f9cb13865c299226cc66615fa2aea331c4670257000c21d89070fd0000e4ab46648fb41f5c44082f00340000614e4b0c94532c2c33349a492aa28a80914ad20ccb⟩,
⟨3,0x24a08003e41e00be04c024410c020,42,0x5a904fd04aa42e4a6394e905980bc039c16272c54524cb1782942c6c58f818c8876000e17801a00003199857e8ad20ccb2c52589466788ce255a4aa8a2a134904ae001829c9616199a5864a298245⟩,
⟨793,0x4940bf04e8250118086,16,0x21a23c5c78a9575198e55c866512b125545150894024513c627a84d99349⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨660,0x49410007c83c017e0a80488218040019,38,0xa6484972c7c2d4814a12f811e040d026983191e6617801a015fa2b48332c46788ce255a586400309e313d04d0c4f509b3243633249a492aa28a8181089416172c2c3334a298245⟩,
⟨3,0x12504001f20f004c024410c020,31,0x4178a119413240c45588ab917023b80a50479921b13d0000c4d98cc91998563866595c8198e233895692aa28a84d2429c9616199a5864a298245⟩,
⟨660,0x12504001f20f0064826010c020,55,0x1ecc1e1038f2c4e18f01370824104609a4b15046e0910273cb17868c18ba58d8a7b14b92a7458f8a6394c6299209545a904fd2774195466615fa199658a4b128ccf2c30585c46788ce13664ab495514542692095c1768405000614e4b0b0ccd2c32514c1228006⟩,
⟨793,0x1baa12503c0190086010006402200a,27,0x91c000026e083c04fca5c9503146c5318b15046e091058e885c8b942c5e3174b169636136658b0b149625199e091412b82ed⟩,
⟨3,0x9282000f9078026010c020,31,0x28dc12b0be90e703180b15030b2172438487d150629d65324b1f031905280bb420280030a7226cc9a49616199a2338a2a02572c32514c1228006⟩,
⟨598,0x24a07c83c0132086030812402200a,29,0xb6b14d409688ee0b510e7011f418582fa13664d24467145404ae53aca83163e216e0914b160c5c2c52589466796272c5458bc6300bf0⟩,
⟨660,0x2300d403e41e40b705802a4132091,3,0x3bc07839206⟩,
⟨793,0x6c884ce24a05f82800b0031,6,0x42409ea268626cc9a492aa⟩,
⟨832,0x1babda76c8b4db9a4cbb8700320100064030417c0b80580280122080034018407c03c01d8080014008,32,0xb76133c1af835707323c507b78acf14802bf42fb025a168e328448d9241265e178089d00072c525894b0c161729ac5418aa5163e2c4e28d8b15162f⟩,
⟨834,0x6eaf6459ba125032017e0a00430184076031,18,0x491861a168e32a43020319256e44a04d99349199e585cb0b0ccd25545150122963e⟩,
⟨598,0x12504001f20f006402180c2020,49,0x34005e40d0841d0847108a2150192073805283e807d3040504ac28d8b13962a2c5e31706300bf013663330ac715a41996558066396182c2e585866688ce255a4aa8a2a134904ae5864a298006216e58b085a8003048a58a4b128ccf⟩,
⟨598,0x9282000f9078032010c020,20,0x64a28d843407382c5431805eb8b8c17d22e505f38256269258a4b128ccf119c51501228006⟩,
⟨3,0x49410007c83c010c020,16,0x2774279812b10b500063330afd0ccb2c52589466792ad255451501229349⟩,
⟨598,0xdebe6e849410007882a013008602d016004000a,30,0x894000709fc178026a03142c543f745f39627080a1ce017682f004aa5324ad20ccb119e23384d992ad2554515012293490a7258586669619⟩,
⟨598,0x49410007c832410c020,59,0x23eca1d92bb1940211c42a0592059853d8a741545298a531ca6314c42986095417807382c4e58a8b1796362c7c095829c8b6b16a427989d504fd276819546661616199a57e8b0316342c5858a4b128ccf119e23384d992ad2554515012b961928a6091400311df00064d24ac70ccb⟩,
⟨660,0x359010007903c41d00b004301840a2049,8,0x24d82a685678a3e14803330b128ccf⟩,
⟨835,0x1ac812504001f20e804300a4040019,37,0x85e04b40a5043b02cc2a4e540ca7414c5298c15f4b1d10b9172858b4b1b163e146c43e8b1516292c4a333c46702570006095897e92ad2554515012293492bf4332c1780006⟩,
⟨835,0x12504001f20e804300a4040019,16,0x4aa53245a9163e259058d8b17834305e057e866588ce255451501228006⟩,
⟨837,0x69bc1c00c801b808003200a,9,0x163e2c6c5324b17831a2c5428dc5f39627⟩,
⟨835,0x49410007c826010c020,32,0x20bc4bd4a11941328fa0d0c39c03450a723330b0b0ccd2bf4572066396292c4a333c46712ad25545150b0c9453048a00188ef8003269256386658256⟩,
⟨838,0x35edac70b005201e60e004001a00c20580280124040008,7,0x2c3c4fd8a0f0cfc1a0017102e5⟩,
⟨839,0x6eaf3480fa07c833418209904882180c205d,13,0xf1a1e6817802fb0ca126b22decb0b0ccd2c0c332caba8cc7⟩,
⟨839,0x69b849410007c83a410c020,74,0x3020f5b1ede189486f924119523e9c95d0b8017041a101a38a9a159e28f8520034616b0197c4428fa01074211c42a040505e40c8c1858b52145654aca8314eb25ea2e4ca4a9491287858f8a3e948013663330afd15a42c1855f06641572199458a4b128ccf2c30585cb0b0ccd119c4ab4955145404ae5864a298245000c0d0c39c11df00064d24ac70ccb⟩,
⟨840,0x37afac8d3709282000f904301840b8020,38,0x5a9067e11e20a507d0085410ec1014191830b2a5653ac4d98ccd2b48233812b961928a600181a1873823be000cac712fd068e4ab49551454048a4d24afd0ccb146c58a812b0ccf⟩,
⟨842,0x1b4ed91092810c06102e01680b005002480a404000a,18,0x42a067e064654a0a7515032a0a09684d993492c52589466788ce28a8091412b82f2⟩,
⟨840,0x1ac8d3709282000f904301840b8020,38,0x7d30405052811f41a5163a168e58b4b1b163e069028d8b150ccd2c525894667961928a6001812b073823be000cac70b6b21160d0c66612fd068e4ab49a495fa19964aa8a2a0245⟩,
⟨842,0xd91e9b849410007c82180c2020,31,0x4cbc3bb8fa70ce4101418594eb16a458f8964163613663334afd15a4119c4aa8a2a02572c32514c122800606861ce08ef8003269256386658347⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨863,0xdd5e9b849410007c82180c2020,43,0x4cbc3bb86680ce4211c2028323061653acb1f0ccd2b48233c46709b304ae5864a2980060e70477c001958e168e2dac845834319984bf41a392ad269257e866592aa28a8091451b162a2c5e0d2812b0ccf⟩,
⟨1074,0x369db22cd209282000f207883a013209104301840ba05a02c012405200a,33,0x5f61940178099780071f4e0c6419194ea2a0a541812d02941f403f74b0b0ccd2b48332cb1a162c2c52589466788ce255a4aa8a2a02452692095cb1782f2⟩,
⟨840,0x69b849410007c82180c2020,45,0x150404b453a423e830b080a10c8b1d162d06be0bc851b03482c542d1cb17834a13663334b149625199e233812b961928a6001812b073823be000cac70b6b21160d0c66612fd068e4ab49a495fa19964aa8a2a0245⟩,
⟨842,0xda86c8f591a9b07883bc0a204902380e005200a,8,0x27d42b3c6110a05065c53acb1f1636⟩,
⟨863,0xda86c8f591a9b11808903e010007903c41d00ba05801a00b005102480e005200a,16,0x24aa4838a30123427b82a684fa02de069449fc9400afd2a0c58f8b1b02f2⟩,
⟨839,0x34dc24a08003e410c020,52,0x4a2000016581db181c0cb817102e506be0bc8a8314eb2c7628d842d887616a458f8638162a06504b20b1b0b8c17d22e501a412fd068e1ce06648ccc2bf457c0b149625199e233c46709b3255a4aa8a2a024504ae00188ef8003269256386658256⟩,
⟨840,0x34de1f008003c419006102d00dc05200a,15,0x49ac5680af7148021d81980329146e3124b1794952c54589c6358c7a⟩,
⟨3,0x24a08003e410c020,44,0x24d62b4057b8a4004ba09c83390fdd04c20d205b58b5221164b206249636292a58bcb150a3717ce31e8b138347068609586358003000c4d246668cc7199857e8ad215f019962338955145404ae5864a298245⟩,
⟨3,0x12504001f2086,36,0x5e014e416609e629d64ee8b1f03282c6c1ce01a48bd717c82e505f386bb0d2a000c4d98ccc2c2c3334afd0ccb2c52589466788ce255a4aa8a2a134904ae5864a298245⟩,
⟨6,0x12503e410c021,39,0x1fe884e053929f00bc0182163e06500964b1b073806922f5c5c60b9417ce1aec34a9616199a55a466396292c4a333c46788ce255a4aa8a2a161928a6091465609e413664d780019349⟩,
⟨598,0x12503e410c060,12,0x5f22f5c4d988ce28a809149af136126c4000c9a48006⟩,
⟨605,0x3647a6e12503e4150086,10,0x4340c600c762338a2a024526bc000c9a48006⟩,
⟨609,0x11807e03300f907903241700b70500264122037,8,0x25dc40d04770ed01daa3c2084e13ba⟩,
⟨605,0x69b84940f90540218062029,53,0x93c165c2ca0420866c146c098429c89262a940dc46548ca12c7c215441d0859108e211466615fa199655a466396182c2e585866688ce255a4aa8a2a161928a6091465609eb13c826cc9af136126c4000c9a4800604ac524cb149625199e58a8b17825d⟩,
⟨605,0x69b84940f9054021805200a,30,0xa7414f5059818dc178065c0a7218cc12e89b32c2c3334b1a162c2c52589466788ce28a8095cb0c9453048a4d789b0936200064d240030256⟩,
⟨605,0x4940f9054021805200a,15,0x1da4630063b2c5e58a8b13825d13662338a2a024526bc000c9a48006⟩,
⟨609,0x24a07c82a010c028,28,0xe3023503e587e519523284630063b2c6c58bcb150c7a2c4e1ce04d996182c2e585866688ce28a809149af136126c4000c9a48006⟩,
⟨1,0x12503e4150086,22,0x630162f0ed258a831c962700020d24121807c04ba09844d988ce28a809149af136126c4000c9a48006⟩,
⟨579,0xd6489281f2086,45,0x4c6162a0a2046e05392aa05324182093d17e02114654963e1de0318031d9636292a58bc6661616199a563866592aa119e2338a2a09b32c32514c1228cac252c4d789b09362000c09585a8943223b800049a48003⟩,
⟨605,0xd9189281f2086,20,0xa722fc017f8c602c2c3334b0c9453048a4d7812b143223b800049a480030692589cb150243⟩,
⟨1,0x9281f2086,45,0x14f60c6e531ca6482550a720c103198ef013d2524c12e83492c4e58a8121943223b82d440008256000c4d889b0935e252c000cb0c945313664d246661616199a563866596342c5858a4b128ccf119c4aa8a2a0245⟩,
⟨3,0x24a07802a410c030,59,0x1ecc1c783c2104620901370269091010147850300195c0a4c24e0b4b23d818f085c89cf0a72316c85b0ccc2b1c332cb0c16172c2c333446788ce13664ab495514542692095ca4986ba17280914a5e14c929ac53e0a9e963e294658b0b149625199e5864b0e16272c5458bca520001⟩,
⟨6,0xcff092819e0a9043016c06002c,38,0x939123c0da619103e307bd2be0332cb0c16172c2c333446788ce28a826ccb1d06ba17280914a7c15502c7c528cb13962a2c5e4810a5114a4000258b0b149625199e471c0019349⟩,
⟨6,0x4940a90430200060019,60,0x19524d8046c12470c7c1f783e787c9000c2b3cb108276122a18f0af8161e2c30585cb0b08cf13661ae8a5e14f809380a741820b94119c101478510b9299258f8a518ef0238e4d2466614932b1c332c9551454048a481000194a22c5858a4b128ccf2c325870b13962a2c5e52900008ccd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨6,0x24a0548218060019,56,0xc08158c87c826e123e44d45758cac000c10147850255053a42e44d98cc92b485860b0b9616199a233895686ba172852f0a6494d62c7c528c1a496192c38589cb15162f06083bc08e393491998524cac70ccb25545150122920400065288a5200012c5858a4b128ccf⟩,
⟨579,0x1bd7d91099c2000f106082f0152099043008001e00d,33,0x7b3070210841d905e00c0841ac65e113519923330ac715a419965860b0b9616119c4ab42028cb52554524cb149625199e471cb0c961c2c4e58a8b178ccd⟩,
⟨3,0x12502a410c030,48,0xc724d7c9b0024304dc09a423e8a36080a3c3865a8539000c0c107780b4b238e481000189b326923330b0b0ccd2b1c332c46712aa28a85288a4986ba17280914a5e163e294658b0b149625199e5864b0e16272c5458bca520001⟩,
⟨6,0x24a07882a4132086,40,0x4b4295030c847d146c10147870cb5199a095c5ca163a2a0c58f8a5183492c325870b13962a2c5e0c107781204294458b0666149329480004b149625199e563866592aa28a8091443b0003⟩,
⟨6,0x12503c4152086,63,0x2720605092611ce3284654891d26be4d809360a9a159e120c242887a10f8221430c8466080a3c2814e90b90a7200181820ef024083330ac70ccb2c30585cb0b0ccd119c4aa8a2a14a229262e5012294c92a9458f8a51962c2c52589466796192c38589cb15162f2948000443b0854108e000c4d99349⟩,
⟨3,0x928152086,45,0xcba16a4101412a8300217211b829c8c5b216c001843b000313663330ac70ccb2c30585cb0b0ccd119c4ab495514542692524c35d0b94048a5324b1f14a32c5858a4b128ccf06925864b0e16272c5458bca520001⟩,
⟨6,0x92810c019,33,0x25105640000264813706820bc09a492aa119e2338a2a09b304ae1ae85ca0245299253acb1f14a32c5858a4b128ccf06921ce000196272c5458bca520001⟩,
⟨579,0x12503b01ce0c905e025010c031,46,0x4240b5224f63b407f40f082be0332cab48cc7255a4aa87d00539000c5858202830b0e7053acb1f14a32c582338a2a02451366095c1a496192c3833349a48876189421a0b13962a2c5e000c63e14a4000258a4b128ccf⟩,
⟨579,0x24a04300c402a008,77,0x8410cd83284654935f26c00d001a10a360486440862085e00dca04100838106000009446050c2105640b1026984cf099256906659560198e233c95692aa2c74528835d0b941f4014e4003040506161ce0a75963e294658b04671454048a095c1a496192c3821d842a0845108e4d2441d09b32c30585cb0b0ccd189421a0b13962a2c5e000c63e14a4000258a4b128ccf⟩,
⟨598,0x24a0640218062008,63,0x96857e866e14d019b0650935f26c027ac1a00342146c56906659560198e4ab4955163a29441ae85ca15061f4014e4003040506161ce0a75963e294658b04671454048a095c1a496192c3821d842a0845108e4d2441d09b32c30585cb0b0ccd189421a0b13962a2c5e000c63e14a4000258a4b128ccf⟩,
⟨579,0x1250218062008,65,0xed0204c2d482f00a6806ae32841cc935f26c027ac7560aec1fd03c209db825604865580ab48cc7255a4aa8b1d14a20d742e50a6b0fa00a720018202830b0e7053acb1f14a32c582338a2a024504ae0d24b0c961c269221d841d09b32c30585cb0b0ccd189421a0b13962a2c5e000c63e14a4000258a4b128ccf⟩,
⟨579,0x92810c031,65,0x5e006ae40982698ed016a429a0650935f26c027ac17b0aec1fd04edc51b02f20608090c6250868107421d8ab48cc72c30585c95692aa18f858e8a5106ba172853587d00539000c5858202830b0e70000ca75963e294658b0b149625199e2338a2a02451366095c1a496192c38589cb15162f294800046669349⟩,
⟨1,0x494086,43,0x18e49af936015d84edc51b0323216c090c7d00539000c10141858738000658641a4961c2c4e53ac35d162a2c7c58e85ca162f29465288a52000104ae2338a2a02452c5858a4b129616199e33344d99349⟩,
⟨3,0x12503f41f20f20788324140091,27,0x34d8a1d93d72c0656c0ad4140125645684ad115a0274c4e9089d114426724cbc95692aa1d463f747f40d4d00024d789a493b4⟩,
⟨6,0x7042000f207883a01a80c90580280122087,16,0x1df4334c6b9127f1d583ae8af795642b6056a0ad195a42b4456807f40d4d⟩,
⟨579,0x12508941f20f207883641920bc0540280122061,45,0x56f29ae1898a6194c90a7418180e0161819e04dcc77d02341d385174a3908f02bf056c0ad409b3001e00301ae8fe81a9a2d4889e12b122503a5c47988ed227400189d213b41fba4ab49af1349255423387518001⟩,
⟨579,0x9281f20f207883641920bc0540280122061,17,0xdb0243657b8ab10243227400189d212ad25543a8c0008fdd1fd04d789a493b4⟩,
⟨581,0x9281f20f106c0324140091,12,0x11e257e87db0db9119c4aa875180011fba4d789a493b4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨598,0x6ea769c24a07f03f013809803081680b003c01800a404001f,27,0xa1017806410a1418442f106161d2e4d2403e12aa119e233875189b319021e9c0b581082c325870b13962a2c5e58d40060001⟩,
⟨350,0x6d384940f9078832414009103080c0052020,47,0x57860e860428ca18e412b0b6b280a31c8b149625259c4b2c0e092d819ce33d498b11022662251c12189b30018233895692aa1d460d747ee8d4d00023204b0e16272c5458bcb1a87a726bc4d24001949916a44e909d30245⟩,
⟨350,0x369c24a07c83c41920a004880c0052020,22,0x29d02f02c300130b0f96252c522fa00af0b52048a3a5c03e000c119e233875189b306ba00049a49635⟩,
⟨598,0xd9109281f00980300160052020,18,0xaf96182992587cb1f1625294658a45f60be800183a5c9a488cf119c3a8c00089b3⟩,
⟨599,0xcd109281f00d904c00c0052020,20,0x2c522cd4b12963e0af00c600af853a00f8003046788ce1d4626cc5a90b3f1d2e00049a487a7⟩,
⟨605,0x1b4ece889281f00f106482c014006101800a4040008,39,0x568889e12bc265e32a474e064213a232b03868c2105520ac415e8e97119e233895692aa1d464d24b13962a2c5e58d40b5800c00024ed4a7594f82c7c27504d987a72c5858a4b12961f⟩,
⟨609,0x4940ff07903c41d00d906482f0140091,20,0x1ae43be875d137a2ac856c000315a42b4444f09b00e97255a4aa87518fdd26923fa06a68001⟩,
⟨626,0x6d384940f106c83241780a004880c0052020,54,0x91e121c24fe44e8af815a42ac81bd03d984a90f9e251431f063c13a223609af8ca90c72098474b88cf119c4ab49550ea31fd03534a4c96272c5458bc0b593b52c4a587ca7c163e13a826cc3d3806904ba586012b825616a458d41ae815e1fba4d240060001⟩,
⟨598,0x369c24a07883641920a004880c0052020,29,0x50a06b24408139006900c8097408f963e13a8586012b825616a426cc0060ea306ba00047ee93492c325870b13962a2c5e58d43d3815e⟩,
⟨599,0x37579a406082f4130061010006002800c,3,0x14281ac9102⟩,
⟨626,0x6eaf4dd9d112507c038010007883a01a00bc0580280060020,14,0x91e121c0c7244e889e127f13663a5c46712ad25543a8c0009349⟩,
⟨644,0x369d9d112503c41920a004880c0052020,38,0x31c935f26c009c812b806900c80bc012e89e517d057c0b148fb61b7258949da961f13663a5c03e000c119c3a8c1ae80011fba4d247f416192c38589cb15162f2c6a1e9c0af0256⟩,
⟨350,0x1b4e12503c41920a004880c0052020,39,0x33ac6e8007a2aca589475e16290ad858b0a6c94a3050658f82bb811e02060bc018c053a2c300a1012b015e02d626cc74b807c001823389550ea306ba3f749a48fe81a9a0004b1a9499⟩,
⟨598,0xd3609281e40f10648280122028,14,0xe08b521ace36b86b08752136600304670ea306ba00049a48fe8⟩,
⟨644,0xdd4e7404940f907903c41920a00488184060020,29,0x5e20c2c4b3830312d819ce178467a931622044cc41218e97119e23384d992ad25543a8c7ee8d4d000258609af11de2692000c5a90245⟩,
⟨659,0x6eaf3a024a07883241400910308160060020,33,0x15a4227455909af8ebc0c880d706b3912809fe01900e0049504aa3a5c03e08cf119c26cc95692aa1d463f746a681030a7458601ae934900180004a64963e⟩,
⟨644,0x1b4ece809281e20c90500244060020,39,0x3ae82b7956515b037405678b6b1b6c16105a9029329b458f8a5182840a7458604d988ce1d460d747ee8fe81a9a58bc9db162c18e432045f416292c4a09580af14991d2e00049a49635⟩,
⟨350,0xda709281e20c90500244060020,34,0x9af82720c7257c413094a3231236b86d491de237039703a80284276c58b0b14962504ac05784d988ce255a4aa875180011fba4d247f414992c4e58a8b179635⟩,
⟨644,0x1b4ece889281e20d90648280122021,45,0xd7827be50686b215ca2b60574cabd82432ac455806b08ebc19d6359c89402610c08440829d06a30ab418285f416292c4a4ed4b0f89b31d2e4aa8751835d1fba4d247f40d4d00025264b0c961c2c4e58a8b179635⟩,
⟨644,0xda709281e20d90648280122030,35,0x58f809894a30ea44ea4b1295622c52358475e0ceb17d82fa029d06a80d641b28b0c028416a426cc0060e97119c4aa8751835d1fba4d247f40d4d000258d4a4c815e⟩,
⟨659,0x19d01250360130021,8,0xaec14e8365161813663a5c0009349⟩,
⟨350,0x6d384940f10648280122030,28,0x163a359c302053a0ab418285f416292c4a4ed4b0f8293050805784d98e9725543a8c1ae80011fba4d24a4c961c2c4e58a8b179635⟩,
⟨644,0x6d3b3a224a07c03c41b00c904880f006001f,33,0xdca287a518c6968d2e0c241910a5188cf1fba3fa06a694990da827880e9163513c805781ae8e97269200309da962c2c525894b0f8616119c3a8c00089b3⟩,
⟨669,0x1900c603e41e20e807283601920c104e024411c088,5,0x12641d6251c87ee8fe8⟩,
⟨758,0x24a08003e41d00e706c0340192088,9,0x15fa2b64509c77f92cb1d384aa87518001⟩,
⟨761,0x369d9d112504001f20f106c0324138091,24,0x1dfe56c46b915f9053a4baca3302f62ab634c469912ad25543a8c9a48fe81a9a0004a4c93b52c5858a4b12961f⟩,
⟨644,0x1b4ece889281e20d8064824406001f,47,0x2b003a804d609d40c343d9850a0f9e17ac48c02840c2c01f046788ce255a4aa87518fdd1fd01b5008416192c38589cb15162f03a458d41ae8e9700180004a6494da2c7c528c17c8fae13c805784d993492c5858a4b12961f⟩,
⟨644,0xda767444940f106c0324122030,45,0x11891cb856cc3a80d3806302a6829d015a0c080f7814214d62c7c528c17c962c2c5258949da961f00f84aa875184941fba3fa06a6961c2c4e58a8b1786d41f5c3ec40e9163513c805784d9835d1d2e4d240060001⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨644,0x6d384940f106c0324122030,41,0xeff2b6235c8afc829d25d65198aad82f61a6234c89db94a30a8058f81f0853a0c0c0fb8b0c028403a4003074b88ce255a4aa8751849406ba3fa06a680012c6a52644f209b31f5c3ec40af1349⟩,
⟨669,0x3753b22ce809281d00d90648284122030,45,0xca8257227446501405100419049d313a429ec528ca6386162c7c0c4030303ee2c3001f095508cf09281b500840fae2c325870b13962a2c5e58b05f416292c4a07045a9000c13660d744670ea31f623a5c0009349⟩,
⟨767,0xdd4e9bb3a224a08c83e41d00db04f027013006101f00c0052020,23,0xbc0154850c13a232a095c8ca00c8253d8a7414c7298c53249a4807c00184aa846788ce1d4600044d9961c⟩,
⟨768,0x6eab69dac712504001fa0f907883a01b60d005f0270122088,19,0x57bc675155b2aca57e4afb130125fc4b2ca331277293a4ab49550ea300023f749a4962c⟩,
⟨832,0x9280fa0700308160090030010007c03a010,23,0xfc8310067e0d080568a94951829a253d8a7a94f30bec19044e8000c1d2e4d244678616119c3a8c00089b3⟩,
⟨833,0x6f5b69dac712504001f20f1074036c1a00be04e024411007c,5,0x300194058f86390c81⟩,
⟨834,0x1b4ed6389282000fd07c83c41d00db06802f813809104400f006001f,13,0x61206004ae495508cf119c3a8c4d98be81d2e00049a49635⟩,
⟨835,0x1ac8d4d84001fe0f1074036c1a00cd058024410e04e,6,0x56213e727d84f046b58acf⟩,
⟨839,0x2000ff07b03c41dc0e806f034017c0b0,4,0x2c1057b099a9280⟩,
⟨840,0x2000f907b03c41d00e506683241700b0,5,0x15f82bdc4bf89339472⟩,
⟨832,0xda709281f20f1064824406001f,67,0x4a00af7147725783a70a330348259c17881a10a9a02b453581a083400bd6142818682ff280a1d409d313a423bc01f046792ad255431ac53704941fba3fa06a686d413c8278c0840fae2c325870b13962a2c5e2fa074b829d18e432049db162c2c5258940e08b5200180d747d8934905080578b1a8616119c3a8c00089b3⟩,
⟨832,0x6d384940f1064824406001f,65,0x2bd0ea030280320e6716581bc41aa8fd402b617c854d0612161205684a181150a14143024b94f829d65358a6486442c7c2ceca5183400c2c4aa84678fdd0da827904f181081f5c5864b0e16272c5458bc5f40e97053a31c864093b62c5858a4b1281c116a400304d9835d119c3a8c0008fb126920a100af1635⟩,
⟨834,0xd916b1c4940f806c826003a019,16,0xbe82c2418901192c7c2ceca5189b300f800305a9162c17d03a5c0009349⟩,
⟨350,0x369c24a0788324122030,43,0xbfc0af811e280a1d409d313a423bc0d0829d060407bc0d0014e8c72276c2fa0b1616292c4a07045a902841f623eb836a015e2c38589cb15162f190258d40060e97119e233875189b309280d740009349⟩,
⟨644,0x6f5f645ac7125016803a019,13,0xb090252046400608ce1d4653242f38be81d2e00049a489b3⟩,
⟨767,0x9283200cd058027c122088,5,0xeb81ace3ec49a48001⟩,
⟨832,0x6eac4940f907903c41d00c905002440c2030,23,0x18c031a06d519ea4cc44a38ca10486091400192aa119e233875189b31fba3534000935e23bc4d24a7c163e⟩,
⟨832,0x6c8b58e24a0788324122030,48,0x2bf24aec94112ce0c8818484ae05eb0c081430285053a023e1d401f70fb11f5c1b501a014f823bc58f8a4994a22c5a4ed85f4162c00183a5c95508cf119c3a8c4d9849406ba00047ee93491fd058e80af16192c38589cb15162f⟩,
⟨598,0x34d824a078832412201f,30,0x73e118923d039704f2075204ac2d48470830d092e151c313807c2554233c4670ea31fba3fa0081800c0af014e8b0c161f06ba00049a489b3⟩,
⟨350,0x34d824a0788324122030,49,0xb5200a40a4cb1f0639294c4d7c9b0135e05e044e83a910df1d043d40ad2158c2ade55ecab215622ac03af06758d671bd63ec4894060604ac14e8b0c161f13663a5c03e000c119c4ab49550ea306ba3f749a48fe81a9a0004b1d015e⟩,
⟨841,0x24a0fc87b838019008003bc1cc0d006482c0140091,12,0x248844f06760db719ea3a5c95692aa1d464d246a68001⟩,
⟨350,0x24a0788324122030,36,0x20b227887d7034922dc49fc94015ee2bd05688ab115f725a04bf4a3c94232878504c73193b423bc4d78a5203402c5258940af0fe81fba0d744d992ad25543a8c0009349⟩,
⟨832,0x49422411083e41e60a4050826012a030,26,0x31c911826b243e481290591d2e233895692aa1d46000436a09e413c4278c4d993492baa5810b0514132878508ca489155⟩,
⟨832,0x9284480f907983b41d00d006482a0142030,26,0x77f8e61213838946a80340201656c48b7159a2bf257dcafd92fd25445240a4792ad25543a8c00089e413c4278c4d99349⟩,
⟨841,0x49422908003e41e40ed0740340192099,8,0x28bc4df817b0efc2138354000095b1⟩,
⟨863,0x92845210007c83c81da0e806c0340192088,5,0x145e26fc0bd877e15b1⟩,
⟨881,0x24a11888b44421fa0f707781f80f907783981b60d606a03381940a6050826012c095,17,0x13112182493888d9244205443e481e9025204640b874b934925543a8c000959a⟩,
⟨897,0x12508903f20f907883981a00c90580284110030,81,0x8c04d8101815d853900de04880b587502c30074033c125724184a788038371153e4efc5678e9a1cc237bc77d0a9a26fc48a093b926728e43074a2f000c119e233895692aa1d463e4c36a09e22c32514cb13962a1cc856d8aea95e82bfc4a00afd95fa22dc57dcad893ff274c4e90afb0ba71d2e31f0b149625138c2d481af815e069257e4731834024fe57b84f209b3276847789a48001⟩,
⟨1057,0x69bb3a39ba12503f013c098048018409e03a0180080030008,14,0x32182760c2c101830205390a74233c4670ea3000226cc7c99619⟩,
⟨1057,0xd37674737424a07e02a013c098048018409e03a0180090040014,17,0x64129e83280141811e023e108403787500018233c4670ea3000226cc7c99619⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨863,0x9284481f907c83c41a00c90580284110030,78,0x20983e10a741818b0c042109a605c078b0c0d219e17e4b1d0f8018de393431c929e12584de07a413de24b82b3c77d0d3624d051dc9658e9c1cc030aca36038118f82e9cb14962527fe27189d313a416a40d7c00608ce25543a8c7c9015e0da82788a298e972c4e58a873215772b044a0073180012bec5668afd95a72bee56c41a495f90680477893f95ee276827904d99349⟩,
⟨881,0x49423111688843f41ee0ef07281f80f907783981b60d606a03381980a6050826012c095,2,0x1b893bf⟩,
⟨881,0x24a11888b444221d0fd07c03dc1de0e707283900f907903c41a00c906302c81600a6050826012c08e,39,0x4f1456290bf252e48449238ae506e24ffc815102320623a64803937e245051c0933947225944b2c961903c2c244ab49550ea3000227884f192802b3445b893f93b413c826cc8ef1349⟩,
⟨897,0x11888a43e010007903c41d00d006783241740b0,5,0x122828bc48449341247⟩,
⟨1057,0x12508903f20fc07c83c41ca0d006482c0142030,74,0x13602bb02d602303a8053907a8586012a81d00cf02a7c63e0ba7159e2a68b149625138c2d4892b8e9924184df89141267183a01f000608cf119c3e4c0af06d42c32514c74b96272c5439909400e6306080e0494f03711aa835486a70d4a06be0d24ad895fa2bee57d8aff15e82baa5700adb12aa1d460004afc95fb068049fc8ef15ee276827904d99349⟩,
⟨1074,0x6b204940fe07e03e419c0cc064826012008902c00c0058020,32,0x4d8190c04607bd0a720f50b0c025503a019e054f8ba7159e2a68b149625138c01f000608cf119c3a8c4d98f932c32514c74b80012692589cb150304⟩,
⟨1174,0x88013c09a0300100044010005,2,0x134008c⟩,
⟨1180,0x24a11203781b40ba050827c12c08e,8,0x218a3d4487c89e313664d24abe9571⟩,
⟨1057,0x9284481f907e03e41e20d006482c0142030,62,0x78b10d11f0012709ef941028184dd09b98e9916a410c87a207d924224c3092a947728b6108474b815e0da8278873215712aee560894015a7205c0e0494f03711aa835486a70d4a06be0d24ad895fa2bee57d8aff15e82baa5700adb12aa1d460004afc95fb068049fc8ef15ee276827904d99349⟩,
⟨841,0x4942240fc83e41e20d006482c0142030,37,0x125528b64830a38123c08424a781b88d541aa435386a5035f069256c4afd15f92bee57d8afd92aa1d460004adb15c02baa57a0aff1280068049fcaf709e413664ed08ef1349⟩,
⟨863,0x9284481f807e83e41e40f107783b41920ba0580284112030,49,0x40602cc125887c8acf15345324a5e101e2c4a58f89239006138c5184907116a27482d4896588f728e048f097f935527bc4aeca4e800c119c4ab49550ea31f24057836a09e413c426cca298e97276839908ef13492bdc0c106a80001⟩,
⟨881,0x9283f01f007e03e41e40f107783241600af05082240d8030,47,0x12581ea14b704aa0d9033c0094153e2e9c5678a9a2c5205b03e79625086427185a9126725d6518431c925524ae491c03e000c119c4ab49550ea31f263e480af06d413c826cc9da161928a63a5c73211de26920c106a80001⟩,
⟨1057,0xd9089283f00fc07c83c81d00e60720224060020,21,0x12a30c6040f431a094229f0566031c8ca12c7c5178a3093492554233c4670ea3136635386a90001⟩,
⟨863,0x9284480f907883401920ba0580284112030,32,0x16a410c8a13926828ee4b2c210923424501f64907037106be4aa87518f9202bc1b50732128018820d0093f95ee13c826cc9da11de26920d246a80001⟩,
⟨881,0xdebe9bb34824a06482a01200890328160074020,15,0x11443a803d42c3009540e814c9136601f000608ce1d460c106a80001⟩,
⟨881,0x364424a07e03e41e20ef07383241640a104481b0074030,52,0x161a2c9c46b09c92a9653cca79063411b027406540ca006e23034b1d162d18f82e9cb149625138c4e989d20b520c72378ca3b8c2b119c4aa87518f931f24057836a09e413c626cc9da161928a63a5cb13962a1cc847789a48c452c6435406a70001⟩,
⟨1074,0x6f5b753af6d6389281fc0fc06b03500dc06c0308134060020,17,0xb0d13822358aa2954b29e653c831a08d8155427406540ca0136623387518001⟩,
⟨881,0x12507e03e00fc07c83c81e20ef06482c81600a104481b0074030,50,0x3a8161802f40740a7594c90864307c5d38a9a2c5218e4b1292ce138c4b609d313a416a4499ca3912eb08420dc400608cf119c4ab49550ea31f263e480af06d413c826cc9da161928a63a5cb13962a1cc83114b190e6323bc4d246a80001⟩,
⟨863,0x49422407c83c41a00c90580284112030,31,0x42fc98c10de257e51809d212cb28e04d5495d8371253c24b01af92aa1d4600044f109e32c084a00620834024fe57b84f209b3276847789a48349⟩,
⟨881,0x1b21d4d89283f00fd07c83c81e20ef076836c1a80d00648284110058,35,0x2b3c54f8e9a170a2744a958efa195258f89b994612b5c569854d12cb257251c097f93de25764ab49550ea30da827904d993b41cc8398c8ef0ba72c523a5c9a48001⟩,
⟨1057,0x24a0f803f01f20f707903c41ac0d406482c014209803701b00b0030,40,0xea058600bd01d029d653242190a9a24ce307ca308639259c4b2c00612aa119e23387518f931f241b504f2161928a6589cb150e642c64398c8ef0ba72c5258944e3015e13663a5c9a48001⟩,
⟨1074,0x6eaf4dd9a412503f01500a104c02400c2030,15,0x5c83a8070d29d6070c322163e00184aa846788ce1d4600044d986d4⟩,
⟨1180,0x37520fe07e02040c2041,3,0x326c4e889d0⟩,
⟨1221,0x69bb3a39a412504a01fc0fc04c02400dc06102780c0052020,21,0xad912a8552c6540ca029e453e03868715055205c895508cf119c3a8c24e0f93136601bc0060001⟩,
⟨1345,0x6ea449412907f03f0060020,10,0x31a14f419503280a7394eb136623387518001⟩,
⟨1221,0x34dd9d1cd209281fc0fc054026012006e030813c060020,4,0x98a1d402a08f93⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨881,0x49422407c83c41b20d006482c0142030,54,0x2428678080c0740b0b9618098a2b3c934147728c210c8a3912fe08420dc4a028ba72c5258944e313a6274842705a9000c255a4aa87518f931f24057836a161928a63a5cb13962a1cc831149400c411cc60d0093f95ee13c826cc9da11de269200041a4835f⟩,
⟨832,0x24a11203e41e20d006482c0142030,26,0x31c9461259c0bd89aa92eb284e0dc41af8349068049fcaf708ce255a4aa875180011f24057836a09e4136647789a493b4⟩,
⟨463,0x12508941f80f907883b41cc0d00648284110030,53,0x750039e05e887c8c1f20402a68b148acf0a8218e480416251d344b3847b89c61df44b609d2109c16a446089bf13dc28e44baca2e800c119e23387c9815e0da827889da161928a63a5cb13962a1cc84778ad806552bf027904d992ad25543a8c0009349⟩,
⟨463,0x92844a0fc07c83c41da0d00648284110030,46,0x20304130a74585c3031618098a2e9c56796292c4a39344e312a327d431145a912fe211e4af08c902f625963a7073001cf119c4ab49550ea302bc1b504f209b327685864a298e972c4e58a873211de00024d24acb95f8⟩,
⟨841,0x12507e036c0f907b03a0142089,13,0x12a320784bf895692aa1d4627904f189b3269235386a90001⟩,
⟨463,0x49422507e03e41e20ed0680324142030,60,0x2972531813601c5090602303a8040602f406dc60f8ba7153458a487c96252040271880413a416a446089ee147225d6150431c945d259c4b2c47b83491aa00c100e7800c119e23387c9815e0da827889da161928a63a5cb13962a1cc84778acb86552bf027904d992ad25543a8c0009349⟩,
⟨841,0x24a10e87e036c0fc07c83a01920a80508240112030,41,0x63429ec32a065014c729920740b0c075002f4307cb149625138c2d4897585410c724b2896712cb0692354000608cf119c4ab49550ea31f261b504f209b32c32514c74b96272c5439900009349⟩,
⟨863,0x49422510e83f01f20f10730324142030,45,0x63429ec32a065014c729920740b0c075002f4307cb1496250a8218e44e312cd21382d48a3912eb28ba003046788ce1f26057836a13b42c32514c74b96272c5439908ef06552bf027904d992ad25543a8c0009349⟩,
⟨463,0x24a07e03e41e20d006482c0142030,54,0x20983e10a741818b0c04c5174e17e456796291f00589472689c625464fa86228b5225fc423c95e119205ec4b2c74e0e6006be0d24ac295ec2be249fc0e788ce255a4aa8751815e0da827904d993b42c32514c74b96272c5439908ef00012692565cafc0340⟩,
⟨463,0x12503e41e20d006482c0142030,18,0x93b945d27524b2c9aa92bb039e1954afc034027684ab49550ea3000227904d99349⟩,
⟨832,0x11284001fa0f807b83c41d00e606c83401780b0,10,0xa01140d250449dc930941728ba5070a4815f3⟩,
⟨841,0x24a08003f41f00f107403941b20d006482c0150030,31,0x5e860507502c30074084c15ed24fe49dca381471183a003046788ce1d4600044d994c929d658f8a518f9202bc5864b0e16272c5458bca520b52⟩,
⟨832,0x12508941fa0f107403981b20d006482c0142030,42,0x38b02b102d60bb8712875208144188b1294a12544508ca09962928ce5174a31834906803a5c03e000c119e23384f209e213c626cca75963e2946073c7c9015e2b2e5728741158c26924aa87518001⟩,
⟨841,0x8941f00e6072036016e048,5,0x1625146858a4a2e9463⟩,
⟨832,0x92844a0fd07883a01cc0d006482c0142030,51,0x5e86050750038a43e46a810f51dfe573c74d95ed280249fc9b8927724c251c07509471183a0d2474c83401d0456c0ac6000c1d2e4aa846788ce1d46000453709e413c44d244d994c929d658f8a518f9202bc5864b0e16272c5458bca5201cf⟩,
⟨863,0x1b50d9083981c8073,3,0x30186150c1a⟩,
⟨881,0x1b2112503f41f00f10768398142048,35,0x29c2858b5202b428d05f28c6e06be0fb8b0c162529422a70b14946728c651c09ef000c1d2e4d2495508cf119c3a8c00089b30da85290b1d94a729925358b1f14a3⟩,
⟨1057,0x4940fd07883981c80d006482c0142030,41,0x6f50e2c30f07128e35068056684e316042c0e2d489960a3425445244a48148f2c4a31b8b14835f28ce518c9550ea3000227904f109e313664d24b1d94a729d658f8a518371039e3e480af0a6e⟩,
⟨832,0x24a07e83c41cc0d006482c0142030,13,0x15ee24fe0d009d7842106e229b87c9015e13c826cc9a481cf⟩,
⟨881,0x1b7d12503e01e40a805082400fe030,31,0xa94037816b0ff61d484e89625171a58a463714a2294226cc0060e97269223389550ea300021b50a7c163e29463e48b0c961c2c4e58a8b1794a4⟩,
⟨1057,0x6f5f4d824a05402840ca030,25,0x2910208250c2858c1705dc0c1c08f830b07dc58603a9161f269201f095508cf119c3a8c4d986d429d605c00060001⟩,
⟨1357,0xdebe7404940a1048020006001c,13,0x10f9038a17843fd961813664d2400608ce1d460004a6494f8⟩,
⟨881,0x24a0f883e01e20e706482c0142030,55,0x1ff08378df3080c01bc22882a30ea015342f5863e0c7827445f416292c4a10840b80c0d2c740dc446c0ca925784624ab715ee2be2003074b9349119e23384d986d429d653e0b1f14a31f240578b0c961c2c4e58a8b1794a428f230ac73012aa1d463a7000093b1⟩,
⟨1057,0x3645a9b12505f82c00ce06601fc0dc020,18,0x55388d60d04274456c8a9f17d02a6856796291d2e4d24b1788d8119c3a8c00089b3⟩,
⟨1379,0xdebe7404940a1048020007c030,10,0x2f5854d0c7c233c4670ea3000226cc36a14f8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨832,0x12503f41e20d006482c0142030,48,0x1320ed42410a9c15a22fa04e885630f68039449603ee2426587cb12842111b032a491e13de18824954a3b8c4524d049fc940037127620d000060e97119c3a8c00086d413c826cc9a494a4297854acaa8163e2946073c7c9015e⟩,
⟨881,0x24a07883a01ce0d006482c0142030,16,0x250051dc1b889e4269218e41a008ce1d46000436a14a3039e3e480af09b3⟩,
⟨1426,0x12503c41a00c905802840c0030,47,0x142c05380b816a42a7074791bb231239703a900d11842519c1b883ee2c30587c9dc163a2c4a31b8b148b8d17ca2fa00060e972554233c4670ea300021b504f209b326925290a6494d629d658f865083402946073c7c9015e⟩,
⟨1493,0x6eaf4d824a07e0284120061,14,0xe188e82c3e4d2400608ce1d460004a6b14f82c7c274065089b3⟩,
⟨1506,0xdd5e7404940fc05082400c2030,12,0xff6070c9a4800c119c3a8c00094f82c7c274065089b3⟩,
⟨1561,0xcdd09282380a104c81f40c201e,6,0x302020b20de4d240060001⟩,
⟨463,0x9281e20d006482c0142030,45,0x146606e246ecb1d13b6086431c463e0619153406ac3de85e22c5258942ea861013a019102c9094219420d00b0c961c2c4e53e0a6b162a2c7c58bca5194a4039e003046788ce1d4600047c9015e0da827904d99349⟩,
⟨832,0x1bd7d646a6f3a224a06601f407e030,10,0x3de81ab2c4e2a68b1509b3001823387518001⟩,
⟨881,0x6b244940f1,6,0x8ef14a414c258bc9a48001⟩,
⟨1074,0x1babd6409281980a104801f40c2030,14,0x1a016250bc417543208ca6119e2338751800113661b50a7c163e⟩,
⟨1426,0xdd5e7444940fd07883241600a104000fc06001c,49,0x1212262a516c61612571cb0581cac514a718143a0c8c48e8223bc39703e98c410ea0039448d07d919520f783de88d80c2c01f000608ce25543a8c000961c2c4e58a836a09e413c44d244d993a12c7c58a454d16252c3e4e640e78371⟩,
⟨1493,0x88014009e0300178080022005,2,0x1da8099⟩,
⟨1074,0x37579d112503c41920b005082000c2030,44,0x9fc41ac26b06270bc00f7820305d50f661f3c31f059202b42b3c54d16252c3e0030b0c961c2c4e58a857e939b29785358a6d063c29f058f836a0e972692233c4670ea3000226cc65084322732073c0af0371⟩,
⟨1074,0x1bab12503c41920b005082000c2030,18,0x8684ff0ff6158cb0c043229f05324b1f13490018233c4670ea3000226cc0af06d4⟩,
⟨1426,0x67404940a1048014007e030,20,0x2c4a58a42bc06480a74043487c906f0c0c185827f93490018233c4670ea3000226cc36a1618⟩,
⟨1506,0x3591976125046419809002800c0040019,13,0x8c153409b0b1294b90af053184d982ed080c01f00060001⟩,
⟨1562,0x6b233a024a066028413009004001840a0030,21,0x15a29a22a70a7985e10c90200887c81c50bc414e800608cf119c3a8c00089b30da8585cb0c0592⟩,
⟨1562,0x6b233a024a067033014209004001840a0030,23,0x29dc05e815a29725344a7a94f30c0c142c3fd906f0b1a186820316172c3026cc9a4800c119c3a8c00086d4⟩,
⟨1587,0x24a039019009e04d01800a4040011,11,0xaec24b02ee00f8233c4670ea3136605ac0060001⟩,
⟨1587,0x6eab37424a074032414209904802000e40610278134060029,30,0xa6894f302b41ff02f004060c663074a308de3205c4270835906f1bb437a400608ce25543a8c00096190da827904f189b32692528c7c91155⟩,
⟨1628,0x36459d112503c41a20c904001c80c20300148080032008,25,0xb050b041604a7406890d160aa4a9394f40506040c4d98e97269223389550ea32c4e58a81b896252c3e05ac0060001⟩,
⟨1074,0x12503c41920b005082000c2030,43,0xaa4a7b14e7297452e024b04060a721970037863318fa2b3c54d16292c4a1d40b0f861a23bc528cb1b043213664d2400608ce25543a8c00096192c38589cb1503711f24057836a0afd27324e6c9d081cf⟩,
⟨1562,0x1ac7070030410e060,3,0x52905f40ba7⟩,
⟨1587,0x34d824a040013c09a03e01800a4040011,10,0x152049605dc26cc03e08ce1d4605ac0060001⟩,
⟨1074,0x9281e20c90580284100030,27,0x1018b0b86330ea44778a51963e0ac61648b0c161f2c4a2b4454e16290c3410c874b800126923e480af06d415fa4e649cd81cf⟩,
⟨1587,0x1a6c125028409e04d01e00c0052011,19,0x142c0818425069a52e024b02ee269201f046788ce1d4626cc36a16182c3e02300060001⟩,
⟨1587,0x358c24a07883381980a10480140078030,30,0x6fa853a0c0c0bb405e826c297858f8a5191de0ea418cc04604062c2e5860b0f962515a22a70b148e9700f800300008f920da827904d99349⟩,
⟨773,0x19d012503c41920b00548284060011,42,0x87c8430060a38d404c8e58299252f0654963e0c84528c8c491de1cb801f000612aa119e23387518f920da827904f193a112b8274430d063312864e6c9cc8afd039e057874b8001269226cc2191618⟩,
⟨1628,0x1ac8ce8092819c0cc050818402200d,10,0x2100a770a161784046008a269200300009618⟩,
⟨773,0xd3665d84940f106482c0142030,33,0x50b020610941a694b804d819701770752060a5860b0f807c0018233c4670ea306e21b5030d0633128610c84d9939b27322bf40e78e9700024d24203015e⟩,
⟨1628,0x1b21d63ea6f34424a08883c41980a102780f0060011,29,0x75000fa1080081850b0bc2477805b0c7d29465344b1f14b8296e52f046788ce1d4626ccb13962a0c343a5c9a4808c15340dc40060001⟩,
⟨1628,0x35379a2cbb09281e20d10648284078030,36,0x29464778b1f075029ac181805b106f0a1614e817702ed04d802f832e09b300f8589cb150f920da818683198afd1d2e4d24567939b01182a689cc837100180004203015e⟩,
⟨1640,0x353797612504401e20d10648284078030,38,0xb1f14d6294602d88ef050a0ea043e483782ee05da181013600be136601f0b0c961c2c4e58a87c906d40c3418cc9cd8afd1d2e4d240460a9a27320dc40060001080c0578b0c065c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨773,0x65d84940f106482c0142030,49,0xe9228ee307c06895f60ea04aec8ef12ce2946539c654163e0c8652e0a5e06682c301970b128305080c003095508cf119c3a8cb13962a06e23e4c7c906d4274225704e8861a0c66250c9cd939915fa073c0af0e9700024d244d98432⟩,
⟨1628,0x1baad9089283f81dc08003f41e40f107403681980c905f02f0138099,15,0x4c98a3090f51bc640a4817109c1bb437a474b934925543a8c00094a3⟩,
⟨1628,0xcbb89281e20e8066032414207e03e018406001d,46,0x141853900de1970b0195cf02d657dc3a812bb23bc4ae4967115529463280654163e29a453580ad01040bf200309550ea300025864b0e16272c543e4c7c9015e0da827904f109e313664d2454d16252c3e5860b0b8371⟩,
⟨1640,0x6b1f34824a04c0240078030014808003e019,16,0x50a53a016014c6096e0c34037816b00f8233c4670ea31366040c0060001⟩,
⟨463,0x4940f106482c0142030,53,0x37a00e201902c2027a092e5440a64963e294647783a80668020613f829c90f920d617482f0065c2c4a587cb0c1617060a27404e8861a0c66250c21913a127364e6457e81cf0da8003074b9349119e2338751800113665864b0e16272c540dc47c9015e⟩,
⟨773,0x1bab12503a01780b00548280102061,10,0x6548e5113a232b04d98e9726924aa87518001⟩,
⟨1074,0x12503fc1e20e805e02c01520a0,7,0x4d807288e9726924aa87518001⟩,
⟨1587,0x334624a07883241780b00548134060019,46,0x3410afd170009c889d135f0c7210c81828aa7025254aca6495a32c7c57c4ac694a32948462474111de1cb8003046712ad25543a8cb0e16272c540dc47c9015e039e4ed42ad061a2c525894b0f96181d2e00049a489b3⟩,
⟨1587,0x19a312503c41920b004e8134060019,52,0x22204ea495915a2228844e899c8ca026bc524c32094a32c6c53d0b1f0283023c0c60037816b0ea018cc2ad01030b1a01f000608cf119c26cc95692aa1d465864b0e16272c540dc47c98f9202bc073c9da861a2c525894b0f96181d2e00048811349⟩,
⟨1628,0xdd56c873a224a0788324132094,13,0xdda26bc524ca51963626924aa87518001276a58a4b12961f⟩,
⟨1650,0x334624a08003c41920b004e826409a030,59,0x2aac6a2868221f62bf45a9063904e419dc30509d129261810654921c17005290723913c227427984d988ce255a5870b13962a06e2073c9da861a2c525894b0f8e97220455a4ab715762c0655a8af7956c2bf45690ab68d031aa04d249550ea3000254acb1f065c204c58607c9015e⟩,
⟨1587,0xcbb89281e20c9058027409a030,63,0x2c3426188d6212e42545a90c250ec201c403486d711ce0af43828c2b18142360a499632137a328465494a426be4d809af0cac0ce45540a75963e0cb805ac3a80dfc204c340c6a805390c66003095508cf119c3a8c4d996192c38589cb1503711f2405780e7861a2c525894b0f96182c2e3a5c0009349⟩,
⟨1628,0x334997712504001f20e80648280030010,10,0x699909c1c300f5029c92ad25543a8c0009349⟩,
⟨1587,0x65dc4940f106482c009a030,43,0xa0c178065c00fa05ac3a811de26bc31f4a51963e29a453580ad009202081780350863300f8003046788ce1d4626ccb0c961c2c4e58a81b88f9202bc073c9da861a2c525894b0f96182c2e3a5c0009349⟩,
⟨1628,0x24a07e83e41e20e806803341600a0,13,0x15ef2b4649fc89d13de26724cbc95692aa1d4600049af1349⟩,
⟨1640,0x375597712503c41920be05e02c0078030,48,0xc0819a029c869f1c94386094b929e25a655acabd925e2b4a5684ad115a0227426cc95692aa1d465864b0e01cf276a186874b800127322a6831994932c6c58a4b12961f26bc1d408ef14a31f2405789a496272c540dc4b0c1617⟩,
⟨1650,0x197712503e41e20c905f82c00fa030,38,0xb314c521382d48a7a12750c20182891a060424384d0c894000c119c4aa8751961c2c4e58a89da9399153418cc1b8935e1284274030d16292c4a587cb0c16171d2e00049a489b3⟩,
⟨645,0xdd565dc4940f106482c00fa030,49,0x71102e40a1409a007600de14e408405e01ffe1b548811030266219a033909d0128401f000612aa119e233875189b318d65864b0e0a6e039e186874b800118fa58a4b12961f26bc1d408ef14a31f2405789a496272c540dc4b0c1617⟩,
⟨1640,0x9282000f90740324140099,9,0xd33213838606a812ad25543a8c0009349⟩,
⟨645,0x6eab2ee24a0788324160030,36,0x23e14e434f866819400a1432e075023bc4d78a5189b300183a8cb0c961c2c4e58a87c98f9202bc073c9da861a2c523a5c000934927322a6831996252c3e5860b0b8371⟩,
⟨1650,0x1bd7cbb89282000f90788324140030,25,0x11f0a721a7c3a8066823bc26cc0060ea32c325870b13962a06e205789da861a2c525894b0f96182c2e3a5c0009349⟩,
⟨626,0xcbb89282000f106482c0130030,44,0x262c496c13915f12b1446e08c48e821cb81d4018c05390d4026cc03e000c255a4aa875196192c38589cb15015e276a186874b800126924e6454d063306e2524ca5206722c7c0a140e796292c4a587cb0c1617⟩,
⟨1676,0x1babcd265dc1820bd030808002800c,3,0x17801ac9102⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1695,0x197712504001e20c905800c004001d,59,0x18103090e472b4a4af074e15ee2bd857c4a31927f24c24f785bd8ca106aa0d5c2f588cf119c26cc95692aa1d464ed49cc94d60d1801a4032025d2c7452843a80e3704e4524ca5206722c7c2a6831981cf00180a1430d16292c4a587cb0c16171d2e0004b0c961c2c4e58a81b89349⟩,
⟨605,0xcbb89282000f106482c0060020,49,0x1001219e38f8abb125b2adc55a8ab490261a06178034f868c00d2019012e800c25543a8cb0c961c276a186874b9349273258e8a508d500ea038dc139000129265290339163e050a073cb148a9a0c665894b0f96272c540dc4b0c1617⟩,
⟨605,0x65dc4941000788324160030,32,0x2b4844e8ab691281a06181035086d50c1409746a8027213664ab49550ea32c325870b13962a06e205780e7861a2c525894b0f96182c2e3a5c0009349⟩,
⟨605,0x32ee24a0788324160030,48,0x2192400471f15762adc55a88130d030c080f5035006a10ab4182821d94930c7252909af936026bc27ac12e828527322a68319861a2c5258949da961f2c30585c4d98e97269223389550ea300025864b0e16272c540dc40af01cf⟩,
⟨626,0x4940f106482c0060021,61,0x9260f6824fc0680c16182e3044184830b28d8311ca7582b5171a58f86508ca929482e245c5135f26c04d78177016b0dac1d48ad20dfc2ada340c8940d500d58181836916182c3e5894b14861a085010ec35386981d2e4d2403e000c2554233c4670ea3000226cc6358f92039e101812e815e⟩,
⟨645,0x4941010788180060020,15,0x18e45c48b8a26be4d804d988ce1d4631acb1296290c343a5c0009349⟩,
⟨1587,0x1bd7d3609283820f206482c013a011,14,0x29d0df3083a55ac8dc15a213664ab49550ea300024d24b0c161f⟩,
⟨231,0x1bab12503c81e20c905802740c0030,47,0x2b4424b02ee24e42a703a913b32bde496c6fe156e2ad855a46818d5001ce070891f8639249644a0958913c227418cc4d9807c0018233895692aa1d46073c203025d02bc5894b14861a1d2e0004142827222044d24a5e163e⟩,
⟨1587,0x24a07982400c0048,15,0x27185130b52294828d05f289b325543a8cb1296290c343a5c0009349⟩,
⟨1695,0xdd509282000f10648280120060,17,0xb52138c07483340a3b294658d84d9800c14dc3e48b1296290c343a5c0009349⟩,
⟨1723,0x1250260120060,13,0x57616a414e84e309b32c30587cb1296290c343a5c0009349⟩,
⟨1747,0x6f5f64224a08003c81b00c90580280132060018005002200c,30,0x4ff8c0d00320c2c06882ee02d658e83a90c6e1a2037f05c68e151a2426cc03e000c119c4ab49550ea32c4a58a430d0e97269253ac6a80001⟩,
⟨1749,0x1bd7da76c84494030014805002200c,14,0x4ff8c0d00320c2c06882ee02d626cc03e000c119c3a8c00094eb⟩,
⟨231,0x4940f106482c00c0030,50,0x7921170247818e47979559243610c871b8e0e1bf237e83a906d5277058e86370b8d2948427036986bb011404102f080e72c7c1a7c31982852c30587cb1296290c3426cc0060e97269223389550ea3000229b87c901cf080c09740af0272⟩,
⟨1695,0xdd5e9b04940f106482c0152030,41,0xd030bc207082f591280c7c44e89af88d82b4655b431c8ca92b1a5638182843223c847a06a9800c1d2e233c46709b3255a4aa87518001039e09c8b0c049301ce101812e815e2c3e4d24a7c163e⟩,
⟨1695,0x6eaf4d824a0788324160030,48,0x28b650ec72c16031c2c5694ad0903f1da644f095b8ca90c8827446560d501bd21c3438b03070a740c200b5841d0ea41a7ca7584932c7c3a5c03e000c119e23384d992ad25543a8c0009349039e101812e815e04e4039cb0c161f⟩,
⟨1695,0x34d824a0788324160030,45,0x64129e832808a202830630040c5a91128023c05ac037853a138c01e83a9066823bc4d7851d94a30d3e5860b0f8e97269201f000608cf119c3a8c00089b32c325870b13962a06e229b87c98f9202bc073c13900e7⟩,
⟨1747,0xcd109282000f907402f81600a004c02400fa07203080f8060020,24,0x25cc2dac89d0b52160844080e8066913860828a6294d129e853cc320800c119e23384d992ad25543a8c0009349⟩,
⟨1780,0xdebec8b58f9a212504001f20e805f02c01400980480184040011,22,0x881113a0bc24b9805c8b6b16a42c240e8066913865358a64800c119e23384d992ad25543a8c0009349⟩,
⟨1820,0x34dd9a212502a013009001f80c0040011,23,0x854a5c94b001165318a618719021a04783f4861609fe234400788cf119c3a8c4d982ed0a7401f00060001⟩,
⟨1747,0x6c8b58f9a212504001f80f907402f81600a004c02400e406101f00c0040011,4,0x19401b4c37a0f93⟩,
⟨1780,0x37afa6e12502a013c09804800c0040019,8,0xea0071408f94c9001823387518001⟩,
⟨1747,0x6c8b58fa6ecd109282000fc07c83a01600a8050026012007203080c0040011,28,0x2e41d4027d01c5021a5314a7a064119401bd02a092b722501b4c0060e9726924aa846788ce1d4600044d996192c383e4c29d071c⟩,
⟨1889,0x3645ac712503f41f20f107403241600a0,20,0x259250ecb0195f8280a5684ad115a0274c4e9089d114426724cbc95692aa1d4600049af1349⟩,
⟨1221,0xdd509283820f10720324160030,45,0x4c5188a2b3c8ca92681cb03a7073012ca28ce4aa875180012c325870b1696180da61d8433411de26bc4d2463e8a3b14dc528c7c916362c52589434f80e704e4101812e81cf02bc589cb1503712b405694af795a3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1221,0x6ea84941c10788324160030,49,0x54102f44b346069472183a1314afc15a22b40003095508cf119c3a8c00089b32c3258707c994932c7458b43a816180da61d84334135e18fa28ec53716362c52589434f80e704e4101812e81cf2c4e58a81b891de29463e480af1349⟩,
⟨856,0xda7092817a09003901840600290100074028011,14,0xa69035800fa1b5404513490018233c4670ea3000226cc7c98f92⟩,
⟨856,0x1b4ecd209281f80bd04c02400e406101800a4040011,21,0x64129e832801418318023c14281ac010822044d2446788ce1d4626cc7c9816b05dc01f00060001⟩,
⟨856,0x375424a0788324160030,66,0xaa5891c29e418986540ca00e2a1ecc154891a061205c83ec86040938150490e112812c244f089d0358098a0bb80b587502c301b4c3b0963a0cd047789af162d18fa28eca5196361d2e01f000608cf119c26cc95692aa1d4600049a496192c38589cb15037114dc3e4c7c901cf080c09740af027201ce58a4b12869f⟩,
⟨1221,0x12504001e20c905f82c0130030,54,0x2108c4524e4496cac50d171a3646247410d5329261d40a52091a24784ce44e8921c276a32a40e2864411e64adc89412b112c23a5c03e000c119e23384d992ad25543a8c00093492c4e58a81b8840604ba057813900e72c52589434f94c92a565540b1f0358⟩,
⟨1747,0x12504001e20c905f02c0152030,38,0x1a0125b0c8832842499316265e44e8ad194932b1a5628a5211891d0447a08ef0e5c119e23384d992ad25543a8c000934906e2073c203025d02bc09c807396292c4a1a7cb1f0358⟩,
⟨1911,0x197608802400c204d0180080010005,4,0x4d8120c0460406⟩,
⟨2003,0xce809282000f106482c0130030,49,0x127f27bc4e6454d077727664bd4af795f82b4a568cad10b520c880bb489d01d00e3814e8249961800f8003046788ce13664ab49550ea300024d24b13962a06e2073c203025d02bc09c807396292c4a1a7ca5e14c92c7c0d6036984c5⟩,
⟨1221,0x9282000f106482c0130030,42,0xad295f1227449fc99793de2732191054d095c0eee24681770750276a1f4c36984c500f8003046788ce13664ab49550ea300024d24b13962a06e2073c203025d02bc09c807396250d3e52f0b1f0358⟩,
⟨1747,0x375624a08083c4060020,8,0xc724d7c9b009b3269223387518001⟩,
⟨2003,0xdebe9bb3a224a0540200040011,9,0x91a0ea026cc03e000c119c4aa87518001⟩,
⟨2013,0x3757a6e12504001f80c9058028013209003080c0040011,26,0xab58df32b4408302e896180fa637e830b12b70176274032206391942003046788ce13664ab49550ea300024d24a6b163e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<88 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x840104020003f007c00f401e003b007400e401c0037006c125801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000a00100010000 else 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a0eee01240240047008c01140220043) else (if page<3 then 0x182030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a02100418082 else (if page<4 then 0x204040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580c90190031c2ea80c6018a031006180c2 else 0x27e04f809e813c027604e809c8138026e04d809a8134026604c80988130025e04b8096812c025604a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e085c08b0115022818500898112022221f4088010f021c0434086010b021404240840107020c04140820103))) else (if page<8 then (if page<6 then 0x2fc336c0be817c02f605e80bc8cdc02f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0ae815c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c029605280a48148028e05180a28144028605080a08140 else (if page<7 then 0x37c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f else 0x3fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf)) else (if page<9 then 0x47e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e0898112822404462bfc11102210440087c10f021d0438086c10d02190430085810a8214042608481088210041e0838106820c041608281048208040e08181028204040608081008200 else (if page<10 then 0x5100a1c143028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c0097c12f025c04b6096812c825804aa0950129825204a20940127824e049a0930125824a049209201238246048809081208240 else 0x5940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af068c0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e029b05340a6414c0297052c0a54149029105200a3c147028d05180a2c1450289)))) else (if page<16 then (if page<13 then (if page<12 then 0x6200c3c187030d06180c2c185030906100c1c183030406060c0818082fe05fa0bf017d82fa05f00bdc17a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb else 0x6b20d5c1ab035506a80d4c1a9035106a00d3c1a702570daa0d341a6034b06883da019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e06940cb4196032b06540ca41940327064c0c94192032306440c8018f831e063a0c7018d834506340c6018b8316062a0c501898312) else (if page<14 then 0x7360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07161ba81c5038907100e1c1c3038507080e0c1c1038006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035e06b81a301ad835a else (if page<15 then 0x7ba0f701ed83da07b20f601eb83d607a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c else 0x83a107020d841a0832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406080a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de))) else (if page<19 then (if page<17 then 0x8b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d04390fa610e021b8436086a10d021987dd08621c70218042f085c10b4216042b085410a42140427084c109421204230844108020f841e else (if page<18 then 0x93c127424d849a0932126024b84950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d else 0x9be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f)) else (if page<20 then 0xa3e147828e851c0a36146828c83ac0a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e0 else (if page<21 then 0xabe15782ae855c0ab615682ac85580aae15582aa85540aa615482a886f40bc415402a7854e0a98152c2a505490a90151c2a30342050815142a205430a84150029f853e0a7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14b029505290a50149c29305250a48148c2910521 else 0xb4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb06f70aea15d02b985720ae215c02b7856d0ad815ac2b505690ad0159c2b305650ac815882b08560))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xbc617842f005df0bbc17742ee05db0bb417642ec054d0bae17582ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a60b4a16902d185a2 else 0xc48188c31106210c40187c30f061d0c38186c30c06170c2c185430986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186021916180430006190bfe17f82fe85fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd433682f485e80bce17982f285e4) else (if page<25 then 0xcc6198833086600cbe19782a086d30cba0a1432d865a0cb2196032b86560ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818c831886300c5e18b8316862c0c5618a831486280c4e09583130625 else (if page<26 then 0xd421a8034f069d0d381a6c34d06990d301a5c34b06950d281a4c349069104e41a40347868e0d1a3634210868b0d141a2434406870d0c1a1434206830d041a04340067f0cfc19f433e067b0cf419e433c05fc1a1419dc5c286760cea19d033986710ce019bc290066e0cd819ac33506690cce19983328664 else 0xdc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d405261b4836886d00d9e1b343660d750d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e82da0d78362035d08790d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a2))) else (if page<30 then (if page<28 then 0xe481c8c39107210e401c7c38f071d0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dec1bd437986f20de21bc037786ee0dda1bb037586e90dd01b9c37306e50dc81b8c37106e1 else (if page<29 then 0xeca1d9036707630ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c3930725 else 0xf481e8c3d103210f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb07750ee81d883b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b38766)) else (if page<31 then 0xfcc1f943f207e30fc41f843f007df0fbc1f703ed87da0fb21f603eb87d60faa1f503e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a5 else (if page<32 then 0x1048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c1a005920ac6201840288041006200840088000ffe1ff83fe87fc0ff61fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e7 else 0x10ba217042d885a10b0215c42b085410a621484288850109e2138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c8418883006b01a7c12e81cf0ce413140af029d105e20b8416882c01ce20ac41508291050209c4130825)))) else (if page<38 then (if page<35 then (if page<34 then 0x113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10f821ec43d087810ee21d84f4887510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c18c886210c2218042f885e else 0x11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e) else (if page<36 then 0x124624884908920123c247448e091b1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11f823e847c88f811ee23d847a88f411e423c047788ee11da23b047588ea11d223a047388fd11ca239047188e211c2238046f88de else (if page<37 then 0x12c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a0933126424c4498092f125c24b4496092b125424a44940927124c24944920f37 else 0x1348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b28964))) else (if page<41 then (if page<39 then 0x13c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a812704e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a5 else (if page<40 then 0x144e28985128a24144628885108a20143e287850e8a1c0c66286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e627c84f889f013de27b84f689ec13d627a84f409e7 else 0x14cc29945320a6314c4298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238294148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0349146628c85188a30145e28b85168a2c145628a85148a28)) else (if page<42 then 0x15522aa05538aa6154a2a905518aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5348a67 else (if page<43 then 0x15d42ba45740ae715cc2b945720ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305650ac915902b1c5630ac515882b0c5610ac115802afc1a18abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa else 0x16582cac5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b0819f42c1c5830b0516082c0c5810b0116002bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aeb)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af85a716bc2d745ae0b5b16b42d645ac0b5716ac2d542b70b5416a62d485a88b50169e2d305a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b3001942cbc5970b2d else 0x175c2eb45d60bab0d762ea85d48ba80c342e985d28ba417462e885d08ba0173e2e785ce8b9c17362e681888b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e) else (if page<47 then 0x17e02fbc5f70bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf else (if page<48 then 0x186630c86188c30185e30b86158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bf917ec2fd01218bf3060a2b2c5f90bf1 else 0x18e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e1b1825ec6268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34))) else (if page<52 then (if page<50 then 0x196232c06578cae195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d19380d0464d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7906be31e063b8c7618ea31d06398c72 else (if page<51 then 0x19ee33d867a8cf419e633c86788cf019de33b86768cec0cda33ac6748ce819ce33986728ce419c633886708ce019be337866e8cd919b0335c66b0cd519a835f06698cd219a233406678cce199a00046660ccb199433246640cc7198c33146620cc3198433046600cbe197a32ec65c0cb7196c32d06598cb2 else 0x1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d111a20343c6870d0d1a18342c6848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e467c0ec1)) else (if page<53 then 0x1af435e46bc0d771aec35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad235a06b38d661aca35906b18d621ac2358058e8d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b else (if page<54 then 0x1b7436e00030db71b6c36d46da0db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e0a562a881ae8d8b1b1436245718d8707aa36186c28d841b0636086c08d801afe35f86be8d7b else 0x1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb)))) else (if page<60 then (if page<57 then (if page<56 then 0x1c7838ec71d0e391c7038dc71b0e341c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc else 0x1cf839ec73d0e791cf039dc73b0e751ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328a611cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d) else (if page<58 then 0x1d783aec75d0eb91d703adc75a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e344874b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d else (if page<59 then 0x1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b2876482ff1d903b1c1800ec61d8a3b107618ec21d803afc75f0ebd else 0x1e7a3cf079d8f3a1e723ce079b0f351e683ccc7990f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c506d98f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c1478202f61e063c087808f001dfe3bf877e8efc))) else (if page<63 then (if page<61 then 0x1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b38f661eca3d9075b0f631ec43d847b00f5f1ebc3d747ae0f5a1eb23d607ab8f561eaa3d507a98f521ea03d3c7a70f4d1e9826fc7a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e else (if page<62 then 0x1f763ee87dc8fb8000609141308fb71f6c3ed47da0fb31f643ec40038fb01f5e3eb87d682f91f583eac7d50fa91f503e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f else 0x1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f187e28fc41f863f087e08fc01f7e3ef87de8fbc)) else (if page<64 then 0x207c40f481e103b207440e481c1037206c3f4881a9034206640c88189030205e40b8816902c205640a88149028204e4098812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148019002200240007ff8ffe else (if page<65 then 0x20fe41f883e907c20f619a083d107920f041dc83a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a64144828104f209c4134826104b209441248241047208c4114822104320844104820103f else 0x218042fc85f10bd217842ec85d10b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e29a885310a52148428c85110a12140427c84f109d2138426c84d1097212c425484a109321244244848108f211c4234846108b211442244f31088210e42188421083210439d08409080))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x220a441088191022202440087f10fd21f843ec5c190f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e021bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431086190c2 else 0x228a19703b09144228645088a09140227e44f889e913c227644e889c9138226e44d889a1133086444c8898912f225c44b4896112b225444a48941127200844988929124224644888909120223e447888e911c2234446488c1117222c445488a111322244444888110e221a4430885910a221244208839106) else (if page<69 then 0x230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45548aa115322a445448a8114f229c45348a6114b229445248a39146 else (if page<70 then 0x239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c48d811af235c46b48d611ab235446a48d411a7234c46948d191a2234246788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188 else 0x241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef11dd23b8476c8ed11d923b0475c8eb11d523a647488e891d0239e47388e691cc))) else (if page<74 then (if page<72 then 0x249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243a487090d921a2432486090b9216242a4850909921224224840907920e else (if page<73 then 0x25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931034724c2498092f925e24ba49701c0925b24b40d2092c125724ac495492a125324a44944928124f else 0x25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad09fa4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b129525284a4c949129125204a3c947128d)) else (if page<75 then 0x26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d80caa4b5c96b12d525a84b4c96912d125a04b3c96712cd else (if page<76 then 0x26a04d3c9a7134d26984d2c9a49348268e4d189a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6098b931526284c4c9891310261e4c38986930c else 0x27224e409c7938e271a4e309c5938a27124e209c3938527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a91351)))) else (if page<82 then (if page<79 then (if page<78 then 0x27a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c427864f089e093c0277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c99392 else 0x282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d5) else (if page<80 then 0x28b25160a2b945628aa514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143c287650e8a1c1436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416 else (if page<81 then 0x29325260a4b9496292a5250a49949229225240a47948e06e25234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a else 0x29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a))) else (if page<85 then (if page<83 then 0x2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da else (if page<84 then 0x2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a else 0x2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b)) else (if page<86 then 0x2bb65768aec95d82bae5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b else (if page<87 then 0x2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e82bce5798af295e42bc65788af095e02bbe5778aee95dc else 0x163e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 33, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank76168]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5601) : wantedMask i=outRhs i := by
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
      · by_cases hh82 : i<5248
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5695, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank75620) j)) : ∀ i<5601, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
