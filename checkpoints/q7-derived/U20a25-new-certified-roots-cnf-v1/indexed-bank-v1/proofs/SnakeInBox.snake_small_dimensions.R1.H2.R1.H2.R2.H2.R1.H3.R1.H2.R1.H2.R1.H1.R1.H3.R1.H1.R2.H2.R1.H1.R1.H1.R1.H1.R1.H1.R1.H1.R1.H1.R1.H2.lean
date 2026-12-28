import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0xe01012f30871b028301804e121001460a0201e00b0c08033906022d30d901803b0c143007025802bf712fad082201f80109020a2a010302030519050a292003060a0e0f1b022d30dd7b085d011807032d30dd0180600117010e08020180401b051f09030c080138010220200202180102300103101002020801023c01031c01030c0408030104b52d31dd431d14040f05070a01060101061ad20202061ad102023c0102202002021c0102300103101002020c010238010318010308080202040402011b028301804e1210010707410a023793010603d2010603ce010603ca010603c6010603c2010603c02010030436bf401424070508040309010205020032c2010101830101019f2de42804d8670501018060100807050201807008040341060102ea010602e6010602e2010602e0403804032106010382010702f6010702f040380403030e070131be0180020201804020100f0503018040201c0303060701018040201008070507010185010231c2018002020189010331ec047c030308047408040331e8060476060406020180402018070302040800,409) else (if page<2 then (0x101002020e0102380103180103080802020602020136d1010703900107038801070384010702fc40201008060107080002e8010702e4010702e0010702dc010702da010702d42010080601018107010180601008070502018060100e04030180601803040180700806014106010180403008070502018040300e04030180403803040180700806012106011f1101061a100611012742180c010180402018070503018040201e0404018040380305018060180601050c070131be047c030201804020100f0503018040201e0404018040300305018060100e0105040701018040201008070306080036835b180c0848060110100202180103080802021c01030c010304044003012d2e2cb74d03a75b20020347143c0c0101b11ab6020201b31ab50202400102200102080102042002012d2e2d8403ab57200466181a0a012d32cf018060170b2d070201e32d319f01e01c0d3720201b251c03180e012d30d901803b061a210615090136a01b043c071905170304140b012d30dd01801f2216220911090101b11ac6020201b31ac502024001023001020801020410020104b52d31be1f241c1c0401170c0b0236bb043c0417210304050f050b00,442) else (0x2004020202020409040001c020100807018106012c940180020101c020100f040301c02018030401c030020501e0100807037e0601018060100807033e0701018060100807050602018060100f0404018060180305018070080703023c0701018040300807031e0701018040300807050602018040300f0404018040380305018070080703021c0701018040201807030e07012d30dd0180370c14210c08022d30dd0180600117010b0802018040201807050602018040201f0404018040380305018060180703020c070101804020100f0306070101804020100f050602018040201f0404018040300305018060100f03020408080010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030130010220200202100102380103180802023e01031e010306021003010c0101380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102301002070400,367))) else (if page<4 then (0x400101300101240101220101100101080101040101020b020032bc0101018060100c030502018060100e04030180601c020141060103ac010503aa010503a4010503a20105039c010503980105300c022220300c02220901018040201c030503018040201e04040180403c0305018060020601c0201c02010908070101804020100e0105070101804020100c03030a0800018001011010020218010308084003012001035919fa02045b19f91e030308023e030120010310043c030138082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020220100202380103180810030140010308020e03014004020202020c0301083802022020020220180202300103101002023001031008080301400103200103211ab20204231ab11e02060501400404090400,309) else (if page<5 then (0x2d440300e0109180701018040201e01050c0701018040201e010906020180403e03050180601e010504080e080001800101700103101002027c01031c01030c044003010180010320023e03012001031001030408380301400102100102042002010818020110300202201002023c0410030140010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c0403014001032001031002020d040001c020100f040301c0201c030401c030020501e0100c03037e0601018060100c03033e07012d32cf0180610f180602018060100c03090602018060100f04040180601c0305018070020601e0100c03030638070136ab010702ea010702e8010702e2010702e0010702da010702d840300c0309180701018040201c03030e07010180402003050180411f1c03090602018040201f04040180601c03030608070101804020100f03020c080001800101600b0200,353) else (0x18040300f03021c0701018040300f03060602018040300f0505030180403f03050180700f030204180701018040201f03020c07012f2d8402ab0801d80810070508056f0c02018040201f03060602018040201f0505030180403f03050180601f030204081008000180010160200202700103101002027e01031e01030e024003010180010320010310043c03010180010320010310010302080202040438030140010210010202200201081802011030020220200202201002023e0210030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100103020e020f040001c020100e01057c070101c020100f040401c0201e030501c030020601e0100e0105047807012d30b51b01fd0180540c1001130a02018060100e01053c0701018060100e01090602018060100f04040180601e0305018070020601e0100e01050438070136a9010702e8010702e6010702e0010702de40300e0109180e0800,370)))) else (if page<9 then (if page<7 then (0x801010401010213020004b00180020103a6010503a00105039e0105039801050394010503900105180402422018040242090102e4010602e2010602de010602d8010602d4010602d0403804032112070001800101101040030120010310023e03012001031004020202023c03012001031008020202060202040438030120200202301020030140010310021e030140010310041c0301400103100802020206020204041803011030020220200202200103101010030140010320020e030140010320040c030140010320080202020602020404081104002d31b902022f2d8602032f2d8404b30180040101c020100f03027c070101c020100f0306060201c020100f05050301c0201f030501c030020601e0100f030204780701018060100f03023c0701018060100f0505030180601f03050180700f0302043807012f2d8401a95a3001900a0c09140c05020305190f034631101500,343) else (if page<8 then (0x2b2010702ac601806011130070136a1360721011907210801018040380601051c0701018040380601110602018040380704040180403e0305018078020601c0380601050c10070131f104b03d180a1622090801018040201e0105041608000180010160010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202040402014002021504002d2c890180030102da010602d6010602d4010602ce010602ca010602c8380403037e06013683010702c4010702be010702bc010702b6010702b2010702b0601804031130070136e3010603a2010603a00106039c0106039601060392010603903804060e1006012d30dd018708022f21180b09012d01f92d30dd18010c351e01182602081f18020a12012c01e32d01f95b2ca75d03c3010c13221e01040212110a2c01e32d01f95b2ca75d01a7029c0d1341090f0b03180307161014091701018040201c03030607012d30dd0180370c142107032d30dd0180370a1f180a080201804020180703021408002f33f10201c104010180010160010148010144010142010120130200,421) else (0x83802022020020220180803014001032002060301400103200402020202041904007131e102022d31df02022d31dd0180030101c020180703027c070101c038020501c0201807030e060201c020180705050301c0201f030501e0180703020c7007012d2fdd01c02018030c0a6f0901018060180703023c07010180601807030e060201806018070505030180601f03050180780703020c30070102d0403807030e10070137040c04080703020c640c0b017331db02042f31d9047c0402018040201f0302041808000180010120010208010202400201103002014040020278010338082003010180010340010308041c03010180010340010308100202040c100301200103081802023e020803014001032001030204040301201e02023808020238010318010302060217040001c020180601057c070101c0201807040401c0201e030501c038020601e0180601050c7007013681010702c2010702bc010702ba010702b4601806011130160800,367))) else (if page<10 then (0x1c0402023e01031e01030202018003012001020401020240020110300201400102402002020401020220020108180201403c020220200202600103201c02023e01031e02040301403e020220200202600103201e02023c01031c0402027c01033c01031c02021b040004b1010101c0201c03040401c0201e030501c03c020601e01c0201090870070135fd010702be010702b8010702b2010702ac010702a8601c020111300701369d010702dc010702da010702d6010702d2010702cc010702c8403c0201091807012cd6067a030201cf27e20604bd06067406061a0a00018001011808400301338701f80a023c5f060320010308023e0301338701f80d3b5f050320010308043c030120010308100202020e0202040c30030140010208200201021e02011010190300,298) else (if page<11 then (0x21e02030134eb3f0404397f050418011f0b00453287020217328502025b31d70180030101c0201e01050478070101c0201e01050c060201c0201e0109050301c0201f030501c03e020601e01e010504087007010283111e0f01090503066a0a010180601e0105043807010180601f030501807e010504083007010180403e0105041807010180403e01050c06020180403f030501807e01050408101e08000180010133af01fc0d375b05031c0440030120010304023e03012c2c01b72fa85d03c3160a20060217360a0a3a100134af01ff12160402200103040838030120010304100202020e0202080830030101ff120a2024050140010204200201021e02011010020120200403014001032002021d04007131dd02022d31db02022d31d90180030101c0201c03030678070101c0201c03030e060201c0201c0309050301c0201f030501c03c020601e01c0303060870070104892d2eab02ca0d1225021a02050f0e600e010180601c0303063807010180601c03030e06020180601c030905030180601f030501807c0303060830070102da010702d8010702d4010702d0010702ca010702c8403c03030e101c080003af0102202002023c0401801b0400,448) else (0x1800103200802020206020204043803010180010320100202020e0202040c020208083003014040020220202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040001c0201f03020478070101c0201f03020c060201c0201f0306050301c0201f05040401c03f020601e01f030204087007010180601f0302043807010180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007010180403f0302041807010180403f03020c06020180403f030605030180403f05040401807f020601c03f03020408102008002d2eaa0390019c0401018001011e0240030133ad01fe0d355f050320010302043c0301200103020838030120010302100202040c0202080830030134ad01807e150a202207013e0220030134ad018001850e0a23060234ad018001930a20031f070102041c030140010302081803014001030210020208081003012020021f0400,377))))) else (if page<18 then (if page<15 then (if page<13 then (0x40010308040c0301041ad00202041acf020240010210010230080202020802013b1a9602043d1a95043c040230100202300e02023808020238010308060203010180403008060127070001c03008060101810601432ce70180030101c0300807040301c0300e030401c038020501f00806012160060135f1010702b2010702ae010702a8010702a40107029c7008060121200701018040380601050c2608000180010150010108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040002ca010502c8010502c2010502be010502ba010502b83804030181050135f3010702b4010702b0010702aa010702a6010702a2010702a070080403212007010180403008070302240800018001010180010320023e0301018001032004020202023c210400,314) else (if page<14 then (0x2d32a502022d32a3020245328f0180030102c2010702c0010702ba010702b8010702b2010702b0300c0309186007010180700c0303063807010180700c03031e06020180700f030501807c0303061820070171308f01c03f0505170f5112022c0c0001800101080840030110010308023e030110010308043c030110010308200202021e0202041c20030140010208100201020e02010838020230100202300808030140010310020603014001031004042904002d32a902022d32a702022f32930180030101c030080703027c070101c0300807031e060201c030080705050301c0300f030501c038020601f0080703021c6007012d31db380401050203190c015f0c01018070080703023c07010180700807031e060201807008070505030180700f03050180780703021c2007012f32a502042f32a3047c04022f30a701f0080406021c5c0902018040300f030204280800018001013c1a9802023c1a97020210010208010202400201202002014040020278010338081003010180040c270400,386) else (0x1f00f030204186007010180700f0302043807010180700f03021c06020180700f030605030180700f05040401807f030204182007010180403f03020408300800018001010e024003013c010110010302083803011001030220020208182003013001023e021003010c010140010302080803013e0102301002020e022f030001c932d302024332d102024332cf02026f32a1020201cb2e980203452e960203712de804b90180040102c0010702be010702b8010702b6010702b2010702ac300e0109186007010180700e0105043807010180700e01051c06020180700f030501807e010504182007010180403e010504082e0800018001010c044003013e0101100103040838030110010304200202081820030101891ac60202018b1ac50202400102300102041002010e01012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c040201022d020001df32bf01802c0400,352))) else (if page<16 then (0x83802023e0208030101807f060e2a03070701020404030140010208010278060237040004b1010104b00180020101c0380601050c70070101c0380601051c060201c038060111050301c03807030501c03e020601f80601050c1060070101c0380601052b51070101f80601050c30060101f80601051c050201f807020501fe01050c102006010a35030205051219470a360b00018001014201014001010a0101400102040802010601014040020278010338080202040433030004b00180020102bc010602ba010602b6010602b0010602ac010602a838040321603207000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c020208182003014040020210301003010180010340020e0301018001034004020202020c03010180010340080831040001c0300f03020478070101c0300f03021c060201c0300f0306050301c0300f05040401c03f0302041860300800,357) else (if page<17 then (0x1807c0309040401ff0306081020060134af018001910f07193c0700018001017c0402027e0103020240030130010104010302202003013c01023e0204030104023b030004b00180020102b4010702b2010702ae010702aa010702a4010702a03c020109186007012c02a4201c030914020a580a0101807c0201090830070101807c03030501807e020601fc0201090810203a0800018001013c010108100202020e30030108200202021e20030140400202380802010180020603010439020004b00180020102b63807030e106007010180780703020c3007010180780703021c060201807807030e05030180780705040401807f03020c102038080003af01023808020206020180030140010308047c030140010308100202040c70030140010308010302200202041c020210106003010602400301080103021030030108010302200202101020030134ad01807e1514050334ad018001930a0a160a0701403808370400,358) else (0x34af01807c0c092a0601021e0202041c020208180202101020030101ff09090f040201ff120a051b41060004b101010187338302022d338102022d32ff020201892ed602032f2ed40203019d2de404ab0180040101c03f0302040870070101c03f03020418060201c03f030e040301c03f0306040401c03f05030501ff030204081060070101991629050202180f074a0a010a0c2905020305120705030703470e0101807f0302040830070101807f03020418060201807f03020c050301807f0306040401807f05040810204008000180010102043c03010404380301040c02020808300301041c020208180202101020030140400202023e023f040004b00180020101c03e0105040870070101c03e01050418060201c03e01050c050301c03f020601fe010504081060070101807e0105040830070134ad019d02401f152d070101807e01050418060201807e01050c050301807e0109040401807f05040810060234ad018001880b0d203e07000180010104023e0301380101020e3003011010200301404002023c040201018001034002023d040002a8010702a23c03030e1060070101807c0303060830070101807c03030618060201807c03030e10203c0800,451)))) else (if page<21 then (if page<19 then (0x18010308010302060203010180601008060147070001e0100806010181060101e0100807040301e0100e030401f008060141400601018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101806010080403060120010310010308020245040001e0100807040201e0100c030301e018020401f0080403018105012d32cf0180600b0c05060802018060100c0303060701018060100807030244080003af0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030102023c0301020602020404380301020e0202040c0202080830030101ff040e2a410500,329) else (if page<20 then (0x4010202100201602004030160200202700103101002020c01030202024b040001e0100c03040301e0100e030401e01c020141404a070001800101080820030110010308021e030110010308041c030110100202180810030120010308020e030120010308040c0301081802021010020210010308080803012001031002060301200103100402020202044904001733bb02025b33a702022f33a50180030101e010080703027c070101e0100807033e060201e010080705050301e0100f030501e018020601f0080703023c400701018070080703021c0701018060180703020c0701018060100f0302044808000180010110010208010202200201200102080102021002016020020270010310100202100802027e01030e0208030101800103200103100404030110100202100e0202180103080802470400,314) else (0x4b101012d33cf02022d33cd02024333b50180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e010504384007010180700e0105041807010180601e010504084e080003b20102039a010202fd0102101002021c01030c040180030120010310027e030120010310010304087803012001031001030440020208384003012e522e03010c042003011001030408180301600103101002021c0410030120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae04012d33d102022d33cf02024333b70180030101e0100c03030678070101e0100c03033e060201e0100c0309050301e0100f030501e01c020601f00c03030638400701181b03d12e04010180700c0303061807010180601c0303060807012f33cd02044533b5027e024c06000180010120010120104b0300,352))) else (if page<22 then (0x2a4010702a00107029c010702960107029201070290780403030e1007012f33f302042f33f102047133ad027e025406000180010110021e03011004020202021c030110080202020602020404180301602002022d30b51b02ff5219060210101003010180010320020e0301018001032004020202020c030101800103200802020206020204040851040001e0100f03020478070101e0100f03023c060201e0100f0306050301e0100f05040401e01f020601f00f030204384007010180700f0302041807010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f0400,320) else (if page<23 then (0x200206030101800103200402020202045904002d2ec50180030101e0180703020c70070101e0180703023c060201e01807030e050301e0180705040401e01f020601f80703020c304007010180780703020c1007012f2ec1047c045806000180010106022003011c01012c2c01b72fa8104d03d929074f140b01080103021010030134ad01807e06010b0d0a08011801021e020803010401011e0102338701f80a023c57060301e32f32ed0a023c1807030f260b031808020206025703002d33f502022d33f302022d33f102026f33ad0180030102ba010702b4010702b2010702ac010702aa010702a4180601113040070101f80601050c1056070001800101080102042002011e01012c2c5b308404b67f160701101002011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204040201025502002d33f702022d33f502022d33f302026f33af0180030102bc010702b6010702b4010702ae010702aa010702a8180403113040540800,379) else (0x1b6b01e01f05043813131a0a0101807f03020408106008000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001e01e0105040870070101e01e01050438060201e01e01050c050301e01e0109040401e01f020601fe010504083040070101807e01050408105e08000180010104021e030104080202020618030104100202020e0202080810030160200202041c040301018001032002025d040001e01c0303060870070101e01c03030638060201e01c03030e050301e01c0309040401e01f020601fc030306083040070101807c03030608105c08005b2eaa03f00301018001012f33f1027904017c04020202022003011801011c01021e020403011e01021c04020202025b030004b00180020102b6010702b0010702ae010702aa010702a4010702a01c0201113040070101807c02010908105a08000180010108021e03010804020202021c030108100202020e0202040c10030160200202081808030101800206590400,375)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x1800101080102041002010e01010801020c040803010601016f19e802077119e7086806020e07020c01020808020204040201026502001734c102022d34bf02022d34bd02022d34bb0180030102bc010702b8010702b2010702ae010702aa010702a808040321204007012f34bd02042f34bb02042f34b9027e040203a6010403a20104039c010403980104039401040390010408040272080402640800038f010203860180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030102021c0301020602020404180301020e0202040c02020808106104000b0486020104b00180020101e01f0302040870070101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204083040070135ab0d12030e03111c241c600b00,332) else (if page<26 then (0x1f00e01050438060201f00e01051c050301f00f020601fe0105041820406e08000180010104020e0301040802020206080301040c0403011002026d040001f00c0303061860070101f00c03030638060201f00c03031e050301f00f020601fc0303061820406c08006f32e602016f32e40201712de804fc0301018001012c2c5b2d2fd704b67f070171329402022c2c5b308404b62f500701019f32c4200301100101080101040101026b020004b001806a03000180010108020e03010804020202020c030108080803011002060301100402020202046904006f2ee50202592ee30180030101f0080703021c60070101f0080703023c060201f00807031e050301f0080705040401f00f020601f80703021c20406808000180010106021003010c01010801020e020803010401010e010208080202060267030034d701022d34bf02022d34bd02022d34bb02022d34b90180030102ba010702b6010702b0010702ac010702aa010702a4080601212040660800,372) else (0x1fc0201090810600701181b02ff52040101fc0201090830060201fc03020601fe0109081020407a0800018001010202047904001735990202358701022d3585020230da01032f30d804ab0180040101f80703020c1060070101f80703020c30060201f80703021c050301f807030e040401f80705030501ff03020c1020400701338701f80d12291f21070134ff0d12291807050d0f780a000180010102060277040001f80601050c1060070101f80601050c30060201f80601051c050301f807020601fe01050c102040760800018001012c34fe023e04022c34fe10304c050104020603010401021a9001081a8f023e3c020402040801080202750400432fc90180030102b4010702b0010702ac010702a6010702a2010702a00403030e106007015b2fab067a06740600018001010801010401010273020004b001807203000180010102020c03010206020204040871040004b00180020101f00f0302041860070101f00f03020438060201f00f03021c050301f00f0306040401f00f05030501ff0302041820407008000180010102040c03010404080301020e026f040001f00e01050418606e0800,428))) else (if page<28 then (0x221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202010401170303010d040101870a00039c0103039801030394010303900103038c0103038808040186040001800181020030810180020101ff030204081060070101ff0302040830060201ff03020418050301ff03020c040401ff0306030501ff0504081020400180080001807f020035ad01022d35ab0180030101fe010504081060070101fe0105040830060201fe01050418050301fe01050c040401fe0109030501ff0504081020407e080001807d020035af01022d35ad0180030101fc030306081060070101fc0303060830060201fc03030618050333af01fc0d17040301fc03030e040401fc0309030501ff0306081020060233af01fc0d261140060133af01fc0d12251f210701338f029c0d262d07030e0c0901338f029c0d262e0603050a0b0a0135ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b0400,424) else (if page<29 then (0x1030020220100202380810030140020e03014004020202020c03010838020220200202200103081802023001031010020230010310080803014001032001031002060301400103200402020202040189040001c31d100f030601880700018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003012001023010020238010308080202221ab60203221ab502033e01030e0103060220030101b001c3320a0403010c12200307181808013f050507010f010513090130010220200202100102380103180802023e01031e0103060210030102a937040c0c0703020d09010c010138010220200202180102300103101002020801023e01031e01030e020803010401013e0201870300,286) else (0x101002021c01030c0440030120010310023e0301200103100103040802020206380301400102100102042002010818020110300202201002023c0410030140010320010304020e0301400802020206080301043c020220200202201c020230100202300103100103040c040301400103200103100202018d040001e0100c03030638018c080060010140010130010124010122010110010108010104010102018b020002c4010502c2010502bc010502ba010502b4010502b0300c0222050101b001c0201e040401c0201c02010908018a080010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c01890400,274)))) else (if page<33 then (if page<31 then (0x2b8010502b6010502b0010502ac010502a81804024201920600101040030120010310023e03012001031004020202023c03012001031008020202060202040438030120200202301020030140010310021e030140010310041c0301400103100802020206020204041803011030020220200202200103101010030140010320020e030140010320040c03014001032008020202060202040408019104001e01030e0240030120010310010302043c0301200838030140010210010202200201081802011030020220200202201010030140010320010302040c0301200802020404080301023e020220200202200103021e020230010310100202300103100e02018f040001e0100e01050438018e0800,273) else (if page<32 then (0x10100201083802022020020220180803014001032002060301400103200404019904002001020801020240020110300201380820030140010308041c030140010308100202040c10030120200202200103081802023e02080301400103200103020404030120200202201e0202380802023801031806020197040001c0380601050c100196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202040402014001030802020195040002ba010602b8010602b4010602ae010602aa010602a83804060e100194070060010148010144010142010120010108010104010102019302002d31b5020102be1804024201920600,270) else (0x2043c0301200103020838030120010302100202040c02020808300301202002023e022003010390010202041c0301400103020818030140010302100202080810030120200202021e02019f0400029a010c132220019e07001c0440030120010304023e0301200103040838030120010304100202020e0202080830030140010204200201101002012020040301200202019d04002001020401020240020110300201400102040102022002010818020120200202201c02023e01031e0204030120200202201e02023c01031c0402023c01031c0202019b040003b1019a0200180840030120010308023e030120010308043c030120010308100202020e0202040c30030140010208200201021e01990300,274))) else (if page<34 then (0x30080803017d19d202037f19d1020340010310020603017d19d202037f19d1020340010310040401a904001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020238010308060201a7040050010108010204400201202002011801011401010e0101400102380102040802010c1ad802020c1ad702023c0102380802020404020140010308020201a5040020023e030102023c03012008020202060202040438030120100202020e0202040c02020808300301202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f0302040830070101c03f030204081001a008001e0240030120043c019f0400,285) else (if page<35 then (0x1008020202060202040438030110200202021e0202041c02020818200301103010030140020e03014004020202020c030102060801b10400441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010140010302080803013e0102301002020e0201af03000c044003013e01011001030408380301100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c0402010201ad0200080840030110010308023e03014519d202034719d1020310010308043c030110010308200202021e0202041c20030140010208100201020e02010838020230100801a90400,276) else (0x20e0202040c02020808300301021e0202041c02020818020210102001c1040003b101c0020002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe010c152001be060004023e0301380101020e300301021e2003013c04020140020201bd0400020240030130010104010302202003013c01023e02040301040201bb030001fc02010908102001ba08003c0101020e300301021e02021010200301380802010401b9020006024003010801030210300301080103022002021010200301083802023e020803014001030204040301400102080201b7030003b101b602004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c01b10400,298))))) else (if page<42 then (if page<39 then (if page<37 then (0x80820030110010308021e030110010308041c030110100202180810030120010308020e030120010308040c03010818020210100202100103080808030120010310020603012001031004020202020401c90400100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e02021801030808020218010308010302060201c70400100102080102042002012001020801020410020110100202100802021c01030c04080301200103100206030110100202100c020218010308080202180103080103040404030120010310010308020201c5040002023c03010206020204043801c10400,255) else (if page<38 then (0x80102042002011e0101101002011801021c040803010601011c010218080202040402010201d502002d33f30201d4040010021e03011004020202021c030110080202020602020404180301101010030120020e03012004020202020c0301200802020206020204040801d104000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b101ce02000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030120010310020201cd0400181b02d12e01cc0500200101200102040102021002011010040301101002021c0402020c010302020201cb0400,281) else (0x80102041002010e01010801020c040803010601010c010208080202040402010201e5020002be010402ba010402b4010402b0010402ac010402a808040201e4050002021c0301020602020404180301020e0202040c020208081001e104000b038601e0030002041c030102080202040418030102100202040c02020808100301021e0201df040004021e030104080202020618030104100202020e100301041c04030120020201dd040002022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020401d9040006022003011c010108010302101003011801021e020803010401011e010218080202060201d70300,288))) else (if page<40 then (0x28501010281010101fd010101fb010101f7010101f302910200028701010283010101ff010101fd010101f9010101f3028f0200028901010281010101ff010101f9010101f7028d0200028d0101028501010281010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f504000801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04001001010801010401010201eb020008020e03010804020202020c0301080808030110020603011004020202020401e9040006021003010c01010801020e020803010401010e010208080202060201e70300,300) else (if page<41 then (0x1dd010101d9010101d3010101d1010101cb02b7020001e5010101e3010101dd010101db010101d7010101d302b1020035ae010101ed010101eb010101e5010101e1010101df010101db02a9020001ef010101ed010101e7010101e3010101e1010101db02a7020001f5010101f1010101ef010101eb010101e7010101e302a1020035b8010101f7010101f3010101f1010101ed010101e9010101e3029f020035ba010101f9010101f5010101f3010101ef010101e9010101e7029d020001fb010101f7010101f5010101f1010101eb010101e7029b020035be010101fd010101f9010101f7010101f1010101ef010101eb0299020001ff010101fb010101f9010101f3010101f1010101eb0297020035c602910200,278) else (0x1b7010101b1010101af010101ab02d9020001c7010101c1010101bd010101bb010101b7010101b302d102003588010101c9010101c3010101bf010101bd010101b9010101b302cf0200358a010101cb010101c5010101c1010101bf010101b9010101b702cd020001cd010101c7010101c3010101c1010101bb010101b702cb0200358e010101cf010101c9010101c5010101c1010101bf010101bb02c9020001d1010101cb010101c7010101c3010101c1010101bb02c7020001d3010101cd010101c9010101c5010101c1010101bf02c502003596010101d5010101d3010101cf010101cb010101c7010101c302c1020001d7010101d5010101d1010101cd010101c9010101c302bf020035a0010101df02b70200,278)))) else (if page<45 then (if page<43 then (0x19d0101019901010195010101910101018b0101018702fb020034de0101019f0101019b01010197010101910101018f0101018b02f9020001a10101019d0101019901010193010101910101018b02f7020034e6010101a7010101a30101019d0101019b010101970101019302f1020001a9010101a50101019f0101019d010101990101019302ef020001ab010101a7010101a10101019f010101990101019702ed020001af010101ab010101a5010101a10101019f0101019b02e9020034f6010101b7010101b1010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a302df020001bb010101b5010101b3010101af010101a9010101a702dd020001bf010101b902d90200,278) else (if page<44 then (0x1870101018101017f039d020001930101018f0101018d010101890101018301017f039b02000195010101910101018f010101890101018701010183039902000197010101910101018b010101890101018303970200019d0101019901010195010101930101018f0101018b03910200019f0101019b0101019701010195010101910101018b038f020001a10101019d0101019901010197010101910101018f038d020001a5010101a10101019d010101990101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018302ff020034da0101019b01010197010101930101018f010101890101018702fd0200,276) else (0x5303c902006901016301015f01015b01015901015303c702006b01016501016101015d01015901015703c502006d01016b01016701016301015f01015b03c102006f01016d01016901016501016101015b03bf02007701017501017101016b01016901016303b702007d01017b01017501017301016f01016b03b1020001850101018301017d01017901017701017303a9020001870101018501017f01017b01017901017303a70200018d01010189010101870101018301017f01017b03a10200018f0101018b01010189010101850101018101017b039f020001910101018d0101018b039d0200,232))) else (if page<47 then (if page<46 then (0x3f01013901013701013101012f03ed02004701014301013d01013901013701013303e902004f01014901014701014301013f01013b03e102005101014b01014901014501014101013b03df02005301014d01014b01014701014101013f03dd02005701015101014f01014901014701014303d902005f01015901015501015301014f01014b03d102006101015b01015701015501015101014b03cf02006301015d01015901015701015101014f03cd02006501015f01015b01015901015301014f03cb02006701016101015d01015901015703c90200,214) else (0x1804e702002604cb02003501012604ca02000204af02000204ab02000204a702000204a3020002049f020002049b02000204970200020493020002048f020002048b0200020487020002048302002f01012701012301011f01011b048102003101012d01012901012501012101011b03ff02003301012f01012b01012701012101011f03fd02003501013101012d01012901012301011f03fb02003701013301012f01012901012701012303f902003901013501013101012b01012901012303f702003f01013b01013501013301012f01012b03f102004101013d01013701013501013101012b03ef02004303ed0200,240)) else (if page<48 then (0x2b359b02002d01012b34ef02002d34ed02002b34c302002b34c102004334bf020041348102004133ff02004133fd02001533eb02002b33d102004301011533bb02001533a502002d33a302002b32f902002b32f702005932f502002b32c902001530b702002b2ff102006d2fc90200152df7020030dc01012d30da02012d30d802014330aa06a3030030b201012d30b002012d30ae02012d30ac06a1030030b801012d30b602012d30b402012d30b20201712ffc08030130b001022f30ae02022f30ac02025b2ffe06069b0400309b08069a03002d2fe602012d2fe402012d2fe2069103002d2fec02012d2fea02012d2fe80201019b2ef802012f2fe402022f2fe20202019d2ef206068b04002d29ac02015929a805ef030001872ed802012d2ed602012d2ed4020101b32de405eb030001c92e9a0201432e980201432e9602016f2de805e703004528e80605e304002d2d8605c30300,343) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d302002b36d102002b36cf02001536bd02002b36a502002b36a302002b36a102002b35f902002b35f702002b35f502002b35f302002b35cb02002b35c902002b35c702002b359d0200,95))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773).symm
def seedValue (i : Nat) : Nat := bankIn (if i<3091 then i else 0)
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
def s0 : Store4 := build4 6 seedValue
theorem seedInit (f : Nat → Bool) (h : ∀ j<3091, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨459,0x37afbabd646a6f3459471900b9858610007983801800b8050027c10e07c03d01e40dc06102b810403a014,32,0x16420fc05db03f70396083811181c7046a07300e684640b580b6416e047c0b4a107c5068a4e159a278446487c10f920a74133080c04c62ef047c029a⟩,
⟨3091,0x37afac8d4de68b2eb9471730b0c1ec0c005c02c814009f04c021c10006102b810403a005,30,0x5db0ae616421cac38103f003160fdc287802201ca08381ec0464054402a80e382d905b801001258242046a28345270bee0558010c14e829a⟩,
⟨3092,0x375621c08003e41e60dc06682e014009904b021c0f8078,17,0x65412b0198c37d86fa0dae1ac83670b9f17262dd44de89c613c027844f106d9⟩,
⟨3093,0x3539a6dcbb651c586099044821c0c2051,5,0x1a609ba062c37d86f4⟩,
⟨3094,0x65db28e32016184001fa0fa07a037019a0b0050027c11008703e01840a2049,11,0x2e905dd86d715d6256039587020d16062c27381a6⟩,
⟨3095,0x2000f907983601700a004c8258110078,8,0x17742bd45cb82320d6227804f0824f⟩,
⟨3092,0xdd5eb234db976ca38c8058616008003e41e60ea07002e81700a004f826411408704001f00f006102f016004001d,25,0x7510f581eb8345818b182c139c0d304dd100c305c60a8bb61828143c15105ee05c00b884f009e217f8300036c870d⟩,
⟨461,0x6b235379a2cba899c23010007f83cc14009f04381840be057020808003c014,5,0x1cd10680fe846583f8⟩,
⟨3094,0x4700c204d01e008003a005,5,0x106054400d01560043⟩,
⟨3096,0x6f5f6ffac8d36e68b2eb9471730b0c2000f607a03801800b8059028013e08704001840bc05c02b810403a005,8,0xb4c1c341710c1315262ff0600029a⟩,
⟨3096,0xdebeeaf6ffac8d36e68b2eb9471900b9858627f08003e81ec0f407003581a80c005c02c814009f04381e00c205c02b810403a005,38,0x2da86f60de81ac42d3818617262d745730bb6174a1b804b3083c0d161b8823d847e18301ed40c5813a007004185f702ac0086143c60b029a053a28685fe06b70a8c14fc3838959⟩,
⟨3097,0x375632008003e81ec0f406e033c19a09f04081f00c2041,13,0xbb6174a2e7c37006d712cc256041e068b0dc411ec23f06d9⟩,
⟨3096,0x1bd7dd5edff591a6dcd1651c6402e616189fc2000f307503801800ba05c028013e08a04381f00f006102b810403a005,28,0x182816983868c13183217b860c054612b214fc549897d131027804f089e211921f043e48c0017dc143c60b029a053a28685fe06b7⟩,
⟨3091,0x6f5f757b7fd6469b73459471900b9858610007983a81c00c005d02e014009f04b022810e08003e01e00c205e02b810403a005,14,0x60a05a618262a4c4f009e111921f043e48bfc18002fb814d06b7⟩,
⟨3092,0x1bd7dd5eb234db9a2cba8c802000f907983341700a004f825810e08103e01e00dc06102f01740ae04a02080e0040014,19,0x305c40306fb09ba072025f021f096e14f460c85690bdc283453a89e013c227885fe0c00⟩,
⟨1741,0x3757b7fd6469b42c010007f83cc1c00cd05f02e014009f04c825812208703e01e00c205e02e015c04001e,19,0x14f4271883c09ba0ae04030b03182e2ed816f06f40d9a16984f009e117f8300035b8702⟩,
⟨459,0xdebeeaf6ffac81900b0c2000ea07003001740b803581840ae01d,67,0x10012582350d9a062c01c0c141826073441a071008020fe846583f80a0e306035b81cb054e28345498acd0ccc19a0280866e00c22f005f70bf00cd2005c1560043053e2b1815d82661018098c5de08f80ce02f202878c1605340a74239801417fc300050d0bfc178e19bc5f687c101ee04003e486900cce2f9c2190438⟩,
⟨461,0x334597517304601f20b9030815c040014,7,0x8380e4023507ee20084668426⟩,
⟨75,0x6f5f757b7fd640c8058610007503801800ba03581840ae01d,70,0x1fc020e0a0e072011a8959039820f040a05fd11d8119016c82dc0b5811f035b81cd174a2ed85cf804b11b010980e58c1605760a7c14d0266053a010c1560a0d143429385630acd0ccc19a05fe0bc70cdc01845e00bee17e019c05e40669002e0050239866f17da1f0407b81000f921a403338be7086410e05ff0c0004c620305de08f8⟩,
⟨459,0x334597508c02600c205701c008003e005,4,0x39001081060235⟩,
⟨460,0x6f5f6ff9a2cba8b9817206102b810403e005,10,0xfb02140d6e0fdc40108000396109850682c0⟩,
⟨461,0x37afbabdbfea7058610007503801800ba04e82640f206b030815c070016,69,0x18b0f3600ec117846417282bc84168bb8176e2ed85d08ba0173e1b502f70c1510461c3817102ca05c01b640fb047c0b4a12005498ac6159a0ed84f009e111922f1c0308bc017dc19a400b82c0059e073015d827c04c620305de08f808e619bc5f806700cdc2f2000a0bfe17da10c821c07c101ee04003e486900cce2f9c12787d2⟩,
⟨59,0x37afbabdbfe9032ed94716184001fe0f307503801800ba05b828413a09904501f00c204101c00b8040005,28,0x7611905ca082d17702edc5db0ba117402e7c0c586d40f3620404f009e111922fb43e087c904f8098c4060bbc11f01f4841186d9⟩,
⟨502,0xdebeeaf6ffa9cd36e9032ed94716184001fe0f307503801800ba05c02dc13a099045021c10007c03081780ae04101c00b8040005,19,0x2edc5d00af20da808bc2f70c1505c40b802d3003b10461b6454989e013c2093c3e9070e⟩,
⟨679,0x6f5f757b7fd4e0b0c2000ea07003001740b704e826410007803581840ae038,62,0x26e84e3100c0b8035885a70a7e2e4c2838bb607f020b416204640a3c0b7023c844703ec0b285270a93158c2b341db066813c027845e3806117802fb8334801705800b3c0e602bb04f8098c4060bbc11f011cc3378bf00ce019b85e4001417fc2fb421904380f8203dc08007c90d20199c5f386b7⟩,
⟨714,0x1bab08003fc1e60ea07003701740b805b828013c09d04a02280f801c,18,0x3b987510524229458087cc105a2ee85dc0bb617462e845cf86d413c0232441186d9⟩,
⟨59,0x37afbabdbfeb2058610007503801800ba05b82640f006b030815c07001c,60,0x100c137460b84e1182a143c16f08270bdc0b282d3003b0db21b8823e847e054e1c3854983b613c027845fe0bc700c22f005f70669002e0b0016781cc057609f0131880c177823e0239866f0cdc00505f687d2052a1f0407b81000f921a403338be717e019c05e40bfe180010c821c06b7⟩,
⟨679,0xd646a6c4cc24b0a603300f406c0308170094005,5,0x37092e04542b7050f⟩,
⟨1390,0xfe84001fe0f907983c41c00c005e02e81700b604f02500f003e,20,0x620223c44803220d6411543e60b94105a2c9c5dc0bb7176c2e845d00b9f137a27804f088c9⟩,
⟨1390,0x1babd646a6c64014c08003fc1f20f307003001740b805b027412808103d01e00d8061025010407c005,16,0x54e17b836806d40adc208c34586d908f611f413e026310182ef047c08cb⟩,
⟨461,0x1bd7dd5edff59032016184001d40e006002e813206b030815c070016,62,0xb809590a7e141c28a02e205c016a00fe03e705b815b809e840105880fdc465803b0d6e07345108a41149c29b85498acd0cca19a02808bfc178e0b0016781cc057609f0131880c177823e0239866f0cdc00505f687d2052a012c3e080f702001f24348066717ce2fc03380bc817fc30002190438⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨59,0xdebeeaf6ffac81900b0c2000ea070030017409903581840ae038,48,0x3ec11f0240003b058e0fdc1080214039a2b1856683b6178e01845e00bee0cd2005c16002cf03980aec13e02950096098c4060bbc11f011cc3378bf00ce019b85e4001417fc30005f6843208701f0407b81000f921a403338be7⟩,
⟨461,0x37afbabcbb0b0c4cc24b08003fc1e60ea07002e81700b704e826411408003a01ac0c205e02c010404001c,21,0x18b03561e6c29f82ca0a0e1b682f7051408fe0b881700a93158c19a007b810004f8098c40607d2⟩,
⟨502,0x690339e21a08003fc1e60e005c02dc13c09604380d805c028,9,0x35c074c1c6445283f2105a2c844f088c9⟩,
⟨714,0xdd5eb2353626612587f029810007982740f807a0360184094005,6,0x15385ee0da01b5041186d9⟩,
⟨461,0xdebeeaf6ffac8161892c2000ff075038017409903a01ac0c205702080d805001c,51,0x11f40e682ca0b4e2e7c5c98bb603ec29b81db06650cd014044f009e117f82f1c33782c0059e073015d827c052a098c40603f80e1c0fdc337006117802fb85f80670179019a400b801417fc30005f687c101ee04003e486900cce2f9c2190438⟩,
⟨502,0x6eac2fc0fe035818408201f,3,0xb2416386e2⟩,
⟨461,0xdebeeaf6ffac81900b0c2000ea070030017409903581840ae036,31,0x7341b30425007607d815d827c052a012c5f8026310182ef047c0670179011cc3378bed0f8203dc08007c90d20199c5f3843208702ff86000acd⟩,
⟨711,0x19a2cba846013006102b810403e005,4,0x484072c11a82c0⟩,
⟨59,0x1bd7dd5edff5903201880b0c2000ea07002e80d6057,33,0x3fa039a00ec16382bb04f80a540258607141a00505f80670179011cc3378bed0f8203dc08007c90d20199c5f3843208702ff8600026310182ef047c05af⟩,
⟨75,0x6dfc3f01000798384132078,3,0x200835686b7⟩,
⟨461,0x3757b7f10e05f02000e104e82640d6041,10,0x41186cf0db212000258b9f17261a403338be7⟩,
⟨714,0x34819cf05400b8058028,5,0x3a611200d701a68bf7⟩,
⟨1025,0xdebeeaf6fe32010d04001e60ea07082e815209d04c822810e07c03a015c08203e01b80a0038016,42,0x43e03590d16198c240841603fa1d4438707120b921dcc11782310f98101035d029200962c045ca0b1615e42ee85dc0bb717462e845d006cf1058208c36c8ab913c023241fd024f0fa41fe43ff86fa⟩,
⟨1025,0xdebeeaf6ffa4019004001d40e105d0264114087035815c08203e01b80a0038016,38,0x579022f176e1c385d001fc0d9e0fa441184010db2101024006ac0df41ffc1650a4107280ed85f683fa049e1f483fc8bb6039a0a543e080f702001f24348066717ce2fc03380ac6⟩,
⟨1390,0x3757b7f0be04001c20b80540274132087035810404801c,23,0x1dcc149031016021f305dd0bb817462e84367882c10461b6424006ac137a278046486900cce2f9c3e907f9⟩,
⟨1025,0x6f5f757b7fd4e0c80496100075038417409904381ac0c005702080dc03e005,59,0xdac26e8416100a17242ff829216022dc05dd0bb707d22e8c5d0082c03f81b3c36c840409001adc4658802100023602b7004e06e210043fc87d2052a0b1010a026614822ae45630668178e19bc3348bed0f8203dc08007c90d20199c5f38bf00ce02f205ff04320870098c40603fa⟩,
⟨1390,0x1bd7d6469b72ed947161899849622008003841b80a804f826411a08703d01e40c005701c00a4028005,26,0x287872b0de81c0825083d80316008000f80b1007c00a41b584dd100a17242ff813a146829845fe0c000ff601385738b70⟩,
⟨1446,0x37afa9cd36e5db28e2c3133092c3200c8054028013208c04381e80f205802b80e0052005,14,0xc406f40aec0f600c58020016200f8014836b09ba28d0530804e⟩,
⟨1709,0x6601c20c9050026412c087,4,0x4661bec402824f⟩,
⟨1390,0x37afac8d36e5db28e2c3133092c44010007c038415009f04c821c0f407903b01800ae04101c00a403a005,27,0x4182f702ec0adc04e805885a6083000a4276036b09ba1ab45790ae7143428d055c8c0004f8098c406070d0ff6010c14e804e⟩,
⟨102,0x37afbabdbfeb206402c312584001d40e105d02e413206b030015c082037,78,0x3a908a000cc1a2c26e87b80de8144c25081150316256429f8112006800e035f050f0bdc1b4036b06d517402edc2b706d90808120016506b711961ffc401080011b028685370ac607280ed833286680a0227804f10bfc178e19bc1fd0043053a0a5413e02bb080201845e00bee0cd2005c00a0bed04c620303e080f702001f24348066717ce2fc03380bc817fc30002190438⟩,
⟨1446,0x65db28e2c3133092c3c011c08003f41c20dd06c028013e07a030010403a005,14,0x301883b0f7025640c586be007025502f7027c04c62030021829d⟩,
⟨1741,0x6eaf2ed947161899849621e08e04001e60ea070832413e09904381f00f406c030010403a005,21,0x671125a24cc44c86020dae1b502d30b7117702bcc3568805137a27804f1070d0ff61b645be0ba0⟩,
⟨2093,0xdebeeaf539a6dcbb651c58626612588782000f3075038413e09904381f00f407903601800ae04101b80a403a005,49,0x5ee0c0804185b90037177202d4574821f1082062437a070203f81b882bb02ec07940f600c583e9090a0080058803e082c106001484ec06d613743668415143428d05208a6115720fe813e026310181fec021829d06e2013835d0404⟩,
⟨3091,0xdebeeaf2ed9471900b0c1c20b704f826410e07903b015c09204101c00a403c005,29,0xbb615cc2c0c0c482b80de81c083dd08341082062c34586e203380f6024084850162106001484ec06d628d055c870d0ff60dc402706ba⟩,
⟨1021,0x5f81fc07f03c81ac082037,2,0x1ff03fd⟩,
⟨1021,0x6eac2fc0fe03c81ac082037,2,0x1fe86e2⟩,
⟨3091,0x1bd7dd5ea734db976ca38c8058610007f83e81ec0e105b827c13208703c81d80ae04101c00a403c005,12,0xdbc20d05d28bb615e21ab426e8c130e1a1fec3718841⟩,
⟨1390,0xdebeeaf591a6dcbb0c8058624b08003cc1d40e104f82640f206b030015c082037014807803a005,28,0x176e20b42b708cb18260ff420204800d742b1856686650cd027844f10061178019a45ff0c0017da1f0407b87c90200005c1fd0371⟩,
⟨1390,0xdebeeaf6ffac8d36e5d86402c312584001d40e105c027c13206b030015c082037014807803a005,38,0x25280b1014a007c0ce0192005e13740c586fb0de8039460b880b0d6e15b80270371140028d01fd070d00c22f003348bfe18002fb43e080f70f921a403338be70200005c3fd8043⟩,
⟨2093,0x36fe10007983841700a004c8258110078,3,0x305c40586b7⟩,
⟨1446,0x32ed947161892c23810007f83f41f40f6070836017009f04c825811007a030010403a005,16,0x1196169841a06050dbc2dc45d28bb8176c2bcc5788232049e1fec3718841⟩,
⟨3091,0x2000ff07983781700b7054827c12c087,9,0xbb8174e2c8c47607e110681c644f088c9⟩,
⟨3092,0xdd5899849610007f83cc1bc0be050027c13208804381f00f401e,12,0xe0e256415c06be160e1b385dd0bb617522e94476070d⟩,
⟨3093,0x3757ac8d4d887029810007982f014009904b02200f806c025012403a005,11,0x44802a80340bdc143c36a86ce173e27804f106d9⟩,
⟨3096,0xd646a6c4cc24b0a603300f406c025012403a005,7,0x1380088853f00aa00d035f050f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨102,0x1bd7dd5edff590320161892c2000ea07082e813206b030015c082037,75,0x19f04a5094e0c0030603700ba517022ed860a889906fc0e984190c141196304c26e88050b4c210437186d907fa120041686fa059415b803302950ff61c3413e02bb080228685370ac6159a0e501db06650ccc19a028089c613c227885fe0bc70cde01845e00bee17e019c05e40669002e00505ff0c0017da1f0407b81000f921a403338be7086410e0131880c⟩,
⟨1025,0x37afb7fd4e69b74819d0cbae51c58610007b03d01c20cd04d82600c005702080e005c02c00e806c02c005,35,0x2ee05b88b950c041ac83d108840bdc24b4444018b0594041826e86b70044009801082450498172405381c7057608e4133029d0558283450d0bed17dc010811a8bf0⟩,
⟨1390,0xdebedff539a6dd2067432eb94716184001ec0f40708334136098030015c08203701700b0036005,34,0x5cb8bba0d642dcc44208880c040b2826e87b60f40172401300d403161adc0e380ab0072012011d82bb104c09f014a8401141a2fb45f703fa0084083811a8bf0⟩,
⟨1446,0x37afb7fd6469b74802c3080038413a09b04c01ac0c005702080dc036005,55,0x2ee05ca8b710d64180844208880aec17b816504dd022204503d005c9004c0350010802a03161adc0e380ab0072012011d82bb04f8283453706650a022fb45f703fa0084083811a8bf00a1e15b83380c000f821f2407b810013c22780348066717ce0ed81ca0bfc⟩,
⟨102,0xdebeeaf6ffac81900b0c496100075038417406b030015c082037,64,0x17702dc45ca86020d641e8844207b31110062c16504dd0d6e17b80110026048a09302e48106014e071c15d80340472099814e82950b4c143c2b7020e008408d403303fa141a28681ca03b613c027845fe0bc70cde00505f687c101ee04003e486900cce2f9c5f70bf00ce02f205ff0c00086410e0131880c⟩,
⟨1390,0xdbf84001ec0f407083781a00c905b82c813e09b04381e00c0036,13,0x8130c060fc05b88b2117702ed85ca8b930d6224e446686b7⟩,
⟨1446,0x19a2cbae51c586118070828413e07902b80e0028005,9,0xaa004409300c582350f441fec1828bee⟩,
⟨3093,0xdebe90334597508003841bc0d006302dc14009804b023810e079030015c08202e0160074018005,22,0x388bb80e322dc41650604004c03942f700aa020c093011c8235141a28685f680170558010c14e841f⟩,
⟨3093,0x6f5f757b7fd6469b74802c312584001d40e106601ac0c005702080d803a005,58,0x5790bb70d5a1b3460a85a60900107c2b70721125e20ec383871009ba0aec60c003404cc010c5068a1a14dc2b181ca03b60cca14044f009e1119201845e00bee17e019c03348bfe1800005c131880c07ee19b85f687c101ee04003e486900cce2f9c2878bfc12b21af833403f8⟩,
⟨3096,0x1bab0bf03f80f407903701780ae041,4,0x90a17bc2d886e2⟩,
⟨3097,0x37afbabcbb0c8058610007983841a00cf04e81e40d606002f015c09a041,34,0x1de81aa034412040c5868b0f40259830206e012c41b8c60c0b70174a2edc5db0ba0173e1b5041608230db212005560ac6159a1994333066813c2278807b8100⟩,
⟨3098,0x1e008003841bc0d80680274136060,3,0x20403018606⟩,
⟨3097,0x1bd7dd5edff2ec32016184001c20cf06482dc13a09b04381ac0c005e02b8134082036,34,0x41186cf0db2121822886e212c4306823203f016e22e805908bb8176e2ed85ca8b9417261ac449c88cd0d6e30644978acd0ccc19a04f009e111921a403338be7⟩,
⟨3093,0x6f5f757b7fd6469b7480320161892c2000ea07083300d606002b810406c005,57,0x7d20d58200011a84ec048a1e80059818b0042054c0888145097c138002a84dd18320b2c15d827c052a30544ac853f0d7c143c5308a6e14ea199433306680a022ff00308bc017dc2fc0338066917fc300000b826310180fe01fb866e17da1f0407b81000f921a403338be7⟩,
⟨3097,0x36fe10007983841700a004e826410e078,2,0x3e906ac⟩,
⟨3099,0x11804c00e003e01b00c805001e008,3,0x29c0ad8159⟩,
⟨3100,0x19a2cba8460130057024810403e005,7,0x71c11d820c048a09080210235⟩,
⟨3097,0x1b7f08003cc1c20b704e826410e078,4,0x1832233435b87f9⟩,
⟨461,0x6f5f757b7fce804001c20cf06683001740b704e821c0d6057024810406c005,39,0x258822b86000e3a119041183f207e01b645938b2109002ed84000c19039a1fe43870c1c057609f05068ac613c223243e080f702001f24348066717ce2fc0131880c1778187847c094a⟩,
⟨3101,0x1bd7dd5e90058610007983841bc0d006682dc12c08e03c81ac0c00570208078028005,27,0xae05818830176c0e985b7837e0c0822644aa06000db21698240041f141a2b181ca03b617da2fc015d86700f8203dc08007c9⟩,
⟨3102,0x19a2cba8460130057024810403a005,7,0x2a801382450472090811a8043⟩,
⟨461,0x37afbabdbfe900586100070833c19a0c005d021c0d6057024810406c005,37,0x6030ff62dcc5dd0b971016012c60f06b7183a20ec3838710057609980218295039a28345f8067004c620305de061e11f00fdc3370bed0f8203dc08007c90d20199c5f3894a⟩,
⟨3103,0x3c019a08003841b40d806783341740a004d8248114060,6,0x3a7882610761808301894a⟩,
⟨3104,0xdd5edfc2fc100079838419e0cd06482e816e09b045021c0f40780370180082036,33,0x48608a21b8836809620bfa203c60d074f1026307c23203f016e22e805908af717702edc5db0b9517282e4c3588939119a1adc4cc87c913c02784464894a⟩,
⟨3105,0xce865d42300e1050827413607902b8104036005,7,0x830024023505761fe413e0bf0⟩,
⟨1446,0x19d0cbae51c586118070828413607902b8104036005,8,0x57616981330043052a30845f8041f⟩,
⟨3105,0xdebeeaf4802c308003cc1c20cf06682dc13608703c81ac0c00570208074036005,13,0xc1d10761c1c38802bb04cc010c3e080f702001f24338094a⟩,
⟨461,0x37afbabdbfea70586100070833c19a0c005d01ac0ae036,49,0xc1812c417f43000823052a30842d306d90900308026e81cd129428345630acd0ccc19a05e3806117802fb85f806700cd2005c00a04730cde098c4060bbc0c3c23e01fb866e17902ff8219043817da1f0407b81000f921a403338be7⟩,
⟨1536,0x37afbabce80b0c2000f3070833419209d04d81e40d606002b8104036005,24,0x418012011a88050c042dc05db8ba00da0208c36c85a6090028345630bf0104c0aec13e07c101ee04003e4892d⟩,
⟨1536,0x6f5f757b7fce80b0c2000e1066832416e09d04d821c0d606002b8104036005,35,0x1e80301018b16e200885dc00a7172a08ec106024200841ac411a8939119a306435b8600125a28344f009e117dc2fc041302bb04f81f0407b81000f921a403338be7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1536,0x37afbabdbfea734db9d016184001c20ce06682dc13a09b03581800ae04f0268104036005,26,0x25b84e0097c137430002cb057609f053a86660a0201845e00bee17e019a45ff0bed0f8203dc3e486900cce2f9c0800017⟩,
⟨3097,0x1bd7dd5ea734db9a2cba8998496100079838419c0c805b827c10e07a03701b00ae04f025010403a005,27,0x305041a00e50dc402cc15185470b4817f43fd810f096e30782700055097c13745068a6114dc29d4133080c04c600d02838959⟩,
⟨1390,0x1bd7dd5edff539a6dd200b0c496100070833419206b030017c0ae04f02080d803a005,47,0x30503798401106830742d30480083e1b882b70547044217f45068ac607280ed833409e013c223241fc00430e200aec133080c04c601845e00bee17e019c03348bfe002e0fdc3370bed0f8203dc08007c90d20199c5f3892d⟩,
⟨1741,0x1bd7dd5edff2ec2c3133092c2000ea070832416e0a004f826410e06b030010403a005,18,0x3668bb709002bc841686ad0df6200050d0ac60cca19a0348066717ce03dc0800710⟩,
⟨1025,0x37afb7fd4e69b74819d0cbae51c58610007b03d01c20ce066827013609803701800bc057027813409404101700b0036005,15,0x12dc28b021f020c100411c8242046a286853a8043053a00d014a8bf0⟩,
⟨59,0xdebeeaf6ffac81900c4058610007502e80d6057,58,0x36687fb080215b860c82bb04cc0a5430005070a7a25640e68c1507ee0fe0033061e00760e501db06650ccc19a028089e013c22ff05e3866e00c22f005f70bf00ce02f203348017002811cc3378bed0f8203dc08007c90d20199c5f3843208702ff8600026310182ef047c05af⟩,
⟨102,0xdd5edfc2f810107f83840d6041,5,0x4800d6e1b644d709af⟩,
⟨461,0x1bd7dd5edff591a9b190099849610107f038419c07a037015c094041,16,0xa261a2c25b89aa099e1adc2f78c180a8e141c29e895914ea2b3437586e2⟩,
⟨1025,0x1bd7dd5eb23537a40ce78c8058610107c83d81c20c0059027c11c087035810406c01d,44,0x176c2b98590872b0f441bd41f8018b059411900d1036307b0143c16e02d9054609a021284400d1611fc36c88cd135426b45270ac607280ed8332866801ee04005f70bf00ce0098c5de08f80dd60a741fb866e⟩,
⟨1390,0x37afbabdbfeb23537a401900b0c2020e106483000d605702080d803a005,67,0x1c437e871917700b28582837005701a2c23209ab083011502d206d90b6230602d30480083e1adc200872110761c1c0e6871007ee0fe05068ab9159a0e501db06660cd014044f088c90cdc01845e00bee17e019a45ff0c0017da005c37586e200cc2b1815d82661018098c5de08f80ce01f0407b81000f921a403338be7⟩,
⟨461,0xdebeeaf6ffac8d36e9006402c3080838418006b02b810403a005,52,0xd1613cc4d584180db216c42760480083e1adc200870709ba15b815d826615722784464806117802fb85f806700cd22ff86000bed0f8203dc3e486900cce2f9c080001704c6203037101cd07f010083758acd00cc2b185de08f817f814043340666⟩,
⟨102,0x6f5f757b7fd6469b748032016184041c20c0035815c082005,27,0x114416802c9057609f014a81cd0dc401985630acd0ccc19a03e080f702001f24348066717ce2fc0338026310182ef047c06eb⟩,
⟨461,0x1bd7dd58c802020e006001e40d606102b810407c01f,22,0x1e7068b082e277c22582e00db20b6816e05a50900107c35d0a4e15262ae456306eb05800b3c0fb0acd⟩,
⟨461,0x1bd7dd5edfc64010107003000d606102b810407c01f,14,0x16e0425088e11fc36c89e80d6e07345270ac60dd60b000fb0acd⟩,
⟨1025,0x6f5f757ac8d4de90339e320161899832010107f83e418009d04c821c0d606102f010404000e,37,0x72b0e081e6c37d018b059406881b183d80a1e0b640a5851e084a11e4223868b08fe1b644ef09e8149c29d45630394076c1998334050101ee04005f70bf00ce02ef047c06eb⟩,
⟨460,0x1bd7dd5edff591a9bd200c8058610107003000d606102b810403e005,60,0xa7e150c283868b0a28277c17102e00db2169424006b708022b985db0b2107e00fdc1fc015c058811900e68295058e07d80e602cf058009985068a93158c2b3433409e1119219b80308bc017dc2fc0338066917fc30005f687c101ee1f24348066717ce040000b826310182ef047c06eb⟩,
⟨461,0x24b0bc03e010007a03c81c40c20570288130070031,8,0x7f0101028384180a7e0f382a185a5⟩,
⟨461,0x1bd7dbfeb234dba40cd165d728e32016184041fe0fd070030017c09f04381e80dc06c030815c09804101700b003c014,50,0x5db0ae61606062415c079c0e1a1ec829e81c809ba151811085fd09e60b802ae81cd0dea1c080c582ca03440d8c1ec02d90b4a107c34586b713be27a05068a4e15262ab055c8bed17f830005f706eb053a0a6814a827c04c620305de08f8⟩,
⟨502,0x6f5f757b7f190092c2020fe07e83800d606102b8130082020,19,0x150c345853f05c0277428385a80d6e0fe02f785aa0b5810083710a93159a199833406eb⟩,
⟨20,0x1bd7dd5edff6a60ea,81,0x2dc083e119035b81cd13d007d836c8c16053e0a6814e8043052a09f015d81cc0c0e0198375803b1018098c5de047311f016bc5e705870af016500308bc017dc2fc000b8670002819a45e40bfe180025d00de01c60ba217685ff8bfc178e19bc5f687c1086419a833600f70c6426f43e48999131025f434806680ccc19943338639020010e01db03940cc828685270ac617c62f585ef8be7⟩,
⟨59,0xce8092c03c01c,10,0x13e029505762fc03e080f701f6098c3e2080c⟩,
⟨102,0x69033a20eb,7,0xe041d3037f17e8227c4580bf7⟩,
⟨460,0xd36673c1d602d,7,0x2f1c21903a507120e0445808e4⟩,
⟨460,0x69b339e0eb,11,0x10c81d70bc7074c2fd81bf01cc17f4227c45808e4⟩,
⟨461,0x67404960db,12,0x4cc0a5415d8bf00f8203dc07d87c404fc0a00131880c⟩,
⟨502,0xd92092c1d60d606a01680ac054,29,0x3a706fe0eb81c48432179001980e685d117a415e05fd8bfe180015e444f88b011c8301c5ff8bfc03982fb43e080f701f6098c3e2080c⟩,
⟨671,0x6bdb592073,5,0x9750b4416202ca85b0⟩,
⟨711,0x6c93592073,10,0x2bc898312f217445e9029f0b2a16c02eb8c07⟩,
⟨77,0x334597516184601820a101b807c038005,4,0x9a0a5407b802d⟩,
⟨1025,0x6520114004,4,0x10800140050015⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1145,0x69bb3a20eb,11,0xe9c1bf83ae071210c85e40066113e22c04720bfb⟩,
⟨1152,0xdebe68b2ea07401e00e006e032010007c032005,6,0x1401d5015601081278a0d⟩,
⟨1390,0xce83ac1bc0cf05c028013209604a021c09c018,12,0xa701c00379822f15e42d445db8bb615fc2bf44e80948⟩,
⟨1428,0x11003ac1bc0cf05c028013209604a021c09c018,8,0xa701c00379822f16a42bc84e80948⟩,
⟨1446,0x2fc08003f81cc0bc03e,4,0x8a41b8c3490693⟩,
⟨1455,0x4001bc0c105f02e016009f04e826811c01e,7,0x2ed85818b2d05722108411081f⟩,
⟨1536,0x13889980be05d,3,0x17944d48608⟩,
⟨1642,0x6d4b64a073,6,0x4db06490c64302c31e0651⟩,
⟨1644,0x1a40ce782b815803b,4,0x74c0df81d70389⟩,
⟨1646,0x33459750cf02f816e09f04d02380c2021,9,0x7e2046a0ad411f030505aa11e05de080c⟩,
⟨1648,0x668b2ea19c06a827c11603d,12,0xfb00a3c40f8295053a11343ab847811f02ef0406075a⟩,
⟨1741,0x668b2ea10005f02e01600a004d025011801c,10,0x5db8b2e15fc21081478822052a23e05de080c⟩,
⟨3030,0x5e00f20730308104070019,6,0x20c824e08f81ae83488692⟩,
⟨97,0x6520114086,4,0xc200b400b8401⟩,
⟨3092,0xd3765dc1800ba04e026c08001b,12,0x52c2fc41350bf308642fdc239847617ec2fd05f80bee⟩,
⟨3093,0x37560fc039818409a041,9,0x51e088211f422386d9158c30483488693⟩,
⟨3097,0x69033a203b,7,0x22401d3037f075c0e245fa0bf7⟩,
⟨3101,0x34d99d1,12,0x7020e981bf88a6112c10c860c8bf7178e2fe85fb0bf4⟩,
⟨3104,0xd3766ec17402c,10,0x1d70432074e2f204480bf706fa2fcc5fc0bfb⟩,
⟨3105,0x4600b00380100064028007,4,0xfc071c055024f⟩,
⟨3104,0x69bb3760ba,6,0x1c4843218402f205fb8bf3⟩,
⟨3104,0x34dd9bb,9,0x381074e0df4453089618402fcc5fc0bfb⟩,
⟨3106,0x1a42ce882ec05c02c,4,0x74e0dfc4530896⟩,
⟨3107,0x110048014008202d010007402200e,3,0x40808e819e⟩,
⟨3108,0x7f83f41ec0ee05f02ec16409a,12,0xdbe2ea85dd843112042394371843c11be23e05de080c⟩,
⟨3030,0x36ff9a2cba89c4172073,14,0x5eb06080d6e08d446588d9100223302130ab91824304423c08f8⟩,
⟨3109,0x6dc1e80e405d82e0150093,15,0xc3c19107ca11be22583e107c511f02ef040607c4176c2c845db8b22⟩,
⟨3110,0xd3667f41740ae,6,0x21903ae178e0e985fb0bfa⟩,
⟨3111,0xd41673c1740ac,6,0x1c4837e08642fd85e30bf9⟩,
⟨3112,0x6dfb64a0e5,8,0xcc819385ef0649181426d84dd0c0e⟩,
⟨3113,0x81013807d03d80f00700320100074034005,7,0x73c01a85eb0206072850a0043⟩,
⟨3114,0xd906a0c126056,9,0x5900ba215dc5e80c050f8c1f202d007c7⟩,
⟨3115,0xd916b1c126056,8,0x17a217442d085da0f8c1f1c3e40c06⟩,
⟨3116,0x6df364606a,9,0x6330c9018c44e189ba0cc82f746048c0d⟩,
⟨3117,0x19806c02f4132093,11,0x8d012787c20f862360244847811f02ef040607c4⟩,
⟨3118,0x375211907e01840bc05c02c0140082020,7,0xb7423e8a8f0db02ec85068a09⟩,
⟨3119,0xfe04001fa0f4076035412a07c,3,0x1b483ef87dc⟩,
⟨1694,0x7e83ec17a08103f81ec0f2075,2,0x34f869e⟩,
⟨1695,0x1f008003c41dc0ec0728324160070,2,0x49d8689⟩,
⟨3120,0x14c07d81ec0b8050026812808800c,2,0x2920110⟩,
⟨3121,0xbd03e80f607503681a80b403a,3,0x19e02140691⟩,
⟨3122,0x5e010007903b01a00b0038,2,0x20c06ba⟩,
⟨3123,0x6dfb64a064,4,0x185018c86058c0e⟩,
⟨3124,0x13f85300b8050026812808800c,2,0x880533⟩,
⟨3125,0x4fc26612583e80da04b,3,0x13f04a48511⟩,
⟨3126,0x29406a02d013009600a,2,0x7a8502⟩,
⟨3127,0x5c00e206e03601a00a0030,2,0x1dd068f⟩,
⟨3128,0x10c06002f007e03e01d80ea07203801a00c806002c0150080038,5,0x4670dd630c82bf86a4⟩,
⟨3129,0x34819d1053821c05c028,5,0x71806ba0e985fb8bf4⟩,
⟨3130,0x347d9cf053821c05c028,4,0xe300d701d28bf6⟩,
⟨3131,0x69b339e2eb05f82dc08002e,4,0x11480e942390bc7⟩,
⟨3006,0x4e224b,1,0xbbe⟩,
⟨3004,0x4e024a,1,0xbbc⟩,
⟨1173,0x92c182041,2,0x24a8bbe⟩,
⟨1566,0x92c1c2061,2,0x30f0bbe⟩,
⟨2296,0x4940c0,2,0x47c0bbc⟩,
⟨1544,0x998494060,2,0x3040bbc⟩,
⟨2473,0x9984940e0,2,0x4d48bbc⟩,
⟨1144,0x494040,2,0x23c0bbc⟩,
⟨1536,0x13309280be05d,2,0x3000bbc⟩,
⟨3004,0x36ff9a2cba8928172073,2,0x5eb0bbc⟩,
⟨22,0x1946,3,0xb407b8016⟩,
⟨247,0x5e00f207603a01a00b0037,3,0x10581fd86ba⟩,
⟨3006,0x29406a02d013809600a,2,0x7b0502⟩,
⟨3030,0xdd56c8c0d4067,11,0x2f78332063113a226f43480be6185818cc3288c11⟩,
⟨3111,0x6a0b39e02d,6,0x45303a5184e2fe41c08396⟩,
⟨3132,0xd7a092c1b6054,6,0x5fe0bff183a161c0e68979⟩,
⟨3133,0x22c07a03b01d00e506a8324152064,3,0x2164316890b⟩,
⟨3134,0x99c07e017,3,0x87446583f8⟩,
⟨3135,0x4001fa0fa07a03b01820be05c02800f8040,6,0x5db8ba0165c1b5823808e7⟩,
⟨3136,0x21a067832414c096047022010e006,2,0x378721⟩,
⟨84,0xcd165d46202c308e030414209f04e0154082005,2,0x2a0016⟩,
⟨1985,0x32e8092,2,0x3e08016⟩,
⟨384,0xcbb0b0c4341c00c804001ec0ea07083341820bc05d02dc164099045021c082010,2,0xc00016⟩,
⟨395,0xcbb0b0c120010,2,0xc58016⟩,
⟨22,0x197616186603200b80580280132094046021c030010,2,0xbc8016⟩,
⟨377,0x7e83e81f20f407603841bc0dc06802800f8060,6,0x5db8ba016e01b5c30209ad⟩,
⟨3137,0x6d3350630b07883a40c8048,8,0x17fe137c600893b17a018bc6040bcf⟩,
⟨3138,0x4001fa0fa07a03b01820be05b82800f8040,2,0x4660c3f⟩,
⟨3139,0x1b7ed918c840d4064,6,0x33209ba17b218c46048be2⟩,
⟨3140,0x6eaf64a067,11,0x302c00a063213a226f43480be7186618cc3288c12⟩,
⟨3141,0x9fc3f40fe07d83c81b40ba,3,0x1af036489d2⟩,
⟨3142,0x690339e0c105f827c06c02e,4,0x7ee0e884198831⟩,
⟨3143,0x99c0ee017,3,0x87846583f8⟩,
⟨3144,0x7e81fc0fc07d83c81b40ba,2,0x46f09d2⟩,
⟨3145,0xb801fc0f207103701a00a0030,3,0x1a341de068f⟩,
⟨3146,0x690339e0b7053821c05c028,4,0x74c0d7038e8719⟩,
⟨555,0x5600f006002c8150090018,2,0x2e4822b⟩,
⟨3147,0x19d0125825c03c018,14,0x30870d178008d45f702bb17e01d680de01bf04c61f043e2080c⟩,
⟨3148,0x1ba8dbdec84636067,8,0x137a18c03480bdd17ca30403198651⟩,
⟨3149,0x35c1920a6050026412c08e044021c030006,6,0x5dc8af400e408cc3910804⟩,
⟨3150,0xf804001e20ec07402fc15e070,3,0x1a2445508a1⟩,
⟨3151,0x19a2125835c12e018,12,0xc21c3c5e0023517dc1d680de01bf04c61f043e2080c⟩,
⟨1747,0x7f02000fd07d03b01b807c,3,0x23a836986d7⟩,
⟨1751,0x133092c3c01c807d03a01c20de06e032418c0a004c82200c0048,7,0x25244ac8906125e13643008805⟩,
⟨3152,0x3841b80d806b834014009f04c82200c0018,7,0x2ee05b88af30c0208cc41e87e3⟩,
⟨3148,0x1ba8dbdec840d4067,6,0x4e886640d2031305f28651⟩,
⟨3153,0x4001fa0fa07a03b01820be05002640f8040,2,0x61f8801⟩,
⟨3154,0x1fa0fa07403941b80cd06482f0148064,8,0x17702e8431586d112ae242036d09bf⟩,
⟨3155,0xbf03f810007f03b01b80b601b,3,0x17bc13d827a⟩,
⟨3156,0xbc03e010007903b01600aa038,2,0x2cb0419⟩,
⟨3157,0x19d0161892c23806102680f004001e,10,0x50bc0182c2fb801d8bf001f6098c3ad080c⟩,
⟨3158,0xdbe6c84642067,8,0x137419903180bd817c218cc3270c08⟩,
⟨3159,0x1fa0f407583781b60bc04e82680f805a,8,0x17462ee836885cf1056273c4e90948⟩,
⟨3160,0x1fa0f4075836c18209f04e816809a01c,35,0xad4419871011961c084d48118027420fc298829318ae203040f880e05aa227c58186ec176c2e7c3e4075f15ba2ee45d10b0117742e8c368882b0db4239c4e909cf⟩,
⟨3161,0xe003f41e20c105f02e0140091,4,0x10841ebc47f08e7⟩,
⟨3162,0x1b7ed918c841cc06a,4,0xc9018cc5f10c43⟩,
⟨3163,0x6b2b4020eb,7,0x10c81d70bc907502fe045808e4⟩,
⟨3052,0x32e808a,4,0xe1601843e08bec⟩,
⟨3164,0x7f82000ff075835c17c07e,5,0x9850dbe1b744e809d2⟩,
⟨3165,0xdeb6ea43f810007a03ac17807c,4,0xdac1b604e789d2⟩,
⟨3166,0xcf03781ae0be050027c134087,3,0xae838882d5⟩,
⟨3167,0xda66c7c0cc064,3,0x26d83178646⟩,
⟨3168,0x6c8358e0d7,8,0xb2017442c38bd0180a25d44c18c01⟩,
⟨3169,0x5f810007f03d01b80bc03e,2,0x22886e3⟩,
⟨3170,0x1a6cce78b9c07402c,7,0x22581bf043217862f1c5fd0bc2⟩,
⟨3171,0x1fc08003f41e80e506e02f015a07c,2,0x369089e⟩,
⟨3172,0x1ba90a083f8100076037018407c01f,7,0x114016a0ac70dc22ec05270a48⟩,
⟨3173,0x10203500fa06102c0154088014,3,0x7582c88597⟩,
⟨3174,0x1c80c803a01c20d806482c0140091044021c090010,4,0xe14136c0c487b3⟩,
⟨3175,0x69bb3fe0ad,8,0x8640eb85e403a717ee2fec4480896⟩,
⟨3176,0x2000f907283601700b00548290110028,8,0x17722e5858c06af06b0222835d09be⟩,
⟨3177,0x11303a01c20d806482c0140091044021c090010,3,0x31985a10ae9⟩,
⟨3178,0x6df36460e4,4,0xc7230b03188c0d⟩,
⟨3115,0x6c8b58e093,10,0x5e885870ba216282ed0c2b180c1f183e387c8⟩,
⟨3014,0x35040ad,10,0x1d70432074a2f185fc8890112c2fb45f6075b⟩,
⟨3179,0x69b015a06b,8,0x178e10c83378438112c2fb45f6075b⟩,
⟨3180,0x6c83506093,8,0x17a017442c305a90b1430a83e307c8⟩,
⟨3181,0x19007c02000ec0740340160070,2,0x343068b⟩,
⟨3182,0x334419806c02fc126018,12,0x46808d43e107c317d81d64245049008f023e040607c4⟩,
⟨3183,0x17e07f02000fe07d03b016c07c01f,3,0x114816905d8⟩,
⟨3184,0x6f5c1c808003e81d00d80680328154078024,5,0x4b1087e0c3456306da⟩,
⟨3185,0x5e010007903a01a00ae038,4,0xb50105c20d06ba⟩,
⟨3186,0xf804001e20ec0738340160070,3,0x27003440686⟩,
⟨3187,0x19a2cba86701780a004d025011801c,2,0x1478295⟩,
⟨3065,0x6a0b39e0ac,4,0x6fc2fd86138bf9⟩,
⟨3111,0xdd483f813c08002f015c07c03701880bc04001f,11,0x11402028acb0dc22ed05108a1f027a058c1d58214⟩,
⟨3188,0x32ec2c30cc06401c20b8058028013209404702280c2010,8,0xc2608c40c486f400c22f000c5824f⟩,
⟨3116,0x36f9b23,6,0x324064e136c30b06350c0d⟩,
⟨3178,0x6c8358e057,8,0x12f217442c38bd0180a16282d48c01⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3189,0x1ba8d9083980e406b,10,0x5f28690181826f43238627181a304031c864e⟩,
⟨3189,0xdd46c840e406b,8,0x17ca30303480630138c26d863a8639⟩,
⟨3190,0xdd46c841ce072,8,0x17ca2f703480664138c270c63a8c08⟩,
⟨3191,0xdbd6c841cc06a,8,0xc6026e831986640c8e2f706060c08⟩,
⟨3189,0x6ea3642072,11,0x19905ee89d10c8e1a406260be518ee31d863a8c10⟩,
⟨3014,0x35059cf,2,0x5fc8bc6⟩,
⟨3065,0x4a00700300148098032005,4,0x15c00980270371⟩,
⟨3190,0xd3767f45ce0ad,8,0x8640eb85e403a31786224044b0bfb⟩,
⟨3192,0x19760480228024010,5,0x70b00c206f00c6818b⟩,
⟨3193,0x3300b80500264126088,4,0x45e093c3e107c3⟩,
⟨3194,0x19d0cba847813c05e01f008002c00e,2,0x9e82bb⟩,
⟨884,0x5b00f806d035019009802c,2,0x1ba067b⟩,
⟨3195,0x5c010007103701b00d0050,2,0x2ae868f⟩,
⟨3196,0x1baad638c840ce057,14,0x5e885d10b0e26644be869017cc315863506510b1416a45eb064e⟩,
⟨1985,0x1974,3,0x1d645f607c1⟩,
⟨3052,0x19ce,2,0x5f687c1⟩,
⟨3014,0x1a82,2,0x5e30bec⟩,
⟨3053,0x6ea358e057,3,0x31d463505b0⟩,
⟨3197,0x6ea358e0db,11,0x31d460285950b4215e05f68979130630186160c10⟩,
⟨10,0xd36652004a00d,10,0x613037e0eba1d703ad800a006a04b007c0bec⟩,
⟨3198,0x34d808b,12,0x74a0e045e3837e086419b0613075d0eb81d6c5fd0bec⟩,
⟨3199,0x69b33fa0e106d8334174099048821c03a01b,22,0x15b0b030e1a20fc5db02bb15cc099039584320e061eb45e38c2617ec0a083d288f8039a307437a07c1⟩,
⟨3200,0x19d00cf03841b609a04c824410e01e,9,0x2b60e1a1c0841f82bb0f4a23e00e687c1⟩,
⟨3201,0x6ea372220407083641a809902e0154088014,5,0x5960d70075840585c9⟩,
⟨3202,0x6ea372232012505002020e101f00f005e020,10,0x16b841f07541ae034588fa11f21bac47c0478⟩,
⟨3199,0x6ea363fa6c19188101c20db06682e813209104381700aa044016008003a010,59,0x11584cb884210863208387023319020b081d28bc70864099016a8c8016e42cc05798b2716062ee45dc0bb615d22ba05730bd717b6062033207ab18d6225c448037e18fe07304bc8be5149004e8083028203940ab014e8478142807ac4a907a50f6c093c40088f8039a307437a0bec⟩,
⟨3200,0x1b4cd8fe7401b80d806a034019a0ca050027812e091046022010e05e02a813008803e012008002000e,26,0x26d866309e80c202c9849b0c5e245c33d850c0a102d045a60b3417702edc5d88ae815ce28700c30c7a0e0a1c5011187c1⟩,
⟨3200,0x6d3363fac619005c01c20df06d8360158099048823010e06102a813008802f0160090040010,49,0x3bc06d8150c1d9047b0d160d3431787af0f520f6048b81880a1814205740b4c17702edc5798af204663200161015f057614f041f894612c017f45fb8bfa12f211e04a907a511f0073460e8bfc17fe1ed8287024f0de82fb03e08bc6⟩,
⟨3203,0x1e106c0340140099048823010e010,11,0x1c140c3023315d22bcc5dc8bb816e42dc412786f4⟩,
⟨3199,0x6ea363fac61918b0c4080e106d81840aa01d,60,0x3ac16582c606b811f4210c6418c8019022f5c5ee0bdb074c19901bf066b114c225863f87b60f4a2548056018b0a1c00dc010803300703058005013a020c07ac152029a053a0ab05fd01cc12f223e023c01cd17ca01842008c7e17802fb85f80c1d17f82ffc5038a14154c2fb03e08bc6⟩,
⟨3200,0x6601b00b80500264128087,4,0xdf208d0118824f⟩,
⟨3204,0x35341c807403601a0099043815408a005,6,0x26d06fb09be015825b0bc6⟩,
⟨3040,0xdbd6c7c43c20407e03c01da0ea05e02e015809404801d00cc05002080f007002000a0044018005,16,0x14a00a00d101cf0d160fa85f007cb18be26f0432063f0ce819ec4fd0b7c⟩,
⟨3205,0x1a400d403a01700b004400b804a005,6,0x1ac02ca009c013c1910bec⟩,
⟨3206,0x1a9a10f08103901a807903a01b00d006683141700b0044021c08802e00a0044018005,13,0x9b10e4a242026d84df004800646428bfa03982ff05e30bec⟩,
⟨3040,0x3751b91dbd6c7f58c2c310203841bc0db06c034013206102a80f004001c,79,0xb28027004f00321be80728c860a1a2f801dc018b0ea21d983b8850e0a3415a80eb0c840c9a198c20b8c540b2c163020f86b811f423e424788fb0dd604e8408881b10860a4814a0b4216302dc45a60afe17722ee05db8bb615e82bcc5790af119001f484008bfa039825e44cc847800c201142008c7e17802fb8559882a1044208014a8bf011f0073460e8bfc17fe2fb05e307c1⟩,
⟨3206,0x3751b91d6308102020e807083701b00d40680304170091044021c0c205802a812008804101e00e005002400e005c028010,44,0x16322ee81ac0aea0fb20d700c4029217861d981fb850e07ea146810d03ea0d5607580e78b24160010642cb0bb90d7031a447d048f09281bac5fd0ab31044208014a8bf0183a2ff011184df17fe2fb05e307c1⟩,
⟨3207,0x1a4006082c4122028,9,0x3a607020d701a687ad0f521eac5fb8bec⟩,
⟨3206,0x1ba8dc8eb184080e807083781b80d806a0340182091044021c0c205802a812008804101e00e005002400e005c028010,17,0xc860922210c5b90bb918d2208014a8bf0183a137c6438bfa17f82ffc5e307c1⟩,
⟨3208,0x3751b910bc04041c20c103401600aa038,5,0x4170b2c1ae047d06eb⟩,
⟨3040,0x1ba8dc8edeb63fac616188101c20de06d83601a006102a80f004001c,57,0x49c122c135c3850766031206205748b4116682ee45dc0bb716e42dc45b808431910198c6430c870316137c0110027004c00a801400e50490090805601c9046a2f805fd097908f00184022840118fc2f005f70a07156620a8410029517e023e00e68c1d17f82ffc5e307c1⟩,
⟨3206,0x35342c308c03841a206102a8104040019,17,0x7b30316137c01100270158093c022840118fc2f005f70bf0183a2ff05e307c1⟩,
⟨3209,0x36f5b1fd6308101c20d406882440d006102a811002800c,25,0xbdc18be199031d84bf0cca075824b04e90226146829e04df0a1c1ee03d987b603982ff05ff8a5b14d015d85e30bec⟩,
⟨3179,0x1b7ad8feb185862040c603841a80d104681a00c2055020808003e009,32,0xd1606885eb81020cc8054c635853c023024bc499892d09be00900c58c8900540730022840118fc2f005f70bf0183a2ff05ff89fa0aec04e85e30bec⟩,
⟨3209,0x1a9a0a403200d006102a8140010005,5,0xb600ac13a426f8bc6⟩,
⟨3179,0xdbd6c7f58c2c310206301c20d406882340d006102a810404001f,21,0x153014614f00c5892f0f663224635840118fc2f005f70bf0183a2ff05ff89fa14b615d809d0bc6⟩,
⟨3210,0x358c2c308803841a20c9010007c018008,13,0x153014614f00c5892f0f662fb85f80c1d17f82ffc2bb0bc6⟩,
⟨3211,0x69b017406b,5,0xbc7086419bc21c0bec⟩,
⟨3210,0x3699b1fd630b0c4080e106881a40c2055010007c018008,22,0x62f805109a00064059805609d2137c6450045080231f85e00bee17e030745fe0bff13f4296c2bb0bc6⟩,
⟨3212,0x1a6c16188683500e806082e817009d0468124076009,22,0x3a887180eca0d643d4818b059400900148bfa039801842008c7e17802fb85f80c1d01ca0e241d70bec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3212,0x6a6858621a0d406301d00e106883041740b804e8234076009,25,0x2ca06b0008c3ba0773031604603d9892d09be32301d7038917f4100463f0bc017dc2fc060e8bfc027403945f60bc6⟩,
⟨3213,0xd3667f05861a80c603a01c20d106482e011a009,18,0x1ae035800461dd03b9818b02301ecc496840118fc2f005f70bf0183a04e80728bec⟩,
⟨3179,0x1b7ad8feb18586204070836c1b00d1030815404001c,64,0xea21c603b283590f52062c1ae00240052137c6468bf6178e10c864600e519142f703320c8b0cc631ac15d813a10222038149029416302bf856d8bb9176e2ed857a0af215e232003e90801046a32180e6097908f001842008c7e17802fb8503882a1044208014a8bf011f0073460e8bfc17fe2fb05e307c1⟩,
⟨3206,0x12508801c20de06e03601a00a00488230110010,7,0x123c421818816e02b9c47c0478⟩,
⟨3206,0x1a6c1730b0c2300e106f036c1b00d004601840aa03a0100070020009,47,0x2c5c1aa8bb80e322ba01ae018817ec0fdc6438bc70416009821902bb039208d4408880e0fa41f643ed829305242bf85db8c8603162fe823c0061008a100463f0bc017dc20a84110820052a2fc047c01cd183a03945f607c1⟩,
⟨3206,0xd360b9858611807083781b60d806802300c205501d0080038009,24,0x176e2bf8579029204621f484008235004432182008c7e17802fb8415082210400a545f808f8039a307407287c1⟩,
⟨3210,0x6ea3723b7ad8fe9b02f00e106f036c1b00d004402000e806102a80e0038018,38,0x31a8c5f0d1619345eb8bdc082e10642c606640d70322c47d08f91022210c14a0b7115fc2ee05db8af315e408c43e90801046a0730415082210400a545f808f8039a30743e08bec⟩,
⟨3206,0xdd46e476f5b1fd630b0c4080e106f036c1b006102a8080038009,38,0x28707660a34062c0eb002204903228643002a01ca25e4022840118fc2f005f70a0715660a545f8041d0896112047c0c62071410cc5f00c6b08f0073460e8bfc17fe2f185f607c1⟩,
⟨3040,0x6ea3723b7ad8feb1858620407083781b60d8030815404001c,43,0x4e8149001915fc01585db84df15e41bec6400c8a0fa4200412780ac190c1120225831d083a2f8023c0061008a100463f0bc017dc281c559882a1044208014a8bf011f0073460e8bfc17fe31ac5e307c1⟩,
⟨3206,0xdc06c030414009d04d026410e01c,8,0x176e2bf8579029419001f484008822⟩,
⟨3210,0xdbd6c7f58c22010203841b00d406802c014009d048822010e06102c015409e048022005002000c,26,0x5ee062f0cc818ec33281d6122c044c289051a09ae1438385076618cc06240c40b4015ce07305fe0a6809be2ffc5e30bec⟩,
⟨3040,0x3751b91dbd6c7f58c2c310203841b60d8030815404001c,69,0xb9617721abc634893c0c5e2f7035c06640c76165833281d60226144828d050e0fc01f6c3b3029405262bf85db8c8a190e062c26f802a004203940110027004c09200560235190c14f040e861c12c02f805fd01cc12f211e00308045080231f85e00bee140e29a0415082210400a545f808f8039a30745fe0bff18d62f183e08bec⟩,
⟨1643,0x34d806b,4,0x191619ac5fd0bec⟩,
⟨3179,0x3751b91da66c7f58c32016188784080e106d836417406102a8070032009,66,0x34388ae17161d4444d8bba176c14305750ae610361a2c0c402930c6a1d983230c5f0a1c1934331851a082e075820c859608f81ae064389390316137c0110027004c09085fd01cc12f211e00228ab310542088410029511f007342e486190c260394015040118fc2f005f70bf0183a2ff05ff8afe16982f183e08bec⟩,
⟨3179,0x1ba8dc8ed3363fac61900b0c43c204070836c1b20ba0308154038009,32,0x3161d98012050e09be1468149080519021f4811a8c6b15fc25e4022882a1044208014a88f8039a00a82008c7e17802fb85f80c1d17f82ffc5e307c1⟩,
⟨3188,0x6a685861980c803841b20c104e8184030009,25,0xc8718e8062c01200290e0a137c11788050fa4200411a8bfa00c2100463f0bc017dc2fc060e8bfc104003945e307c1⟩,
⟨3179,0xdd46e47699b1fd630c80586204070836c1b20ba0308154038009,40,0xa3414380eb07660b2c062035c0c871272062c26f8022004e009863a0af215ce2edc635802a01ca2fe84bc8045080231f85e00bee10400a545f808f8039a30745fe0bff0b92184c5e307c1⟩,
⟨3201,0xdd46e47699b1fd4d05e01c20d904c81840aa041,14,0x62f84f00c9a105c20c859608f8107c35c04df101620142e48bc6⟩,
⟨3040,0x1ba8dc8edeb63fac616188101c20db030815404001c,56,0x176e2b9c57f018805261d98287051a03ac165835c0c87127220440c584df18d600a80728022004e009805602351902184c2e48be017f425e423c0045080231f85e00bee17b82f5c332066b0398281c559882a1044208014a8bf011f0073460e8bfc17fe2f183e08bec⟩,
⟨3040,0x3751b1fd630c8c586204070836c0c2055,32,0x190c32044070235057608f81600be0104020a814a8c7f11f011e00e6806118fc2f005f70bf0183a2f6c5ee06640cd607305fe0bff17ca2acc3e08bec⟩,
⟨3179,0x19d0161836c1b00b704e821c0c2021,21,0xbb616062bc4337022e10661c08407018b057608f80cc02c0060a2fb85f80478119823e00e687c1⟩,
⟨3199,0x19d00cf03781820b7050026812c01e,4,0x57420cc15d87c1⟩,
⟨3201,0x1a6c10f03e817c0bc05b82b815809a,8,0x85a230c3a9066c17f4073063f0bec⟩,
⟨3210,0x358c2c310f08683801900b003e81c00c105f02dc14009d04d026411a06102e008003e010,32,0x59a14f017089230aec1bac037818910840e7038e87030f5a0ee064087650de8062c00b840111982088387006118fc2f005f70bf0183a2ff05ff8bc6⟩,
⟨3210,0x3751b91d630c8058621e10d07003201600a605002200fa07003301940c105f02dc14009d04d026411a06102e01680aa04101f00e004001f,42,0x7901520866040816b81a217681a2c53308fd01ec1ae0166858c05c20b7c37588420ee80e580880118035206b8645066b005a23304110adb02740160287040118fc2f005f70bf0183a2ff05ff8bc6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨3210,0x6ea3723ac61900b0c4080e006d836014009a04c81840aa01c,78,0x4d8893e137c1ac026f86b809d216300eb06a40f961dcc3a9041408222290467049419140b1063f80580a1c26504cb0825128a17b81478c860398176c4bc8999008a10044fd0a4814d02a341fd03f808f02088635870e16062ed85788afe176e2bc85740b2f17702bcc5cb8bba15ea32003e902951198232c4d488f8039a018463f0bc017dc2fc060e8bfc17fe2f183e08bec⟩,
⟨3211,0x1ba8dc8eb1843c2040fc03c81b00d406082fc1740b704e825011a06102a810406e005,30,0x4d8893e137c1ac026f86b809d216300eb051a00b01a9028707cb0ee21dcc3a904140822229024a01cc18fc2ff05ff8045119820885e30bec⟩,
⟨3212,0x6ea3723ac61900b0c3801600a605002200e0065030417c0b8056828013a08d03081680aa04101f00e004001f,41,0xf202a410cc08102d703442ed03458a6611fa03d835c02cd0b180b8416f81100a34016037581a90a1c21080c587710ee81d941cb066b005a100463f0bc017dc2fc060e8bfc17fe208809d0bc6⟩,
⟨3213,0xd63652043418c0b003801980c905782b014c0960468220100071030817004001f,16,0xa780b3462002e10e06145c08c050e00c2005c2008c7e17f82ffc09d0bc6⟩,
⟨3213,0x3751b91d630c8058621a0c60580220101070030415e0ac053027413209604681840b805902a810404001f,30,0x29e0c4002a605d008101ad0344062c3b30c8d0d161bec47e84df0d7013a42c60061002e100463f0bc017dc2fc060e8bfc17fe04e83758bc6⟩,
⟨3213,0xdd46e4758c320161886831816008804041c00de065030417c0af056029813a09904b02340c205c02a810404001f,27,0x139c34584df11581c841ce05360e1214f02bb02cd05be0b88646848f0dd6018463f0bc017dc2fc060e8bfc17fe2d441dc0bc6⟩,
⟨3214,0x69b06402c30a004401820b105782b00c204101f00e004000c,22,0x1a680230714029416b81ad08f61a2c0c588a210f61eb41ec0bf717f4100463f0bc017dc2fc060e8bec⟩,
⟨3215,0x6b1864022c10d05c02d81600a003c81c00be05802bc14c08704001f00c2058028013008203e01c008003e011,23,0xe281ba02d70c7e0ef40d109b40d1622ac456068407381c2429e02cd05c007303358bfc17fe0ee05e30bec⟩,
⟨3210,0x3751b91d630c80586204070036c1b00a004c81840aa01c,82,0x456053a0e121a2c29e01ad035615d8647818b0ecc143828d058b0b2232343758842191c1c743a88c8c19160b1009d02bb05242044407081d1038206c6450b97165e2bf856d8b5117742ee05db8bb615ea2bcc5790af119001c383e901cc0bb625e44cc840113f429205340a8d15342a981fd03f808f0233041108f818d60a5446589a9039a018463f0bc017dc2fc060e8bfc17fe2f183e08bec⟩,
⟨3210,0x1ba8dc8eb186402c310203801b60d805001840aa01c,54,0x16f851a0dd615d8287084203121cac5968ae6176c2c0c15a8833101c321c38102bb0316039410582230044009812400ac039208d46450bfa08f001142008a07151a0fe0466082211f031ac14a88cb135207340308c7e17802fb85f80c1d17f82ffc5e307c1⟩,
⟨77,0xce80b0c2300c105080dc038005,6,0x15d881f009a0a545f807c1⟩,
⟨3211,0x358c2c30b004601c00c105b828013408003081600aa050020808003c01c,34,0x1100ac046a062c3e9076605280a4c57e8bb6160631fc28705fd0a3417b817002df008a100441102950e200aec0308c7e17802fb85f80c1d17f82ffc3e08bc6⟩,
⟨3212,0x358c0db05b8280134087030814403c011,25,0xbb916a82c1829b0c7f0e422504383883a09be143829e01a6035206ac47c01cd0e200aec60e8bfc17fe15d85e307c1⟩,
⟨3216,0x1ac60e7036c13e08e04381c40c2051,13,0x5360e42250441d04df0a78143827385430a2e2ffc2bb0bc6⟩,
⟨3216,0xd630c8058610006d82f016e0a004d01840a201e,29,0x7af10841a2c5988c9016a82ee85dc8b07160c0ad4381018b19182330388006118fc2f005f70bf010660aec47c01cd183a2ff05ff87c1⟩,
⟨3217,0x100078830417c0bc05c028013e09a04b024410e01e,7,0x2ed85968b0310840ad43d78702⟩,
⟨3218,0x1b91d36067c220100078836c16e0a004f82400fc07c02a81400700300100070022005,35,0xa001700a50fa404e814a02930d94265847108e319021d48451089210842cb457e8bb7176c2c1058181cc18fc2330411080e052a2fc041988f8039a30743e08bec⟩,
⟨3216,0xdc8eb186402c30b00460220100070036c0c205802a808003c01c,40,0x4204080530174056a32480c58c910d1611ec23f047d079a322c1fd047811981c4003088331920203815d804d07f0100463f0bc017dc208814a8bf011f0232c4d481cd183a2ff05ff87c1⟩,
⟨3218,0x33442c305f02e014009f04e826812c087030810404201e,14,0x5db0af1160608bc15a86f40fa41c0811a818b047c06605f707c1⟩,
⟨3211,0x3723ac61900b0c2c011808803801b606102c015403c01c,41,0xac0de803940c48ae6176c2c0c15a8702031632302bb0c8b091e1bac6480c9210661c4040702bb08f0018402288cc11960a5402683f81352100463f0bc017dc2fc047c01cd183a2ff05ff87c1⟩,
⟨3212,0x6b1832016008083801820a0048823811006102c0154082020,10,0x16f851a0aec14380c4872b091e1bac0d70bc6⟩,
⟨3216,0x1a6c10f0700338118080036c17c0b7050026812206102a8080038005,22,0x1300ac046a1f4814a099619021eac3d68c8710842fe823c00451198208814a8bf011f0073460e87c1⟩,
⟨3219,0x3699b1fd200c8028012806082c412206102080dc03e005,22,0x62f836e06d80c1819883a606fc0e2816b847b0d1601383d587af0f521eb464383d807f40b001620bec⟩,
⟨457,0x19a208c02600c205502080dc03e014,5,0x20b039208d416007c1⟩,
⟨3212,0x358c1990b004601c00db056028013409104702200c205802a8080038005,25,0x751114823385db0c9019182bc45978ae815fc2ee05db8af315e4073063f08f808f0232c4d481cd183a2ff05ff8bec⟩,
⟨3212,0xdd46e4758c204070036c1b20a004d024410e06102a807c038005,44,0xa780b3438202de1918138426f88060eca1ae02cb01d60a34016028707660de425e45468822058008bc0e705c9049e1f4814a870e03920fe0503804508f02fc046608cb135223e00e68c1d17f82ffc5e307c1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨3212,0x3751b91da66c7f58c32016188101c00db04881840aa01c,65,0xc8d10841c74452051a0ea614383b287660524204440e881c103632305978afe15b62ee05db8bb615e62bc8578822f192607385fd01cc145c292046608220580093c3e902950e1c072464585c91914013447c0a8d13f40fe05038045080211e00308c7e17802fb85f808cb1352073460e8bfc17fe2f183e08bec⟩,
⟨3213,0x6ea3723ac61900b0c2e016c0b005002200e006d82b0140099048023411006102c015403e01c,66,0x620070909be14f00d301ab191e164464686eb1084323838e88a40ea6204440e881b052820942988118027407304cc801708020fe841102c005880fe023c018b176c2bc45dd0af515b62bf85db8af2165e2ee0579822f049e1f4814a870e00c231f85e00bee17e0233046589a911f0073460e8bfc17fe2f183e08bec⟩,
⟨3213,0x3751b91d630c805861700b60580280110070036c1580a004c824011006102c015403e01c,27,0x20701490c73191a2bf85db8af2045e233041108f8049e1f4814a870e00c231f85e00bee17e0232c4d481cd183a2ff05ff87c1⟩,
⟨3214,0x3751b91da66c7f58c32016188101c00db05601840aa01c,49,0x30069a00641b4005118be13400598c89034c015826f873f0df403946468bf717f401845240a5b15342a980e48c8b0b92322802688f8151a27e81fc09a9140e01142008c7e178011e00e6818b19182fb85f80c1d17f82ffc5f60bc6⟩,
⟨3215,0x1b4cd8fea6b3f812806c826411208702080e0022005,14,0x62f834506d002c4057019c009c137c1ae073f0df403945e30bec⟩,
⟨3216,0xda66c7f5341a80a403201820b7056822010e06102c0154022005,22,0x1ac887706b81c7c1b4064618be134033180b3191200900d3005609be2330613089017f822585f60bc6⟩,
⟨3210,0x1ba8dc8ed3363fac61900b0c4080e006d81840aa01c,62,0x1ac887706b81c7c1b6864618be198c20304170832165823e06b8100c324058c0bb915e808bc6478c26112c2240647018b19181c383e9024f0392322c2e48c8a009a0a540308045080231f85e00bee17e027e85038a2e14b62a3455983fa07f011e046608cb135223e00e68c1d17f82ffc5f607c1⟩,
⟨3212,0xd6306402c00e006682c0140091046022010e06102e0160040010,14,0x16682de0a780aec2bb07040e0406203958c1d17f82ffc5e307c1⟩,
⟨3214,0x6a682900c803381840b00550280110010005,5,0x4d00166322426f8bc6⟩,
⟨3215,0x1ac619005802000ec07403801a00cd058028012208c044021c0e006102e0160040010,5,0xc6d17162ee85750c8c⟩,
⟨3216,0xdd46e47699b1fd630c804080e006c835019a0c104c824411808703081700aa0440100040010005,25,0x7af191e26e04ab08fd0d16139c2bb0c8e09be201862f862f0d70164c2cb01d60b922ffc0228a5b151a1e7437a0bc6⟩,
⟨3212,0x3699b1fd6308103200e006a03341820a0048823011008703081700b005502200e006e0240100050020008,14,0x19a00ae18be1ea464383d80b2632300eb0bfa17f82ffc5170a8d⟩,
⟨3040,0x1ba8d8feb186462c3102036c0c2055,70,0x5707a9190e0f600c407b10680137c0e784e90b1a32305740bb815e608c864806f40e1c1e7412780ac006e0084005013a03161438083003c182c0a9014d029d0558322846603fa11960fe04d48be0145c28505038bfa12f223e023c01cd00c201142008c7e17802fb85f80c1d17b62f705eb86640cd607305fe0bff17ca2f183e08bec⟩,
⟨3210,0x3320f907903a81b00cd064828012208c044021c090010,16,0x136224f848404db09ae1c280c30b4215d02ee45dc0bb715e82bcc57907b1⟩,
⟨3210,0x358c2c307c836c1b009903c012003a00d,54,0x35309c20d56265c26d86b110862e545a08b8d12a423e85dc0bb613522ba057308cb030c1c3838287140fc008c81188c8a19061ec43ce850e031600d001781cc13062664200824f100223e00e686fb09be018463f0bc017dc2fc060e8bfc17fe04e85e30bec⟩,
⟨3210,0x1ac616183e41b60d804c81e009000d,25,0x81c05240a3c57f0bb715e432003e907f810440a54645013a00c231f85e00bee17e0200447c01cd183a2ff05ff87c1⟩,
⟨3212,0xce036c1780a004e825011801c,3,0x2070149028f⟩,
⟨3216,0x4580f907903a81d20c9,3,0x26d049e093e⟩,
⟨3219,0x1f80e407103200f907403601a80d006603241820b8050024411008703c0120088041,9,0x48f0d5e062448c049c0e14136826d81ae⟩,
⟨3220,0x1b91da66c7f58c3200fc07203881900bf03f01f20e807003601a80cc06082e0140091044021c0f006102e012008804101f008003e00c,30,0x22806ca0d56240435706af0a9a26f862f862f0a42148c0898a6917622a4c54702e108f60b34345853c0f681ec82bb0c9309be2ffc2870bc6⟩,
⟨3221,0x21e0fc03e41e80e806c02f01700b705202500f0037,3,0x10483e586ae⟩,
⟨3179,0x3723b4cd8feb186402c30bf03e41ba0db06c02640f006102e012008801c,66,0x26c8725093826c44df0c950ee6046064a02c418fe31ac38708cb07f026a44ca082b104a20a840e097908f01bec6450b03176c2bc456d8b3415d02ee05798b4217722bd05cb8c8c15fc2edc579082219202ee857a8c800fa41fe014a880111f007340308c7e17802fb85f80c1d09be26640e60bfc17fe2fb05e307c1⟩,
⟨3220,0x21e0e403c81d40e807203601a80c9044021c090044,7,0x127048304d909b61c944d88b34⟩,
⟨3179,0x1b91da66c7f58c32016185f81f20db06c02640f006102e012008801c,70,0x3400684073e1c8438503b809b21d4c431085d082032541fc06a613521aac47e890111f4123c24a06ae0d5e26f84db0c94102232186358c90172e2d085c68b8117742ee45dc0bb7176c2bd457a0af315e42bc464007d20ff0208814a81cc12f2260c4cc8478100223e00e686fb09be018463f0bc017dc2fc060e8bfc17fe1f045e30bec⟩,
⟨3222,0x674049416008083e41b009904b023811006102e014009e020,17,0x2b816060aec5db02cd0bfa2bc4170823311f4122c24a06eb11f011e012787c1⟩,
⟨3222,0xce80b0c49416008803e41e80e806c026412c08e04401e00c205c028013c04000c,23,0xf3408102e102a60b3415d818b0ff41e743fe823215ea2ee85cb86af192c2fb85f80478049e200447c07c1⟩,
⟨3223,0x358c2c312507202c011007c83a01ca0d806382640f006102e012004000c,22,0x484050e09b414482bb0c960a781c8438a070a0df6137c0308c7e17802fb85f80c1d17f82ffc4df0bc6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3224,0x19d01900b0c4941100688324132097043813c04000c,17,0x1020344054c345818b12661ecc4d482bb11961c343870bee17e011e02bb07c1⟩,
⟨3225,0x65d86402c308803841a20c9020808001c00c,7,0x688081068b031624cc3d98576⟩,
⟨3226,0x69b05862141050440120074028010406e02000e805001c00c,19,0xf8007901d1034000a00810c230146062c335802d080231f85e00bee17e0307414e83fa⟩,
⟨3222,0x1ac61900b0c4941c80a503e41d00e506c02640f007403081700b4048022007402800c,55,0xb84166847b05761a2c38107b419340fe04d48c9902e8325864c00f60a04044028709060aec136426d8c970cd600b420086fb09be018463f0bc017dc2fc060e8bfc17fe2ec850b0bb4143027ec5470bb1142a29ac5d98a17020c0ab014e829a08f026f83e08bc6⟩,
⟨3222,0x358c32016189282940f907903a01ca0d806b02640f007403081700b4048022007402800c,33,0x70e0d4c08cc355890109161ab83578b9615e82e345dc8bb616842cfc64b09be136c11e0127880111f01bec26f806118fc2f005f70bf0183a2ff05ff8bc6⟩,
⟨3223,0x24a0fc03e41e80e80738360170078,7,0x232c4d488d511f41ab835788f8⟩,
⟨3224,0x49422807c83a01ce0d804c822010e078,13,0x8cb13521c383fe823019001f8064b8b9615e8093c40088f8⟩,
⟨3222,0xda66c7f58c32016189282940f907903a01b00d606a02640f007403081700b4048022007402800c,24,0x938241826c84db16842cd85dc8c980e4a1918319862f192c1bec26f806118fc2f005f70bf0183a2ff05ff8bc6⟩,
⟨3179,0x3751b91da66c7f58c32016185f82940db04c81840b2055,31,0x18cc3178646127824f864b0c6b1914137c35c04e90b1812c02c5858d0b92176c4bc898313320734022840118fc2f005f70bf0183a2ff05ff8bc6⟩,
⟨3222,0x1a9a10403c01900a803881a00ce06102c0154082005,18,0x16503aa070a0ef02688029092c32245538a5c17f42ff002b047b09ce137c5f60bc6⟩,
⟨3225,0x6b1858611c07c836c1b00c804c82000ce06102c01540a001d,41,0x843190617f44a907b611f40b7416f8a8f176429743ce8c8e0316008409d050e0078041860b02a405340a7415608f808f00734030804500ac137c2008c7e17802fb85f80c1d17f82ffc5e307c1⟩,
⟨3226,0xd6308181a80a804e82340c205802a811004a005,15,0x14383b8851a069a075c027004f06422fdc5fd0bfc17fe01145e30bec⟩,
⟨3222,0x3699b1fd630c805860f9074836c1b009903381840b0055,58,0x89851a072014381a687660eca062c01480240034326809d0c8c15fc2edc5790c800fa41fe04110295193229a450a8bb1192c139c23d80560d16137c4dc088a127818bc3198bf717f425e423c0061008a100463f0bc017dc2fc040088f8039a30745fe0bff0cc62f185f607c1⟩,
⟨3226,0x69b33fa0ad,3,0x309844b0890⟩,
⟨3227,0x69b0150028,13,0x8a608640e981c48381069a32685e38bf606b82fdc5fd0bec⟩,
⟨3222,0x1b4cd8feb186402c307c83a41b60d804c81840b0055,31,0x2ed05190a5f016232241b1802906cc326c273868b09be270449f088e00a2191862f8c960cc611e00e6840118fc2f005f70bf0183a2ff05ff8bc6⟩,
⟨3228,0xa483901a806a03281840b00550248104052005,29,0x1a201cc0dd4058813a0b220a9009c012f0cf628c800d01d706102a6c4f80bb41762297c52e002d008a0dc41b3004e00ac00a42c98368⟩,
⟨3228,0x3699b1fd4d05181ce0d403081600ac0550248104052005,16,0xdc134c27180b5191232701b40c5f136c194c3358bfc002e13d002b0029⟩,
⟨3229,0xd630c805860f907a03a01b00c104c81840a2049,28,0x17702e5457406af03121ebc47e87040de81e74345853c0316139c27181a60aec018463f0bc017dc2fc060e8bfc17fe200435d0bc6⟩,
⟨3225,0x6d3358c32016185181f20db06c02640c205802b0154092029,63,0x2edc57f0af2052420a811707d2104426a43ce829507f0062c64c833403380f3405800b1027428c800d0a1517682ec452f8a5c191232744df062f06d218cc3230c9c0052015827a097900c20114127880111f0325860205a013060dc41b30478039a01382008c7e17802fb85f80c1d17f82ffc3e08bc6⟩,
⟨3229,0x24a0fc83a01b00c904c824410e048,17,0x9a90f66232c26d870e0e2808cc57a8b4217742ee45cb8b96049e1bec3ce88f8⟩,
⟨3230,0xd630c804940f907a03a01b0099048821c0ce05002400a4048006,39,0x3100382053c0a9a0ef05540bb617642bc45180232060c1040387033406dc0d8c46583f80d1626a447e88fa0dd61ab83578c9d0f3a093c40088f80d740dc41b304780df6137c5ff8bc6⟩,
⟨3230,0xda66c7f58c32016189281f20e80728360132061028012005200c,29,0x345015c02c45180bb213f802940ce00230330062c64f0c5f137c18fc030801706e20d9823c004e080231f85e00bee17e030745fe0bff⟩,
⟨3231,0x3699b1f12503e41d00e406c03501920990438154090005,15,0x241824e04db09b22d0859b0bb919301c94323005a0c6618bc35d06fb⟩,
⟨3232,0x358c1c807403941b008804381840a2048,11,0x1448287053c12101c8426d04db09be2ffc2bb0bc6⟩,
⟨3210,0x3699ac61900b0c28c0f906d836013206102c01580aa029,46,0x38706a604641aac480848b0d5c1abc5cb0af4171a2ee45db0b42167e328064f09be136c327c37d8c8a09be32644bc899908f001842008c7e17802fb85f8024f100223e00e68c1d17f82ffc35d0c96180816804c18bc6⟩,
⟨3225,0x4941c907c83a01ca0d805c02a4110028,14,0x24783580d5e2c645cb0bba17722d0c5a108f808f01ae84df0859⟩,
⟨3230,0x11403e41e40e807283601ac0c104c822010e041,16,0xe1c1a9811906ab1202122c35706af172c2e4057a024f10021ae84db09be⟩,
⟨3230,0x7c83c81d00e506c03581820a904c821c082028,19,0x2ee85cb8af50d5e08c824784870e240d601ab8b181772327842c89be049e200435d06fa⟩,
⟨3210,0x1b4cd630c8058614607c836c1b009903081600ac055,40,0x17742bd45cb8c80192e121c43287d906b20d5c58c0bb90e34326032306330c5e327837d0c9b191432584cc8478180816804c1806118fc2f005f70bf0100223e00e68c1d17f82ffc35d0bc6⟩,
⟨3222,0x9283500f607402dc1520a604c8258110028,15,0x2ed85908af10fc208bc24704870fb2217c1ac835708f0093c40088f8⟩,
⟨3231,0x9283f01b607c83d81d00b805b829812c095,8,0x9281ac83f087e00fb423e023c06ba⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 6 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 6 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3233,0x3699b1fd4d092828c0f9074039c1a80b704c821c0c205802b0154092005,27,0x232835907e1091612281178c9f172c2bd05908bb9176c2c6058a8c960df4326c46a871f19382ff023c024f100223e035d070e⟩,
⟨3234,0x6a685860c8060828413206703081600aa041,21,0xbb114b82854647003c004806980c5879d0ff0015826f840118fc2f005f70bf0183a2ff03e08bc6⟩,
⟨3213,0x6ea3723ac61900b0c1e80e807283801b60c804c82200ce06102c01540a0011,59,0x126431707710eec323059a0afe17762edc57b0af210ba08bc6468c8b0fa42088156003c14142aa05478a4a13f82a6c50a8bb317642ec452f0a5d14b8323801201ae12f2093c400805609be100438708cb1352018463f0bc017dc2fc03198ca208f023e00e68c1d17f82ffc3e08bc6⟩,
⟨3235,0x6b1840c0db050027413209604882200c205802a8110010005,25,0x1d70a340c84287001a0ecc04e86460afe176e2bc811787d210440ab04bc8045049e200447c01cd183a2ff05ff8bc6⟩,
⟨3215,0xd630c801d00e5070036c1900a004c824411008703381840b00550280040010005,39,0x323c4ab07b70f5e1a2c23d86eb0274143816f8106182c0a9014d029d052a328c5478a1517642ec452e8a5c191c2fc047c0478008a015826f870e119626a40e68c1d17f82ffc5e307c1⟩,
⟨3213,0x1ba8dc8eb186402c307c83a01ca0db06c826411006703081600aa050,50,0x42104141326327c3ee022f172c2bd05978b2117722ee05db0b18162e2c541ac08590e32321c64d8029191e062c6468bfa0802093c40084df07f01c3846589a91016018463f0bc017dc2fc04df0ca2100c11e047c01cd183a2ff05ff8bc6⟩,
⟨3213,0xdd46e4758c32016183e41d00e506d836413208803381840b0055,34,0x5dd0b8b15d431b439589560f5e23f4382068b0a78062c28704e709c606982708576191a018463f0bc017dc2fc026f8ca2100c11e047c01cd183a2ff05ff8bc6⟩,
⟨3213,0x6ea3723b4cd630c8058614607c83a01b609903081600ac055,44,0x176828c852f80b0191c0cd01b4804e034c326c0c586fa0de80394646862f0c6619186508979180816804c180611196015826f8806080231f85e00bee17e00fe81fc09a91016322823c01cd183a2ff05ff8bc6⟩,
⟨3215,0x6d3363fa6c19003e41d20c803381840b004902200e006e005,16,0x176828c852f80b0016c139c19a0029009c1a2c64d89b8111418bc3198663⟩,
⟨3210,0x3751b91da66b186402c30a303e41b609903081600ac055,29,0xc9b193822383230c8f191a0fe802b03f809be26a4403080b191425e423c01cd180816804c1840118fc2f005f70bf0183a2ff05ff8bc6⟩,
⟨1500,0x674049605b,2,0x2ee07c1⟩,
⟨726,0xcd1092c17601f,2,0x16b07c1⟩,
⟨3023,0x363c30b,2,0x5e78bc6⟩,
⟨3020,0x6c8062230b,2,0x5e60bc6⟩,
⟨894,0x67f015802c,2,0x1bf0bec⟩,
⟨933,0x68f815c02e,2,0x1d28bec⟩,
⟨930,0xd200b9c15c02e,2,0x1d10bec⟩,
⟨1641,0x69b811606b,2,0x3348bec⟩,
⟨661,0x668813801c,2,0x14a87c1⟩,
⟨549,0x19a404e0260038018,2,0x11287c1⟩,
⟨699,0x674013c01e,2,0x15d87c1⟩,
⟨74,0x19a208e02700c205b0208080034005,2,0x2507c1⟩,
⟨84,0x66886202c308e030414209f04e0154082005,2,0x2a07c1⟩,
⟨1647,0x347c06b,2,0x3378bec⟩,
⟨460,0x34d80eb,2,0xe60bec⟩,
⟨60,0xcd1047013806102a8104022005,2,0x1e07c1⟩,
⟨1294,0x6b1819804c,2,0x2870bc6⟩,
⟨1283,0x1ac8067033009c04c,2,0x2818bc6⟩,
⟨654,0x37579a212504001e60e105e02e814009e04c82280f801c,2,0x14707c1⟩,
⟨714,0x1a4005400b8058028,2,0x1650bec⟩,
⟨845,0x19fe05602a0058028,2,0x1a68bec⟩,
⟨882,0x690038010006082f016e0a0048810005c02c,2,0x1b90bec⟩,
⟨462,0x19a208c024411208702c00dc03e014,2,0xe707c1⟩,
⟨558,0x19a20cc03601700a004e824410e018,2,0x11707c1⟩,
⟨1247,0x6a68190048,2,0x26f8bc6⟩,
⟨72,0x19a208c02600f2057020807c02c005,2,0x2407c1⟩,
⟨456,0x19a208c02600c205701c008002c014,2,0xe407c1⟩,
⟨46,0x37af9a204c01540700240100044018005,2,0x1707c1⟩,
⟨565,0x6688130018,2,0x11a87c1⟩,
⟨172,0x19a208c02600c20550208080028008,2,0x5607c1⟩,
⟨171,0x19a208c0260070037010007c028008,2,0x5587c1⟩,
⟨844,0x33fc1a805c02c01580a60520220058028,2,0x1a60bec⟩,
⟨1414,0x6bc81a8054,2,0x2c30bc6⟩,
⟨1440,0x6bc81ac056,2,0x2d00bc6⟩,
⟨1399,0x1af406b03500ac054,2,0x2bb8bc6⟩,
⟨1138,0xd360bac180040,2,0x2390bec⟩,
⟨852,0xcfe03d01780b805b82c81600ad04a022010e028,2,0x1aa0bec⟩,
⟨459,0x19a208c02600c205701c008003e005,2,0xe587c1⟩,
⟨3010,0x347c2e7,2,0x5e10bec⟩,
⟨860,0x67f0150028,2,0x1ae0bec⟩,
⟨65,0xdebe68816e09803a016007803801b8080028005,2,0x2087c1⟩,
⟨1340,0x6b1819c04e,2,0x29e0bc6⟩,
⟨57,0x19a208c0260070037010007c022005,2,0x1c87c1⟩,
⟨3100,0xcd10460130057024810403e005,2,0x60e07c1⟩,
⟨3102,0xcd10460130057024810403a005,2,0x60f07c1⟩,
⟨58,0x19a208c027412a03801b807c022005,2,0x1d07c1⟩,
⟨1646,0x19a20cf02f816e09f04d02380c2021,2,0x33707c1⟩,
⟨1644,0xd2002b815803b,2,0x3360bec⟩,
⟨1152,0x6f5f34407401e00e006e032010007c032005,2,0x24007c1⟩,
⟨3130,0x1a3e053821c05c028,2,0x61d0bec⟩,
⟨1741,0x334410005f02e01600a004d025011801c,2,0x36687c1⟩,
⟨1648,0x334419c06a827c11603d,2,0x33807c1⟩,
⟨3004,0x1b7fcd10928172073,2,0x5de07c1⟩,
⟨3131,0x34d82eb05f82dc08002e,2,0x61d8bec⟩,
⟨3114,0x6c80126056,2,0x6150bc6⟩,
⟨3142,0x34800c105f827c06c02e,2,0x6230bec⟩,
⟨3137,0x369830b07883a40c8048,2,0x6208bc6⟩,
⟨3146,0x34800b7053821c05c028,2,0x6250bec⟩,
⟨3052,0xd360b9c07402c,2,0x6310bec⟩,
⟨3014,0x3640093,2,0x6360bc6⟩,
⟨3170,0xcd106701780a004d025011801c,2,0x63987c1⟩,
⟨1985,0xce8047813c05e01f008002c00e,2,0x63d07c1⟩,
⟨22,0x1b4cd4d0c805861480a303a41ce0db06682640c205802b015409201c,40,0x2c2bc85738bb715fc323064387660316009064484e70d16223464d8c9c09e82fe84bc8478180816804c18061080231f85e00bee049e200433188220ff023e00e687d2052a2fc060e8bfc⟩,
⟨3180,0x1b91da66b186402c30a303e01d20db06c82640f206603081600ac055,65,0xef066210cc18302d707240d8c16202c007f01a2c64d8c8b135224f4443080509be0058287051a0548282c52f0a31151e29284fe01d706102ed05d98bb217622adc55b0ab51568105c331866b12f200b4022841f08f811e00e685960c8c18fc028805a18be30102d00983080231f85e00bee17e030745fe0bff⟩,
⟨3187,0x358c2c307c036c13209604401e40ca06102c015406e029,45,0x23031600683b3013a19182bf85db8af2045e1f48411050e009a0a5428d02a41416075c5da0bb1156e2ad020b836d12f20114127880111f0107c23e0478039a1658028805a080231f85e00bee17e030745fe0bff⟩,
⟨3194,0xd630b0c2f20e806d829813209604401d00c205802a811006e028,46,0x3a9887b10221dc41ac829419182c6057f0bb917702edc57a0af315e408bc3e908220a1c013414a851a054817b850581d717682ec455b8ab4039825e4022840118fc2f005f70bf0049e200447c01cd183a326c5fe0bff⟩,
⟨3213,0xa703380dc061027812808c00e,3,0x15000a40147⟩,
⟨3187,0x1b91d630c8058614e0a505181f00e8073836c1b209903c81980ca06102c01580aa048,66,0x14e8c8b03a62a3850409fb059a2ed05d8814903b4075c289051a186c323429e09640d0805d0320006f176c2c543458c960c6a0f8c3558417083231e864d8c730e3e1c3846583f800da26a4392873f100a137c33585db12f2018400b802d008a107c23e0478039a1658028805a080231f85e00bee17e030745fe0bff⟩,
⟨3188,0x1a9a16188181f00f107403641ac0d406403041700a604e82200f806d03081600980440140090030014,26,0x2dd0c7416c02bd05740bb91770006858c0b17025e0d641ba88800d1e19ac2008c7e17802fb85f80c1d19362ff054d867b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 6 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 6 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨3180,0x3723b4cd630c8058614e0a505181f00db06c82640f206603081600ac055,65,0xbb7162c2bf81ac8c8c190e1d980c58024016c139c3458c740fa41fe0411050e052a14682c882a414bc075c1840bb317621c6837d0ab61568326c20b8c9c09e013d06398c6c17f425e40308045049e200447c041f08f811e00e685960c8c18fc028805a18be30102d00983080231f85e00bee17e030745fe0bff⟩,
⟨22,0x3699a9a1900b0c28c0f8073836c1b00cd04c81e40ca06102c01580aa049,57,0x75310f61dc41ac8c8c16302bf85dc8bb8176e2bd05798af21022320064307d20ff0208800b0295054817b852f01d717662ec438d06fa156c2ad064d8417193813c00e60979180816804c18061008a200447c041f08f811e00e6859600b4100463f0bc017dc2fc060e8bfc⟩,
⟨3187,0xcc83c81d40e807203601a80c9044021c090044,6,0x5a10c9417722edc57a0af2⟩,
⟨3188,0xd483c81d40e807203601a80c9044021c090044,6,0x5a18c9417742edc58c8b16⟩,
⟨3211,0x1e40ea07383901b00d406483041520990438120088041,12,0x1900121c3ec835906ae31d0639871a110c0dc440086fb⟩,
⟨22,0x1b4cd4d0c8058614607c039c1b60d806682640f206503081600ac055,53,0x23031602c43b3036319181a2c57f093d176e31cc5790c800fa41fe04110295054828c40eb8bb317622ad855a041706da326c64586fb09be00580e6097913320184022880111f0107c23e0478039a165831f805100b4100463f0bc017dc2fc060e8bfc⟩,
⟨22,0x1b91da66b186402c30a7052828c0f806d82640f206603081600ac055,39,0x322c64d84df06da13c020b8ab41762075c28d050e002c31b002d063f0c8c317c0e60979133223e060205a013060184022840118fc2f005f70bf0083e11f023c01cd183a2ff05ff8596⟩,
⟨3180,0xbc03e010007903a019c0b0038,3,0x193420b8419⟩,
⟨3215,0x6b181ca0d806082a413208703081740aa048,25,0x72009b20d5c5a10b1817722bd064009080fa41fe028702950a340a905f80c1d17f8200437d8371110a137c5ff8859⟩,
⟨3233,0x8981d00d806483101700a9052022010e048,6,0x39004d906ae2d0858c0371⟩,
⟨3235,0xcd1047013806102e010402800c,4,0x20c0a6814e8295⟩,
⟨3215,0xd6308181ca0d806a030415209904381d00c205802a8120082005,22,0x64007d20ff0328c57a0bb9194200dc25b01d7191e2fc060e8bfc008a200450a86fb110a137c5ff8859⟩,
⟨3215,0xd630b0c2f20e506d82a413207403081600aa048,42,0x11787d20ff02bd06518bb9006e12c458c0c7a06ae1c6438708cb07f026a44028c8f10b222141b8897908f00114200824f100223e00e68a1517622ad037d84df00c231f85e00bee17e030745fe0bff⟩,
⟨3233,0x83840c0c105401d00d40680338104070037014809002800a,9,0x3e001e207401b0035e07920c1819a0a31⟩,
⟨3236,0x66886402c308e03941c20d806483041700a0044021c0c205502401040780310148068030014,15,0x7281520295045c2bd05dc8c6912761a2c0c5836303380bb41ec0bee⟩,
⟨3236,0x19a21900b0c40c2020a004a01ca0e106c03501920c105c02a014008804382000e807203401840b0055024010407803801b00a4030005,15,0x75c181002a05ae02c4652027307ca06bc1f501d00382011450a804e⟩,
⟨3215,0x6b186402c310105e41ca0db04c81e40e406703081600aa048,47,0xcc818300ef07920e282198ca4100a1ff44d483f819420dbc0270c9b191e1bec26f866b12f201840168045080231f85e00bee17e0093c40088f8083e11f023c01cd183a2ff05ff859617622ad05250bb2156a28c45d98ab6⟩,
⟨3233,0x69b029012805401a00ce0580248110070005,7,0xd1005800b50052013864d84f4⟩,
⟨3194,0x358c32016185e41ca0db05482640e806102c01540a2049,28,0x18f41c6438708cb07f022244d4868b0ad4139c0e681d700ac25e4022840117622ad01b886fa00c231f85e00bee17e030745fe0bff⟩,
⟨22,0x6ea358c0db04c81c80c2056,85,0xbb715ce2bf80c40c8c0f6a1d98643853c031612fc0120496191c31e837d037119421f48411050e052a146815201d7194413c802b04f4191e29785188bb317622ad855a0c6c0c5e18cc00b059608f8107c35c0c8a18d62fe847c0478039a0184022840118fc2f005f70bf0183a2f6c5ee0bd70cc819ac0e60bfc17fe2f9452a8a6214de2b1c5d80be0037807046150c040b401a404cc8577130625e46028c75⟩,
⟨3179,0x6d3363fac61900b0c2900e506082a40c205802a8124082008,40,0x9161a183958b8915d02ee058b835812ac22243820c870dea1a2c29e018b0a1c139c27181a609c215d86470c5f10b218fc5fd006109e801582008c7e17802fb85f80c1d17f82ffc1b88883⟩,
⟨3194,0x125081828007403081740a204c02480e004802000e005001a00a,15,0xf8816b81d011960fe0096838a135203982b50569034c11e04f8013a⟩,
⟨3210,0x65d858619007883341820b004e8230110010,4,0x3101edc3cf818b⟩,
⟨3214,0x9283f01d80e606701f20e807383701b60cd06403101700a004e8260118078030816009801c,12,0xc2616d42840c9710361f801498c8c12f2260c41108f8⟩,
⟨3214,0x24a0d484001f20e807383901b80db066832017009d04c02300f006102c013008801c,20,0x11aa1ac046585b513522080647049b172c2d805a60b3415fc2ee45db8b18162c25e44c188f8⟩,
⟨3215,0x19d0125047814209d030813c032011,13,0x13d02a60b3410582c407f00aec4d4881f104023e011f0478⟩,
⟨3179,0x6ea3723b4cd630c8058614608f036c15209803081580aa049,85,0x6870c2627142da86b2192e2e505c40b5e176e2bf86460c8f031621943ec86f506b40d64647088011fa01b834586b809a613bc2780663016602d863d08220a1c0a5428d02a40bdc04e838d01d7003419182c980510c6618bc635888306e225e447c0c040b40260c0308017005a090812404f400ac2ec45040a4a1764282452f0bb3141402b0013823e046a11e00e68045080231f85e00bee17e030745fe0bff⟩,
⟨3179,0x3751b91da66b186402c30a304781b609803081580aa049,32,0x6d232843230c9c193631ac52f0a3117662828056002700ac25e460205a0130601142008c7e17802fb8121023e08f00734124023517e030745fe0bff⟩,
⟨3194,0xd2004001e20e807283401820b8058027412208c04401c0076010,15,0x19b0455089d0d0e1a184210b8b16602ee85dc8aea15d206203cf8822⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 6 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 6 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨84,0x6ea3723ac61900c4058620e08e03941920c1034819c0c205502080a403200d,50,0x5758bbb03102e3002a0c6d05762558132050e03943058152029518f41ed037b018b01e223f446c819c06c004b41e483d80d161ae05fc836e06de0d143318bfa0cd601840168045080231f85e00bee17e030745fe0bff048408f8518813a⟩,
⟨3214,0xdd46e472ec32016189282f01280728324150087034019c0b004801c00a4048008,27,0x2e585dc86af137c236463487a5127223e849d86f60d7026a4345818b18640fe01b1819c079a0f601a38334016202c047c0478⟩,
⟨84,0x3751b91d630c806202c3125039415009803381840aa048,59,0x31e83b307b40dec1438651818b01e2016025888fd11b206701b0035e07b0006834586b817f201501b7036f068a198c6470ab7146228545da0bb31762282c5050a08015800980270c9b17f419ac47c0061005a01142008c7e17802fb8121023e08f0092011a8bf0183a2ff026f8bff⟩,
⟨3194,0xce806781b60be04b024410e01e,8,0x103a0ae015a87020f420aec47c01cd⟩,
⟨3214,0x69b041c13608003e41ca0db06482a413009104381d80e206102a809802800a,48,0x1e20e141d502d714940f801f38bb203ee282410582c4039231e8206841411960fe04d489390d6431a03358242047c08d45f80b03176c2c545cb0bb916300d606438bfa10b20dc437e8885110623e035d09be08f611e00e68c1d⟩,
⟨3234,0x34d820e09b02600ec0710308154082037013007c02800a,20,0x1e20e141d502d714940f801f38bb203ee282410582c4039219ac121023e046a2fc060e847b⟩,
⟨3214,0xd36083826c0f9072836c1920a904c024410e07603481900c2055024009802800a,28,0xe2031e815d8ca211960fe04d488fa092832381a886ba08f02a5c5818bb6162a0d606438bfa10b20dc437e8885110623e00e68c1d⟩,
⟨3214,0x1ba8dc8eb186402c310704d81ca0db05482600d20670308154090010,56,0x19141d9828702950a340a900eb802a0158282c5da0bb1156e2ad03458c540c98165823e06b8191c2ba05dc0b1706b0321c0c58bfa12f200b40228401048408f823c0248046a18cc1b8888311f0073437e806118fc2f005f70bf0183a2ff044284df17fe21641a2864d⟩,
⟨3234,0xbc01e40ec06102c0154082038,4,0x832165823e06ba⟩,
⟨3214,0xdd46e4758c320161883826c0e506d82a413006903381840aa048,51,0x75c2cb859106e800c401b812f014a0ef40d101ad08f61a3c1a88ca2156e2ed05d88a0b141002b001101ae191c2aa454e8a9713fa19ac4bc8045080231f85e00bee048408f823c01cd049008d45f80c1d17f818cc1b8888509be2ffc326864b⟩,
⟨3236,0x6b183200c906082c012208803081740aa010,12,0x3101ec43cf87660a1c0a5428d02a417e030745fe0bff⟩,
⟨3237,0x19006683241600a004e8244110010,3,0x6203b307b1⟩,
⟨3238,0x1c80c803e41d00e106482c0140091044021c090010,2,0x6330939⟩,
⟨3214,0x6ea3723ac61900b0c26c0e506d82a413006903381840aa048,60,0x106631e815d81c911960fe04d48ca60f3e328c6520b4315d02c0c5dd0bb8176c2c6458b8b1506b0321c0c586b8044600880108ca2038e02b055b0a1714142ecc647064d17f401142008242047c11e0124023506e2220c47c01cd0dfa018463f0bc017dc2fc060e8bfc110a137c5ff8859⟩,
⟨457,0x67404ce19e08c036c13009104381840aa014,16,0x106631e815d82230392071c47c0242047c11e00e68248046a2fc01fc08cb⟩,
⟨3239,0x674033c0db05b824410e01e,6,0x63d08330e200aec47c01cd⟩,
⟨3240,0xc802c010107c838018206102e016009a020,5,0x5170d160b7c47e86eb⟩,
⟨3240,0x1ba8dc8e7406401f80e4070033c19007403941b60c905e02e01600a004c024411008703c01840b80550268120028010,21,0x41410841ac86540a8f176428240e488cb07f026a465309be0d7023e011f0478039a092011a8bf0⟩,
⟨3241,0x3500f206703081700b00550220104070014,7,0x2ec455a01d718d8165823e06ba⟩,
⟨3242,0x3751b91d630c803f01c80e006783200e8072836c1700b0050026012208804381e00c2055024005002000c,21,0x50e195032944110ca3142a2ec450401c9135232985f804781948137c47c01cd183a2ff05ff86b8⟩,
⟨3242,0x1ba8dc8eb1864021e0fc072038019e0c803a01ca0db05c02c014809804902200ce06102a8120020009,39,0x104846583f80f9626a40ef06b20f4a1e7c2458489195426f835c0ca9005400844bc8061008a100463f0bc0048411e012402351948062c0de01c117dc2fc026f88f8039a30745fe0bff⟩,
⟨3243,0x6b1839019008e03a01ca0b004e024411008703081700900410100050020005,16,0xe14061c26c07b11210143809d0c16053a328c14a8bf0183a2ff026f8bff⟩,
⟨3240,0x3751b91d630c801ca0db05482601240670308154090010,59,0x32a465400580a1c32943cf8822195628545d88a08015832a86520b43172c2cbc5740b0317742ee45dc0bb7176c2c6458c0b17162c2c541ac0c8703162fe84bc80450802090811f0478049008d41b8888311f0073437e806118fc2f000de01c117dc2fc060e8bfc110a137c5ff8859⟩,
⟨3242,0x41c20606a01700b00550268044010005,6,0x190801c03ae00c402c0045⟩,
⟨3243,0x3200b803b41ca0cd0340184082011,7,0xeec0d101ad08f61a2c4ab067b⟩,
⟨3244,0x3751b910bc03d41ca0680308160082038,5,0x47c082e1ae04df06a4⟩,
⟨3243,0x64024a0b803d01ca0cd06482a410e0680320184090011,23,0x26a430988cb09b2136038c872006ae2c585a18bb7177418a83168cab121011e01b8888311f01bf44428859⟩,
⟨3214,0x6ea3723b4cd8feb1864031009b036c13009203381840aa048,42,0x655051a0a1c32ac6560ab715502ed05d98bb21762282c5050a09141002b00110ca8191c0150317863312f20184022840118fc2f000de01c117dc090811f0478039a092011a8bf0183a2ff026f8bff⟩,
⟨3240,0x34d80d404c01a00ca06102a8104022005,46,0x1f282d703a010cc0788165014c0ef00d101ad08f61a3c1ba851a0b2204bc33d8aa8149427f000d01d706102a6c5d98bb2176228285048a08015800880d7066b005a0114121023e049008d45f80c1d0c7e01442c9805a⟩,
⟨3243,0x3751b91d630b0c1d00db054829813006803281840aa048,51,0x2adc20b847c0d7024e44d481c914102ec45da01d703b432905740b0317702ed863a0b17162a0d64643818b19502fe80e60979133201141210478049008d431f859300b410041b8888311f0073437e806118fc2f005f70bf0183a2ff026f8bff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 6 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 6 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨457,0x6b185860e8072036c18c0a905302600e806102a8120088010,57,0x49c194a13603d28931194626a401081c90158282050b0bb11764075c0ec0ca416862ba059a0b0317742ee05db8bb618e82c6458b8b16162a0d64643818b17f407304bc8999008a100411f0478049008d41b8888311f0073437e806118fc2f005f70bf0183a2ff026f8bff⟩,
⟨3245,0xdd46e474d8320118089039819c0bc03a01ce0e106d836419a0c9063029813a08c03481980ca06102e81600aa038,26,0x3a988ae11361914286068b0d56204440d863518a80a4c35c05e7104024c449c81cc18fc17b8152051a104423e00e68c1d⟩,
⟨3245,0x1ba8dc8e9b06401a90bc05c02d00e8073836c19a0c9053027413008c044021c0d206603281840ba0550240110050011,40,0x77a1a100d101ad08f61a3c322835211aa1ae846585b9135232b45b00b4c15fc2eec5dc8bb8176e31d058d0b18162e2c580e60979130626641210478039a092011a8bf0183a18fc3928634⟩,
⟨457,0x3751b91d630c805860e706d82a413006603281840aa048,70,0xb283bd014c06b423d83a60d160df843d888007b0215c1ac8357195a1438018013a0a3400f055b8a97155027f000d01d7142a2ed05d98bb21762282c5050a09141002b001101ae039218d0655871a110c1bf4441837117f425e447c0045047c11e00e68248046a18fc028859300b41004392806118fc2f005f70bf0183a2ff026f8bff⟩,
⟨3243,0x83840c12603a01a80cc04101c00b80580270120050014006,6,0xe803e0086601a8078834a⟩,
⟨3245,0x125083840c12608802a00e806a03301840ba03801480900400140088034010005,15,0x15a84d480a607f005881988cab015c00c00ce01ae08f0005c0168a31⟩,
⟨22,0x3751ac606d81c80c2056,85,0x9a90bce232c16b8340067c01a81a500ae03a00d781c5038101cc32b409d051a054828c452509fc0034075c4f80bb317642ec45050a09141002b00130c9b039201682c980510c8c317c6470c6b049008f81210235002c295451d8a2814362ec05f00478039a2f4c00b802d008a100463f0bc0037807046150bee17e030742bb8979180a31d45ed8bdc17ae199033581cc17f82ffc5f28690133230102d00983⟩,
⟨457,0x41c20605b81d00d406602080dc0520270120050014006,7,0xe2865581d006620d001fd0a2b⟩,
⟨3040,0x83840c0c105b81d00d406602080dc05202400c805001a005,12,0x7c003c40e80360025a0f245fc81c91462005c01683fa⟩,
⟨3179,0x10303040e806a02080dc062029012005001a00a,7,0xf8007781d006c004b41e483fa⟩,
⟨3214,0x8180e804101d80dc048014,4,0x3a00f8021983fa⟩,
⟨3245,0x33a00db06302dc14c091044021c03c006,7,0x2ee00388b050e201c0865382bb⟩,
⟨3246,0x69b040c0c105b82600e8066022010406e029012007c028005,12,0x15628285d98be00034009833583fa047608d45f80c1d⟩,
⟨3247,0x1ba8dc8ea6840c0e707203841b60b704c024410e07403301200880370120050020005,66,0x20c86eb07c621080e808ce11be0a743a88295156e1da03b30bb409381c0c50584d80312062035c01c716862cbc5740b34127217245dd0bb8176e2ed863a0b19162e2c5858a8359110c321c64d8cae0476082c65687b30dec1c9426f8bfa039831f84bc8999002e0fe823c08cc046a2fc038f87a511f0073460e8bfc⟩,
⟨3248,0x640148070834412206502c0124088008,6,0x277868b016c1ee82bb04f4⟩,
⟨3249,0x34d832010304641ce0e106082dc12208703a01940b0056024811008203700c8050020005,34,0x494806e097a02d405b066306b22c5c5dc0ae8031032c037a8c8719362f8052f0a5517662ec05050a0717f419ac00b88cc0c661c7c3d284f4027400680138051⟩,
⟨3247,0x3751b91d4d0c8040c0e7070836c16e098048821c0ca05602a80dc020005,23,0x740179021b015402a46588027048832bc47c004507f411e00e6823517e030745fe06330c7e01442c9805a⟩,
⟨3248,0x1a6c1900520250118070836c16e098048821c0ca05502480dc020005,36,0x30c04e857306f5003a2ed864d8bb416061c085fc81d3194e0aec17682f2043608601058cb0015402a40138244008a0fe823c023517e001442c9805a0f4a23e00e68c1d⟩,
⟨3247,0x6ea3723a9a1900b0c1ce0e106d82dc13006502b015406e010,45,0xc7406b222186438c9b0b9200980e380ab0476082c65686f60e4a137c6580a5c145e28205d88caf03162fe80e609791332005c02283fa08f0233047c01cd046a18fc02d04010e3e018463f0bc017dc2fc060e8bfc⟩,
⟨3248,0xce806781c20db05b825811c01e,7,0xae04178833107e0aec47c01cd⟩,
⟨3246,0x1ba8dc8e9b01ce0e4070836c1920b704c021c0e806602c815409004401b8090022005,38,0x5040bb1007232b86580c9b0dfa1be43798c9416842c0c5dc8bb7176c2e585ca0b930d60235447d093e0d7009242e481cc12f2266402283fa119823e00c8023517e011e00e68c1d⟩,
⟨3246,0x3751b91d4d039c1c20db04c021c0ca06002a8120022005,58,0x1a9030b090412102f502d7110c0eb00d00447193603c414605ee17c000c00178031152e29280eb801a191c2a0c5da0bb317642ec45058a0a141228200550cae09be19ac2ed897911f000b402288cb07f40fe030406330c7e01442c9805a032011e00e68022046a2fc060e8bfc⟩,
⟨3249,0xd484001c20dc06d83401780a004e82300c001c,9,0x81d0c080a4c5b88afe17702edc58b8b16⟩,
⟨3040,0x1ba8dc8ed3358c32016183841b609803281800ac055,89,0xbb717282bf8359029210ca1f641ad0cb1129c220046a86630d161ae01858482090817a816b8c82075806804100822088e326c0788295051814382f70be0006000bc018813a1494075c00d0c8e15062ed05d98bb21762282c5050a09141002a81220cae00440640657871f0c8c01682c980510c7e18cc33585db12f230102d0098300c200b4022840118fc2f005f703fa07f011e046608cb0c1023e00e6823517e030745fe0bff⟩,
⟨3246,0x1ba8dc88c802000e8070836c19a0c105b82c01520a60520274118081030010406e01c,25,0x6b20d7010503f00481108432303458b96165e2bf84a70bb917702edc6588b18162e2c581ad08cc06e220944110820⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 6 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 6 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3247,0x6ea3723a6c19005001d00e5070836c19a0a9053026011806001e00c005e02c0100070028008,49,0xaa141a172436506af11c4238c5ca042c176e2ed857f0afd052626f840888c30d703098241848109040df834588771100123865702d719040fe846608cb046a2164412882210400a545f808f8075c0ee01d603f80c1011e00e68c1d⟩,
⟨3250,0xa082dc13005501e00e006e0240100064028008,10,0xe8021b0b1a029c0550a0917642ec45250a49⟩,
⟨3247,0x3751b91d360c802800e807283841b60cd054829813008c03000f005e02c00e0050022008,8,0x195e06800c8023517e011e00e68c1d⟩,
⟨3251,0x3751b91d4d09281d00e507083341700a904381640aa019,11,0x136864c892d12101bf426f86b8048809242e48371⟩,
⟨3252,0x1a4006082c415203b,3,0x19b043d8877⟩,
⟨3246,0xdd46e4758d94819003a01ca0e106d82a413006002a80f002200d,57,0x68b0344253816b8cb1195c0d6847d0cb40d70165864703fc01dc2ec45d80a08140e02a86598caf196420804110825052a1438018002f0062002809d0bfa0cd600b402283fa07f0233047c019008f00088200823517e00dc442c8719119618200e68c1d00c231f85fe0bff⟩,
⟨3247,0xd6304781d00e106d83341520a404c023010e06002c00ec038011,55,0x16d847d07210c0232c429b094a0a78054c0ba013b04160aec4070282103a206c1498b6016e22bf85a88bb917702edc5db0b18162e2c5858a835a19680ff05fd097913060fe04660190046a11e01b88719119618204a9082210400a545f808f8039a30745fe0bff⟩,
⟨3249,0x2060a805002200b7030015409804101e00dc05a0200088030010005,19,0xb5c1f1057403a013500ac057600ac12c805280a2003404240cf004f072c01141fd01ae⟩,
⟨3247,0x358c3200a004781d00e106d83341520a404c021c0c005801e00ec038011,36,0x3441a2c16b88f90dd6210859788a4177019b058b877106b432bc65a03fc17f40fe81fc08cc032008d423c03710e32232c304082210400a545f808f8039a30745fe0bff⟩,
⟨3247,0x1ba8dc8eb186402060a004782200e8070836c19a0a9052026010e06002c00f005801c0088030014008,37,0xbb616de2c0c30202b5101c20cc388083f057615d80a90174014a028864103ac034003bc6578820052a19ac47c03f8119618200d70190046a2fc023c01cd183a2ff05ff8952⟩,
⟨3253,0x11a08802680b404101780800360120088030014008,6,0xa900a201d806801d701ae⟩,
⟨3247,0x3751b91d630c801d00e5070836c19a0a904c021c0c005501e0044018005,58,0x58182ba176c20bc4198710107e2c5415d835a04c832d00770cb50504040c1560caf196229e052509fc142a286c5070bb217622ec05048a08140e02a8659853117f419ac2ed81c1005a01141fd03f8119823e00c80478004408d45f8037110b21c644658608039a30745fe0bff⟩,
⟨3249,0x8e015409a03c010007402800c,3,0xa8008302ac⟩,
⟨3251,0x19d00cf03841b60b7050026810e01e,7,0xae84198710107e0aec47c01cd⟩,
⟨3254,0x3751b910bc04041c20c103a019c0b0038,4,0xd7031b047d06eb⟩,
⟨3255,0xdeb6ea372224a0d485e02000fe07b03a01ca0dc06602dc14c0a004e826812c09004501f00e806702c00e003800c,25,0x48518d81ae064f86ca18c61f8008c0294052611e04660b21176c2c5456d8afe17402edc58b0b9617722c6041108f8⟩,
⟨3255,0x3751b91d4d06a41d00e5070836c1980b005302600ce06002e815409a03c00e0044018005,60,0xd6426f827900b60b6c137c49885760c0a181040e8cb70818234020a0842196c2adc52f0bb41766282c50500aa0082146c2c5859218fc25e44c1804507f40fe046608cb0c1006b80c80478004408d402c0b2f16e22ee058b8b60172c2ee458c0822104023e00e6882a052a2fc060e8bfc⟩,
⟨3242,0x1ba8dc8e7403f00e806a030417e0b704c01700aa04d02080dc022005,20,0xd701ac012485c919542ecc5d88a0a141000e415d8414106612501fd08cc0320008811a8bf0⟩,
⟨3242,0x6ea3723a9a19008303520e807283841b60cc0580298130067030015409a03e01e0044018005,35,0x68834582d711f21bac4210caa196e208041102951962292850b0979008a0fe81fc08cc1196182047c0190046a2fc023c01cd183a2ff05978bb8162e2e585dc8b18⟩,
⟨3242,0x1ba8dc8ea686400e807283841b60cc0548298130067030015409a03c01d8044018005,34,0x35788fa137c1ae012485c9015428245d90caa172c2ee458c035a19680ff05fd004507f40fe046608cb0c1023e00c80478039a008811a8bf0183a2ff01b88859⟩,
⟨3255,0x3751b910fc04001d00e505c01640aa019,5,0x6af137c1ae012485c9⟩,
⟨3256,0x119035011007402e00a0030010005,8,0x9e00680770bb117602820503802d⟩,
⟨3255,0x3751b91d4d03a01ca0e106082e01520a604381640aa019,13,0xbb916302e581ab8cb70dfa23e826f86b8048809241b88859⟩,
⟨1455,0xdd46e4758d94819003a01ca0e106d82a41300670300154078011,54,0x2d78880106620fc407068b05760a540d5015202e8320865880a501440eb00d00cb8195401602870caf195c19ac0d70a15176228204fe0a4a176428240550cb70e322330465806111f006400110045080231f81fd03f80c1011e00e6823517e030745fe0bff⟩,
⟨3202,0x358c20608803841b60b7054828010e05501800bc0480200088030010005,27,0x2ee058280710e420ae04198710107e1bf429e02bb09be05580a9017400ac028800d08f8039a30745fe0bff002e01140d70719⟩,
⟨1455,0x6ea3723ac6ca40c801d00e5070836c15209803381800aa011,51,0xa300eb8031006e3208415082001dc0a541e4838a0866111c14e844b063a16bc4fe0a8317642ec45d80a091410281c0550cb70cd6176c4bc802d008a0fe81fc08cc11f0064023c0022080208d45f80719119618200e68c1d00c231f85fe0bff⟩,
⟨1455,0x3751b91d6365206400e5070836c15209803381800aa011,31,0x2ecc55b0a5e082c02d80d38056049210182cb04df0d701a2c442888a1112198c2d783fa07f0182023c01cd0044100463f023517e030745fe0bff⟩,
⟨1455,0x1ba8dc8eb1b29032007283841b609803381800aa011,59,0x2dcc5dd0601125a2e5c415050e0d5e0a5449e003111f426f814e84df00341ae00e8082f107e086c12204b0049216342e482bb014e02a801c8a0a17662ec45188a2f17f20cd00ce004e193616bc0110190008a100463f03fa07f011e046608cb0c1023e00e6823517e030745fe0bff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 6 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 6 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3202,0xdd46e475340e807283841b609103001640aa019,23,0x2650301060316e22ee05ca86af0f6623e84df04df0d70091012485c91198232c30407a511f0073460e8bfc⟩,
⟨3242,0x3e41d00e5070836c1a00c906082e0140060,11,0x2650301060316e22ee05ca86af127223e84df06ba⟩,
⟨3246,0xdd46e441f00a803381600aa03801b80a4048008,10,0x5d98ab614621058058040606de165835c0334⟩,
⟨3247,0x1f20e807283841b60c906082e0122060,3,0x32a83d987a5⟩,
⟨3202,0x3751b91d4d03a01ca0e106d82a0130091043819c0c00550220090028008,43,0x2dd05dd860410542c2041f8295194e0aec2bb0239041402d805480aa14be28285da0bb3146428c4058036909be32bc47d0cae19040fe823c08cc119608d45f807a511f00cd064d83f80c10073460e8bfc⟩,
⟨3257,0x1ba8dc8ea686400e907283201820a804c019c0aa04402080dc0480140080034014008,38,0x73012f09c40ef8345823905da0bd84dc04d1016c02a865700b50488137c11a8bf0183a27c05d88a2f15502ec85180a0a176628c452f8bb4146402c0331833407f4326c5fe013a⟩,
⟨3258,0xdd46e441f00a803381540700370148090032008,3,0x92465706b8⟩,
⟨3257,0xdd46e4753432007483941820a804c019c0aa04101b8040010005,20,0x3432e45d88056145e137c058093c0cc600b402283341974013864d823517e030745fe03fa⟩,
⟨3202,0x1ba8dc8ea686400e5070836c150098048821c0ce06002a8040010005,21,0x4df00ac32bc6410cb91974013864d804507f40fe023c08cc1196182047c01cd046a2fc060e8bfc⟩,
⟨3257,0xd36086832018c06082f41600a0048822010e010,11,0x46409d072b030a1c0c3a888df1044225c0e60c7e⟩,
⟨3258,0x358c11c056824411a05501e008002800c,9,0xcb10a1c0a543b4076517e030745fe0bff⟩,
⟨3259,0x3751b91d630c8043c21a10307003201780a403941c20c806082f016e0b0052024411006702c01540700200080030010005,27,0x13c405b068b0aec22740c4037819741d4446708a4108432d80278321063a00680e60c7e17f8011446607a5142a015826f8bff⟩,
⟨3259,0x1ba8dc8eb1864021e10d08183801900bc05201ca0e106403041780b7058029012208803381600aa0380100040010005,11,0x134005980b60aec062009d0cbb00ac137c5ff87a5⟩,
⟨3260,0x1ba8dc8eb186402060bc05201d00e5070836c152091043819c0c005500c8040010005,50,0x6368481122e31b065b04d80b2c1c2835c0189195e1ecc27a0cbb196e0fe81fc0b2f17122d0c5dd0b190476329c581847819722ba05dc0b1715b62edc58b0bb6162a0d5442c837111981c6446586080f521bd43d288f8039a30745fe0bff⟩,
⟨3202,0xdd46e4758c32007283841b6098048821c0ce06002a8040010005,50,0x1248cbb0d7022144450cbc19722adc52f0bb417662ec45058a0a141002ac11d8ca7165e2ba056d8b0317702edc5db0b17162c2c541aa87a90dea1c6442c8371190401141fd03f808f023304658608046a2fc03d288f8039a30745fe0bff⟩,
⟨1455,0xdd46e47699ac61900b0c1c20db04c01800ac055,84,0x50403ac09d82a003ae323850d8a0e0a1c2ec45d809081410281c26c01c70e1405d011d82c404160b540c48ca716862ba05818bba17702ed82cb0b19162e2c5435c0cb706aa32bc44287b30e32216426f8c871936009c013002a0050039464107a5031616bc62f862f17c008d45fd05db12f230102d00983038201840168045080231f85e00bee17e00fe81fc04781198232c30408f8039a30745fe0bff⟩,
⟨3040,0x6ea3723ac610d08181ca0e106d82dc152099048821c0ce05501b8080020005,70,0x35488e30fc210b046702820cd81d440818cba02741c0c0c4072b0f6c143815001d7080c165814e86b8052a015840585c90fa41f6826f8232045e1ab465c8af415d02b6c5dc8bb8176e2c6058b8b1606aa1ea438c885906e22fe80e60bf018fc25e44c1899908f00114466024f0ffa23e00e68c1d17f82ffc38706f416422e3450a89b6⟩,
⟨3202,0xd6308183200e106402c01500a004882200ce05501c0098020005,21,0x4bf0a7802d03dc057614be06205da013a14640068058002906d2015826f8045009c326c5fe0bff⟩,
⟨3202,0x358c2060c803941c20b00540280132096048821c0ce05501c0098020005,14,0x48b04d718d22d085dc870a15e8062435688050f6613d064106f4⟩,
⟨3247,0x1ba8dc8ea683300e105c02a014009904b022010e06702a80e006e005,11,0x32b8014880b0b92137c11906ad049e013864d8bfc⟩,
⟨3255,0x1ba8dc883841b20a804c819c0aa03801b80a4048008,3,0x32b840585c9⟩,
⟨3259,0x6b183c0100070836c1b00a003881800a2049,5,0x9520a1c18082710576⟩,
⟨3255,0x6ea3723ac610305202000e106d8320150099048821c0e20670300154020005,36,0x30c1ee0382053c097e02d065d8cb702740068014805609be01140270ae816e22ee05798caf0de81c383fe88cc119623e01fd047807f018200e68c1d06dc326c5fe0bff⟩,
⟨3040,0x6ea3723b4cd8feb1864021a10303941c20db04c824410e06002a8080020005,41,0x9940c06180840287b3196e297c5da0a32060c0db834587af091e0f606410b7115d02ee05798caf0668013864d8be018be18fc1fd03f808f023303fe88f80e1c232c30401cd183a2ff05ff86f4⟩,
⟨3201,0xd3608784341e00e406401c80e106d83601920a004b02441100870300110020006,30,0x3b40c810310266040e848f09261250300860212a41c0c24e006f09ae1ecc39284f412f223e023c071f136026640e608cb0c10073460e8b34⟩,
⟨3202,0x6b186400e106882440da065,5,0x5210d1614383dd07b6⟩,
⟨3255,0x6b1864021a10303901c20db06c026412208703a01940c00440148050020005,38,0x4ca06030c04123c0c40c8202740068184002906d0137c6408b4216e22ba05dc8bb8176e2bd05798af2046411e000b88cc049e1ff447c070e119618200e68c1d17f82ffc37a0051⟩,
⟨3255,0x6ea3723ac6190086840c0e4070836c150099048821c0ca06002a8080020005,49,0x2d7090229281ba8bb2054a0a7451800e6016204e00978c6b027419ec00d0308005213c026f86b803ae201440585c9196e326c335897911f000b402283fa0588329c58188cb07f0182023c01cd183a2ff05ff89f0153601442c9805a⟩,
⟨3259,0x22205c02c01520a6050026412c088,7,0x1f641aa822f162e2bcc1278371⟩,
⟨3260,0x6b1864020607203841a209103a0194088024,8,0x9de0c2034584df19041ee83d98bff⟩,
⟨3261,0x6ea3723a9a07082e01600a90530280132096044021c0d2065,13,0x6b809e0202c26f82320d5a2bd05dc8b1806b2198c1278371⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 6 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 6 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3262,0x358c21a10306601d80e406d83401900bc05b82b81520a6050026412c09104682200e805502200e8040014,46,0x4a3850d085e233824d8751166814381410cba17722edc15005ee02060a7458c0b1603ae0a541aa85c90fa41f643ed0232045e07305f80c7e12f211e01278a1506e22d345dc0cbb0f52233047c01cd183a2ff05ff813a⟩,
⟨3263,0xd3608683500e706082dc1600ae054829812c088,13,0x8ce0ea21f8442b885f13840d541ac81cc18fc23305908371⟩,
⟨3040,0x3751b91da66c7f58c32010d08181c20db04c824410e06002a8080020005,44,0x197c1ab457a0bb9163032fc33d8308197a1c0c0c48188197832e45740adc177032ec3d48cb7191c1c7c02d059300a226c03178be00398266423c004507f023303fe88f80e1c232c30401cd183a2ff05ff86f4⟩,
⟨3255,0x69b04340e106d82dc1320910438070020006,46,0x340092a124623f04b98684031201bc421039f0e061eb438e88a407701d443b2881105240a505978ae815fc2ee45dc0bb715e82bcc579022f10541f48411029503982fc063f08cc049e1ff447c01cd183a1c3837a0b81⟩,
⟨3262,0x8683200e607083581600a6050025812208e044021c020006,7,0x12ec3dc07b309a606240378b39⟩,
⟨3264,0x3751b91d630c8035014807283841a20b80580298122088033815409e005,20,0x11140d6464d86b8005213a805a049609e212fc02c068b09be14383dd07b30f6c15d85fe0bff⟩,
⟨3265,0xd3606a01ca0b80580298110028,3,0xd5442c8c9b⟩,
⟨3266,0x4a00ce04901c00a404c005,5,0xb000520da41b8804e⟩,
⟨3264,0x3751b91d630c8044c21a0a404a01cc0e507083581700b00530280132096048821c0ce05501c00dc020005,20,0x122c135c633080509be330819a0cc1198014f0382070a197c2d0858c0ae917f82ffc00b86f4⟩,
⟨3264,0x6ea3723b4cd8feb1864021a0bc05202500f207303841ac0b8058029814009904b024410e05501c00dc020005,20,0x1ee101827905960d70202c2e484df04641ab457a0bb9198026c032301cc17f82ffc12786f4⟩,
⟨3267,0x1ba8dc8e9b064022810d05e01c20db05b82c013209604401940aa04901e00dc048014,40,0xda422804ca87510d94233845208d00d160754421048409020f8c2040c88082e03dc27806b8101617243f007dc046408bc5d10b3015e8073063f03fa08f0233012787fd11f0073460e8593⟩,
⟨3268,0x3751b9119007c02f00e707083641820b7058026412206502a812408804101e00dc048014,19,0x19ec639030a0f742ecc34581d209020f8c644041701ee13c035c080b0b920fe84db0593⟩,
⟨384,0x1ba8dc8eb1858621a0e006a032017807383841a80c105e02dc1600a604c81d00d005802a812408804101b809003a010,33,0xbb503b6007801a02a00052143864d8180197e233845204140822210864401cc008a10041fd08cc0ffa1c3837a018b00c231f85e00bee17e030745fe0bff⟩,
⟨384,0x3751b91d630c8058621a0d406402f012807383841b00d406082f016e0b005302640e806802a812408804101b809003a010,36,0x1620d8c014868b1936270444706b011aa23e835c04ea030010041fd0b2f17702bcc5cb8bba15ea08c8387024f11981ff437a018b00c231f85e00bee17e030745fe0bff⟩,
⟨384,0xdd46e4758c32016188682f012807383841b60b7058029813206502a812406e010,37,0xc9b197a0da00c00cc419722e2858c0ae915ba2ee46618979008a23303fe88f80e1c1bd014e8cb70316005c0308478039a01442c9805a080231f85e00bee17e030745fe0bff⟩,
⟨384,0xdd46e47699b1fd630c8058621a070836c1600a604c81800aa010,52,0x19022d085b88ae817722ee05db8af415e62bc8356880509be060002d0c5f136c194c660098313320fe81fc08cc0ffa23e038706f4145e297055a0bb117c00a6065b8017194e2c0c465860808f007340c5840100c231f85e00bee17e030745fe0bff⟩,
⟨384,0x6ea3723b4cd8feb186402c310d03841b60b004c81800aa010,44,0x15d006245dc07b315e6137c6578cc20c8c326c38f87190e100d280c003fa07f023303fe88f80e1c1bd05178bb117c00a6065b8017194e2c0c465860808f007340c5840100c231f85e00bee17e030745fe0bff⟩,
⟨3201,0x6a681f20e106d82641220870300154090005,29,0xc941954321064807b309be07304bc8999176e2bc85dd0af516842ee457a023210161c3812788cc119618203fe88f8039a30745fe06f4⟩,
⟨384,0x3751b91da66c7f58c32016188681c20db04c81800aa010,43,0x2c41b5002919021ae0240868b009c0b5c3d787a9190e0f600c00a49145e2ec45f00298053a32dc1620ca716062fe847c0061002e100463f0bc011960fe81fc060808f007340c58bee17e030745fe0bff⟩,
⟨3040,0x1a4019003e01820b104881e40e80580248104070005,14,0x55c0bb5082e28cc24080b10d160dac014804e0f5e1ea464383d8⟩,
⟨3201,0x8180920440148050018005,3,0x68014804e⟩,
⟨3204,0xd63081835019007083501700b0052028012208804381d00b00550248074020005,15,0xd5464d8c8102741c200c4072b0f6c143815001d717f82ffc0228056⟩,
⟨3255,0x1a6c0d402e016e0b0052022010e028,3,0xd5438c8c9b⟩,
⟨384,0xdd46e47699ac61900b0c1c20db03001580aa010,61,0x6e097a134c05a80b6195e0dac0148371196e297052b0bb119082f802cb06b8052a015840585c90fa41f6426f8232045e1ab458a8af115cc2ed80c006f403162fe84bc8c040b40260c00b840107f40fe023c08cc049e1ff447c070e0b5e018463f0bc017dc2fc04658608039a30745fe0bff⟩,
⟨562,0xdd46e47699b1f07c03500c005a02a812407003701800a4022005,28,0xbd40a3020b802f006217b855b03081902075c5418bb3176218fc5188a2f18be02c4657036b09d4165835c004500ac00901b8804e⟩,
⟨3204,0xcd108181b00d406082e014009904381d00b005502480a4022005,15,0x2edc57f0af2052432003e90822052a00bc09d05ee1902075c0228056⟩,
⟨3247,0x1b4cd8f81a4092029,3,0x317c1b40369⟩,
⟨3263,0x6ea3723b4cd8feb181c20db04c821c0c005502480a4022005,41,0xbb715fc2bc81490c800fa420884a902950a1c00bc018813a19022ec451780b1195e202c119019c009c0dc45f805db12f201141fd03f808f0233046586080ffa23e00e68c1d17f82ffc02b0024⟩,
⟨3264,0x358c0e106d82e0132096044004401a005,21,0xbb715e42bf811782920fa420884a902950a1c00bc018813a17e0093c3fe88f8039a30745fe0bff⟩,
⟨3208,0x3751b910bc04041c20c10340154092038,4,0x9d41ae064408fa⟩,
⟨3267,0xcd105202000e106d830417009904b02200d00600248110038008,21,0xb60aec17243020605103a0a505b88afe17702edc5798af2045e20a83e90822052a093c3fe84f4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 6 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 6 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨3267,0x1ba8dc8e9b01c20db04c825811006803001580aa0490120044018005,62,0x283067b0c6604300cf039600dc03c026981a7034a0f8005a80b603a432d4141058b0b24040c15282a00070064814e82ac198632204fe0a9f14c0296855b0a1714222ed05d90bb51766007400d801e00382fc033585db0382005c016804507f40fe023c08cc1196182047c01cd183a13d002b0024⟩,
⟨3268,0x1a6c0a483841b60b7054826410e03c01600740280120088030014008,35,0x2c145dc0cb31976099065a00f3196a0a08081819205582fe833585db08f023303fe88f8039a307438706fa0e322ed45300a0e1760296c50a8bb114b827f05d90a5d⟩,
⟨3268,0xd3605241c20db05b829013208703a01600aa04401e00b00500140088030014008,37,0x75110f621dc4088cb705282c6057f0bb9176e2ed857a0af215e208bc3e90822052a33102f701d7176229700e60bf018fc25e40e088cc049e1ff447c01cd183a1c3837d0c9b⟩,
⟨3269,0x1ac619003841b60a9053026412c0880300144092011,24,0x17702dc465d860411f222004b009520d1614f028701a7034a06902bb08cc119618203fe88f8039a30745fe0bff⟩,
⟨3268,0x34d80e106d82dc14809904381d00d005802a814009204401e00b00500140088030014008,3,0x2d866204f4⟩,
⟨3230,0x3e41e40e506c03581820a904c821c082028,2,0x4450c9e⟩,
⟨3267,0x3751b91da669b01c20db04c821c0d006002b01540a00490140044018005,29,0xc9e0d7013a82e48cc40c5e01440278321063a0c88661899911f011e060205a0130600b4022870e119618200e68c1d00ac009037d0c9b⟩,
⟨3268,0xdd46e47699b1f07903941c20d606082a41320870348124082028,6,0x64f080b0d7013c862f863f⟩,
⟨3261,0x6ea3723b4cd630c801c20db04c821c0c005602a8124022005,28,0x11001a2c65e84ef0c5e33106618cc519801c6437d0c9b197e266423c0c040b40260c46607fd11f01c384658608039a30745fe0bff⟩,
⟨3263,0x1b4cd8f88681e40ea07203601a80c906082a413208702a8120082005,4,0xb4322c4d8062f⟩,
⟨3263,0x3699b1f10d06a01e40ea06c03501920c105b82a413208702a8120082005,8,0x6ae221442c8cbf0e320dc446606fb⟩,
⟨3246,0x3751b91da66c7c4580f207503941c20d806483041700a802a80e006e0300148030010005,21,0x6af192026f835d0cae196c12c02590ab600342ecc5d88a31145e02b819a0c5f0c7e01145cb804e⟩,
⟨22,0x1ba8d63036c0e4056,71,0x28bc0588bb10cc60068639805a0c5e32b8011819c009c326c65f8b1817742ee45db0af515e82bc466006ad100a1bec26f8cbd03001c383fe85af11980fe846583f80c0e182000b0bd717b82f6c022840100c22f000de0be503822f4c602047811f01a402bb85a0039a26644c18979180a30a863a8bee17e0307463f06640cd607305fe0bff⟩,
⟨384,0x6ea3722320074839c1b00c905401940c005602a01200820300148090030008,15,0x105c1148ab614fe2ecc240863d14621a2c35c00b1127a24f83318366⟩,
⟨384,0x6ea3723ac619007201ce0e106c031815008803281800b60560240060022005,32,0x176229a451781110162148401884f906d81438345853c096c24b4499892f0aec136426d818000460670027059006cc11e02ee0c1d19362ff026f8bff⟩,
⟨384,0x3751b91d630c805860e707083681ac0d5054026410e065030016c0ac048,46,0x2f888fc0c02180816609140a780aec26b87040e041ecc0c5818000de1c9437d84df17dc2fc01278017002a2da45db0af116e22ee05798b4217722bd064008070fa820043fe88f80e1c1c7c46586080bb830745fe0bff⟩,
⟨1455,0x3c01de07083701b40d806b034019c0c105002780c005e,4,0xbe223f03008602⟩,
⟨3246,0x358c1e00ef03841b40d806b03541a00a004f01800b604f0220090010005,24,0x1766285c00e010500680a60021829d0a1c0a544a808280b5e0b3015d8bf011f011e02ad8bbd0bb830745fe0bff⟩,
⟨3246,0xd6308683c019007383841b40d806b03541a00b8050025812208804381800b604f0220090020008,28,0x102e1d443f087ab0f5a24ac0c4806f056a20cc38102d5195c073063f0017002a23e05818b2116d21c7c46586080bb830745fe0bff⟩,
⟨3202,0x358c32010f08683c019007383901c20da06c03581aa0c805c02a014009604a024411008703401940c005b0278110020008,30,0x2c085ee0d48125c65e0a69176228bc058836309f21a2c24d050e19041ee83db0576195c013800a859006cc11e02ee0c1d19362ff05ff8b34⟩,
⟨3202,0xd630c805860e707203841b40d606a832015009904381a00ca06002d8110020008,33,0x6f0e4e1c1029e0c820de8062c5f70bf0002e00545db0af1176e2bc85740b7117702bcc64008070fa820043fe88f80e1c1c7c46586080bb830745fe0bff⟩,
⟨3246,0xd630c803c00e106c03541820a00300144092011,8,0xc0423e44a8068b0a1c069c0d20576⟩,
⟨3254,0x1bd6dc88c802f010107083040f206d0340194070037,11,0x1b2831d04080d16106847e08fb11f21bac35d063d⟩,
⟨3261,0x6b182980e106e83540b60500278110022005,12,0x22013e4017850e052a254041405ee17e030745fe0bff⟩,
⟨3263,0x69b042020610104401b80d8050026410e06d032816c0a004f0268124052011,35,0x9544068c86057603b814a81ed05e40bd00a98156054209e42ea0c81014a0290088038f006213e42988bf00cd600b447c0057005200540d7019c08f0177060e8a69⟩,
⟨384,0x1ba8dc8ed3358c32016183901c20da06b035415009904381800b6056,84,0xc861aac342041a0778120432b068b129c143865f8602197a32d8186063d0d7401b811684d3016c02d06570a5f156c29fc55409fc14d229545da8bb417662ec85d88bb0146828cc5190a31146028bc51700b103383208657802900ae13d00c0071f11960fe0304024f002e013800a859006cc11e064d86460c6618bc60205a016e22ee05798b7817722bd064008070fa820043fe88f80bb830745fe0bff⟩,
⟨3202,0x334419c06e03041500a004a01a00c204902080a4022005,17,0x82205240a54017813a014a27f05d90a30016206980ce0198035c01381b30029⟩,
⟨3261,0x3751b910fc039c1c20d806a8304170078,6,0x4e106af0d6225f847d06b8⟩,
⟨3263,0x6d3363e08003c81940c205602480e0052005,21,0x6e09a6138c05a80b614bc29545d98bb0156c2acc20b84ed195e00a402b84f4002e18cc35d063d⟩,
⟨3264,0x65d86402c3113039c1c20d806482801100870240104062029,7,0x24f4634868b03160d8c0ce03d8⟩,
⟨3267,0xd630c805861c80bc839c1c80e106c035418c0a804401d00d006502400e0060005,26,0x290868b0a1c24f448384db09ae1ecc0c58308004600a80588a3117662ec455b0ab417dc2fc060e804e19362ff026f8bff⟩,
⟨3268,0x1ac61900b0c3900e707203841b00d5063022010007403401940a004801800a4012005,22,0x5538bb107760c20290868b0a1c24f448384db09ae1ecc0c5802300542fb85f80c1d17f8013826f8bff⟩,
⟨3269,0x1c807083601aa0cd0648318110048,3,0x135c483892d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 6 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 6 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨384,0xdd46e47699ac61900b0c1c80e106d03581aa0a804c821c0b6056,55,0x136c499893d0d16148418400590a1c33145d88a2f016233102b384171986330039286fb09be0db465f863d08f81ae865e8180172e2d085dd0bb915ea2bd064008070ffa2fb85f8004e002a1f5040088f806cc11e02ee0c1d19362ff05ff86460c6618bc60205a0⟩,
⟨3267,0xc801e00e403c81940c204d0220104052024,11,0x2a9c5d883bb0610145c29083630d1611f01b6863d⟩,
⟨3267,0x358c32016187201ce0e406c031811007903281840b604d02400a401c005,30,0x5d88a6913f6044005304f90062008c0ce01980a78062c49807b40aec136c49e8cc300b214702988bee17e0013823c05dc183a2ff026f8bff⟩,
⟨3267,0x358c32016187201ce0e406c035418c0a804401e40ca06102d812001c005,27,0x2ec851809fc01620298011819c0330062c3d8857609ae241c2870cc306da2fb85f8004e06cc11e02ee0c1d19362ff026f8bff⟩,
⟨3267,0x1ba8dc8eb186402c307383901aa0a8053026412c08703281840b6048,32,0x192e25f864806b8198605d05cb8b4200de2ee85dc8bb615ea2bd057882300e4a200c37d84df0398093c00b801512fa1f5040088f80bb830745fe0bff⟩,
⟨3268,0xdc88c803f00f907b03d01ce0d806082e015007803401940c20560248104052005,35,0x153c365006e0c7402d01dd83bc14be2aa052a8bb417642ec051a0a32146028b8058836309ce1a2c48009010dd624a44e086b10d5c005c02703660c6613d002b8029⟩,
⟨3270,0x33442c312502841320610248110052005,18,0x5d889fb003402940d3019c008600bc0c582950f3a1fe01828bee009c23e023c0029⟩,
⟨3271,0xdd46e446401f807383601aa0c105c02dc15007803401940c20560248104052005,4,0x198823544bf06b8⟩,
⟨3272,0x3699b1f03c81940c20560248104052005,3,0x32fc23e0366⟩,
⟨384,0xdd46e47699ac61900c405860e406d03581aa0a804c821c0b6056,34,0x5dd0b9715ea331c64008080d7033206630caf00ae330c38f870e1196181c4d481800c8c18cc3178bf01936005460205a008f01f5040088f80bb830745fe0bff⟩,
⟨3267,0x19d016184a4142099030816c06e005,17,0x2650576012802687fa0ff00c145f808f808f0177050a8bb1145e28285d98a31⟩,
⟨3271,0xce80b0c33c11c05b828012c087030816c04001d,19,0xad441987020576062c1360265007007281540043053a0ab05f70bf0002a23e023c05dc⟩,
⟨3273,0x65d858611004f823c10e0610248104052020,8,0x14c06980ce018b0e0405d00148015⟩,
⟨3274,0x880140082029010004401c008,3,0x2980ce01ae⟩,
⟨3275,0xdd46e444fc21a0fc05201e80e6070037c1b40d806b03041700b704b0238110087034019c0c2050027812406e008,17,0x9010d621ae020804ed00de02dc25d85f5097e156c00b801509e82ce45b485fd⟩,
⟨3276,0x69b04ce21e07a03941780ba05c029c128087,9,0x85d0f961d48207071d039831f81fc08cb⟩,
⟨3275,0xdd46e4758c2c313f05201e80e6070037c1b40d806b03541820b7053028013a09b04c823810e06803381840a805002480dc020008,36,0xb021dbc25b01860168248826980720a78332c37a018b17dc2fc060e8bfc17fe005c00a870e09e82ed85788bb715e42ee457a0ae817702bcc5cb8bba15ea32003ea0801⟩,
⟨3277,0xdd46e4758c2c313f03d01cc0e006f83681b00d606a830416e0a8053028013a09b04c823810e06803381840a8050024810406e020,30,0x287003110480294641019c035c332c5f80c1d005227f05d90a3014be2ed05190cc206680d9864d8bfc17fe005457f0bb715e432003ea0801⟩,
⟨3273,0x3751b91d630b0c4fc26707283801b40d806b03541820a80500274132087034019c0c2054024810404001e,46,0xc306f40ecc062c28701a609c215d86668ccc101a0ae015a8cc910660aec5f70bf0183a26d84be070e119627f05d90a3019840cd01fc036619362ff05ff8015176e2bc85818bb615e22ba05dc0af319001f504008822⟩,
⟨3277,0x6ea3723ac610f07e02c014807283801b00d505c029413a09403401840bc0540248080010005,16,0xd5e1ae037584ed05c202d827080550a1c20902f7058110c621884be04f4⟩,
⟨3278,0x6ea37221f80b003d81e80e006c02e00c205e02e0140092020,6,0x35886b80dd613b417082de⟩,
⟨3279,0x6681b40d806082e814009e04e826412408a04381740b601c,4,0x4c4321813c85ee⟩,
⟨3210,0xdd46e4758c32007283801b40d806b0354150099049021c0d0067030816c092020,71,0x1ebc64506f40ecc1a2c0c5850e09ce06982708cce199e230c20907cb199a0b4416a8cc910440a546638bee17e031f82c80bbd12f81c384658029142a2ec45178a8f176428c052f8bb414642edc5790af716062ed85788ae817702bcc5cb8bba15ea32006618cc206680d9823c0c9b07f026a40de003f002a1f5040088f80bb830745fe0bff⟩,
⟨3210,0x6ea3723ac619003941c00da06c03581aa0a804c824810e06803381840b6049,60,0xecc14380c304e10aec332c666080d0570324838106f4106620880c582bb052a0660160029a19142ba05818bb8176e2ed85798af215e232005f70bf00b202ef43ea080111f026d84be070e119600a452f8bb41464330c661033406cc11e064d83f8135217700de003f002a30745fe0bff⟩,
⟨3210,0x3751b91da66c7f58c32007283801b40d606a82a013209204381840b6049,25,0xc32080c11f035c08080b92322855b0bb314623308657801506cc11e019a03f81352177060e8c5f0c7e326c5fe0bff⟩,
⟨3218,0x4040c104b01d80c205602080e006e0320130084030005,8,0xc607dc16002f4002e00fc5008a3b⟩,
⟨3273,0x6b186402060e406782c013608b03941c00d8062030416e0a004b022010e08003b01840b8056026812008203c01c00dc064026012008003c018,29,0x5fd05700b843850ca009b224ec3458390021200d81cb00ef07580f2c1fe01f71066018c15d8c1d0cd62ff000b802d007e005426f8bff⟩,
⟨3273,0xd630c80586206101072033c1780b005001ca0e006e83601aa0a004b022010e079034019c0c205b02b0120052018,40,0x12761a2c650036305c20b5c16882c4199214384120295198e324822583e90834101823e06ba17e0013800a88f806cc11e0465833407f026a42ee0c1d17f8242c26f8bff0bdc280451d8a15⟩,
⟨3273,0x3751b91d630c8058612907283801aa09904381a00ce06102d8158090029,60,0xa9014f02ae07210dd6328026c86af192008a835c0cc9156c29fc5478a4a17662ec85d88bb0198628c45180a2f145c073000a897d07f02c0c5db0af116842ee457a0b9717742bd42f70581176e2bc811806fb049e1c3846589a9100223e02ee0c1d17f8164040187d41216137c5ff897c⟩,
⟨3275,0x19761900b0c3900e506c03241880880240104062029,7,0x136849d87b40d16062c1b1819c⟩,
⟨3276,0x19761900b0c39012806c03241880a8044019c09003801800a404c005,10,0x3da018b0d161368011836e0cc602b8183004e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 6 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 6 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3210,0xdd46e47699ac61900c401c00da06b0354150099049021c0b6056,50,0x47e86af0d161ae01b7036f0cc633246660ccb172e2d085dd0bb915ea2bd0118090b10061bec26f8c8a0e1c0cd046583f80c0e26a45f70bf0049e1f5040088f806cc11e02ee0c1d19362ff05ff897c18be18fc0c001bc007e005460205a0⟩,
⟨3273,0x6b186400e5070835413208703381840b6048,47,0x12dc537854d09f2150c2a40bb00d1614f050a093b0e42134c60b029a053a136826b850e052a18504a808280b02242c37d84df17e000542c8047812f82edc5790b4217722bd064007fd0fa8200447c05dc183a2ff05ff8807⟩,
⟨3277,0x358c0e106e83540c20490208090010005,17,0xbb2142c006c01a0c1600aa010c14d029d0a1c0a544a8082817e030745fe0bff⟩,
⟨3279,0x6102681100780240100074010005,6,0x5d9001b142c00d060b0043⟩,
⟨3280,0xcd109281e80f207503981c20dc06d03601ac0a404c825012408a044021c038010,36,0x197c1eb438e87020e1a0f683a88262102e0fa83b282820f960a486430822052a005c57b8bb615e22bf85db8af215d02ee05798c800ffa200447c018b037800fc00a8bee⟩,
⟨3281,0x3081340880410120074010005,3,0xa68667829d⟩,
⟨3273,0x6d3363fac619003941c20da06b0354150099049021c0c205b,43,0x334037a0cd10a1c062c4310911096c32082c08ccd195e00a466481cc17dc2fc063f004e193606f001f80150b2011e04be89b612f8317c31f8afe176e2bc864007fd0fa8200447c05dc183a2ff05ff8807⟩,
⟨3277,0x6b1864024a0a404401e80e607083701b40d606a8290132092044021c0d0060024811005201c,45,0x7209a605d005a00a4195c06700d70cd0039831f800b847812fa2ee457a0b7117702bcc38704f40052005409d029215fc10383e58822052a2fc060e8bfc17fe2edc5790c800ffa1f5040088f8100e0fe04658608⟩,
⟨3206,0x1ac619009281e80e607083701b40d606a829013209204381a00ce060024811005201c,59,0x12fc05a053c195c20ec0c582b80de81bcc66682d504c4104440b82820f963218411029517dc2fc060e8c7e17f82ffc0de003f176e2bc857b8b03176c2bc45b88bb815e632003fe87d4100223e0403870e119613d001489fc176428c052f8bb41464330819a03f80c100d9823c0015⟩,
⟨3206,0x1ac619009281ca0e106d03581aa0c504c824810e0680338180092029,20,0x190200d00218c860a1c218848a0911096c26d84be0bb1145e330819a03f80c100d9823c0015⟩,
⟨3206,0x1b4cd8feb1864024a07283841b40d606a82641240870300150092029,35,0x320402a80340086143814a8950105016046430bb1145e33086578bf0183a2ff05ff801506cc11e04be0bb715e432003fe87d4100223e0403833407f0182062f863f⟩,
⟨384,0xdd46b181ac0a804c821c0e4056,85,0x702056a20cc15d826c0530062c0820105007028545d8803400860a74517850e052a33304a808280bdc332c2c0890b0df6137c643070e0668232c1fc060819922d085818bb9176e2ed857a0af215e2320040387fd1914317c4be063f03002f5c5ee0bdb17ca1a401b308010fa825f423c08f80aee17702c805d117a62f4060205a0180a2fb85f80c1d0cc819ac0e6001619362ff05ff81bc007e00546150c75⟩,
⟨56,0xcbb0b0c4940e106c032418c0c4054026412c08702e012005201d,26,0x5d88a2f142a02c401c00230338062c33187b309b2135c5a10bb915e81ab414e83660ffa11e047c004e0df60ab00218015⟩,
⟨3206,0x6ea3641ac61918b0c4960f207083681b00d4063031015009904b021c09001d,53,0xbb1145e0068058836700b0067401780230d701438345818b1920198c49689330f66136426b8b4217742ee457a8af40d5a16185eb8bdb0ff62f405e782bb0ba209982ee080c04c62fb85f80c1d0cc819ac0e6004e19362ff05f286fb09be2ffc0218015⟩,
⟨56,0x3751b20d630c8c5860f207083681b00d4063031015009904b021c09001d,24,0x17a016182e882a00542143849684d716842ee457a06ad0ffa00e047c0c8617dc2fc060e8c9b17f81bec26f8bff⟩,
⟨3206,0xd900c441b40d4,5,0x5900b0c17445e98bcc⟩,
⟨3210,0x6ea34d832307c03c01a80a8034016c0a004f0268090022008,28,0x18be14842a683bb07782aa05d9048114601a2c35c00b117ae2f6c0ce0366180811e02c305dc0b20307464d8bdc17ca199033581cc⟩,
⟨56,0x1ba8d906b186462c307903841b40d806a03181880a804c825810e048,54,0x5190bb4016200740ce836700b0011434586b80b0c2f5c5ed8bd0179e174464500310046143829e018b1920198c4968933125e1ecc2bb04d909ae2d085dd0bb915ea2bd035687f9052a00e05f70bf0183a199033581cc009c005464d8bfc17ca1bec26f8bff⟩,
⟨3210,0x3699b1fd630c805860e106b834418a0a804c821c090014,47,0x317c1b7063f015e31cc1a506ad189a0c140ba00a5014828bc4fe0bb11764006800d819d0062008c287068b0316242849689330f6615d80e60bee17e030741278017009c005464d8bfc12ea262038788040df6137c5ff84b6⟩,
⟨3246,0xce80384142099,10,0x133080c04c60aec14a88f80ff61fe43fe8bf0⟩,
⟨3273,0x36f5ac6161892c1c20da06b8314150099043815809001d,37,0x9b01384245826d8c8a0b342f5c41e8bcf0576174413305dc1018098c4c40bdc0cc819ac0e608040df61c885db0af116842ee457a06ad195c30745fe070f09be2ffc0218015⟩,
⟨3276,0x65d858619e070835c1820b7050027c12c087022010405201d,18,0x4fe0bb20144006c0c9019c005e008c0c5870202e80ae0419883d05aa01380218015⟩,
⟨3277,0x358c2c307b83841ae0c505b826410e04801b80a404001d,43,0x2ec84fe001b0146008c0c587b30aec00d026d850e122c24200ba09b0189a234820801cc17dc2fc01278017009c262040206fb0e4412d85db0af116842ee457a06ad195c30745fe070f09be2ffc0218015⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 6 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 6 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3280,0x27811008202900f8074022005,12,0x13f82ec8051001b02a606700178023035c01380218298⟩,
⟨3282,0xd3608681ec0c105c02dc1620ae0530258122041,8,0x11861d443f087ab091c073063f0b21⟩,
⟨3273,0x36f5ac616183841b40d706282a0132087030015809001d,67,0x1f8446708c30ea21da00c40cd20e06313438f849c1360245826d87b30316334029e095e0b3e333414c02bb1998232c1fc08010c1011e047c0cc903982fb85f80c7e1936093c00b801512ea262040206fb0e4412d85dd8af616062c845db0af116682edc5790ae817702bcc5a10bb915e81ab46570c1d17f81c3c26f8bff⟩,
⟨3276,0x69b058621a0e407103200e106c035c1920c506082e016e0a004e825811e0880438120082010,19,0x334865288d2093826c048b04db0e061ecc0c581cc17dc2fc060e897513101c8825b0708⟩,
⟨3277,0xe206701d20e106a03141780a8050027412803801800a404802000e004401c008,13,0xa2027427f01490bb2104c28c024e00b1122c198c25b01ae⟩,
⟨3187,0xd360b0c3320e106c035c1920c506082e016e0a8050025812808f044021c0e404802080dc04001c,44,0x15c0cd0518062017642ec04fe09fa199418fc2bb0c7309b633340ce0023199820880e6066b009c00544ba89880e4412d85db0af115fc2cd05db8af215d02ee05798b4217722bd014a8bf0183a0d9864d8174⟩,
⟨3187,0x1ba8d630b0c1c20da06b82dc150099047821c0e404802080dc04001c,74,0x1830a3003922ecc5d90bb11496292852482da09021a2c2c98cc0127a194c35c062f1360324048b066309b63228022858617ae2f6c5e80bcf0ba20b102ee003b11f031cc5f70017005a013800a8bdc17ca199033581cc0df600e039108040d2026204ba8c75176c2bc45dd0af516842ee457a06ad195c1c3c26f87d2052a2fc060e836619362ff05ff8800⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 6 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 6 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x19083208119003a007200dc01b0035006800cc0190031006000bc640802e005a00b0015802a005200a00138026004a00900118022004232240100cd1199e32e000f801e003a007000d801a0032006000b8401002a004c00900110020003c007000d0018002c0048008000e00180028004000600080008000 else (if page<2 then 0x195a3134032806400c6018865f0cab0392018002f805e00ba017002d82a700b4016402c005700ac01546508be0198633186640cc4193832fc661005300a401440280c85009e013860e01cb0098307860b004d009430a45fc8480009232480240047008c0114022004300840104020003f007c00f401e0ca8 else 0x146028865a80a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c0470c21011a0230045808a011202200438086010a021004180820102020003f807e00fa01f003d807a00f201e003b807600ea310003a007300e401c4038006f00dc01b4036006b00d401a40340067)) else (if page<4 then 0x1be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0017e02f805e80bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a865900a90150029c60d80a61994333405280a4 else (if page<5 then 0x230045c08b01150228044c089011118680440618010f021c0434086010b021404240840107194632e808301051962041008181020202040007f80fe01fa03f007d80fa01f203e05df00f6186c03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e718d6039807280e401c6038807080e0 else 0x2a8054c0a9015102a0053c0a7014d0298052c0a50149191a05200a38146028a05100a181420282050009f813e0f8204f409e013b184604e809c8138026e04d809a8134026604c80988130025e04b8096800a025804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d0119))) else (if page<9 then (if page<7 then 0x31c06340c5818c031432940c48188030e06180c28c83197232900c20ca618d231980c18182030205fc0bf017d02f805ec0bd017802ee05d80ba8c7802e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab0155 else (if page<8 then 0x3a207400e781ce039407200e381c6038a07100e181c2038207000df81be037a06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192191e06440c8018f else 0x41c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f703ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba322863281dc03b607680ec81d803ae07586548c8e03aa07500e981d2)) else (if page<11 then (if page<10 then 0x48e09181228244048609081208240047e08f811e823c047608e811c8238046a08dc11b0c4f046831b81198231046008bc1170c50045a16502b7022c045608a81148228044e312c11282260448088c62382220442088010f8c3e043c087410e021b0434086410c0217042c085410a021304240844108020f else 0x50631cc01d828205020a0013f827e04fa09f013d8c5304f409e413c0c1404ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c049609281248248) else (if page<12 then 0x57232c015c02b7056c0ad415a0cb3194e31e864882b305640ac415802af055c0ab462a82ac05560aa815482a8054c0a9415202a305440a841500cc9053c0a7414e029b0534331c14c8298052a0a5c14b029405260a486460c620d9a0a44148028f051c0a3462c028c05160a281448288050e0a181428284 else 0x5ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba333861702dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2463202c818de0b1816282c405860b0816082c0057e0af861382bb057a0af063f82ba)))) else (if page<19 then (if page<16 then (if page<14 then 0x6640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c32f0186830c06160c281848308060e31c018303050cdc0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f6 else (if page<15 then 0x6c80d8c6658cc006c40d841b0035f06bc326c1ae035d06b60d686438c9919820d641ac0c6806ae0d581aa8c96196e0d501a9835206a20d401a78c9e187430e4625034d069c0d30165034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a0333 else 0x73e0e781ce839c07360e681cc8398187631181cb8396072a0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386070a0e101c1838207020df81c0037f06fa0df01bd837a06f20de01bb837606ea0dd01b98bec18440dc81b8837006de0db81b6836c195e0dac1b5036906d00d9c1b30365)) else (if page<17 then 0x7ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef062483bb186e0ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a507500e9c1d303a207480e8c1d083a0 else (if page<18 then 0x18e231506440cac194430e020a8414082610482088410081e1038206840c081610282048c950810101c20300f7080a101020183fd080410001ff83fe07f80fec1fd03f9196c0fe01fb83f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de else 0x89c1134338044c089611282248448088e11182228444088611082208440087e10f821e8c19087819b065a043b087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427186210982128424084610882108420083e107820e841c0836106820c8c320830105c20b0c6c))) else (if page<22 then (if page<20 then 0x19a41218242848409061208240847f08fc11f423e047b08f4306060a8c8b192611e023b847608ea11c823a047308e211c0237846e08da11b0235846a187e3108628846908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c22905a618c21144228044f else (if page<21 then 0x988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c64a0c74092c125424a049309241244248048f091c1234246048b091412242440487 else 0x9fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a027384e609ca139027184e209c2138026f84de09ba137026d8cc509b4136426c04d70070327462084d60dae015026a8ca009a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c5)) else (if page<24 then (if page<23 then 0xa7a14ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a1c1440287850d0a18142c28505090a10141c28305050a0614102810c350a02140027f84fe else 0xaf615e82bb85790af007d82bb05750ae815cc2b905710ae015bc2b6856c0ad615a82b485680ace15982b285640ac615882b085600abe157863d855d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29e053e) else (if page<25 then 0xb6e16d82da85b40b662fb463505b20b6216c063e05ae0b5a16b02d585aa0b5216a02d385a50b4816802d185a20b42167c2cf059d0b38166c2cd0c2a002c06002cc85980b2e16582ca85930b2416442c8058f0b1c16342c6058b0b1430f02c305890b10161c2c285840b0616082c085800afe15f82be857c else 0xbe817cc2f905f10be017bc2d785ee0bda17b02f585ea0bd217a02f385e60c0017942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb18ae17282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b8))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0xc5c18b4316062b0c5418a46290c4318be18a031386260c4a189031186220c42188030f861d0c3c187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0232a860d0c1f02f217fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f5 else (if page<28 then 0xccc19943320c7718b4198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8311062b06530ca41944328064f0c9c2f58626064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc61986320c6218c03178c3d else 0xd441a84350069e0d3a1a7034d869a0d321a6034b86960d2a19a8163829f0d282ef034986920d2231d4348068f0d1c1a34346068b0d141a24344068718da1a183428c720d3e313834206830d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4335866f0cda19a43340667)) else (if page<30 then 0xdb6317036d06d90db01b4c36b0c5d0daa1b5036906d10da0318c3678c2f0d9c1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae192e32f4025882d182e1ab064c06ab0d541aa435406a70d4c1a9435206a3 else (if page<31 then 0xe2c317838a87140e261c4838887100e1e1c383868c130d5a3200386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f70dec1bd437a06f30de4018437886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc else 0xea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e5832ec63c872b0e541ca439407270e4c1c9439207230e441c84390071f0e3c1c7438e071b0e341c6438c0717))) else (if page<35 then (if page<33 then 0xf261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b0876018fc1d7c3af075d0eb81d6c3ad07590eb01d5c3ab0755 else (if page<34 then 0xf9e1f383e687cc0f961f285e30c2b0f921f203e387c60f8a30943e20c2d0f861f083e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a318b21e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca8794 else 0x10183090405880a101220204038806100a20104018802100220003ff8cae0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e80c9f)) else (if page<37 then (if page<36 then 0x109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d else 0x111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a10b2216042b885610aa2150429885210a22140427884e) else (if page<38 then 0x1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a2114230986338c9a18ec228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e else 0x120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be311462408de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca)))) else (if page<45 then (if page<42 then (if page<40 then 0x128c25144a20943128425044a0093f192024f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908 else (if page<41 then 0x130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea32184ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947 else 0x1382270061409bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b18fa07344cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c50c60131226204c38986)) else (if page<43 then 0x13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c0e60c5b08f201984e909d113a0273c00a09ce139a27304e589ca139227204e389c6138a27104e189c2 else (if page<44 then 0x147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd else 0x14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d))) else (if page<48 then (if page<46 then 0x15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d else (if page<47 then 0x15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd else 0x16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd)) else (if page<50 then (if page<49 then 0x16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d else 0x177a2eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d) else (if page<51 then 0x180430046000bff17fc2ff45fe0bfb17f42fe05fb8bf617ea30745fa0c2017e62fc85f88bf017de2fb85f58bea17d22fa05f38be617ca2f905f18be217c22f7c5ef0bdd17b82f6c5ed0bd917b02f5c5ea8bd417a62f3c5e90bd117a02f305e70bcd17962f285e48bc8178e2f085e28bc417862f045e00bbf else 0xc12182230406078c0e181a30306058c0a185830246040c07180c30146020c03)))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 17, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<3281) : wantedMask i=outRhs i := by
  by_cases hh26 : i<1664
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
    · by_cases hh45 : i<2880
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
        · by_cases hh43 : i<2752
          · have h := outPg2688 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases hh44 : i<2816
            · have h := outPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := outPg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
      · by_cases hh48 : i<3072
        · by_cases hh46 : i<2944
          · have h := outPg2880 ⟨i-2880,by omega⟩
            rw [show 2880+(i-2880)=i by omega] at h
            exact h
          · by_cases hh47 : i<3008
            · have h := outPg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := outPg3008 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
        · by_cases hh50 : i<3200
          · by_cases hh49 : i<3136
            · have h := outPg3072 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<3091, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773) j)) : ∀ i<3281, Replay.Sat f (wantedMask i) := by
  have g0 := seedInit f h
  have g1 := Q7RupNew.run_good 6 s0 g0 p1 ok1
  have g2 := Q7RupNew.run_good 6 s1 g1 p2 ok2
  have g3 := Q7RupNew.run_good 6 s2 g2 p3 ok3
  have g4 := Q7RupNew.run_good 6 s3 g3 p4 ok4
  have g5 := Q7RupNew.run_good 6 s4 g4 p5 ok5
  have g6 := Q7RupNew.run_good 6 s5 g5 p6 ok6
  have g7 := Q7RupNew.run_good 6 s6 g6 p7 ok7
  have g8 := Q7RupNew.run_good 6 s7 g7 p8 ok8
  have g9 := Q7RupNew.run_good 6 s8 g8 p9 ok9
  have g10 := Q7RupNew.run_good 6 s9 g9 p10 ok10
  have g11 := Q7RupNew.run_good 6 s10 g10 p11 ok11
  have g12 := Q7RupNew.run_good 6 s11 g11 p12 ok12
  have g13 := Q7RupNew.run_good 6 s12 g12 p13 ok13
  have g14 := Q7RupNew.run_good 6 s13 g13 p14 ok14
  have g15 := Q7RupNew.run_good 6 s14 g14 p15 ok15
  have g16 := Q7RupNew.run_good 6 s15 g15 p16 ok16
  have g17 := Q7RupNew.run_good 6 s16 g16 p17 ok17
  have g18 := Q7RupNew.run_good 6 s17 g17 p18 ok18
  have g19 := Q7RupNew.run_good 6 s18 g18 p19 ok19
  have g20 := Q7RupNew.run_good 6 s19 g19 p20 ok20
  have g21 := Q7RupNew.run_good 6 s20 g20 p21 ok21
  intro i hi
  rw [outEq i hi]
  exact g21 (outRef i)
end U25CarryPilot
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
