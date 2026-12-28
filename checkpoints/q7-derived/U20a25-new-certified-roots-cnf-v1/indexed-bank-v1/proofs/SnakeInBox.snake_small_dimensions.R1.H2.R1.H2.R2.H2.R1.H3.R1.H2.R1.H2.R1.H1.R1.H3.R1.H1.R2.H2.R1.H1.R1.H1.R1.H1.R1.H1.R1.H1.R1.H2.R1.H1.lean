import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x2f9c02ae041309180712131c030c200d03308601c01b19080c2c071808180b0317452d34a7247406050c11010707180e02318a7b085d01180603318a0180600117010e0c080138010220200202180102300103101002020801023c01031c01030c0408030103bd051b1508050204b5328a431d14040f05070901060101061ad20202061ad102023c0102202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807021b028301804e1210010707410a021409031d07050314090818040315070201af260a0c1a05043793010603d2010603ce010603ca010603c6010603c2010603c02010030436bf401424070508040309010205020031be0186020101830101018060100807050201807008040341060102ea010602e6010602e2010602e0403804032106010382010702f6010702f040380403030e070101804020100f0503018040201c0303060701018040201008070507010185010231c2018002020189010331ec047c030308047408040331e8060476060406020180402018070302040800,404) else (if page<2 then (0x31f5150f11150901691809010e230607030806016f120a010180402018070503018040201e0404018040380305018060180601050c0701018a01aa050b260a060a05030601770a0e010801e001b20a0425090a02050a050802cf430a04250a0e0203100a0c0201804020100f0503018040201e0404018040300305018060100e0105040701018040201008070306080036835b180c084806012d30b51b01ff0180520e0b0512450b0110100202180103080802021c01030c0103040440030132a420018040010f0f050c09022ea004a837102018051c0f0809330c012e8d039a0188083806243208012ddf7903a9083818051b08022d35a614030730f102a801ff03020d0f170910301003040b0d10042d018532d45f13730902010c08180c022d359f0714040b0d110f240a0101c11e110f0321060101b11ab6020201b31ab50202400102200102319801c03008285a09070208010204200201318a0180410e08220602318a0180370a1f18011a08012d32cf018060170b2d0702318a0180410e0824060201bb14111c031806012e8d03ab57206a1b170701318601803b061a2106070202e81f023f0406120303150a0101f00807030d050204b532ae38040105120106090236a01b043c071905170304140b0102c12b20150b150901050c0509130d01318a01801f2216220911080101b11ac6020201b31ac502024001023001020801020410020104b531eb1f241c1c0401170c0a0236bb043c0417210304050f0a010e01012f30871b028301804e121001460a0201e00b0c0803390602318601803b030533983c3003040c14300c050a00,595) else (0x18040300305018060100f03020407010a764019120f050901050202080d0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030130010220200202100102380103180802023e01031e0103060210030101c0201807050d06010c0101380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e0102380103180103080802020602020136d1010703900107038801070384010702fc40201008060107080002cb0623030602e8010702e4010702e0010702dc010702da010702d42010080601018107010180601008070502018060100e04030180601803040180700806014106010180403008070502018040300e040301804038030401807008060121060700,304))) else (if page<4 then (0x5b19f91e030308023e030120010310043c030138082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020220100202380103180810030140010308020e03014004020202020c0301083802022020020220180202300103101002023001031008080301400103200103211ab20204231ab11e020605014001032004020202020409040001c020100807018106012c940180020101c020100f040301c02018030401c030020501e0100807037e0601018060100807033e0701018060100807050602018060100f0404018060180305018070080703023c0701018040300807031e0701018040300807050602018040300f0404018040380305018070080703021c0701018040201807030e0701318a0180370c14210c0702318a0180600117010b070201804020180404018a1f43190401130407050a02018040201f0404018040380305018060180703020c070101806019040205050708010180402010040401c00f18090f05032801b3080d0f09140803095c08070504040b0306130101804020100f050602018040201f030204080800,417) else (if page<5 then (0x1c0201c030401c030020501e0100c03037e0601018060100c03033e07012d32cf0180610f180602018060100c03090602018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070136ab010702ea010702e8010702e2010702e0010702da010702d840300c0309180701018040201c03030e0701318601803b051b2d060233aa6f1c0438191c0c08020180402003050180411f030501c708111c03090602018040201f04040180601c03030608070101804020100f03020c080001800101600101400101300101240101220101100101080101040101020b020001e00105018060100c03050201e00105018060100e04030180601c020141060103ac010503aa010503a4010503a20105039c010503980105300c022220300c02220901018040201c030503018040201e04040180403c0305018060020601c0201c02010908070101804020100e0105070102c54d0a290a06080510070a0201804020100c03030a0800018001011010020218010308084003012001035919fa1e023e090600,400) else (0x10100202300103100103020e020f040001c020100e01057c070101c020100f040401c0201e030501c030020601e0100e0105047807012d30b51b01fd0180540c1001130a02018060100e01053c0701018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136a9010702e8010702e6010702e0010702de010702d440300e0109180701018040201e01050c070131b2018040201e0a0602018040201e010906020180403e03050180601e0105040807010180400f140d030c030e090001800101700103101002027c01031c01030c044003010180010320023e030120010310010304083803014001021001020420020102a432a302020818020110300202201002023c0410030140010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c0403014001032001031002020d040001c020100f037e0c0700,354)))) else (if page<9 then (if page<7 then (0x404081104002d31b902022db301032f2d8604b30180040101c020100f03027c070101c3041910030c09070201c020100f0306060201c020100f05050301c0201f030501c030020601e0100f0302047807010289083007080505070230d2018a0401cb040d100f0901770b0132b601c708111f09270408450a01018060100f03023c0701380197110718050802be010b3801a807090f19100f09013f0b02018060100f0505030180601f03050180700f030204380701018040300f03021c0701018040300f03060602018040300f0505030180403f03050180700f030204180701018040201f03020c0701018040201f03060602018040201f0505030180403f03050180601f03020408070131e60678021005000180010160200202700103101002027e01031e01030e024003010180010320010310043c03010180010320010310010302080202040438030140010210010202200201081802011030020220200202201002023e0210030140010320010302040c0301200802020404080301023e020220200202201e02023010020f0400,402) else (if page<8 then (0x39601060392010603903804060e100601318a018708022f21180b0801018040201c0303060701318a0180370a1f180a070201804020180703021408002f33f10201c10401018001016001014801014401014201012001010801010401010213020004b00180020103a6010503a00105039e0105039801050394010503900105180402422018040242090102e4010602e2010602de010602d8010602d4010602d0403804032112070001800101101040030120010310023e03012001031004020202023c03012001031008020202060202040438030120200202301020030140010310021e030140010310041c0301400103100802020206020204041803011030020220200202200103101010030140010320020e030140010320040c03012f8602ac7d043c1236070240010320080202020608110400,311) else (0x201e02023808020238010318010302060217040001c020180601057c070101c0201807040401c0201e030501c038020601e0180601050c7007013681010702c2010702bc010702ba010702b4010702b2010702ac601806011130070136a1360721011907210801018040380601051c0701018040380601110602018040380704040180403e0305018078020601c0380601050c100701018040201e0105041608000180010160010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202040402014002021504002d2c890180030102da010602d6010602d4010602ce010602ca010602c8380403037e06012d592fa65d03e20a060c1d0f123f340d0102b0571c0904043683010702c4010702be010702bc010702b6010702b2010702b060180403113007015b1206050403110309240a01039233060413050236e3010603a2010603a00106039c3804060e10140700,360))) else (if page<11 then (if page<10 then (0x20010308100202020e0202040c30030140010208200201021e02011010020108380202202002022018080301400103200206030140010320040202020204190400328a01027131e102022d31df018003012ed702f4407f040101c020180703027c0701308a01c0192c7b050101c03807030e050201c020180705050301c0201f030501e0180703020c700701308a01c02018030c0a6f0801050401073001061128480a01018060180703023c070102b5010b01b20d0f17180703020d39360b010180601807030e060201e018070504030180601f03050180780703020c30070102d0403807030e10070137040c04080703020c640c0b012f8503b479060401328801047331db047c0402018040201f0302041808000180010103f0600201200102080102024002011030020104a82802014040020278010338082003010180010340010308041c03010180010340010308100202040c100301200103081802023e02080301400103200103020404170400,369) else (0x2c8403c03030e10070101e2308303e20703200f0f0a08152a070a170410012f8504ad021c040003af0102202002023c01031c0402023e01031e010302020180030120010201807e010908130602040102024002011030020101f731b7061e015b250701400102402002020401020220020108180201403c020220200202600103201c02023e01031e02040301403e020220200202600103201e02023c01031c0402027c01033c01031c02021b040004b1010101c0201c03040401c0201e030501c03c020601e01c0201090870070135fd010702be010702b8010702b2010702ac010702a8601c020111300701369d010702dc010702da010702d6010702d2010702cc010702c8403c0201091807012cd6067a030201cf27e20604bd06067406061a0a00018001011808400301338701f80a023c5f060320010308023e0301338701f80d3b5f050320010308043c190400,337)) else (if page<12 then (0x1c0201e01050c060230b201bd062421050301c0201e0109050301c0201f030501c03e020601e01e010504087007010283111e0f01090503066a0a0130b201bd0624170613070230b201c32426040330b201c31d2804040f3003020418010504050a690c010180601e0105043807010180601f030501807e010504083007010180403e0105041807010180403e01050c06020180403f030501807e010504081007012e8d7802af01bb14111c021e09000180010133af01fc0d375b05031c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e0202080830030101b4308303e20703121d0f12270a0e2b0d0140010204200201021e02011010020120200403012e8d02a5018265170a0f26063b030b014001032002021d0400328601027131dd02022d31db0180030101c0201c03030678070101c0201c03030e060201c020020601c11f1c03090503308601e01c030531a24206081006060401c0201f030501c03c020601e01c0303060870070104892ed802ca0d1225021a02050f0e600d010180601c0303063807010909101a2202430d3109010180601c03030e06020180601c030905030180601f030501807c0303060830070102da010702d8010702d4010702d0010702ca403c03030e101c0800,481) else (0x20202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040001c0201f03020478070101c0201f03020c060201c0201f0306050301c0201f05040401c03f020601e01f030204087007010180601f0302043807010180601f03020c06020180601f030605030180601f05040401807f020601e01f0302040830070117339901986a021408205703020c07290e0135901d019b030204080f2109010180403f0302041807010180403f03020c06020180403f030605030180403f05040401807f020601c03f03020408102008002ed70390019c0301018001011e0240030133ad01fe0d355f050320010302043c0301200103020838030120010302100202040c020208083003013e0220030134e8437e0a080d060334ad018001850e0a23060201807e0102071b1d1f080102041c0301400103020818030140010302100202080810030120200202021e02030134eb3f0404397f050418090235ab601e2207190706020f011f0c0032b2010245328702021732850180030130b201c01d0a1706060301c0201e010504781e0800,429))))) else (if page<19 then (if page<16 then (if page<14 then (0x38010308060203010180403008060127070001c03008060101810601432ce70180030101c0300807040301c0300e030401c038020501f00806012160060135f1010702b2010702ae010702a8010702a40107029c7008060121200701018040380601050c2608000180010150010108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040002ca010502c8010502c2010502be010502ba010502b8380403018105012fa6029a02a20310401d0f080335f3010702b4010702b0010702aa010702a6010702a2010702a0700804032120070135f36403090804031019180a01018040300807030224080001800101308401e00718050c2d4008010180010320023e0301018001032004020202023c030101800103200802020206020204043803010180010320100202020e0202040c02020808300301404020210400,339) else (if page<15 then (0x83802023001032cd65d01fb01e30d0f053c4009042cd65d019d02bf06090f2918013f07100d023008080301400103100206030140010310040429040033c4010232d401022d32a902022f32930180030101c030080703027c070132ff1020690401018101d011030d200f21080231c401c32d080a050301c0300807031e060201c030020607140d20080705070301c0300f030501c038020601f0080703021c060201a201b20e310e030d030e600a0131c401f001070c1c06033288380401050203190c015f0b01018070080703023c07010180700807031e060201807008070505030180700f03050180780703021c200701070d0d021518101246190a01339701046f32aa0204338910205906050132d201042f32a5047c040230d601f0080406021c5c080233987a0203018040300f030204280800018001013c1a9802023c1a97020210010208010202400201202002014040020278010338081003010180010340010308040c0301041ad00202041acf020240010210010230080202020802013b1a9602043d1a95043c040230100202300e0202380802270400,413) else (0x2b8010702b6010702b2010702ac300e0109186007010180700e0105043807010180700e01051c06020180700f030501807e010504182007012f8104ac087712050132ff02206904020180403e010504082e0800018001010c044003013e0101100103040838030110010304200202081820030101891ac60202018b1ac50202400102300102041002010e01012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c040201022d020032d0010201df32bf02022d32a5020245328f0180030102c2010702c0010702ba010702b8010702b2010702b0300c0309186007010180700c0303063807010180700c03031e060201f00f020501807c030306182007012f8505ad0e0301713296018d0302318001c03f0505170f5112022c0b0001800101080840030110010308023e030110010308043c03012d35b6020310010308200202021e0202041c20030140010208100201020e290300,355))) else (if page<17 then (0x2ba010602b6010602b0010602ac010602a838040321603207000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c020208182003014040020210301003010180010340020e0301018001034004020202020c03010180010340080831040001c0300f03020478070101c0300f03021c060201c0300f0306050301c0300f05040401c03f020601f00f030204186007010180700f0302043807010180700f03021c06020180700f030501f10608030605030180700f05040401ff010601807f030204182007010180403f03020408300800018001010e024003013c010110010302083803011001030220020208182003013001023e021003010c010140010302080803013e0102301002020e022f03003390010201c932d302024332d102024332cf02022ed9010301cb2e980203452e9604b90180040102c0010702be300e010918602e0800,346) else (if page<18 then (0x1f807050c111f060101807807031e031d070117349977202059130c1109011734990183107d070917080201ff031509031409070101980801fa02060103020804040804140838100003af01023808020206020180030140010308047c030140010308100202040c70030140010308010302200202041c020210106003012601ff050c101c040113101c410c010602400301080103021030030101ff03020c1021060108010302200202101020030134ad018001850e2a050234ad01807e1514160a0701400103083802023e02080301020404030140010208010278060203014530f103a8772020480c05032d01370d0004b1010104b00180020101c0380601050c70070101c0380601051c060201c038060111050301c03807030501c03e020601f80601050c1060070101c0380601052b51070101f80601050c30060101f80601051c050201f807020501fe01050c102006010a35030205051219470a360b00018001014201014001010a0101400102040802010601014040020278010338080202040433030004b00180020102bc3804032160320700,408) else (0x34ad018001880b0d203e070001800101308601c736144e050104023e0301380101020e3003011010200301404002023c040201018001034002023d040002a8010702a23c03030e1060070101807c0303060830070101807c03030618060201807c03030e050301807c0309040401ff0306081020060134af018001910f07193c07006f339602010180010133920271030132ff10086e04017c0402027e0103020240030130010104010302202003013c01023e0204030104023b030004b00180020102b4010702b2010702ae010702aa010702a4010702a03c020109186007012c02a4201c030914020a580a0101807c0201090830070101807c03030501807e020601fc02010908050301807f06080310203a0800018001013c010108100202020e30030108200202021e20030140400202380802010180020603010439020004b00180020102b63807030e106007010180780703020c3007010180780703021c060201f8010601807807030e05030180780705040401807f03020c10060201807807050d0f20380800,394)))) else (if page<22 then (if page<20 then (0x30d202a43509010603081005500b0102023c0301020602020404380301020e0202040c0202080830030134af01807c0c092a0601021e0202041c020208180202101020030101ff09090f1b050134ad01800184010b100716080135af018912140c05010803030c040b081810123f0b0330043401971110040404030809180f09010f300403411500048a01010187338302022d338102022d32ff02022f81010301892ed602032f2ed404ab0180040101c03f0302040870070101c03f03020418060201c03f030e040301c03f0306040401c03f05030501ff030204081060070101991629050202180f074a0a010a0c2905020305120705030703470e01030306082b0306180803030306082b030717240902030306082b031e071d3c0a0101807f0302040830070101807f03020418060201807f03020c050301807f0306040401807f05040810204008000180010102043c03010404380301040c02020808300301041c020208180202101020030140400202023e023f040004b00180020101c03e0105040870070101c03e01050418060201c03e01050c050301c03f020601fe010504081060070101807e0105040830070134ad019d02401f152d070101807e01050418060201fe010c15040201fe010601807e01050c050301807e0109040401807f05040810203e0800,492) else (if page<21 then (0x100404030110100202100e02021801030808020218010308010302060203010180601008060147070001e0100806010181060101e0100807040301e0100e030401f008060141400601018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101806010080403060120010310010308020245040001e0100807040201e0100c030301e018020401f0080403018105012d32cf0180600b0c05060802018060100c03030607015601d6020b01b70802040c040b41013f040b010180601008070302440800038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060410400,334) else (0x602004030160200202700103101002020c01030202024b040001e0100c03040301e0100e030401e01c020141404a070001800101080820030110010308021e030110010308041c030110100202180810030120010308020e030120010308040c03010818020210100202100103080808030120010310020603012001031004020202020449040033d201025b33a702022f33a50180030101e010080703027c070101e0100807040401e709030804033e070201e010080705050301e0100f030501e018020601f0080703023c40070101885a2fa36003d1110702040e021c0f030f0f02510291100f30080a3f080130c1049a0801850402018070080703021c07011b6b1801ce12070302130326071128180f011701cb2fa6104d7902e53d1031060c0d0d01018060180703020c070131fe01e0030d50012610090901018060100f0302044808000180010110010208010202200201200102080102021002016020020270010310100202100802027e01030e0208030101800103200404470400,384))) else (if page<24 then (if page<23 then (0x2d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e010504384007010180700e0105041807010180601e010504084e080003b20102039a010202fd0102101002021c01030c040180030120010310027e030120010310010304087803012001031001030440020208384003012e522e03010c042003011001030408180301600103101002021c0410030120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa01022d33d102022d33cf0180030101e0100c03030678070101e0100c03033e060201e0100c0309050301e0100f030501e01c020601f00c03030638400701181b03d12e04010180700c0303061807010180601c03030608070133fa01042f33cd027e024c060001800101181b02d1018d22050120010120010204010202104b0300,351) else (0x29201070290780403030e100701349e01042f33f302042f33f1027e040231d902e015027a04025408000180010110021e03011004020202021c0301100802020206020204041803016020020210101003010180010320020e0301018001032004020202020c030101800103200802020206020204040851040001e0100f03020478070101e0100f03023c060201e0100f0306050301e0100f05040401e01f020601f00f0302043840070101f001060180700f0302041807010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f801022d33cf01804e0400,323)) else (if page<25 then (0x1e0180705040401e01f020601f80703020c304007010180780703020c1007012f2ec1047c0458060001e101025934f002010180010106022003011c010101e32fa605ba0302080103021010030134ad01807e06010b0d0a08011801021e020803010401011e0102338701f80a023c570603180802020602570300349c01022d33f502022d33f302022d33f10180030102ba010702b4010702b2010702ac010702aa010702a41806011130400701358d3d020101e233eb69030201e233f02e0f12151c070101f80601050c1056070001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010218080202040402010255020031a902f001870301349e01022d33f702022d33f502022d33f30180030102bc010702b6010702b4010702ae010702aa010702a8180403113040070102a4010702a00107029c01070296780403030e10540800,352) else (0x1e01e01050438060201e01e01050c050301e01e0109040401e01f020601fe010504083040070101807e010504081007010201fd0502020206020d21023e025e0e000180010104021e030104080202020618030104100202020e0202080810030160200202041c0403011c03eb0202018001032002025d040001e01c0303060870070101e01c03030638060201e01c03030e050301e01c0309040401e01f020601fc030306083040070101807c03030608105c08002f8503f00201018001012f33f1027904017c04020202022003011801011c01021e020403011e01021c04020202025b030004b00180020102b6010702b0010702ae010702aa010702a4010702a01c0201113040070109090d031f1f031e22090101807c02010908105a08000180010108021e03010804020202021c030108100202020e0202040c10030160200202081808030101800103200206030101800103200402020202045904002d2ec50180030101e0180703020c70070101e0180703023c060201e01807030e3040580800,388)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x2bc010702b8010702b2010702ae010702aa010702a808040321200602031203090f040d184009015b308205b70604012d35b902022f34bd02042f34bb02042f34b9027e040203a6010403a20104039c0104039801040394010403900104080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030102021c0301020602020404180301020e0202040c02020808106104001c03ea020104b00180020101e01f0302040870070101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff03020408300602110304060b07080918400a0101e01f03060833023b080146019a1f07020902131a0509082a0d01030105080b03020c30241c0b011b6b01e01f05043813131a0a0101807f03020408106008000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001e01e01050408705e0800,387) else (if page<28 then (0x40101026b020004b0018002015934bb02025b308204bb7c6a05000180010108020e03010804020202020c030108080803011002060301100402020202046904006f2ee50202592ee30180030101f0080703021c60070101f0080703023c060201f00807031e050301f0080705040401f00f020601f80703021c2040680800018635be02015b308005ba03010180010106021003010c01010801020e02080301040101018735b902022d5a35b70304010e010208080202060267030034d701022d34bf02022d34bd02022d34bb02022d34b90180030102ba010702b6010702b0010702ac010702aa010702a408060121204066080001800101080102041002010e01010801020c040803010601016f19e802077119e7086806020e07020c01020808020204040201026502005935c102011734c102022d34bf02022d34bd02022d34bb0180030102b8080403100c2045640900,339) else (0x2c34fe10304c05010402060301040102023e3c020402040701080202750400432fc90180030102b4010702b0010702ac010702a6010702a2010702a00403030e106007015b2fab067a067406002d35b202015b01022d34d602010180010103dd2ed8039146040108010104010102730200018735af020104b001807203000180010102020c03010206020204040871040004b00180020101f00f0302041860070101f00f03020438060201f00f03021c050301f00f0306040402b001f014030501f00f05030501ff03020418050301f00f05051720060201f00f0302071c1940080101f00f050429103f7008000180010102040c03010404080301020e026f040001f00e0105041860070101f00e01050438060201f00e01051c050301f00f020601fe0105041820406e08000180010104020e0301040802020206080301040c0403011002026d040001f00c0303061860070101f00c03030638060201f00c03031e050301f00f020601fc0303061820406c08003481010133d301010180010133e3200201100101086b0200,396))) else (if page<30 then (0x1ff0504081020060201fe01141419407e070001807d020035af01022d35ad0180030101fc03030e1060060101fc030306083006022d33ad01fc0c092f060201fc03030618050333af01fc0d17040301fc0309030501ff0306081020060233af01fc0d261140060101fc03090f09200f31080133af01fc0d12251f21070101fc0309081740190701338f029c0d262d07030e0c090135ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc0201090810600701181b02ff52040101fc0201090830060201fc03020601fe0109081020407a0800018001010202047904001735990202358701022d3585020230da01032f30d804ab0180040101f80703020c1060070101f80703020c30060201f80703021c050301f807030e040401f80705030501ff03020c1005035201ff050c010f20070217339902910609031409400901338701f80d124821060134ff0d1229040607061b201807030e10090134ff0d12291807050d08022202af11010f3f11010f780a000180010102060277040001f80601050c1060070101f80601050c30060201f80601051c050301f807020601fe01050c102040760800018001012c34fe023e4c750600,495) else (if page<31 then (0x10c122003071818080101c007191e04043f050507010f010513090130010220200202100102380103180802023e01031e01030602100301010c1526010e0a09080201b7182907030f060101c020180705050202a937040c0c0703020d09010c010138010220200202180102300103101002020801023e01031e01030e020803010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202010401170303010d040101870a0031be0102039c0103039801030394010303900103038c0103038808040186040001800181020030810180020101ff030204081060070101ff0302040830060201ff03020418050301ff03020c040401ff0306030501ff0504081020400180080001807f020035ad01022d35ab0180030101fe010504081060070101fe0105040830060201fe01050418050301fe01050c040401fe0109081020407e0800,358) else (0x2bc010502ba010502b4010502b0300c0222050101b001c0201e040401c0201c02010908018a080010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c03010838020220200202200103081802023001031010020230010310080803014001032001031002060301400103200402020202040189040002ea0807030607030e080101e01807060b050101c31d100f030601880700018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003012001023010020238010308080202221ab60203221ab502033e01030e0103060220030101b001c3320a181801870700,306)))) else (if page<35 then (if page<33 then (0x10010202200201081802011030020220200202201010030140010320010302040c0301200802020404080301023e020220200202200103021e020230010310100202300103100e02018f040001e0100e01050438018e0800101002021c01030c0440030120010310023e0301200103100103040802020206380301400102100102042002010818020110300202201002023c0410030140010320010304020e0301400802020206080301043c020220200202201c020230100202300103100103040c040301400103200103100202018d040001e0100c03030638018c080033e1010160010140010130010124010122010110010108010104010102018b020002c4010502c2300c0222018a0600,269) else (if page<34 then (0x2ba010602b8010602b4010602ae010602aa010602a83804060e1001940700358d01015b34b4020160010148010144010142010120010101c31029031015060108010101c01b24060401040101020193020002be010502b8010502b6010502b0010502ac010502a81804024201920600101040030120010310023e03012001031004020202023c03012001031008020202060202040438030120200202301020030140010310021e030140010310041c0301400103100802020206020204041803011030020220200202200103101010030101c30c300306180f070140010320020e030140010320040c03014001032008020202060202040408019104001e01030e0240030120010310010302043c030120083803014020018f0300,284) else (0x3b1010102070830030918019a0800180840030120010308023e030120010308043c030120010308100202020e0202040c30030140010208200201021e02011010020131ef400202083802022020020220180803014001032002060301400103200404019904002001020801020240020110300201380820030140010308041c030140010308100202040c10030120200202200103081802023e02080301400103200103020404030120200202201e0202380802023801031806020197040001c0380601050c100196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202040402014001030802020301524201bd030e300111100101950b00,279))) else (if page<37 then (if page<36 then (0x40c02020808300301202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f0302040830070101c03f030204081001a008001e0240030120010302043c0301200103020838030120010302100202040c02020808300301202002023e022003010390010202041c0301400103020818030140010302100202080810030120200202021e02019f04001c0440030120010304023e0301200103040838030120010304100202020e0202080830030140010204200201101002012020040301200202019d04002001020401020240020110300201400102040102022002010818020120200202201c02023e01031e0204030120200202201e02023c01031c0402023c01031c0202019b0400,284) else (0x8023e03014519d202034719d1020310010308043c030110010308200202021e0202041c20030140010208100201020e0201083802023010020230080803017d19d202037f19d1020340010310020603017d19d202037f19d1020340010310040401a904001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020238010308060201a7040050010108010204400201202002011801011401010e0101400102380102040802010c1ad802020c1ad702023c0102380802020404020140010308020201a5040020023e030102023c03012008020202060202040438030120100202020e3001a10400,265)) else (if page<38 then (0x4001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e03014004020202020c030102060801b10400441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010140010302080803013e0102301002020e0201af03006f32c30c01ae04006f32d202016f32d00201712e9604ba03010c044003013e01011001030408380301100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c0402010201ad0200080840030110023e01a90400,284) else (0x80103040404030120010310010308020201c5040002023c0301020602020404380301020e0202040c02020808300301021e0202041c02020818020210102001c10400038a01c0020002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe010c152001be060004023e0301380101020e300301021e2003013c04020140020201bd0400020240030130010104010302202003013c01023e02040301040201bb0300018501fc03030401fc02010918050201fc02010908102001ba08003c0101020e300301021e02021010200301380802010401b9020006024003010801030210300301080103022002021010200301083802023e020803014001030204040301400102080201b7030003b101b602004201b30200,308))))) else (if page<45 then (if page<42 then (if page<40 then (0x40102021002011010040301101002021c0402020c010302020201cb04000808020202b307080120050110010308021e030110010308041c030110100202180810030120010308020e030120010308040c03010818020210100202100103080808030120010310020603012001031004020202020401c90400100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e02021801030808020218010308010302060201c70400100102080102042002012001020801020410020110100202100802021c01030c04080301200103100206030110100202100c02021801030808020218040401c50400,259) else (if page<41 then (0x1801021e020803010401011e010218080202060201d70300080102042002011e0101101002011801021c040803010601011c010218080202040402010201d50200308f04b70603012d33f30201d4040010021e03011004020202021c030110080202020602020404180301101010030120020e03012004020202020c0301200802020206020204040801d104000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b101ce02000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030120010310020201cd0400181b02d12e01cc0500200101201001cb0300,285) else (0x8080202060201e703005934c00201080102041002010e01010801020c040803010601010c010208080202040402010201e5020002be010402ba010402b4010402b0010402ac010402a808040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea01e0030002041c030102080202040418030102100202040c02020808100301021e0201df040004021e030104080202020618030104100202020e100301041c04030120020201dd040001e133ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020401d904005933f0020106022003011c010108010302101001d70400,298))) else (if page<43 then (0x1fb010101f7010101f302910200028701010283010101ff010101fd010101f9010101f3028f0200028901010281010101ff010101f9010101f7028d0200028d0101028501010281010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f504000801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04003381010101c932960201019d01026f31e602011001010801010401010201eb02002c2c2c34e901ea050008020e03010804020202020c0301080808030110020603011004020202020401e9040006021003010c01010801020e020803010401010e0201e70300,309) else (if page<44 then (0x1d1010101cb02b7020001e5010101e3010101dd010101db010101d7010101d302b1020035ae010101ed010101eb010101e5010101e1010101df010101db02a9020001ef010101ed010101e7010101e3010101e1010101db02a7020001f5010101f1010101ef010101eb010101e7010101e302a1020035b8010101f7010101f3010101f1010101ed010101e9010101e3029f020035ba010101f9010101f5010101f3010101ef010101e9010101e7029d020001fb010101f7010101f5010101f1010101eb010101e7029b020035be010101fd010101f9010101f7010101f1010101ef010101eb0299020001ff010101fb010101f9010101f3010101f1010101eb0297020035c60101028501010281010101fd02910200,278) else (0x1ab02d9020001c7010101c1010101bd010101bb010101b7010101b302d102003588010101c9010101c3010101bf010101bd010101b9010101b302cf0200358a010101cb010101c5010101c1010101bf010101b9010101b702cd020001cd010101c7010101c3010101c1010101bb010101b702cb0200358e010101cf010101c9010101c5010101c1010101bf010101bb02c9020001d1010101cb010101c7010101c3010101c1010101bb02c7020001d3010101cd010101c9010101c5010101c1010101bf02c502003596010101d5010101d3010101cf010101cb010101c7010101c302c1020001d7010101d5010101d1010101cd010101c9010101c302bf020035a0010101df010101dd010101d9010101d302b70200,278)))) else (if page<48 then (if page<46 then (0x1910101018b0101018702fb020034de0101019f0101019b01010197010101910101018f0101018b02f9020001a10101019d0101019901010193010101910101018b02f7020034e6010101a7010101a30101019d0101019b010101970101019302f1020001a9010101a50101019f0101019d010101990101019302ef020001ab010101a7010101a10101019f010101990101019702ed020001af010101ab010101a5010101a10101019f0101019b02e9020034f6010101b7010101b1010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a302df020001bb010101b5010101b3010101af010101a9010101a702dd020001bf010101b9010101b7010101b1010101af02d90200,278) else (if page<47 then (0x1930101018f0101018d010101890101018301017f039b02000195010101910101018f010101890101018701010183039902000197010101910101018b010101890101018303970200019d0101019901010195010101930101018f0101018b03910200019f0101019b0101019701010195010101910101018b038f020001a10101019d0101019901010197010101910101018f038d020001a5010101a10101019d010101990101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018302ff020034da0101019b01010197010101930101018f010101890101018702fd0200019d010101990101019502fb0200,277) else (0x5f01015b01015901015303c702006b01016501016101015d01015901015703c502006d01016b01016701016301015f01015b03c102006f01016d01016901016501016101015b03bf02007701017501017101016b01016901016303b702007d01017b01017501017301016f01016b03b1020001850101018301017d01017901017701017303a9020001870101018501017f01017b01017901017303a70200018d01010189010101870101018301017f01017b03a10200018f0101018b01010189010101850101018101017b039f020001910101018d0101018b010101870101018101017f039d0200,232))) else (if page<50 then (if page<49 then (0x3101012f03ed02004701014301013d01013901013701013303e902004f01014901014701014301013f01013b03e102005101014b01014901014501014101013b03df02005301014d01014b01014701014101013f03dd02005701015101014f01014901014701014303d902005f01015901015501015301014f01014b03d102006101015b01015701015501015101014b03cf02006301015d01015901015701015101014f03cd02006501015f01015b01015901015301014f03cb02006701016101015d01015901015701015303c902006901016303c70200,216) else (0x3504ca02000204af02000204ab02000204a702000204a3020002049f020002049b02000204970200020493020002048f020002048b0200020487020002048302002f01012701012301011f01011b048102003101012d01012901012501012101011b03ff02003301012f01012b01012701012101011f03fd02003501013101012d01012901012301011f03fb02003701013301012f01012901012701012303f902003901013501013101012b01012901012303f702003f01013b01013501013301012f01012b03f102004101013d01013701013501013101012b03ef02004301013f01013901013703ed0200,236)) else (if page<51 then (0x2b35c902002b35c702002b359d02002b359b02002d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd02001533eb0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702001530b702002b2ff102006d2fc90200152df7020030dc01012d30da02012d30d802014330aa06a3030030b201012d30b002012d30ae06a1030030b801012d30b602012d30b402012d30b20201712ffc08030130b001022f30ae02022f30ac02025b2ffe06069b04002d2fe602012d2fe402012d2fe206910300309301012d2fec02012d2fea02012d2fe80201308f01022f2fe402022f2fe206068b04002d29ac02015929a805ef030001872ed802012d2ed602012d2ed405eb03002ed7010101c92e9a0201432e980201432e9605e703004528e80605e304002d2d8605c303001804e70200,333) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d302002b36d102002b36cf02001536bd02002b36a502005901012b36a302002b36a102002b35f902002b35f702002b35f502002b35f302002b35cb0200,83))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547).symm
def seedValue (i : Nat) : Nat := bankIn (if i<3281 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<3281, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨702,0x1ba8d6302dc150099047821c0e406002b0120082020,68,0x99428f841f84d70c4c11584c40a6d139c1574107004a0c1a32586478c920cb40adc15b050e0cca22fc14d869608b40af84590c9b0dfa1c1454a87a018fc2ee45f20bea18f22ed06028c7c176e1ecc45802d705c0155c3e588b60ac21edc34a8a2e145e328c3948a420c3c07b802200130c401ca830f8cac196432e465e07ad⟩,
⟨3281,0x6ea3641ac619183681ae0b6054026410e06002b0120082020,101,0x3f007bc0d5040e8c7405a42c3046b03220f1813e451f06900e48189830c08d9077827d4540075a0d82145c53689f7139c1be82ae830c041c11640250c861968183464b0c9a190e323c649049f0cb40aa015b850e0cca0af445f829b0d2c2604655005a19361bf43828a950f4014c463c8bb418fa2ee063f0bb917822fdc63d0bb5186831c063d8bb6180a31f05db87b31160220c16b82e00aae1f2c45b05610f6e290834a8a2e145e328c0f70044002618806560cb207820ed865c8cbc⟩,
⟨702,0x6ea358c0a804c821c0e406002b0120082020,57,0xc75157e2bcc06080ce0068073801281bd10c017e42ae8593139c270053687c8072e01f815f0cd107822a546550cac050e005402d03b60f40155c3e588b60e5229080f700440026188063c8bb4180a31f05db87b3116032c865c87b70d2a28b8517861e0c3e1ca82b08cbc⟩,
⟨194,0x3751ac6054026410e0720300158090020,87,0x3080e78025037a20480cf82d20e4801f81e108d913ea24983ad051714da27dc4e7055d041c012846a860d192c32682750c8f1924127c32d02a8056e199415e88bf053613b815f0caa050e005402d03b619361bf43828a950f4014c463c8bb418fa2ee05e08bf718f42ed46028c7c176e1ecc458088305ae0b802ab87cb116c15843db8695145c28bc6518729148418780f7004400261880395061f195832c865c8cbc⟩,
⟨526,0x6deb641ac607083681ae0c5054026410e056024010004201c,78,0x271083e107e05ec4090a1705a4189803f08d91500249828b8a6d139c1574107004a11aa22cc3068c9609d4323c649049f0cb40aa015b82b6030c199415e88bf053613b84058287002a07b802200130c4028bc5210c9b0dfa1c1454a88b60f401f2c2988c7e17722e8c63c8bb417822fdc63d0bb517e431ec5db0c0518f82edc3d988b00f6e158444182d7195832c865c8cbc⟩,
⟨612,0xd360b0c1c20d7068032418a0a804c823c10e060024010404201c,49,0x943084c142021d02d2037420483d401bd038c0c10132069011b227d428b8a6d139c157454a8caa050e28bc52108b60f401f2c2988c7917682f045fb8c7a176a2eac5f00c3418f62ed86028c7c176e1ecc45807b711060b5c6560cb2⟩,
⟨702,0x19d016188784340e106b83441920c6062826412c06002b010404201c,27,0x21ec23b098108b4235445986210d2c26c047782bd060824504e801c60a2e06f44f28860195428bc45b053117ee220c16b8cac⟩,
⟨194,0x1ba8d6302a013208703901800ac048,44,0x124c29b403f09ce04c8157415f020e01840b806028c7c18f431e45db8bb517681ecc2ab87cb0f4022d82b08a95050e00540f70044002618803db8ca30e5229084580695145c28bc30f061f0e5432c865c8cbc⟩,
⟨526,0x19d00cc036014009904b0104042011,10,0x459826b1360220c15e82d7038c07106560287⟩,
⟨61,0x3751b20d360c8c3300da06c035013209603001240700300148070022005,34,0x22c803d190c183464d0c87191e324824f865a05500c7833282bd117e0a6c4d808b2116822cc135888305ae32b01438c9b19461bf43828a9511601a545170cb2⟩,
⟨612,0xd3608781c20cd057026412201c,15,0x1ff446588d4059a0b4840908d911060b5c54a8cac101622c06590bc1⟩,
⟨702,0x92c03e01d,3,0xa7845f829b⟩,
⟨736,0xd63092c11e087034019c0920440148078028011,17,0xb1f01a831d029d01d70062170401907ac057a0c106590cb9197815d80158013⟩,
⟨3281,0xa401a00ce04f0248110022008,4,0x1a814e80eb8576⟩,
⟨3282,0x8080d403a01880a402200a,3,0x43c0e681cc⟩,
⟨3283,0x2000f606082f816e0a004a821c080036,3,0x1134446888b⟩,
⟨1259,0xd36030008002f,8,0x7bc252065a049f09d613a81ef840e⟩,
⟨3284,0xd630c801f20f607383841b00d7063029812c06602b0144092011,10,0x63e06d60c48287453f8a170e4817040ec81d7⟩,
⟨3285,0x1ac6070836018209904b004401a005,20,0x18f42f045da82d204d6235446c888305ae164c019003402c432b014388b0196432e465e08b3⟩,
⟨976,0x3751b91da66c7f58c320070835c1820a804c821c0ac04902200bc028011,35,0x33503e8898901801b6422c875a031a0dfc1cb83c00784033c0688af2157e31d463a0019006233540e681e000b41edc45d802b00260f401ef840e078e0ed865c8cbc⟩,
⟨3284,0x3751b910bc04041c20c10340154092029,4,0x7841d6823e89b2⟩,
⟨3286,0x34d819908003041740b80570280122040,7,0x252427087fc152a202c63c8bb4⟩,
⟨3286,0x1a6c0cc84001820b80570280122040,9,0x4e61198265c66b08bf09dc2fc863d8bb6⟩,
⟨976,0x3751b20d630c8c1c20da06b82a013208702b012408002f,52,0x15e8034463b03ba07842de4392075a19a826c44d90cd604d21e640de83d000d6012830683c7192c32686478c920cb422cc33284eb09dc32a8656028700b407b80220620145e1edc64d8ca30dfa1c1454a88b0196422ec0158013076c32e465e0418⟩,
⟨104,0x6ea3723a4019006402900f8060828012208c04401a00aa04902080e0010005,10,0x2fc81b801ac01a02b6061a0eb415d80f0006b⟩,
⟨104,0x6ea3723b7ad63086840c1f80c805e02900e106d03601ae0c105c02dc15c0a004b024411008702a8124082029,35,0x6e027f835a0f901b045368a7b0e821d4c4c4875c00d011f41e38c9602c4324800c065a00d6012830a8cb700b4290864d86fd0e0a2a5465c8cbc0056004c1e081e0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1149,0x6d3064021a0fc056029014607c83a81c20d806b83041700b704381a00c005602a0124030008,25,0x870acc035406b072400d829fc3e886e80d8229b453d82630ea61d484c489b20eb800540098a420aec33043068a2f⟩,
⟨3284,0x3699b1fd630c8044c21a10308083e010007b039c1c20d706082e016e096048822010e079034011008203e01800bc04c024,23,0x1c9038e04120e2017040b4835a06a81ea40cf86d009fe022c35b87c80fa229cc3740cb9197800540098418⟩,
⟨3287,0x19008602f017007803980f2076034019c09204101c00c005e026,7,0x14ec20f03750908105027c8724⟩,
⟨3287,0x1b4cd8feb1864021810106402f017007303841820a0048822010e079034012408203801b80c005e026,14,0x20885c102d21ea40cf81b910b8219c66b84690db2106020601e0⟩,
⟨1115,0xdeb6e47699b1fd630c8044c21a10308083e017807383841ae0c105c02dc12c091044021c0f2068022010407003701800bc04c024,9,0x35408b633502060a7313101b4035b86e8⟩,
⟨104,0x1bd6dd46e476f5ac610c08184041780b805602900e106d035c182099048821c0c0056024810405e029,50,0x36045b0d6e1ba066b875a08fa0f1c64b0cc10c1a01a062d0c4c175631f463e0c7b18f22ee05db8bb6176809a43cc828700b428bc3db8c9b0dfa1c1454a88b0196432e465e08bb0056004c20c03c1077222cc4c0837e08b41a582870b18⟩,
⟨1115,0x6ea37221f807283841b00d706082e016e078,5,0xa7b0ea626244d9075a⟩,
⟨1149,0x6c781b40d4,5,0x6150cb418346490cc1⟩,
⟨3284,0x6ea3641a6c191892833011c08d04401b40d806a02e0132096043818009204101780a402200c,24,0x21a0af0094017d024a0b784418226017c00f43d9020e005e01104580695145c32c80158013081c0f041dc81e0⟩,
⟨3287,0x6b182200e106f835c0920410180044018008,11,0x3040eb81c60b820c1050b88ef196432e465e01e0⟩,
⟨3288,0x88010406002f00f8044018008,4,0x17c05f40e301e0⟩,
⟨3284,0x3751b20d630c8c23811a08803681ae0c104c821c0c004902080bc052011,32,0x3ae170406007ac033e0bf4472830419b0335c5e30c79176833504c0869619aa22cc28707b7116032c865c8cbc11761a545170a2f0056004c1dc81e0⟩,
⟨3284,0x1ba8d630818404140088035c13208703901800ac04902080bc052011,46,0x3480c340f1e17e463d832201862ed8185017d038c236401e82bd05ae164c0190034006201ac02501e80cca26c066a0cac00881edc3948a42116032c865c8cbc11761a545170a2f0c3e1ca8015801307820ee45688ad8⟩,
⟨3289,0xc803200ad05002441180880288134092010,5,0x8590e4806e02b205f9⟩,
⟨1050,0xda66c7f58c3200c805c01a00ad050024411808804381a009a04902380c005e010,12,0xd6e169029d041a0824170439207a910b206d80dc0cd9⟩,
⟨1050,0x1ba8dc8ed3358c32012585c029010c07083681ae099049021c0d005602a812406002f00f804001a008,58,0x36c8a400a7418842e08a2310ca10683ad056c0a9c035806a0cd905a4235044181060ff81fe815f031e063a2a54405802f08fa28bc2bb03df083022fc5dd0c7917682f0463d0bb5175631ec5db02690f3206f40f70044195432b014388bb0f6e22c06590cb9197801ac0098162⟩,
⟨104,0x1ba8d6302a013208703901800ac02f,81,0x8630b2606d801b87a7057a0c1020d0162006201ac0250bab03d031ec3328bb6136009a40340799037a33505910b7916842dac5868abf156631e063b8c7618ea31d06398af715ec2bd457a0af315e42bc406883b907820f406550cac050e01680f700440c401edc64d0c96116032c845d8695145c1ca80158013078e11f4517861f076c326c65187291484187837e8705152a32e465e00c2⟩,
⟨976,0xd6308083200e10500244110087017007402000d,22,0x4d802be10b00c1025507a7106206d80dc0863021e164c01b0037196e32c83828cb9197800bc0098162⟩,
⟨976,0x358c21e10106683200e106d034013209204380b802000d,36,0x5500a6816808d409560f7808780390b260c1013204050f4e20c40db01b8196e202c382802f1782058844182d707a01e640de81ee0088004c65508b0195832c865c8cbc⟩,
⟨858,0x3699b1fd630c8040c0e106c034415009103001580920440208090030008,29,0x2630c301b401ad0a730d6e1b6429d00d601a82c885a10c7718ec2bd457a00d1077c1704392086510ce17e42bb03c707820ed865c8cbc⟩,
⟨976,0x1ac610f06683200e106d0340150099049021c0d0038017004001a008,20,0x15e20344639843a07a006e002d03b611601e640de81ee0088004c6550cac196432e465e0162⟩,
⟨976,0x1b4cd8feb1864021e0cd06401c20da06c02a013209204381800ac04902080b802000d,24,0x1a22bc81df0c740e480d6843383d000740a1c02d002b078e0f041db01bd03dc01100098caa195832c865c8cbc⟩,
⟨858,0x6d3363fac619003841b00d105402440c00560248104030005,17,0xaf218e803441ad03be00d41c902c9886710c6016801583c707820ed865c8cbc⟩,
⟨1050,0x1a6c10406683200da06802a0140092044021c0d006002080b8020008,42,0x124898108b4059034b02d8117e0c3814e02d70ff4127c408894807bc321c202840806081ea03d3819f037006e41db843a01a003445790adf196e202c02d03c1076c06f40f70044002632a86560cb2⟩,
⟨3284,0x6b1840c1900680280122088043812408203101700a402000c,24,0x3001a8024059305ae205040884aa0f5004400dc01b9076e10e865b8cac19641c1465c8cbc005e01680158013⟩,
⟨3289,0x10308080e4056024810404801f00e8030010005,10,0xf4006b0250006016c02de00900bb00220ad8⟩,
⟨3290,0x1ac610f0818404148070826412208f046821c0e406802b01240820300170090018008,28,0xd5c14e81f680d4025c0fa02b1006a07bc164c408826405ae336420285c106081ea03d487a7196e32b06590705197232f00098576⟩,
⟨3291,0x1ac619008183c00e106c03401980b10560280122072030015809204101700a4018005,24,0x7dc04e81ef05640cf01014392069010b4217028409b00cca07a4025003100d4164c65b8cb2197232f00220b2c⟩,
⟨3290,0x6b1864020610105201c20da06b8340132092046821c0e4068030015809204101700a402000c,47,0x23303fd866505fa0bec0f488ef00d60c1000c0cd900900b5c4090cdb104006e466d080b00b400ac63d0bb517742f1863c8bb4186833505d58c7b176c09a414388bb0f6e1e640de81ee0088004c6550cac116032c865c8cbc⟩,
⟨858,0x1b4cd630c801c20da06b82a013209204381c80c0056024810405c010,64,0x5500a6c16809b00220250c42c03f419b6220c13202d719b20c103d38831036c06e066d0b2218ee31cc57a8af101a2335063a041a06b40f4061a0bab17822ee863d8c7a18f22ed85da8bb404d21e640de8caa19581c14143802f00b407b802207b7116032c845d802b00260f1c23e8a2f07820ed865c8cbc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨976,0xd63078039c14c0a404401c20de06c034014009d03401800920300088030010005,17,0x5c10b7215380c8819f0b0a0350060013603ac01a82c988d90cf01a3c2bb01e0⟩,
⟨976,0x358c1e00e7067829814808803841b00d7050027412c06803001240820300088030010005,19,0x2604472869613600bf415e8304038c067c06080c00bf20f4066b8cb2197232f00f002ec⟩,
⟨61,0x6ea3641ac6191881829011006d035c13a09904b018009204101700a4022005,38,0x15402bd117e0a6c4d8011019aa00cc1e80c3418282f1863d8c79176c2ed001e82ec005e22c065908bb0d2a28b801583c708fa28bc64d8ca30dfa1c1454a8cb919780f040e70b2c⟩,
⟨61,0x1ba8d6302a013208703901800ac041,54,0xf4006b025000600e2003205bc012016b803d16442afc56c0c7718ea31d06398af515e62bc857880d1039c0d681e08620195832c8022005a0f6e325834a8a2e0e5400ac00983c708fa28bc30f83b61936328c3948a420c3c1bf43828a95197232f00610068⟩,
⟨858,0x34d824b103012408802e0148050022005,11,0xaa008802bd006600c80188cb20e0a00bc14d88bf⟩,
⟨976,0x1ac60708360132096020004401a005,15,0x127c15402b709d40af416b8cd5006432b06590cb919780a6c45f84ee⟩,
⟨1050,0x6ea3723a6c10104a01b00d70540280132096034010005c02400e0044014008,34,0x5f2045618f225684c48bb408b21d681358408190c0e5c1e003c2092413a864380cf01a2127c66902a8056e220c15e82d7195832c838283b6050e0a6c45f84ee⟩,
⟨736,0xdd46e47699b1fd6303841ae0a804c821c09204402000b8028011,53,0xc7918ac2f1822d82fd0d82116417006c6190c020c1fb04ea190e0e5c1e003c20924127c06780d111d023bc669030405440af820d0c73002e0f405790aec18e80d6865b8705002a00bc02d07b7116032c845d802b00260f1c1db0cb919780a6c45f84ee⟩,
⟨976,0x69b033c0e106b828012c091043810005c01d,16,0x11c610202750c87093e0bf447407a711de0c1015102be19640a6c45f84ee⟩,
⟨61,0xdd46b1815009904381c80c0056,78,0x5010a121302265443283f7136826cc3ea01b909c4138442d07a811aa22cc20404ea190e127c15402b7057a0b5c1e80bf2175631705e30c7b18f22ed85da02690f3206f4170006b00941834647865a0cca22fc14d84ee007a01a045d80c211601a546550cac1964202c14381ee0088004c31007b71936328c517072a193411f4517861f0e52290830f06fd0e0a2a5465c8cbc⟩,
⟨104,0x1b4cd8feb181ae0af04c824410e05502000a4038010,51,0x2c7c63a00d4078e00ac018854e0ac201b4045807e0b2605882fc89200fa806d40dc84e210b41ea000a804a0026235463e0bb717562fc863d8bb604cc22cc275049f056e0aa015e88bf053613b814387b7108e1e6444182d7195832c865c8cbc⟩,
⟨194,0x1b4cd8fea681c008003081780b80550280124052005,9,0xc7516a42c802ef80220ad60f1c0158576⟩,
⟨104,0x3699ac606d035c13209104381840ac05502000a4038010,71,0x280822d0a5e08f019b031081ba116c1584061067e062a170450904c90cf01ea43d785f9134a135c16901b50370138840888580ff801a05f90bab184e2f046160bea18f631e863c878f176c2ed45da04e104cc235445984ea093e0aa042382b7056c220c15e82d7152a32b0659080b197232f014380130f6e11f45178799053622fc35584ee⟩,
⟨194,0x10d03601ae0c606082fc1500a704f826c12c056,8,0x12500df031088e311ca23241cb8bd2⟩,
⟨736,0xe0030417c0b80568280122040,3,0x13884a48858⟩,
⟨194,0xd36035c1920c1054027c1320910438158080010,32,0x366138842d07fc05c003085f90bab173c31ec63d0c79176c2ed45da026900fc1f2c45b0a9510160a1c00a80130f6e1e6445f87a711d013b842408b3⟩,
⟨976,0x69b01a80a803901a00b805802a8124018005,19,0x1ab803486180922082c58f8af218e631e063a0017003800c4382805a009400ac1db006b⟩,
⟨98,0x1ba8d6302a01320870390158080010,79,0x1b044a6006207840f583ad078f111422f0271826604d231e85f98bb7175431f05d601b5129221601ef0593006c00dc0b103d00ad60f1c2b080c2116632d02750c87093e212047407a706080b9415102be00d01834647865a0cca22fc14d84ee076c0a1c3db8c9b1946326823e8a2f0c3e1ca4521061e0dfa1c1454a803d0f3206f40f70044002618803950caa195832c865c8cbc⟩,
⟨104,0x125067833419006d035c1820a004d8258124091046022811008703081700b003c0100074028010,17,0x32816a217e4477868818e806d817e8ad80f4e0c7447381fb05301fec15e02ec⟩,
⟨194,0x19e0c8030414009f04d025812208c044021c082010,5,0x507036a0be83d3831d⟩,
⟨1015,0x1f80c803e41e80d806b83341820b8050024411c08c04401e0082010,9,0x981131229983a988630a1006d80da850e⟩,
⟨104,0x358c0f907a03681ae0c8060826412408c04381e00d006703081700aa04c0208074020008,54,0xb8011716642c946398b1e004414e818a85650b821ea40cf83f7060803080340c5a17562f185dd0c7d18f631e45dc0bb6176809a4424850e10161c14143802f0f6e1e640de81ee008832a86560cb21972185402500130ad6158465e02db05bc164c45a08bc⟩,
⟨104,0x6ea3723b4cd6303681ae0c8054026412408c04381900c205c02a810403a010,49,0xc7716442bd401100d10bf210e80db01b5175631ec5db026910901e9c18202be136001a053d88bc0eb4081435b86c1050e1edc3cc81bd03dc01106550cac19640f041e3847d145e01282b5802000d600ac2b0805a076c32e465e0013⟩,
⟨99,0x1b4cd8fea681a806503081700ac0550248104052005,10,0x58d8c7600c6082436c86180d8c01282b5806b⟩,
⟨1249,0x34d820805401a00ce0580248110070005,3,0x1a458f8af2⟩,
⟨2097,0x6b183200a004882301100870308144092010,5,0x7a90b8206d82b285f9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨99,0x6ea358c0c8054026410e07202e01580aa010,73,0x174062a170418207a90f4e067c0da843a07260e4406880d015ea2cc863b8c7316442c780110831175631ec5db02661168211c441875a05ae081403406b700c605881e8028700b41edc64d0799037a07b802206200e5432a86560cb20782018801583c7076c326c651872914841bf43828a95197211f4517861e0c3e01282b5803d00d6004c2b08cbc⟩,
⟨104,0x14905402300d004c024811008202900e0050020005,14,0x1db80d1020c2bd40188ab318ee31d05910b1f005e01681e0802b⟩,
⟨99,0x3751ac606402a013208703901580aa010,54,0x4c7026605a42ed85e08c7b18f42eac5d50831004401a040908471106164c16b859d05ca19e0031806b00940a1c3db803d0f3206f40f700440c401ca86550cac196401880158013078e15841db0c9b19461ca452106fd0e0a2a5465c8cbc08fa28bc30f061f⟩,
⟨104,0xcc83e41d40d806b833418c0c105c02dc140096048823811808804381e0082010,16,0x14da29ec3e403f7011000540098a4218f22ed05d58c7b176c316863e8bb8⟩,
⟨104,0x69b049419907c83741b40d806b833418c0b80500274136096049023011008703c0158082010,36,0x11e826e446604ff0cfc0a683d407a90f4e1eb403406880c4226244c08a6611b22a5440581bd03dc01100098caa195832c846a89b0177430b063c8bb417e431ec5db02bc⟩,
⟨100,0x1b91da60c804341f80ee03e41ba0da06c035c1980c606082e015009603c01980c20560248104052005,12,0xcd81aa0553862100c8290035b86d9078e11f45178678⟩,
⟨2453,0x6ea3723b4cd630c804941990a403741b40d706402e01500a004e826c12c092046022010e06102b0110082010,54,0x27a041e0e48217421d0b6b036c06d463a87a915e61704068053a0a980e4403200680eb415382b7865101a8035802d03c100560f1c1db047d145e26c063c8bb4184e31e85da8c5a18fa2ee04188bab18f62ed82b081bd03dc01100098caa195832c865c8cbc⟩,
⟨104,0x1ba8dc8e9b049419907283741b40d706682e014009d04d825812408c044021c0c205902b0124082010,21,0x3f70f5e29ec034075a0ade19440de81ee0088004c6550cac196426c05d58c7b176c316863e8bb8⟩,
⟨104,0xdd46e47699ac619009282900da06b832015009d04c82481180870308158082010,47,0x6d843107a90b8214e806b80680b261adc360806a00d8265441882d005a42eac5e08c7b18f42ed85da826611aa220c17602870f6e1e6401583c70ac20ed823e8a2f116621244d801bd03dc01100098caa195832c865c8cbc⟩,
⟨2453,0x6d3363f9a20a4032015009c03081700b00500248104052005,17,0xaf518ee034056d839102561adc01d006c01ae035802d03c100560f1c02402d7⟩,
⟨3284,0xce802a0138091047821c0d006102d8104052008,23,0x10b4068816815e42b7863a0c7315b02b5c029829d06320c103d3819f00b4004c1e089b00cca0b6c16b8cac⟩,
⟨1015,0x1ba8dc8ed3363fac612506642900d706683201700a8050027012c09104702301100870308170082010,35,0x13fc52007c8130229b45330a7b10c621681fb81b6036a1d682b78651132a20c462d0bab18fa31ec63c8bb8176c2ed054a8cac19640ed865c80131484158465e09b0⟩,
⟨101,0xdd46e47699b1fd630b0c2900d906b832015009c04c823010e06102d8158082010,40,0x18e82b605bb82da09062f182348c790d6e2ea403284f513021168418875a14cc265445e08bb0ca2004c3db879907820f1c2b083b6109226c033281bd19540b6c17402d7195832c865c8cbc⟩,
⟨101,0x6ea3723b4cd630c802900da06b8320150099049023010e06102d8158082010,33,0x6a0040164c1fb826900ca335017402d700d00a1c02d07b70f3200ac1e38561076c11f451788b3109226c033281bd03dc01100098caa195832c865c8cbc⟩,
⟨104,0x3699b1fd63035c15009c04c824410e06102d812408200c,43,0x9a445d8bb614cc31ec22d0bab07021f502c986b7087401a803600d101a000645790c7518e82b6456c012b05d0012066a02d719580a1c02d07b70f320f040158013078e0ed842489b00cca32c865c8cbc⟩,
⟨1015,0x1ce070835c19e0ca063024411c04e,3,0x16e450b8865⟩,
⟨78,0x3751b91da66c7f58c21a0fc03e41b00d706602e01500960488238110087030816c0ac049023810403000c,49,0x326009c11d04c0845a14cc0fdc53d86c10a9a1b1804385c10b0215ec2c2821f026c2d480188b2c163031d463a0c7315e62bc857880d0072e022000a805a078200ac1e383b6136019946590cb91978167c2b1806a0b26004c60a054e⟩,
⟨78,0x3751b91da66b1864014806d035c1900a804c824810e06102d8158082010,74,0x21680d102d02bc856f02bc18e831cc16a0b2c1656019009b053a0af60c6418405c106081ea43d3819f009c1d682a7056f0ca231686138bc101a8035863e8c7a18f201a82b1859f17702ed45da059304cc204846a888305d801a00b10065050e01683db8799078200ac1e38561076c11f451788b3109226c033281bd03dc01100098caa195832c865c8cbc⟩,
⟨100,0x33a011e048823c10e06102d80f8076020,6,0x153816806320c103d3819f⟩,
⟨101,0x6d3363f9d008f047022c0d7050027813208e044021c0c205e02d815808203e01d80a404e020,23,0x22063c87d117681b641330381110601f00298227054e0c106560287002a011000987b7116626c03328397⟩,
⟨1014,0x6d3363fa4010d035c1820a004f825811c08804380b8052027,12,0x7ec0e0417e86d913be1f440440bc6002a004c1cb831d⟩,
⟨104,0xda66c7f58c21c06b82c0150099048823810e06102d8124082010,17,0x681106058813301b517682ea414387b70f3222cc42489b00cca32c865c8cbc⟩,
⟨78,0x1ba8d63032015009904381c80ac010,69,0x31900ca0c101fb0c7900d00190088042d066e0ee41db843a01a2034057a8ad815bc2b1063b8c7418e62c8858f8b1e009c21244d806650cb4323c3068063078e00ac2b08cb7005e01683db8c9b1934325823e8a2f0c3e1bf43828a9519461ca4521061e007a1e640de81ee0088004c310072a195432b065903c100c40ed865c8cbc⟩,
⟨99,0xc803200c9050024411c08802080c4052010,5,0x8610e4806e41df043a⟩,
⟨101,0x19907903a81b00d0064831814e088,11,0x29b449309ce0aba15602bb0c791768301463e0bb7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨104,0x6d3363fac619009281ae0c9054026412208e0438184082010,42,0x63a8b6b15e610781a885d007941b643e404f4130217043920a6610be218443005f900ca018c1cb807e152a005402d001314840f041db0cb919781f2c5d58c7b176c09a442489b0050e22d83db8799⟩,
⟨1014,0x6b186400d1067032418c09103081780b6056020808001c006,20,0xa9802180ba817016642c606398b50065615ec2cf84f40b261c9042f086110c017e42bb05c1⟩,
⟨1279,0x34d824a10d06401ec0e006f83681a00ce06682e015c0a6050027812c0910440178082010,15,0x1ff040a09790370224827f8986130219f85330a95101626c05f20c2c⟩,
⟨104,0x6d3358c32006d035c1920a804c824410e06102d8158082010,64,0xf809100b2816815bc2b106398ad700a60a74176026409fe1884540051714da2738298855d0ab00fd818c830806081ea03d487a70f5a067c0340c0517562fdc63e0c7b18f431e45db8bb6176a2ed01348849116626c03328a95195832c865c8cbc050e0054022001314841edc23e8a2f0f3215d845b07cb⟩,
⟨612,0x3751b20d630c8c5860f207083681b00d4068032418c0ae054026412c09104381840aa041,44,0x18e82ddc103848205ca184427a82640c301d6828b86c113ee273837d055d180a2fdc63e8c7c18f414c45dc0bb7176a155c3d988b01964326c6518c9a08fa1bf43828a950f320f041db0cb9197815d80250013⟩,
⟨1014,0x3751b91da66c7c64019907903a81c00d806803341920c604401840bc0550278104070020,27,0x2d5063b832a16f4171824107240c2213d430c09f50eb41b0453689f70df427002ae8558180a31f463e0c7917702edc5da0576⟩,
⟨1279,0x19a2050826412201f,5,0x2be05ae26c04238849⟩,
⟨612,0x1ba8d906b186462c307903681b00d4068032418c0a804c825812208f04381840aa041,41,0x9ce0a2e15742ac006d0b260fd813200131936326864b047d0dfa1c1454a8ca307820ed82bb07a806100c542e087a917ee31e85da8c0518f82edc13484ff06081e9c6560cb2197232f01438799⟩,
⟨1014,0x17007802000e2067028013c060029,3,0x10782e803ca⟩,
⟨612,0xdd46c8358c32316183c81b40d806a032418c0a804c825812208f04381840aa041,42,0x1ab05a40790186053986b70db20fd85b60c7616a60cac036859d077c13d02c9872410bc218443005f904c80c5418405c106081ea43d38cb200b4004c1db0c9b192c11f437e8705152a32e465e0ca3⟩,
⟨1367,0x3c010007103401940aa0500268110060024,7,0x2dac63a841c06aa169030c06d2⟩,
⟨1367,0xda66c7f3440f006b8324150099048823810e07103401840aa0500278134082029,28,0x108e04ac03f0023072e03441a88af315b031d463a0b6b16d40fd835b8557050e005402d07b70f320f0402504f4077c16740368013⟩,
⟨1367,0x6d3363f9a2078035c1920a804c824411c08703881840aa0500278134082029,4,0xd6e0f201e50557⟩,
⟨1367,0x6d3363fac6190035c1a20c9054026412208e04381840aa041,13,0x5570b261704392085e10be21842fc8cac19640ed865c8cbc⟩,
⟨1971,0x1b4cd8f81c40d2029,3,0x1adc1e403ca⟩,
⟨2453,0xce80284132091,4,0x60813fc4240cac⟩,
⟨78,0xdd46b1815009904381c80ac010,42,0x32807e04d226542ab82640c1a323c32d00680f9622d802700620f3206f46550cac19640a1c00a81ee0088004c310072a0f6e326c64b047d145e187c37e8705152a32e465e0ca30e52290830f003d⟩,
⟨98,0xda66c7f58c3200e403601a20c906302a014e0880308104022005,30,0x36c83f609e824982e087240ab427904f309be0b2600d00608b6b157e31d457980ce039c07281e0805a03c000941db0cb9197815d81cb85f9⟩,
⟨104,0x3751b91da66c7f58c1990b803c81b00cd064831814e0880388184060029,22,0x1fb06970db21d6849309f70b8215684f209be0aec31f45dc05f900ca2a5465c8cbc180a31f05db8728⟩,
⟨104,0x3751b91da66c7f58c19907903601920c6054029c1100710308154022005,20,0x3001b401a059300d02dac63a8c7415e62bc806787b3039e016801283b6197232f01cb804a⟩,
⟨612,0x19d01258184042011,3,0xaf40e381c5⟩,
⟨98,0x6ea3723b4cd906b1864019907903681b00d406483181500a70440184022005,45,0x2bd054405f866900bf0182099055f8c7318ea005c00c806d006817042c989e813cc1c90034004a0c1a323c32d0665117e0a6c2770062180a17e463e0065176e32c854a8705005e016823e81e0004a0ed865c8cbc⟩,
⟨104,0x1a6c050826408001e,11,0x127c27502a2115623a015e830419640a6c45f84ee⟩,
⟨104,0xd360284132040,13,0x4ea1152127c16b82a8063c0af803408bf053613b86560cb2⟩,
⟨1014,0x3751b91d36092c33014006c026412c08803080e006001f,25,0x322061813d422c875a116422d06430267190e220c24f82d705500c7815f050e117e0a6c6560cb206a001a01348287⟩,
⟨103,0xce80b0c49412905082640e406102b0104022005,13,0x1e900ce010422d08a914cc26c0656004411602b6063a0af2⟩,
⟨98,0x1ba8d6303241500a704c821c0e4056,56,0x56c010418201e807ec199445f829b00ce2c3456c0c7518e831cc5798af215e203380e703c100d009a40310397195832c8143805a03dc0110310072a0f6e326c64d0c9608fa28bc30f86fd0e0a2a546518729148400f4012804e00260ed865c8cbc116c1e803e5861e⟩,
⟨65,0x36419d006d03501500a104c82380c20410148078022005,35,0x77403b018d019c030405f0af2157c2adc63a0c7315b02b5c020860d191e00c832d02b6057a199445f829b136022ac1820cac002a00bc02d01e0004a0d401e081ce⟩,
⟨1367,0xdd46e47699b1fd36092c34019806c02a014209904b0240110061018009003e008,22,0x35b83c907961d6806888b415e6099c63a8883161a0cc41fb050e050e0d404580cb2078201a01db031d⟩,
⟨65,0x1ba8d630324150099047021c0e4056,61,0x98811241b64445838104ce03384c0845a0a0622cc0338a661360155c0208be717982ed00e703c118f831e403408b00116022003f0cb2050e005402d01ee0088188039507b71936328c64d047d145e187c3948a420dfa1c1454a803d03c000940270013076c32e465e08b60f401f2c30f0062⟩,
⟨98,0x1b4cd8fe74058624a05402841320720308158082030014804401c005,21,0xc7400302af829700be0d6e00c8024039205ae034406708a900ce32b002d01e0004a0f040e509b0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨126,0xda66c7c64019909403601a80c906302a011003801800a4048008,20,0x14e6145c29889e60e481b642ad055d0f660e4837d00d1019c15d85fb8c7a176a301463e0bb7⟩,
⟨3284,0x3699b1fd630c803320f206c03501920c605402200c2041018004401c005,31,0x29b44fa89c00e4815742ac059303be17e401a00c3017c2afc63a8af300fc301463e0c79176e2ed054a805a03c000942bb03c1076c32e465e01ca⟩,
⟨1014,0x3751b91da66c7f4d824b0cc03601920c6054026412c088030810406002400f804401c008,23,0x15742fc86fa018603446020ac015e631ec63b0c75179c2c38586855707ec07802bb03c1076c07281348287⟩,
⟨98,0x3751ac606482a01320870390158082030,40,0x60820dc1fb08bf00c409a466a0cb2050e01680f700440c401ca83db8c9b1934325823e8a2f0c3e1bf43828a9519461ca4521003d004a013800983b6197232f045b07a00f9618780cf8041⟩,
⟨1014,0xda66c7f3a032012586641b00d40648318150088030815406002900f004401c005,22,0x244807e02522bcc56c0c7518e82afc55f00be05ca00c815b02bd060801680f00025053622fc132004a⟩,
⟨1367,0x6ea37222e611607203880ea06c035c1920c605c0220072029,17,0x9d00a2e26f829887500ab415744c489f708b21d681e003c2145e29082bb0c5a⟩,
⟨98,0x1ba8d63032415009904381c80ac030,79,0x29b44fa89c00e4815742ac059303be17e401a00c4017c2afc63a8af300fc155c4598c8609d4321c24f82a8063c0fd86028bf70c1a31f463e0c7a18f2323c5dc0bb7176a2ed032d026904c8199445f829b00d013b8031072a195832c8143805a0f6e326c64d0c9608fa28bc30f86fd0e0a2a546518729148400f40f00025009c004c1db0cb9197815d845b07a00f9618780cf8041⟩,
⟨126,0x4341c807903c41d40d8068032418c088,6,0x53689f5139c15742ac0576⟩,
⟨65,0xdd46b181920a804c821c0e4056,60,0x18e82af800c00bf006814c42c9855a13cc27b02fc807e009430143068c7c18f2323c5db8bb40cb409a413206650e4801a027701cf039c01880cf80410f961e8045b05760e5432c8143805a0f6e325823e8a2f0c3e1bf43828a9519461ca4521061e007a0780012804e00260ed865c8cbc⟩,
⟨98,0x6ea3723a6c0a483601ae0a804c82580d004902200c4022005,18,0x24041a06b401a027701cd039c00bc02d0025076c31cc58f0c74163e2bd463b8b22⟩,
⟨98,0x6ea3723a6c0a483601ae0a804c82580d00670248110022005,16,0x6b413b81bf83c10440033c068806215ea31dc63a0b22163e016801283b6⟩,
⟨126,0x1ba8d6303a01b00c605402641100870390158082030,73,0xa7b14da1d403e40c5a0110262463e8c7913022ee05da0a6604d23354459875a00cc26c02b7866501ac07a001d019f004403040618b22157e31dc63a8c7315ea2bcc57880d103940f046560cb2050e005402d01ee0088188039507b7193407800128013078e0ed864d8ca30e52290837e8705152a32e423e8a2f0c3c187c0ec0561008232f0027003d⟩,
⟨63,0x6ea3723b4cd906a681b40d806b83201500990438184080011,31,0xfc45984eb0c300d6835b8c7400c42c7c011006b0ad601283068c8f0cb4199403404ee195832c83db802500260f1c1db0cb908fa28bc0ec0561⟩,
⟨98,0x3751ac606c0318150099044021c0e4056,87,0xc9853b0a6d0d101f20310808800fc00545a9019f018622cc63c8bb4131226045330cd50eb415bc06b0c5a18fa2ee033c003e178231e85da8269050e1edc44182d70064019801d00c1157e31d457981e0039407b831009b00cca07a00110b2218ee2bd40ec004418e62bc406883c1039c00fc01e8c9a0e540f1c2b080411936328c3948a420dfa1c1454a847d145e187830f805a004a013800983b6195832c865c8cbc⟩,
⟨98,0x1ba8d630360150099044021c0e4056,42,0x2a7006201a800e80608b22157e31dc63a8af515e603440e701ca078200fc395005a193407800128013078e0ed864d8ca30e52290837e8705152a32e423e8a2f0c3c187c0ec0561008232f0027003d⟩,
⟨102,0xd4d032015007203401840b005601c00c0022005,26,0xe504ee0182199401d01e801ac00885910abf18ee31d46398af515e62bc40688cb2008801680f00025076c32e40ec0561⟩,
⟨126,0x6c835340da06a03200d006101880a4022005,18,0x63a0b1f06b40088035804a0c1a323c32d066509dc07340e70cb2197200940ec0561⟩,
⟨858,0x6ea3723a9a06c835c1900a804c81c80d006102b00c0022005,7,0xf083ad0066117819441db0cb9⟩,
⟨61,0x6ea358c0a804c821c0e4056,91,0x2618449076c130013dc27b03260656236833c003e0d1031685e0862117c831f463d0c7917702ed45da098904d626044418a6605ae164c66a80320068019c4d800c10cca2d4855f81e8116831d4639875a15ee2bcc578856f0ad6034403307a50f4207281e08062007e0d6803f01d8078e1584020802503c0013801e8c9a08fa326c65187290f6e2908517861e03dc016802200130c401ca86560cb20dfa1c1454a861f076c32e465e0287⟩,
⟨62,0x69b0124086,11,0xc08e00a7008807b86408796195432b0659080b⟩,
⟨63,0x41c0a803901a809203801800a4048008,5,0x6b107860f100688af4⟩,
⟨65,0x11804c018409204101c0064028008,3,0x32813f0276⟩,
⟨78,0x19d010802600c005802b010407002700a0048010006,14,0x4c0869604920af403e825604e209cc06400ca04de32b05638acd⟩,
⟨98,0x6c781b4056,4,0x145e18a823e8cc1⟩,
⟨102,0x6ea363e31b03901a4092029,11,0x1ad05420a7a0e52328c64d83c707860f1064e0cce⟩,
⟨103,0xd9003cc1b4056,8,0xcb4185464785fd0c54290851b8cc2⟩,
⟨78,0x19d010802a013006803301600ac049022010405202400a0048010006,19,0x21c29c054e01aa03585910b1818ee31cc57a8af101a001382bb0041159a09e01378cac⟩,
⟨126,0x358c0e106e835401a005,9,0x370b260b5c50488db195832c865c8cbc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨806,0xd630b0c3c010007083701b00c1030007401a005,12,0xd20218c4290593037a00dc0190caa195832c865c8cbc⟩,
⟨806,0x358c2c30f0067023010007083601aa0c103000dc01a005,12,0x5a4222446a805405ae0c9803f0162195832c865c8cbc⟩,
⟨806,0x1ba8dc8eb186202c312508401ce0d505402600d006602b0124088005,42,0x630337049203440680af218e800c41930c34178231ec63d09b218b0315c3ad074e04fe194402709821302116834b069500822b3400a804400b4011c13c002804de32b065903b6197232f04d804ee⟩,
⟨858,0xdd46e4758c31012508381e20e706a8260122066032818006e029013808001a005,35,0x31ec61a0c580d201d38518875a0da001dc63a0acb018c09244c109811362219c429007e0d2c1a543828015005e01680238278005009bc6560cb2197232f04d804ee⟩,
⟨806,0xdd46b181ac0a803901980ac049,69,0x870a9c159406a80d604fc0d680418724037a0e5c1dc8337077c0738068001a007e2c8458d8af415dc31d8193006c0d6e1b64655001503dc011064d0c9b192c328c394806700b4011c13c002804de00f46560013007c18802bb0066076c018837e8705152a324c2fe8615198426c027706650cb4323c315072a0c3e32c865c8cbc⟩,
⟨858,0xdd46e4758c32012503941aa0a804c01c80d00670308150092005,57,0xc7a0c0a315c4448751025629d4518898f0bdc26c4504875a14cc164c242045a01ae1c90035003a0a620e501c08391085e0ef803480d016f400fc5908af415b031dc63b0c74159c2b34565804104fc1c1402d004704f000a01378cac19640ed865c8cbc0aec26c02770a36⟩,
⟨967,0x3751b91cbb0c8058611807a03941c20dc066830417009803001240820310148064028008,19,0x31603a88c7b14ea30d03ad069004fe19444d8886310a4032839201bd066e0ef80e70278⟩,
⟨1014,0x6ea372210007883b01ca0dc06a831017006402c8150092019,11,0x222835d860518f4315c3a88a750eb409fc3288a36⟩,
⟨1014,0x1ba8dc8e74058611807883941c20d506683101820b704c01900a804902080e0028008,26,0x63d0bc117e20b4847a085c1024222446a88e5037a0b5c18201c104e209cc1a800ca07ec26c45078caa04de32b04c10a09⟩,
⟨1050,0x1ba8dc8e6885862670bc04601e80e106a83341880c104c01a00b005402080e0028008,22,0x63d8606178428c4169075a1024222446a8484037a0b5c12a8340038209c41a800c8019432a81378a09⟩,
⟨1149,0x358c20207c83941c20d806a83341880c105b82500f0071034019c0c0054023010406e026,25,0xa030d20170428105d010fe0dc423b0748122a1d4c3a88c3318b431f863d0c7d0c12181430406e8146c260850489b2⟩,
⟨1050,0x6ea3723ac61900b0c40417808e04601ca0e106a82600d0067030016c09204501c0098010005,32,0x2500b7813882d7111211f43ad051904fe194420d072407ec164c035003a0a62011c1378cac0c2a26c027706c6146c11684c086960cca32c865c8cbc⟩,
⟨1149,0x8402800f405b82600f007203881900a804101c00dc06002400e8064028008,10,0x30084fa04000c7c126024e018c0b781388acd⟩,
⟨967,0x3751b91ce80c805862100a003941c20dc06a83341820b704c02300e406403001640a804902080dc052005,25,0xc7b17841818169088911aa015016b847d0e480f1c1fb09c9195401680238278005028d84c10acd0ca209fc1378cac⟩,
⟨967,0xdd46e4758c32016188402800e507083541820b704c01c80c806002c815009204101b80a401a005,30,0x4e707510c0c315c63d8c7a17842f04169088911aa015016b80370b260f1c4d9075a04fe19441378cac196432e465e0a3613042b340b1007e⟩,
⟨806,0x6ea358c0d605401c80ac049,94,0x63c8bc617800bf416908ed111223543d388e50b8206f416b83040a7009580e0827104e60d4006a80d6019003281e3807e02c400c420d0b2216f22b345868ad818ee31d863a8c7418e62bd457a0af315e42bc403083811302116834b069506b41b04363032609dc26c02fe86650c2a19686498c8f0c54330865501ee0088326864d8c9619461ca4033804704f000a0137803d195832c8009803e0c401ca82bb0066076c018830f86fd0e0a2a5465c8cbc⟩,
⟨858,0x1ba8dc8e74058626707283841ae0c104c021c0d006702c0124082029,37,0xc5b18fc116c5e58a3b05fa1d683d388ef11ca12100de830404aa0d000e0827306a003200650b79159a31d857a00610f7626081c0898108b432a80238278005009bc6560013⟩,
⟨858,0x3751b91da66c7f58c32016189281ca0e106b830415009804381c80b0049,66,0x63d0c0f18ae16383a8881211b229d451d898f02561d682f709b1140e283c2c9848401ae1c900de806a007414c41ca039108f810bc1df01ce00d203405bd003f16422bd056c0c7718ec31d05670acd1596010434b035a0d6e1b48655005a008e09e0014026f195832c8009857600cc0ed837e8705152a32e465e04ee⟩,
⟨78,0x3751ac612503841820a803901600ac049,46,0x43853801aa03585908b1b18ec1f4402706d900d81b18360835a09dc00540f700441934326c64b0ca30e52019c02d0047005009bc01e8cac1964004c01f06200e5415d803303b600c4187c37e8705152a32e465e0326⟩,
⟨858,0x41c0c603401980b00560248110010006,7,0x21c29c00d501ac2c8458d8576⟩,
⟨967,0x6d3363f9d0125835c13008703401940b005602a8124070008,21,0x2bd04760a8006400ca04122b3463b035a0fa21b6430c06c6002a011c1378cac145e0a6c0358013⟩,
⟨1014,0x19d0125846013005801c005001a008,8,0x57a08ec0a680c8019409bc656029b⟩,
⟨49,0xda66c834d824b06d035c15009803401600ac049,28,0xd22c8457a0c76159a0fd80188c7409c21adc1e3806b0c1a323c32d066500c4011c13c002804de32b06590013007c18801db0a2f⟩,
⟨78,0xdd46b181820a803901600ac049,56,0x6b41f4429806b70db201e01c083b9076e034001f8af415d631d863a0c73159a2b2c565045a0082299834a804e09dc00c400a802f1936328c394806700b4011c13c002804de00f46560cb2002600f83100066076c018837e8705152a32e465e0a2e145e0c9830f872a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨63,0xda66c7f3a032016188381f20e106c035c1820b7054026010e07803901a80d0056024810406e029,49,0x19f02ce06ec47786881756188463d8c7915bc058862c0c5618e600683a90aca00d829fc3e8886710a4031835b86d90e4806f41248381066e10b41df01ce0874034001f8af4195401680238278005009bc6560013131e26c83dd8989⟩,
⟨858,0x25011806082dc150098034010406e0290120064028008,6,0x630337049203440680278⟩,
⟨967,0x33a02c307b03841b00d7063030416e08702b0104042019,15,0x31f85e5862605fa1e9c47788e5037a0c100e0827306a032a865607bb⟩,
⟨967,0x33a02c308c03e41ce0e106c035c1820b704c021c0f005602080e006e008,24,0x130022483a98be818ac31f463c86250c4223bc472830401960f1c3e407d1008e09bc6560013131e26c83dd8989⟩,
⟨1050,0x67404340f607083601ae0c105b821c0ac01e,9,0x7af0c420bf447788e511c20c103dd8bc6⟩,
⟨63,0x6ea358c0c105401c80ac049,61,0xcb04e6106863c8c5608b61b0436306d9078e2b3463b003f1312260422d069609dc199432d098f191e1d6834a860d04fe09f813e0651009c07b80220c9a19363258651872900ce011c13c002804de00f46560cb2002600f83100066076c018837e8705152a32e465e0a2e145e0c9830f872a⟩,
⟨49,0x3751ac605401c80ac049,30,0x3068c8f04f819680188665136000fc517832600cc018864d8ca30e52019c30f86fd0e0a2a541db026f007a00f8310072a195832c865c8cbc⟩,
⟨63,0x1a6c060008403c019,11,0x127c27502a204e223a015e830419640a6c45f89b0⟩,
⟨63,0xd360300042019,11,0x127c27502a8063c09cc01f8cac19640a6c45f89b0⟩,
⟨78,0x42007201d00d8066012,2,0xf2044c⟩,
⟨102,0x3699b1f0fc04001f20f606c0324170078,7,0x1b1836c86c113ec29ec3a90753⟩,
⟨806,0xc002040f8078037818009e02f,4,0xd12104c209078f⟩,
⟨806,0x3699b1fd6304a41f20e106c035c1920c606002e813c09603c01d00e406002b00f807403801b00a404802000a004801c00a,43,0x5a81cb832608ac17042650a3e142e18845f50be418f23158033078f06440ee420c010f07d012dc0ff004e17262c3463b0c7518e831cc57a0af315e42bc438284ea1306262422c8c86190e127c65c8cbc⟩,
⟨967,0x1b4cd8feb181f20e106c035c1920c606002a00f007403901a00c0056012007c03201700a0048014008,28,0x128410201ef03b9076e03441930cb409d4321c24f82410550061018f023c063a32b06590278076c0a6c45f89b0007e32e465e0256⟩,
⟨1050,0xd1f0104062029,6,0x4a1040807bc0ee41db8cb4⟩,
⟨967,0x1b4cd8feb181f20e106c035c1920c606002a00f007403901a00c0056012006402e0140090028010006,33,0x320049401f458681fe158831d463a0c7315e62bc857880d108340b782750c87093e0a8847402bd06080f1c12b0cb204f00ed814d88bf136000fc65c8cbc⟩,
⟨967,0xda66c7f58c0f907083601ae0c9063030015009803c01d00e40680300158088005,33,0x1fe05560ab0089038502aa03440680af4003031d863a0acd159603181e38705002a00bc022005a008e09e001403b6053626c001f826f195832c865c8cbc⟩,
⟨1115,0x674049603b,5,0x2bd05440aa014d88bf⟩,
⟨1148,0x1a6c1758300062029,3,0x10682750c87⟩,
⟨1156,0x67404960bb,4,0x6080c784740cac⟩,
⟨1249,0x46415007403901a808803c01d00e006002900e8050010005,20,0x6fc043c06701e5089800d857a01fe003031dc63b0c7418e62b385668acb159400bc022005a⟩,
⟨1367,0x7e02000f907b03a01b0078,3,0x264c3aa8752⟩,
⟨1566,0x4001f20f607403781b00d706302580f0056,4,0xaae315863c8621⟩,
⟨1716,0x3699b1fce80b982000f907083601ae0c606002a013008703c01d00e406a034815808804101800a404001e,32,0x640092858681fe18ea31d05798af200a20e4822c86d91312290030f00c609c20b783dc88ef057a0c1002d004704f000a01378cac0026116c4d806fa⟩,
⟨1874,0x3699b1fcd10b981f20f706b82600d2030014808003e005,14,0x63b0af4159a0144065839208b21b644c48a40008e09e0014026f⟩,
⟨1823,0x6d3363e32010d07c02000fe07903a81cc0d006703140e0069,11,0x1c484ac87230e3e273c36f0a6d0db21be83920c44⟩,
⟨806,0x1b4cd8feb182520f907083601ae0c9063030015c09e04b01e00e807203701800ac03e01c00a404802000a004801c00a,15,0x5a41bf0c73064c2bc423e0408190e127c242045b136032c865c8cbc⟩,
⟨806,0x6ea358c0c005401c80b2056,105,0x98308ac11641bf00ce064c1328185040812c81c6436b06e80e3e05f80de85c10f361e8451f0a17114e15782ae868d180a313061a0bea17c831f063d8c7918b2316062b05570ea40b5c15f031d0d68299c4f587240f661be81e3875a0d2a0a04295861205001944655002f03dc011064d0c9b192c328c39480670dfa1c1454a806200b4011c13c0028002622fc64707cb0ac200c43068a2f0c54323c32d06650c3e00fc137803d007c18803950cac09d411f01db0c86190e127c242045b136032c865c8cbc⟩,
⟨967,0x6b1849614e0a503e41ec0f1074039c1c20d806a031814c09d03c01980ba048023011003e00a,41,0x1170afa05c80c505170d101704204055e0d1a28744b20719180a30d05fb86d318f831ec63d0c7918b2316062b8c560aae299c4f586ab0e0a158445f8665190e127c242045b196432e465e0a73⟩,
⟨1716,0x140088043018006102e813008203801800bc04e02000f8034014008,12,0xbda03100f00322020c063418503df02c4053c14d89b0⟩,
⟨806,0x3751ac606002a00e4056,94,0x190030c07d0020c08906b40b3a1a541e382bd05ae053c52009f0040e00603ad06c90a5c0f2404306b70db21c901c903970f661be806700d115e82c3455f8ab316642c9458c0aeb18ec31d463a0c73159a2b305658aca01940c9823e04ea093e121022d803f0c1a1f2c517862a191c323c32d0665053626c000a802f1934326c64b0ca30e52019c37e8705152a018830f805a008e09e0014026f007a32b06590013007c188039503b6197215840188cbc⟩,
⟨434,0x3751b91da66c7f58c320161892c41c0d7064830415008703081740aa038017009c01a008,39,0x2900369875a18f20f244b20ba90d6e1b6439201b210b40e483d986fa0f36102006881bd190e0554019849f0224121022d8caa195832c8382802f00b4004c1db0cb919780e5c57a07cb⟩,
⟨119,0x9282320e003a01a80520270120050014006,10,0x3b83811302116853304ee18e82b2c63b0acd⟩,
⟨434,0x6ea3723b4cd8feb186402c3125883840c0d7064830415008703081740aa038017009c028008,8,0x3006c8296005a00260ed865c8cbc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨434,0x3751b91da66c7f58c320161892c42820e103035c1920c1054021c0e807203081600aa038017009c028008,24,0x3ca11300ff03e001a20e041c906b700de081c0d901120e0a00bc022005a00260ed857a045b196432e465e061c⟩,
⟨434,0x6ea358c24b10a083840c0a803a01c80c205802b015404e01c,55,0x79422601fe05861858103852e0d6e03441bf037f070a0f7c0d9062a191e196830e061503dc011064d0c9b192c328c39480670dfa1c1454a80620c3e01680238278005009bc01e8013007c188039503b60ac200c457a050e08b6235416b8cac196432e465e0326⟩,
⟨434,0x6ea358c0e005401d00e406102c015804e01f,34,0xf4066503640af803b8c7718ec31d06398ace159a2b2c56500ca0e0a0054017804400b4011c13c002800260ed813a026f007a00f8310072a195832c865c8cbc⟩,
⟨967,0x6bc80ac054,3,0x28bc306862a⟩,
⟨434,0x3751ac607002a00e8072030815804e01f,30,0x65845a00ee2998332865a191e0f1c14001b20e0a187c00a802f00b4011c13c002800260ed813a026f007a00f8310072a195832c865c8cbc⟩,
⟨1148,0x67401c00a804c01d00d406102d80a404c02400f8050014008,27,0x4481db818e019c059c57a020415bc31d863a0c73159a2b2c565030c0478032c22d0a6609dc0c643328278063a09d01378cac⟩,
⟨1716,0x92841c20607001d00d4031014809002800a,7,0x810089045a07720edc53304ee⟩,
⟨1823,0x68f841c20607403401920c6050024410e06a02400e806202e0120050020008,15,0x301c63f0559175c14c40dc80180f5005542040112005e004c21d079b⟩,
⟨434,0x1ba8d63038015007403901840ac01f,83,0x16740830207003014c42ac8c0418f62eac0dc081107bc0f7c38f8cb410c2212c3cd8c87037a0b5c24f8cd2057c121022d86b40e481be81df843a01a0033857a0ab318ec31d06398acd15962b2806502800f9628bc1e3862a191e196823e01b204e832a801781ee00883258651872900ce1bf43828a9500c4187c02d004704f000a0137803d195832c8009803e0c401ca81db0cb90ac200c465e0326⟩,
⟨1148,0x1b4cd9067406400da064830413008703a01840ac04801880bc05201e,45,0x5550ab201bc298820718e82b2c0650c0405ca0a003e58a2f18f60f1c3150bab191e06e4139065a109a21843cd87a7057a199439201bd09dc0ee80e683b9087432a80f700440c40011c13c002804de32b00098304⟩,
⟨1365,0xd9069b04960da06803181820ae054028013009604702200c205601800b0040010,35,0x3381cb8af4011031d863c8acd175203280dc828010b00f1c1ef0c8f12ac19682420665002a01680238278005009bc1db01bd03dc0110009803e0c4032a86560cb2⟩,
⟨1823,0x3220f907903a81b00d00648318110048,7,0x15744fb8c0418fa31ec5d68bab⟩,
⟨1365,0x6ea3723b4cd9069b01c00da06b83401920c1054028013009604701840ac04801800bc040010,52,0x180c31f42ac0c5a0a62019800c050802c406e40db071f13121d68143065101942b3463b0c7415e82bc8028898206fc260422d0a6609dc155454a806200ce01680238278005009bc1db03df08301f2c3cd81bd03dc01100098caa195832c801f0620⟩,
⟨1365,0x6ea358c0e006b82a014009604701c80c205601800bc040010,57,0x66503d013b814004f4019410785668b6b18ec31d46398af415e62bc406884120f661704392085f10c217e42aa8c9a19363258651872900ce1bf43828a9500c4187c02d004704f000a0137803d076c15840188326037a07b80220013007c18803950caa195832c865c8cbc⟩,
⟨1874,0x19d0030808403c019,4,0x57a13b81390276⟩,
⟨1365,0x1ba8d6303801ae0a804f81c80c205601800bc040010,17,0x555109a1e9c0de8caa195832c80f7004400260c983dc803e197232f0310072a⟩,
⟨1877,0x36419d01258368150098030815806002f0148078022005,25,0x18d019c02f857a0abf18ec31d45668acc01940a001e38c8f0064196815e866500b4011c13c00280ea409bc65601e0⟩,
⟨3282,0xd630c801f20f606c035c1920c6060827c12c07803081580a2011,8,0xc3c23ac4fc09b50b821c900ee81df⟩,
⟨1365,0x3751ac6070035c15007403901840ac02f,74,0x17e80541790067c63d862311d617040c080c319a40b784c481fe0eb409301430651018c03285668abf18ec31d463a0af415e62bc802888e506fc260422d0a6609dc1d542aa87b90f9607b80220c9a00b4011c13c002800260c103a9026f195811f00d903260ac200c401e83b6192c018864d8ca30e52019c37e8705152a00f8310061f196432e465e072a⟩,
⟨1877,0xd6303d01b00d506482f014005400e004401a005,15,0x31ec5e1060605a4235c4df85930068058844482d7195832c865c8cbc⟩,
⟨3282,0x6b1864020608803e41b00d506483041780b805001e00c2054018009004001c00a0044010005,23,0x31f462d06080ea2235c4fc09b50b261c900ed81df0a62030400c075503c028e044482d7195832c865c8cbc⟩,
⟨3284,0x3d01b00d506683101780a004e82440a801c,7,0x2f1463f02d20c12204846b8889⟩,
⟨3289,0x6b186400f907903601820a0048823810e0610288134090010,14,0xdc871f10b81f2839205c10b34165454a8cb90f36158465e05f9⟩,
⟨3284,0x3d01b00d506683241780a004e82440a801c,2,0x66a09bf⟩,
⟨1148,0x1ba8d63038015007403901840ac02f,103,0x16f060b871918f805a442f87ca179201d02e082fd0b961a201958cd90b3e164c66a07a7037a334802a02d709700b7825f0a3803fc1d6812602860ca203180650acd16a42afc55b8c7618ea31d06398af415e62bc8578805111ca1ee04c1040c06fc260422d0a6609dc17f433286150cb4323c315055508f810606610caa002a00bc0f700441934326c64b0ca30e52019c37e8705152a018830f805a008e09e00140013076c1584018832606081d480d9026f007a00f8310072a195832c865c8cbc⟩,
⟨1365,0xc1035010407a02e0148098032005,9,0xaf318ea0144088842b07d012800178278⟩,
⟨3282,0x8300be05b01f00f0076032,4,0x518197c15984ab⟩,
⟨3289,0x6400f9064830417c0bc050024411c08802080c4052010,10,0x5f988f418f826d45d6072400c60ef821d098f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3290,0x1820b704c01d00d404101b80c005c0290130080032005,14,0x63024c159a07f863b0c7415e82bc8028855500b4011c13c0028⟩,
⟨3291,0x4940e004c01d00d4029013809004001900a0028010006,7,0x318124807704f011684c08a66⟩,
⟨3292,0x6ea3723b20ce80c801c00da064830413e09804702200e806a03081640ac02e0148080020005,40,0x18b01d4463d89f80a1826885d5872419b2018c1df0cda19b623944c0845a14cc13b8332865a131e323c3ad03c7050c0a003288015005e0168023802804de21340de81ee008818806550cac⟩,
⟨1716,0x8c838018209803a01a808202e0148080032005,16,0x19b4260422d06b419b629982870015005e0168023802818e82b2c63b0acd⟩,
⟨3293,0x33a0119070030413007403901a80c205601700a403c005,26,0x94803605b80b9408781e8056c0af422d8665117e0a6c27706b415b031d06398acb159400bc022004706081d481378cac⟩,
⟨434,0xdd46b181c00a803a01c80c2056,55,0x33703cd87a7037a073866d098108b4336c53304ee0cca196864783c70500032866e847c0ea40c100d90caa002a00bc0f7004419343258651872900ce1bf43828a9500c4187c02d004704f000a0137803d195832c8009803e0c401ca81db0cb90ac200c465e0326⟩,
⟨1148,0xd900c441b4056,4,0x145e18a85170c93⟩,
⟨2606,0x46415006a033811007402e01680a4032005,12,0x72403440288af402aa31d800f0acd00b4011c13c0028⟩,
⟨3292,0xce80184042019,2,0x3a90274⟩,
⟨3293,0xd630b0c49611c07c83c81b00c6060821c0c204801e008003c00d,28,0xe3e06e442c084d0f4e1e6c42f03de037a164c01b003205da0af41820a95195432b000985611968321c24f848408b632c865c8cbc⟩,
⟨3294,0x19761900b0c2500f907903a81b00c9063030415009d046021c0ce04801c00bc052008,14,0x38f81b810c2212c3cd8724037a0ee80e6843a019c0dfc02d0013⟩,
⟨1362,0x3751b91da66c7f5e5ac61900c405860f206082a013008703a81840ac048,48,0x21e28b866f02d7057c33740b10af400302b6063b0c7418e62b345658aca0194116c2a909f00d821adc3ad06180c3414b414007cb078e18a854a8caa0e0a00bc02d004704f000a000983b60ac212ec66e026f195832c865c8cbc⟩,
⟨3293,0x33a02060db06783380f606082dc12c08c04381f40b603c01d80dc06401c,20,0x1124222c3d682d005f423484728304054e0af014584a308be12ac27706651304235416b8cac⟩,
⟨3293,0x19d01900b0c40c0f907903a81ca0d7064830416e0a8046021c0ea072035019c0c205b02400e006e02c0148080038008,38,0x5870c76063e2bd020603b919bc044066e8bc117c82f1863d0c7918ae315827b07500bfe27d04c489f00eb832a80178013089612ec3a0861509dc19944c106c60f961eec16b8cac⟩,
⟨3294,0x5402600f206703080a404c0240100064028008,8,0x18ec2bd056680d001940f2c1430278⟩,
⟨3295,0x358c2c30e403a01b00c60438184090041012007401a008,15,0x15743cd885e037a164c0190020195432b06590cb90ac232f001d0013⟩,
⟨3293,0x3699b1fd630c805860f9079035c1820b7054026010e075039019c0c205b02400dc05800d,53,0x9b511e81c90472843a0f660c10067035a00a8032c5790acb18e8235466e82d719be30145f90c7c18f6316462c0750131227c03e58a950e0a09e03a084ee0cca26080b10cde07023370014004704de32b0659005a00260ed865c89f40d821b182b08cbc⟩,
⟨3296,0x1b4cd8fe7406402c310403a01b00c9062030416e0a804c021c09004101b80a404c020,28,0x18f630105d5855b037221343d3879b10c206f439201ce08741ecc18200ce06b4032c5790acb195401680238278005009bc6560013⟩,
⟨3284,0x1ac61900b0c39217c0a604702180f907a03a01aa0c906082dc10e07d03c01840b603c01b80b004000d,41,0x5820a2412c02cd05a619a804180de875505ae1c9016d09b50a18141023887510ea031645e30c7c18f230146010caa195800bc30a898202c400e800989ee0efa13d82770665196432e465e065c⟩,
⟨3297,0x1b4cd8f82dc15009804001c408203c01b80a404c0240100064028008,13,0x24e018c0c7c5668b0d18ec31d457a0af301a00ef83d98278⟩,
⟨730,0x33a02c3133870033c12908e04001820a004c021c10006102d80f0070008,28,0x11e8235421d02d711ca0c7c16d030404a0095806580c6159a2c3463b0c7515e82bcc023801319b809bc65604ee0cca11684c10981⟩,
⟨957,0x19761900b0c3900e506c03241880870240104062029,4,0xf3606f41de81ce⟩,
⟨3284,0x1ba8d630380150072033815805800d,78,0x12700c6063e2b345868c7618ea2bd05798051077a335027b05ff17082cb056c0ab318e833804f709c30bfa33744fa075a19bc1b041c086c6198432a802d004704f000a01db056109761d0466e026f19581854277045a13022998332865a191e15480d90695064c00c401e847c192c326c6518c9a0e521bf43828a9500ce01880f70044002600f8310072a0c3e32c865c8cbc⟩,
⟨3293,0x64021e0e003a81820be05e02e81700a004502040c2041,7,0x1ff44a209580e4823d027a078f⟩,
⟨730,0xda66c7f58c320161899c2520f907a039c1820a804c021c0f006102d812007800d,61,0x9b50e480b686708cdd00a825e44bf0cdf112430145f90be4178c31f063d8c7a18f2316462c0c5718ac23943a783040492095832880cb018c03285668ad818ec31d057a0af2152a202c02d004704f000a000983b619b809bc65604ee0cca32c865c845a13041f383e409f60ac232f04c58981⟩,
⟨3284,0xdd46b181c00a8039015805800d,81,0xbae18fc06dc62d80640ea8043c56f08610f3626d463981bd0e482b280e703be08740e3c1bf035a01a2034016d098b13ec1d6836806c90d6e1b6466a0162195400bc02d004704f000a01db056109761d0466e026f195813b822d098213022998332865a191e15480d90695006200f423e0c961936328c64d07290dfa1c1454a806700c407b80220013007c1880395061f196432e465e0326⟩,
⟨3293,0x1b4cd8f84641c00c105402600ea07203501840b604802080dc0580290100064018005,41,0x52509600cac2518cd2021e1df4216842f077217fc0670cde0702167c35b851b0a6014c457a0b5200302e105898c7618ea31d06398acd15982b2c565002f00b4011c13c0028089612ec3a08615⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 6 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 6 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3296,0x6d3363f9761900b0c25011807c83d01b00c906082dc15009f04c021c0f004101b80a404c019,22,0x63d8bab18b0018c3a887a7109a1e6c4da81bd0e4807383d986fa019c0d6802d004704f000a00098982⟩,
⟨85,0x6ea358c0e005401c80ac02c,90,0x66c879b00c806f408781ce0772235418f8054025613d802a859f0bfe146c2980531161a00605898ad815bc31d463a0c7315e62bc85788ce011ca1d68182025004920a1832880cb018c032866e8cd4195400bc02d004704f000a01db056109761d0466e026f19581854277045a13022998332865a191e15480d90695064c00c401e847c192c326c6518c9a0e521bf43828a9500ce01880f70044002600f8310072a0c3e32c865c8cbc⟩,
⟨299,0x6ea3723b4cd8feb186402c313384601820a804c021c0ea072030816c090030,41,0x2da00301b6429806c60c0213d818f8b0d18ec31d463a0af415e62bc8028875a04a0092414300c60194016802382780050004c1db04bb0e8233701378cac0c2a13b83328cb2197232f022d0981⟩,
⟨85,0x3751ac607002a00e4056,50,0x35b86c9070203440670af418ec2b3409583b700aa116853304ee0cca1968647855203641a540f700441934326c64b0ca30e52019c37e8705152a018823e061f00b409e0014026f007a32b06590013007c188039503b6197232f00188326⟩,
⟨99,0x1ba8dc8e7406402c308c83c81d40e106483181820a804381d40d4065030816c09003801700a4040008,31,0x1c7c031879b10a427ac03201bd0e48043c4f881ce077c0edc216875a01a21b403648caa195800bc02d001309dc1aac56f0c7315942bd063b0acd⟩,
⟨99,0xdd46c7f3a02c308c83c81d40e1064830415008703901a80c205b02400e006e0290138080028008,53,0x71f037021703cd88d3037a27c416b803302c427ac3ad04e1025c1c901e4852e0d8e1ecc06883b707d00fd003c020400c61f3835b86d907020df86550cac002a00bc64d0c9b192c328c39486fd00b4004c27706ab18e82b2c5758c7315942bd063b0acd⟩,
⟨299,0x1b4cd8f84641820b605401a80820370148098032005,25,0x6e00d6e0dc036484420408043c1db842d07720340028802f00b4011c13c002818e82b2c57f0c7315942bd063b0acd⟩,
⟨99,0xdd46b182320a803901840ac037,68,0x71607f818f810702ac19c403c001804161860140061c00de07a035b806307020df80958b0d15d631e063b0c7518e831cc5678acd15982b2c5650015005e07b802200621936328c39480670c3e1bf43828a9500b4011c13c002800260ed82b08031064c3370137803d007c18803950cac196432e465e04ee0d5611e43560055⟩,
⟨120,0x2000e804101f00f00700320180090040014,4,0x161831d018f81fe⟩,
⟨263,0x8003e41d00e707083601ae0c604f82580f0056,3,0x187852008ef⟩,
⟨299,0x19a210f06701e80e106c035414006a02a010407a02e0120050010005,15,0x6c0b1053105a4181463b88db1112044c16b83e809400b7825f002f⟩,
⟨434,0x32ec32016188981ce0e106c03241400870240104062029,4,0xf3606f41de01ce⟩,
⟨299,0x3751b91da66c7f5e99a21900b0c1c20d8064830415009f04382000f006a02b015009004101c00dc052027010005c028008,36,0x15e831d80688b0e0d920c7c03c01b202562f1463f0c7c18f4316c62c8c570e9c28e02fe810713ec1f3835b86d9048c091c1c0837e19540168009825611c2263c4d9075a⟩,
⟨516,0x1b4cd8febd358c2c312508182000f9070836017009f04b021c0f007503301580a80480168090028008,26,0x2ae079b0b2606f46028039006631f02fe801818b2041c298074f13ec1f3835b86d9195432b06590cb90026158465e0741⟩,
⟨730,0xe406781d00e106c032418c0c405f028013e096043818409001e,5,0x2fd0f301a8c2ad055e⟩,
⟨730,0x72033c0e807083601920c405f028013e096043818409001e,6,0x35182fd0ab61ebc3d282da⟩,
⟨516,0x1b4cd8febd358c2c308003e41c20d805c02a014009604382000f007503081580a804801c00dc0600260100078028008,44,0x72164c00c09c00a620b686028bc618f831e462c8c560ea227d036086c60408043c22f840c09ae0c7c5868c7518e831cc5798af215e20338382802f00b4004c1db056109dc1aac1820cb2197232f025d8741⟩,
⟨516,0x1b4cd8febd358c32016184001f20e106c02e01500a004b021c10007803a81840ac05402400e006e0260100078028008,22,0x63e0c59035e1d443cd89f8037a1c900e703be087408103a08caa195832c81db0cb90ac232f027706ab⟩,
⟨102,0x1b4cd8febd03f010007c83a01b00c905c01e00ac054,9,0x6d90d8c290036085fd14f628e00330751⟩,
⟨956,0x1af411304001f20f507903a81d00e106c032413e09604381e00ac054,6,0x8387cb14e017f453d8a38⟩,
⟨1362,0x6b185862060e403a01c20d806a83181100480120050010005,15,0xd00de80180b262180298855c0aba15686550cac196432e42b08cbc⟩,
⟨263,0x6bd358c32016188981f20f4074039c1c20d806082a013e09604381e00c205602a01400900380130080028008,32,0x11aa1d5416b8cdf018206f43cd8552157e31d463a0af315e417f4067010703641f386550cac1964016800983b61972158465e04ee0d5623844d90c05⟩,
⟨434,0xda66c7f2ec320161887839019e07a03a81d00e507083601920c406082a013e096045021c1000640308140090038014809803c008,21,0x41c0f661c904a787100d762dac4878c750ffa2bcc47188e7019c0b681de805a002613b835588e1⟩,
⟨957,0x32ec2c30c803841920a004f821c09a00d,8,0x36c1e9c3cd8860037a00d00b10013⟩,
⟨102,0x3699b1fd7a6b186402c307c83c81d00e106c030415009604382000f006102b01500a004801b809803c019,60,0x884043c10083b708560ee40288af218e631dc63a0017003600601de8593138014c40d906c614da1b6408383bc180a2eac5e30c7c18f631e863c8c5918b0315c62b0066152a32a8656080b0e0a00bc02d056109dc1aac10209b2131e23841820cdc196400a013c03b6197232f00238013⟩,
⟨61,0x6ea358c0a803901840ac037,54,0x36306c10db227d04fb006602561d681820256050c19282f586510196033006300ca00c613b866e06ab198407b80220c9a19363258651872900ce1bf43828a9500c4187c0238278005009bc01e8cac1964004c01f06200e540ed865c8561006232f01930055⟩,
⟨99,0x1b4cd8f83e41d20c9,5,0x6c60d821b644fa09f6⟩,
⟨102,0x7c02a00f207403881a00b004101c00a4048008,7,0x31d857a0b7901a212081df04f9⟩,
⟨204,0x92c00c004,8,0x421c40f8811d117e0a6c0098006⟩,
⟨263,0x6c00c004,6,0x1000403e204740098006⟩,
⟨299,0xdd56d3c642065,9,0x7291520329037e8c9f19301b303678ccf⟩,
⟨434,0x6c8358e056,3,0x189c5220cc2⟩,
⟨299,0x1baada6ec84642065,11,0x329064b87290dfa2a1054086da02561b1836606cf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 6 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 6 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨516,0x81016e07903a01c40d004101c00dc052024,9,0x39006a212181df04f90eb80f345788b76⟩,
⟨356,0x47807c02000f806802c00e,2,0xb2031d⟩,
⟨956,0x6eab69fac918d83980ca056,11,0x290831407291986329036d8c9c193a1b183678ccf⟩,
⟨957,0xd7b6b240ac054,3,0x28bc3058628⟩,
⟨956,0x3755b7dda7eb240ca056,8,0xdfa0ef05480a840e52329036606cf⟩,
⟨1362,0x6f5c18207903b01d00d004101c00c8048014,5,0x4b8090c080c5be075c⟩,
⟨1568,0x1baad6481940ac054,5,0x3bc198e331866183bd⟩,
⟨1870,0xd20674405c02c,5,0x94207b8101465a8cb1⟩,
⟨1971,0x37ae12806082dc0f207603a01a008203801b80a4048014,8,0x6a210bc1c684860aa42df03ae03cd⟩,
⟨2628,0x1a6ece880e805c02c,5,0x49f079e322065c074e⟩,
⟨1971,0x1bd7094030416e07903a01a008203801b80a4048014,7,0x10ac1018351088a0e403d983cd⟩,
⟨1971,0xdeb830416e07903a01a008203801b80a4048014,2,0x57b87b3⟩,
⟨3284,0x34dd94904900e805800b,7,0x32a86560c81148807b808f811c⟩,
⟨3284,0xd37652412400b,3,0x3350090011e⟩,
⟨3289,0x9401a008203801b80bc052024,4,0x6a20df81dc83cd⟩,
⟨3293,0x3645ac706a01680ac054,6,0x32d0a3d192017ec3050cc3⟩,
⟨3293,0x1b22d6381680ac054,6,0x648065a0c4e28cc5178cdd⟩,
⟨3295,0x1a6c05700e805c02c,7,0x252024f83de190e10142040cb7⟩,
⟨3295,0xd3600e805c02c,7,0x321c65a049f07bc25704a10cdf⟩,
⟨3296,0xda76c8b4d80d806482dc0cc06002b015009002f0140064012004,52,0x11ca05e844909d313c615740dc8c0617562f905d18c7d18f631e45ee0bda17b0214843003ae0d2a0ec449c091c192826c00d006da0bfa22fc04a809410f221d443a087310e221bc0fb8003007c004c0828cb7101632a86560cb2023e106049a03b6⟩,
⟨3297,0x1b4ed9169b01b00c905b82b812609104401980c005602a0120050010,41,0x8e502f422484e989e3033e15740dc8c0617562f905d18c7d18f631e45ee0bda17b0214843003ae0d2a0ec449c091c192826c036d05fd117e21e443a887410e621c443787b0196e202c49a03b6⟩,
⟨3298,0x36f9b22d79eb1b4d80e706c03241700b0053024411008703c81940c004802200a004800c,37,0xb2f18ee04e01ab85a40d901c902bd8c970cb433146460c930b82164c34a885f10bc218443005f90aba30185198c7d0a202f701d707ce12702a1036906d0076c1bf454a86cc⟩,
⟨1657,0xc283c01de07083601aa0d006703141820a004f018009e01f,6,0x18a06790cb427305198a2f⟩,
⟨1657,0x6bd358da6c18508a81cc0e407083601920c105c02dc1600ae053024411008703001580a80480220104058010,35,0x22484bc8be70a1a28fc4ab0c7c0d201a3c1ef0a70104a205052105170bfa19e42e083040ab01ea43d387af0f5406e00dc8c36186030185fd0bad19642a544300852⟩,
⟨3299,0x6df3645ac6d3609281b00c905b82b812208803c81940c005602a012008802c014009002000c,27,0x19c52a0a7118fa19e434a8c93191e330836d0ce2076213b84d806d2078e32dc49a07c2007c338464e06fd152a1b3036303b6⟩,
⟨3296,0x36f9b22d6369b01b00c905b81e40ca06002b015009002f01600a0032009,35,0x338842a06da07bc323c4ab065a0908199452b0ce30f8400f867081a0004800b0011805e0088338064e06c6020a0f1c40586fd152a1b306550cac1964106049a03b6⟩,
⟨3297,0x1c807383601a00c9054822010e048,3,0x15743e70938⟩,
⟨3298,0xd7a03cc0ac054,3,0x17f45210a37⟩,
⟨3299,0x19d012588b81d80ea06d02b815209e049024411402c,10,0x1ed08541212204446a08010ff4121045f8bbf⟩,
⟨3299,0x1babd7a674064022e11007803901c407503841b00d406482dc15c0a9048822811008703a01940c005602a012008802c,30,0x34809b310a426c06718a0d0ef81b34388072406b21e9c28b89390df402242ac055d0f761f2c51e85fd0da41ec03e1001500bc004c4300cd0⟩,
⟨3300,0x37afac6d360c803901a80c803841b00d506483041700a6044021c0e80650240110050010,24,0xb2616902ae072406b21ebc49c86fa03720eb842903b10da432dc1db005e10c006804058caa195832c80220013⟩,
⟨3299,0x6eaf643af4d6369b01cc0e106c032416e0ae044021c0e806503001580a804802200b0050010,41,0x3a710a824244008484136033906718c3218042fd85ec0ba918fc31e863c8c9814e429b853686da0d8c1b4837e8a950d9824d03e103b60340202c6550cac196401100098ca50e5233883678cd0⟩,
⟨3299,0x36fbb22d90eb1b4d830b06c032416e0ae044021c0e806503001580a804802200b0050010,35,0x12103fe09b010a80ec41d70bdc18fa31e46030c0219c224e06718ca40e52338843006951918324036783c7196e2a5449a07c2076c06804058caa195832c80220013⟩,
⟨3300,0x674061424b,3,0x19683328a56⟩,
⟨3301,0x34d81c907903901920b80580298110028,10,0x1d7093817b829b463e8c79180c300854a83b6⟩,
⟨3302,0xdebec8758d9d016183c81d40e906483041600a904882200f206502201040700370178080020005,32,0x374015016b82de0b260c7c2d2040a09f22ea43920c79193029b436d0359127224e037d06c60da41b4065606fd0d9801782060ca50e521b3c5680b11⟩,
⟨84,0x1b7dd90eb1b4d80f206c03241820b8053022010e079032816c09004402080e006e02f014008002000c,59,0x1ff046688110ee80b5016908d60ef8015016b87100b440b8809c01360af617042c989cd111c273042f885e0bf2156867087ce18c62f045368c7a18f214405ec8bd8075c33986728b3115a0334065207290d9e1b4854a83b6083007b83d803b10340202c6550cac196401100098cb7⟩,
⟨3303,0x358d9d00d483d81c20da06c03581a00c105c02dc1640b00530244110087030016c082010,21,0x67c0d220c504c3050d0b820c1044907a90f4e1ea80dc8c34175630b05f20c7b18f22f685ec0852⟩,
⟨3304,0x49421a07d03d81c80e106d03601a80c905e02ec1700b705902c014c09404882281100870240110074010,28,0x5a4236440905170ab030105fb8bc118f631e85d58baa05d806e414c07b80f541ef015e089209322f905dd07b010c021484c209b0⟩,
⟨84,0x1b7dd916c8758da6c06d03601920b7044021c0f206503001580a804802200e807002c014008002000c,59,0x12600dd0c7a0a2e2f942ac08920f4e1ebc3d501b918042fd85d48c7919d026104ab03de1212222848983a719ce21484300695192833884bf8aa51548290851b80540cb41b4849a07b00f840ed827703b1136006804058caa195801100098cb708b41a586720ce30830337c3680cb2⟩,
⟨84,0xdbeec8b643ac6d3603601920b7044021c0f206503001580a804802200e807002c014008002000c,35,0x14401d70ce619a032903948a541466015022d03b10d2c13b84d80ce419c61b3c36906d0196e2a5420c0cdf12681f081db01ee0f6006804058caa195832c80220013⟩,
⟨84,0x6c8b58da6c06c032416e08703c81940c005602a012007402c0140080032009,38,0x63e867914e2338467283b110c013b84d8069519c833886498c8f198401500d000240058008c02207c200261b48082827b078e32dc54a880b195432b0659041812680ed86700cdf⟩,
⟨1176,0x19d01258304142091,6,0x15f02d70608212c4268cac⟩,
⟨1657,0xda76c841cc0e4,3,0x1b1836d06c2⟩,
⟨3296,0x34d831a,3,0x1bf43828a95⟩,
⟨3299,0x6c8c1f00f207303900f0066,7,0x1ca436787570d6c331c6660759⟩,
⟨3301,0x35e4073,3,0xf1c31b0619⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 6 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 6 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3296,0x6d475e40f2,8,0x193a33806528cb90e5232f06728cbe⟩,
⟨3302,0x364631b07903981c8066,7,0x1ca43678ca50d6c327464f06db⟩,
⟨3303,0xdeb83900e8071034019409a005,4,0x6b21690037005e⟩,
⟨3304,0x10e04001fa0eb06c02f017009904b02200f8018,7,0x22443bc826718c42ed05470a91⟩,
⟨1840,0xda9ebdb3a20f2,10,0x65d8a93197a2a343980cd00e52333c6528ccc⟩,
⟨3305,0x1b22d638c440b4056,6,0x51e86270cb432506460cbe⟩,
⟨3305,0xd916b1c622055,3,0x33a430a860f⟩,
⟨3305,0x6c8b58e311,10,0x317865a0c4e28cc517860a19d2323065f0c94⟩,
⟨3306,0x19d012586601b00c105c0258110018,9,0x2be06080b5c455888304d2099c1378cac⟩,
⟨3307,0x6681b40c105d0284136099,5,0x7fa115222ac4028871⟩,
⟨3308,0xdd5e6881ba0d506681e40e2065,12,0x5be12bc366872505ae1df046b8a0a0cf01b405c48cd0⟩,
⟨3309,0xd7b6b24614056,5,0x65a147a185431403bd⟩,
⟨3310,0x674049614007e836019a096045022010004101f00e0060018,23,0xb484090bc1034031e846d0883038c2ed416b82bd04d20b7825f035008320c8828701f1053609bc6550cac⟩,
⟨3311,0x69b04941a80cc03601ae0b80440104050018,15,0x26041d38a660a0022c0445026904ce1edc1378cac196400f843a89b0⟩,
⟨3312,0x1bab13386d83300d806082a413208804381e40ee018,12,0x1124222c4c302670f0c1ed83e1046b130211683a40935⟩,
⟨3313,0x6eac4ce1b607b03041640a904b021c0f2077,8,0x130c22483c307c208d6260422d0935⟩,
⟨3314,0x2660db03d81700b705902a412c087,3,0x115023c87c2⟩,
⟨83,0xcd1047013806102d810403e005,4,0x53a014c16b8308⟩,
⟨83,0xce8099849419808e0360170088043816c082018,12,0xa60c1044187b50f6409a44580a660d2c004c1378cac⟩,
⟨3315,0x6bd01e605b,5,0x5fd0c5e185451b8a42⟩,
⟨3316,0x35e40f3,5,0x60f0c54183451b8a42⟩,
⟨3317,0x32ec0ec06803341780b0056829014008a04400b0024010,6,0x5d50c7a03700f5840a01a0⟩,
⟨3318,0x34d819a0cc03681b00b804c8248110040,16,0xff4220c3da87b219d401a0143880b007c22fc275049f0908116c2770cb2⟩,
⟨3319,0x5e00f207403401600ae037,2,0x2330468⟩,
⟨3320,0x14806401c40d005802b813c092044,3,0x143c29c8566⟩,
⟨3321,0xdeb83900fa0710340194088024,3,0xd6436686d1⟩,
⟨3322,0xcd104601300580248104040005,5,0xca0052011c13d026f⟩,
⟨3323,0xd1f02c4152091,6,0x1ef83de0810215042a8cb4⟩,
⟨802,0x50018008002080f8060020,3,0x12241910323⟩,
⟨803,0x5e010007903a01a0092019,4,0x90409fc13d875c⟩,
⟨3324,0x34d821c06c02e016e0b004c822010e028,7,0x22281d3826717b02ed014387b6⟩,
⟨3325,0x69b02300c004c01e4092005,14,0x65003f04fe00a4023826f1958122c275049f08b612104d80cb2⟩,
⟨3311,0xd36092835019806c035c152018,10,0x3cf803e19de21d41e688b104de32b065904ee⟩,
⟨3313,0x37562670db03041640a904b021c0f2077,2,0x6788748⟩,
⟨3309,0x6bdb59230a,6,0x519865a0c1618bc3078ced⟩,
⟨3326,0x6c93592311,4,0x19da323465f8c95⟩,
⟨3327,0x33a026612506602380a9043816c0b2049,10,0x3cf805304de09f834b0651195813b849a89b0⟩,
⟨3328,0x668835019806c03041520a604b021c082018,9,0x3a90a00222813482670f3e09bc1e68935⟩,
⟨3329,0x7f01fa0fa07c83b018207c,4,0xef2267c4dc0aa7⟩,
⟨3330,0x37afb2507503980cc064,4,0x151a333c36286dc⟩,
⟨3331,0x36fa0f807901640aa049,4,0xeae1ca42b60619⟩,
⟨3332,0xd7a6b1c0ac054,3,0x28bc3050627⟩,
⟨3333,0xbc03e00f207603a01c40d0041,3,0x121827c848b⟩,
⟨3334,0x8901d40c105d02c415208a,3,0x1ff84968929⟩,
⟨3335,0x2000c105f02f01600a90530290110040,7,0x31ec5f90bda09ce0ea41e68935⟩,
⟨3336,0x1a4006082c415206b,6,0x20283de125a24a41f90416⟩,
⟨3337,0xbc03e00f207403881a00b0041,3,0x120827c848b⟩,
⟨3338,0x3f41f40f407883b01820bc05c02c0140040,7,0x31e85f88c6309c61de44db077d⟩,
⟨3339,0x674049619006803341600a0048822010e010,8,0x57c0b5c18208120f4e06e03ea0cac⟩,
⟨3340,0x674049619007883341600a0048822010e010,2,0x6858864⟩,
⟨3341,0x69005ce0eb,6,0x1ef83de0808320c4a88966⟩,
⟨3342,0x347c0eb,6,0x1ef83de081032d04a88966⟩,
⟨3343,0xce8046014209102c0124082005,4,0x19f426541a80cac⟩,
⟨3344,0x1a6ecbb652412408a,7,0xc00980a7008807b866a0c81⟩,
⟨3345,0xcd1092c3300f906b8280110018,4,0x4d222f0136026f⟩,
⟨3346,0x35e4093,5,0x60f0c54183443a0875⟩,
⟨3347,0x375624a08083f40f2077,7,0x11682358a660f0c26cc4dd09b0⟩,
⟨655,0x8580f403e01e00ec06401a,2,0x255828f⟩,
⟨2006,0x69b02000b705802a414c09904b0228110040,17,0x7fe1292256827184e417e431ec3eb0a95126a13a824f848408b632c82770068⟩,
⟨3348,0xd1f03041620a9,6,0x1ef840807bc24b44948cb4⟩,
⟨2006,0x69b02000b70548264110040,15,0x1f583db07c2100a00f843888bf1a2813a8643849f0908116c65904ee⟩,
⟨3349,0x44810007503681820ba05c02c0140040,13,0x8e30ffc1fe84a488d509c613905f90bbc100a21c445f84ee⟩,
⟨3350,0x4d816c07603a80f806e026,3,0xdc0248844b⟩,
⟨3351,0xdd587f02000f307882f015a07c,5,0x9520ef21df05518aa5⟩,
⟨3352,0xd916bd758e0f3,7,0x19683318c90198628dc5210a54⟩,
⟨3353,0x66e813609800f0070036018,5,0x2b6060409641378cad⟩,
⟨3354,0x19ba12582ec03c01c,6,0x16b8302056e23a014d88bf⟩,
⟨3355,0x33740c1050826403c01c,4,0x6040b5c45588a9⟩,
⟨3356,0x6c935920f3,10,0x2fe062f0c2a19686488a2d146e290852a0cc4⟩,
⟨3357,0xcff092c17602c,3,0xf702420948⟩,
⟨3358,0xd7a6b1c1ac0d4,3,0x183c3050627⟩,
⟨3359,0x1bab11204001e60ea06682b813607c,7,0x1ff8465894b0ee63190402877c⟩,
⟨3360,0x11204001fa0f3076038019807c,11,0x199c33c08d60ef41de46140c64146e29505518aa5⟩,
⟨3361,0x44810007c83a81b40c105d02c0140040,2,0x68a898f⟩,
⟨3362,0x7b01e00ed07503901ba0ac,4,0x141c1c243830710⟩,
⟨3363,0x32c0f305b0278130097,4,0x47409585210877⟩,
⟨3364,0x6c97646067,3,0x1b8837506e3⟩,
⟨3365,0xd92ec8c1e60ea,9,0x6fd0d98327836206dc0dba349053d0a84⟩,
⟨1196,0x1a6ece88300174040,6,0x24f84ac09d013b065a0cb1⟩,
⟨3366,0x1baad918c6c1cc06a,4,0xdb632743710ccf⟩,
⟨3367,0xda86c8c1cc0e4,3,0x1b1836186db⟩,
⟨3368,0x13605b00f807003701900a4032007,3,0x8a405500b2⟩,
⟨3369,0x9b046016c09802b80f80700370190064028008,4,0xc5c08b4064023f⟩,
⟨3370,0xcdd092c1b603b,8,0x6040b5c15d02b805500a8814d88bf⟩,
⟨3371,0x9b04a016c0a803380f807003701900a4048008,4,0xdc003401b80381⟩,
⟨3372,0xd916b1c0e605a,3,0x337431b0619⟩,
⟨3373,0x92c0b603b,3,0xab845f829b⟩,
⟨3374,0xf403e01e00ea07203501a40cc054,4,0x18e61ab82ff06c9⟩,
⟨3375,0x6bdb58e0f907083640ac054,3,0x17ec5188a3b⟩,
⟨3376,0x9283f40fe07d83c81b40ad,4,0xebc1da44a40951⟩,
⟨763,0x6781bc0a004f826812c08e,2,0x17d831d⟩,
⟨3377,0x37c0fe05f82d815a09e,4,0x992135c4a10948⟩,
⟨3378,0x3dc0fe07803bc1cc0ad,4,0xe281c644a10951⟩,
⟨3379,0x12587002000c105f02f01700a0,2,0x273050e⟩,
⟨1060,0x6c01e00c005882b8150090,2,0x212043a⟩,
⟨3380,0x1ca06d03301960ad,4,0xaf016144030951⟩,
⟨3381,0x11804c01840ae02000f8064028008,3,0x31c141823d⟩,
⟨3382,0x2000fd07a03c41ca0dc05e02e81600ae04602280f802c,10,0x48783d80ff831f063c8c6518c41dd453c0a77⟩,
⟨3383,0x6c976460eb,11,0x1ca43678ca50d88333036e86dc1a4829dc5408a90⟩,
⟨3384,0x6c8c6420eb,11,0x1ad837306cf0e5232946500ca11520349c53b8a81⟩,
⟨3385,0x1baad918c6c1c806a,9,0x6cf0d861ca45420c9d194834986678cc7⟩,
⟨3386,0x6d4b592073,2,0x3988732⟩,
⟨3387,0x1b25d918c6c1d4072,5,0xca50e5232746928cc8⟩,
⟨3388,0xdeb892c08c02600b0038010004,3,0x24c0660013⟩,
⟨3389,0x4d80ec07501f00dc04c016,3,0x8a0248844b⟩,
⟨3390,0x2d807c03801b409802f,4,0x7a61c401ef8416⟩,
⟨3391,0x4780bc03e010007c02c00e,2,0xb3031d⟩,
⟨3387,0xd92ec8c0e406a,3,0x1bf469d8d37⟩,
⟨3305,0x1ac9d638c440e406a,3,0x34ec67f0ce9⟩,
⟨3392,0x6c93596057,8,0xcb428cc648860c1980183c3178cc4⟩,
⟨2387,0xd3767445ce02c,5,0x3dc1908254c65c0cb1⟩,
⟨3393,0x337597704d807803801b,5,0x2b606040b546550cad⟩,
⟨3394,0x19ba070835419a0c906302e813608a00f0070036018,32,0xff422a83da87b204ce264c5db8605177431f063d0c79180a300c60105580f40221468c85760c3828cc4f68a09137e27943cb0c811a8207b80f88874⟩,
⟨938,0x6a01d00b00548298110028,3,0x24481d703aa⟩,
⟨3309,0x3645ac9,4,0x19da32406618cbf⟩,
⟨3395,0x6b246420e7,14,0x37e86cc19301b0c6630ced194032943948d3a14e62a045420ca1⟩,
⟨3396,0xda78c841ce065,8,0x194a326039486fd0d9e1b305408a84⟩,
⟨3397,0xcdd0c284960bb,7,0x346815202aa0cb40aec14d88bf⟩,
⟨3398,0xcd06401b40cd06482e81600a004d824410e010,7,0x1e9c3fd07d403742014438879b⟩,
⟨1372,0x7083681aa0cd06483181740b004d824410e010,16,0xff421384260d4617562ee863d8c79180830082ae080510e215d83cd89ed⟩,
⟨3399,0x1e00ef03841b80da06a834019c0c905002780c005e,6,0x33e0a5f0d1e1a404f68a2f⟩,
⟨1218,0x6df464632008083f81c207a02f013c07c037,12,0x14ce1c903ab85d208d613082628b9019a01e3c3c30ca4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 6 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 6 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1218,0x67445d624b11208681c20da06603241740b004f024410e07a03901780a8010,52,0x9c42608274846009ae13083c30a5f0d1e1a402e009ef0c1821a06a38cc4194834dc69c0cc719da32f44c0845a19761ca43b00a9215262a4050907fc0f521ea040d8811103406e40dc084c0ff4201443888bf0f361aac4300bba18582eac5f90c34⟩,
⟨1218,0x33a22eb12588904340e106d03301920ba058024410e07a03901780a8010,7,0x6e43d3884e09842eac3cd8860⟩,
⟨3400,0xdbf6c97646072,6,0x3660d3b0d8829f46648ccc⟩,
⟨3401,0x5f010007d03d01d00b803c,2,0x258877d⟩,
⟨3402,0xdeb89f84960f807201fc0f40790388194082005,8,0x8b411ac2c50d0519ce1b205be06d0⟩,
⟨3403,0x6eac1f808003d01d00b8041,5,0x4b1096e1df05c48cd0⟩,
⟨1548,0x6be359605b,5,0xa2f0c52183030a862f⟩,
⟨3404,0xd656a744cc24b0b8033810007f03d01c40d0065,7,0x17842e905960b8016902c50a12⟩,
⟨3405,0xd2166ec05c02c,5,0x942080c0f6c6578cb6⟩,
⟨956,0xd656a773740da05d01fc0f407203881940bc05c02b013c09404101f80c405801c,106,0x3ba0993131c1ec84cb0bb618c6317063d8c7a18f22eac5d50ba90fa8212850686950ade02182a7016f08621c403cc807306b234643d486510092011c11305921a9812080fe8ce71a92352c6a5048b0d901b403ae044e0cf42aec0270b7216342e405c48b7c16de2ce068e0c7718ec31d46398cd01a7633a408981120222043c02f03bc0da41b30363078709f611682300cbc1972337c250840f087410a408e81bd03a81e5800a80141902350418901ee10e207c414d8805117e26c02168cc6198e33b465e85d2⟩,
⟨3305,0x8003f81e80f207203701a80c805e01d00b805800a,9,0x67a0dce2e3c3580c7818ea04500888787⟩,
⟨3387,0x6eab592072,7,0x34703948d481948333c6638ced⟩,
⟨3401,0x22c05b01b007802e006,4,0xfa095831781f5⟩,
⟨3402,0x190070833c1600a0048822010e010,3,0x6e443287a9⟩,
⟨3404,0x266125864029c0e1058028012208804381e80e206e02f013c094010,8,0x33e05d43ea05960ec016285090d4a⟩,
⟨3406,0x3100b0038010007102f017009e020,3,0x17181958695⟩,
⟨3407,0x1a42ce88b9c05c02c,5,0x94207b810086420cb1⟩,
⟨3408,0xd21674449614e07b03841b40be05d02dc1600ad048821c0f4071037017809e04a01b00b8050010,24,0xff421303dc0d4c08ac2eac5f20bba18f631e45ed0bd8075224d03cd07c212120ed0203094208b4201443888bf⟩,
⟨3409,0x1af8d4ee9bc4cc24b07b03841740b7058029812208e044021c0e205b028813c020006,23,0x31f004586240f76285c4f785fc0ab81f2850905600b1416482b305960c2a18bc3320cbd0c1822fc15a829b⟩,
⟨1218,0xd7c6b244960e105f02e81600a9048821c10007f03c81c40dc06402d814007403601700b0050010,44,0xbf815703dd87bc08ac13085f20c7b18f22f685ec0560075c15d437d05e10dfc33a430a862f0cc82dbc45f811d14881d2033d0b9019a034ec33002b50f0e0acc14d87c20f3424d022c8d4f1912127c3060665⟩,
⟨3305,0x1b24d64e9bf37426612583e41d40e105b82c012e08803881b80b604f020808003c010,44,0xe3e21806a60560109800a416b80c604f4011c51883021a3217f03dc07b60f761ef012b06150c5e2b4059c0cd01a76198068e060c19880acc15882b5037a1e5800a0c811a820a9014d81ee10e207d440288bf⟩,
⟨956,0x6c9353b9ba03f81c40b604f02080fc06202c,86,0x29905d80a9c022c1ff0c7c18f62f9c5f3045619d21d5c4b304c21aa21ea049a079a0f8410181cd83dc1aa035383a4067a077817483320cc719da2ce05ab0b9019a034ec67f07291a3819803c384fb09ae116821d03be066a0acc15882b2056a29100de81d4196c1e5800a8014190235041520312053607b843881f5100a22fc22c8d4f1912127c6a28c91077a32f43178615094218306620665136010b42078460⟩,
⟨1218,0x36e0e106d03341740b004d824411c088,12,0xff4213842607d417762ea463d0c7917ca2f904028871⟩,
⟨3305,0x690b3a21b60bf034019a0be05802a414c096048823811008003f816c06c02e01600a0036010,21,0x81407b806dc2030bab07f831ec63c8bda17b01c641d482b412221d2022984560f0e24d022c8d4f⟩,
⟨3404,0x3100b0038010007102f017009a020,3,0x16681958695⟩,
⟨3406,0x33740e1050824403c01c,4,0x6040b5c427084c⟩,
⟨3408,0x690b3a20b7053821c05c028,4,0x76810183e107c6⟩,
⟨3409,0x34859d105400b8058028,5,0x942080c0e6c1da0cb6⟩,
⟨956,0x3649a9dcdd01fc0e205b02080fc06202c,75,0xa42b000c604f4011c2ae0d190bf81ed83dd87bc04ac33a4261079a1aa235406a608620f521d802c505c00b840ef022c8d4f00281e580de8c81191235040f7049f14880a904388805056a0ac81598d450cca22fc14d89b0085a0cd41df01d4087407d43320ad016ac2e406680d3b0cc033f864883bd197a18bc30a860c198813ec26b840f0624128422d0460⟩,
⟨1372,0x46013004100c8058022005,5,0xc600480704023827a⟩,
⟨3305,0x33740a104c824403c01c,4,0x6040b5c4240847⟩,
⟨3397,0x21a06f03601ae0c605b825811c088043815806e006,3,0x11d03108088⟩,
⟨3365,0x6c97646072,5,0xca50e5235206928d37⟩,
⟨1787,0xdbf6c8c6420e6,4,0xdb61b8c65006fb⟩,
⟨3400,0x34dd9d105d02b0150028,8,0x7ce0e6c24f8cb6191032e065a83b4⟩,
⟨3404,0x35edac90b0038010006102f0140092020,5,0x3bd0ada1840195032b⟩,
⟨3407,0x6b241f0078,9,0x7291a381d5c6928cc71a7433b46660759⟩,
⟨3410,0x3698073,5,0x6b70dcc330467286cf⟩,
⟨3411,0x116013,3,0x180538044⟩,
⟨3412,0x32ec013,6,0x18d530026011008e00a7⟩,
⟨3413,0x3644013,10,0x66e81f503e607d065e0cb9196432b06550d54⟩,
⟨3414,0x35e8013,9,0xd0403e807cc65e0cb9196432b06550d54⟩,
⟨3411,0x58408b,3,0x7b86a98804⟩,
⟨3415,0x7201c20d5066832418c088,5,0x558137e27b44f28576⟩,
⟨3416,0x1c20d5066832418c0ba058026c122087,18,0x3fd084c109c35185df8bae18fc301c2ac09bf13da28cc3cd87b00f4c15d843181e0⟩,
⟨3417,0x1ac6070836c132096044004401a005,19,0x9985da8c7a17820b4444188d511660b5c4d808b014ac32b06590cb9197800c80b10287⟩,
⟨3418,0x352100070836c1a00bc0500274118060,9,0x8d00d240b4c61a0bc218f62f6846e82ec⟩,
⟨3419,0x23805c0208074022005,6,0x9480320090071016f02ec⟩,
⟨32,0xd6303841ba0d50308124048005,47,0x207c1d481400f5a06e00dc8bdb173e2eac63e0c7b176e2ed83d90856126a06f413783b6004c00a40158105004001a816b803e0b2601f86550cac101632c865c8cbc03dc224046d8a0910e8011035286a20d3e26c027706ab⟩,
⟨3420,0x6ea01b6055,4,0xc3e295c3078619⟩,
⟨3421,0x1a400540104062011,4,0x73207380e801d2⟩,
⟨3366,0xdd56c8c63606a,3,0x29cc69c8d26⟩,
⟨3422,0x26612584a412005001d00c005e02000e0044010005,18,0x2c502b50b8404240c0817d00680310060802f00880a6c5688c7315e22afc63a8af3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 6 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 6 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3385,0x1ac7094839c0d4064,12,0x1a5819803570d390dfa1ba05398a8119a02bdc6398af1⟩,
⟨3423,0x6eab58e0e603981a80c805a,8,0xdfa29dc69306b61a581b986660ccf⟩,
⟨3424,0x35edac707c836413205b,3,0x198c45d08bc⟩,
⟨3425,0x4340f907b83a81c80b7,3,0x29b44c58aa4⟩,
⟨3218,0x363c0da,4,0xc5e19680310c92⟩,
⟨3426,0x1f007f83e41e20ec074039c160070,3,0x1c885410aa1⟩,
⟨3427,0x3d80f307803b41980ac,4,0xe0c1c405480a7a⟩,
⟨3428,0x69bb3a206b,4,0x148810581f904a5⟩,
⟨3429,0x6d4b6460e607201c40d2049,3,0x1ad82b98571⟩,
⟨3430,0x16007002000c20550280134092020,3,0xca42b5859d⟩,
⟨3431,0xcd103c81b40d806b03501700a004e824410e018,5,0xc79176821a013287b0⟩,
⟨3432,0x6eac3f80dc06a83001780ac03e0104070030016809004000c,10,0x3ba878f0e200c8451c813316221df066803e8⟩,
⟨435,0xd3609283320bd0500244110087,11,0x14180d981e009dc26c063c8bb417562e7c63d8bb6⟩,
⟨3433,0x3340da04d821c03e01d,6,0x14f0298063a1e983d802ec⟩,
⟨3434,0x6a01d00b805802a4148088,2,0x1d683cd⟩,
⟨3435,0x36a1ac707301cc0ac054,4,0xdb633743730660⟩,
⟨3436,0x5802020d103081700b0020,4,0x6521a902fc878f⟩,
⟨3437,0x197616186401a00b00500238110010,2,0xdc81bd⟩,
⟨3438,0x6b201980c70438138098048,4,0xf9415842c38591⟩,
⟨3439,0xcd1046013a09502c00e0040008,4,0x19409bc4418226⟩,
⟨3440,0xcd1046013005801c0080010005,3,0x328023826f⟩,
⟨3441,0x69b02380c002e0078022005,8,0x9d4127c6ad848408b60af44d80cb2⟩,
⟨299,0x1baad908c84636072,9,0x72914f432903610c97193004ac6678cc5⟩,
⟨3442,0xd916b1c1e6056,3,0x189c68c0a42⟩,
⟨3443,0xd3606a01e20e506082dc10e028,7,0xec83e109321276242c1db0982⟩,
⟨3444,0x16e08002e010406e0290100074022005,14,0x1c780ce063e2bc85860c7415b00b786ad845d079a01680e70025⟩,
⟨3445,0x6f5f4d80b7040010406e0300148090040008,11,0x337c25003e8063e0e3c1bf00ce16222bdc22e83cd⟩,
⟨3446,0xd36010407a02e,3,0x337c25003e8⟩,
⟨1157,0x5e010007903b01d00b0038,2,0x242875c⟩,
⟨3423,0x6eab58e073,8,0xdfa2a046930d5f1a5819803678700⟩,
⟨3447,0x4cc24b03d01840a2049,4,0xb8416282b28563⟩,
⟨3448,0x125850010004101f00bc052020,3,0xc8828703b9⟩,
⟨3449,0x1440398130090045,4,0xa3614c430c86cf⟩,
⟨3386,0x1babd91eb240e6064,6,0x5468d370d8a34e83988cd0⟩,
⟨1577,0x6c9359605a,7,0x196851e8c910c5235006600cc4⟩,
⟨3392,0x9b02d806e026012808403e01b,5,0x229054a09001b48368⟩,
⟨3450,0x69bb48397704d80e803801b,6,0x15b82d5093e32b46440cb0⟩,
⟨3451,0x68032ee0bb04d80b003801b,5,0xcad05aa0f6c15b8948⟩,
⟨3452,0x1acacdde5dc13603a01700b003801b,6,0x2038d7b12b8127c6448d4d⟩,
⟨3453,0xda86c8c0cc064,3,0x29cc36186db⟩,
⟨3454,0x7f02000fd076036c13607c,3,0x1de846788d1⟩,
⟨3455,0x37560fb04081ec0f2071,5,0x7680ef81e183928726⟩,
⟨3456,0x7e02000f907b03d01920b8,4,0x13e41d503a9875c⟩,
⟨3457,0x1af4d6383e41b20c9,3,0x34784f809ee⟩,
⟨3458,0x3380dc05e027412808b,4,0x59c200840282ec⟩,
⟨3459,0x50827c13a09b,4,0x53626c015b08d2⟩,
⟨3460,0xcff02a012008a03880c405e012,6,0x6550cac03400ed00e983ba⟩,
⟨3461,0x12505001c008001d80e0060020,6,0x22f831f08b4128053304ee⟩,
⟨3462,0xa403200ce0580280124088008,3,0x152c06980d6⟩,
⟨3463,0x380076033,5,0xa6608b40a6c22102ab⟩,
⟨416,0xcbb0240024010,3,0x354c0de81a0⟩,
⟨445,0x4a00ce04901800a402a008,5,0xd107880f34110021e⟩,
⟨3411,0x6b2b3d603b,6,0x4a1040707ba0f9c2070cb3⟩,
⟨1548,0x3649acb,3,0x18a43060cc4⟩,
⟨1577,0x9002800c004,4,0x400100030013⟩,
⟨3464,0xd926b24126054,9,0x65a0c5e32442fe060b10ea21d843a0cc4⟩,
⟨3465,0x1b24d6481680ac054,7,0x17f051e8a330cb432441de8cc4⟩,
⟨3466,0x3591a9b070834409c04c,3,0x280c2df8591⟩,
⟨3467,0x6781c20de05b827c11601e,7,0xbfc47288e1100626c045f8805⟩,
⟨3468,0x6701c20dc05e027411601c,6,0x16988d3100426c045f8805⟩,
⟨3469,0x364409004581c406202c,17,0xcac07b832a820301a00814075027708bf100c201c4028d55197032ec65e8ced⟩,
⟨3470,0x68f805c02c,4,0x12840f782040cb4⟩,
⟨3471,0x6681c20da06082e814209b,5,0x7fa11a623844028871⟩,
⟨3472,0x4600b003700f8064022005,6,0xfc823c008e09e40e00287⟩,
⟨3386,0x6b2758e073,4,0x1a74357c3678ced⟩,
⟨3473,0x34800f106082c405c028,4,0x80a0ed44ac0932⟩,
⟨293,0x23802000e806802800c,5,0x12505bc0bb0277029b⟩,
⟨3474,0xd2003a01700b705802a414009904a021c05c028,9,0xc7c17b62edc1d50266073a1ed8143879f⟩,
⟨3475,0xcd1046013005801c0080028008,2,0x65026f⟩,
⟨3476,0xdd56b1c126072,5,0xca4198e1ca443c0877⟩,
⟨1594,0x6ea358e072,3,0x6c8395063a⟩,
⟨434,0x3641ac7,2,0xd90639⟩,
⟨1593,0xd4e04601900a804c01840b004101c0064028005,6,0x2af83b6005200a00650276⟩,
⟨3400,0xd376744150028,9,0x40607be25701cd8d4812aa0ed065b0cb8⟩,
⟨3477,0x9402a00e20680248104052005,5,0x2b01a20ef81e0805a⟩,
⟨3478,0x7301d80dc066831011604c,3,0x16344048802⟩,
⟨3479,0x37ae0b704c016007003701800a4032005,7,0x320124802800a2011c5680af7⟩,
⟨3480,0x6eab58e0f803c01c80d4056,11,0x2a0437e86fc19361d583948cc51ae406c86638758⟩,
⟨1148,0x6c80622056,4,0x147a18a823e0c93⟩,
⟨1148,0x3640311,8,0x1466183432d060f0c5e11f06470c93⟩,
⟨3214,0x37ae24a07002040e804101c009c048014,7,0xe34101898108b412e053309b0⟩,
⟨3219,0x1fe0df04d82000ff07d03781800ba05b02780fc03e01c00dc064016,6,0x4b004c80f041e103a4022d⟩,
⟨3481,0x6a03300e806c02e016009c014006,5,0xc7515da04440418397⟩,
⟨3482,0xfc04001fa0f907b03a016e078,3,0x1d504c18aa7⟩,
⟨3483,0xd1f00c4052011,3,0x36380e681cc⟩,
⟨3292,0xce8046013006102a80e0028008,5,0xd93050033701378cac⟩,
⟨3484,0x4001f20f407503241700a004c825010e078,9,0xaa413ee36003a88c5a18fa2ee03d908b8⟩,
⟨103,0x6c801e6056,2,0x338a54⟩,
⟨98,0x363c056,4,0x147a18a80310cc1⟩,
⟨3485,0x3300c104e826412c088,5,0x2661152220c14388b3⟩,
⟨3486,0x69b022208002080f806e0300148090040008,12,0x1aec0df818f80ce161c2bcc63b0c7515802afc22e83cd⟩,
⟨358,0x8f015c09e03e01b808003e00e,4,0x2cc0c4c122831d⟩,
⟨3487,0x1f80dc03e00f,4,0x53613b80c3830c⟩,
⟨3488,0x3d01b80d5066832417009904b025010e054,8,0x177231f813386090f4022d44df8287⟩,
⟨198,0x46007002000c8058028008,2,0x630287⟩,
⟨3489,0x3541a00cd064831817009904b0220090018,8,0x18fc2ee460382670ab0221445a89bf⟩,
⟨3490,0x33740db04d807803801b,4,0x6040b5c15d02b8⟩,
⟨3491,0x13309282f007f03c81d80e8057,6,0x242862c09fa122c34b04ee⟩,
⟨3492,0x34dc0c9054826c112018,9,0xd1004da1e583f487a2100a21c46568cb0⟩,
⟨3344,0x69bb29224b0548224030010,13,0x7dd04da06f0688080503dc21c445f81f1053632ac6568cb0⟩,
⟨3493,0xcdd65dc49603b,5,0xd4105500a8814d88bf⟩,
⟨3494,0x3645ac702d0164092019,3,0x337413e027d⟩,
⟨3495,0x12584600b0038010007c032008,6,0x660047015203280668287⟩,
⟨3496,0x42807201d00d8066012,2,0xf2844c⟩,
⟨3497,0x197608802400a00300100048018008,2,0x6081a0⟩,
⟨933,0x5a00f007003481980c8028,2,0x1d286fa⟩,
⟨3498,0x353a0cc035814008800c,12,0x270164837f05830c1834946768b3119a034ec65e8700⟩,
⟨3499,0x1bab07e02000d6025,8,0x9641df01b5036e0dfc1c045c48cd0⟩,
⟨3500,0x19d012585f810007f03581840ba021,8,0x57a0a9415004c306941bfc380829b⟩,
⟨3501,0x19d01258184082021,3,0xaf416d8308⟩,
⟨3502,0x37ae0fe07802000fe07103581840b20400140084036010,22,0x63b0afb161006981770461054a135c21d067a0986107c1a38341094a0fc820b06fe0dfe1c045b78b90⟩,
⟨1200,0x5f01f808003e81e80d805c,3,0x12ec2580666⟩,
⟨1638,0x1bab07e02000d605c,6,0x258077c1712334037f0701⟩,
⟨3503,0x4cc24b03d01c40c2051,4,0xb1417082cd05c6⟩,
⟨3452,0x359597712581ac03c01c,7,0x35046be04a507e4105814d88bf⟩,
⟨3504,0x359424b06d81ac03c01c,10,0x6448d4d093e368815d84a507e4105814d88bf⟩,
⟨3505,0x6b2b37606b,10,0x1ed84071290257024f8c891a9a12941f90416⟩,
⟨3506,0x3d01b80d5066832414009904b02200a8018,7,0x2ee463f02690c1226fc45a8885⟩,
⟨3507,0x5c010007903881ac0c2049,5,0x5e10ad215d437f06ff⟩,
⟨1155,0x5e01f008003c81d80d0058,3,0x124431e0483⟩,
⟨1596,0x3841bc0dc06a834019a0c90630280110060,6,0x63d8c3418081a3c6ab89ed⟩,
⟨3508,0x7403841bc0dc06a834019a0c905002200c0048,7,0x31ec61a0c040d1e156c4f689bf⟩,
⟨3509,0xd656a744cc24b06701e80e2051,4,0xb2c16282e00a12⟩,
⟨3510,0x1acace883000d6040,8,0x93e13a41e7874e094a0fc820b04ed⟩,
⟨3511,0x3a01c20dc06b834019e0c906202800c0048,8,0x18f6301061a055e0d1e285c4e909ef⟩,
⟨3512,0x359424b035815403c015,10,0x64080141af8012810e880503dc21c445f81f3⟩,
⟨483,0x41407201d00d8066012,2,0x22601e3⟩,
⟨3502,0x1bd7d6503f81e00c004001fc0f407103581840b2021,16,0x4c836b86db0335077e130c20f85e0068e0d0437f06ff16de2e4014d89b0⟩,
⟨3397,0x35922c309803a01bc0d806001e80d606102a813809004001880a003c018,53,0xc791a8a30084c0845a0aba27903d6058a0f401f282c905c0008400542b00cbb0f2c00502740a2d1902127c648826f19540968182048419c832b00d30db6094a1c101f904160dfc160c3060d2519da2cc46680d3b0e0018703078805117e26c021d05c2⟩,
⟨3513,0xa0030010007f02080f006e020,3,0xc90230045d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 6 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 6 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨749,0xd6483c01c00c004001fc0f407803581700b2055028008003c012,85,0x1b9105c21203ef0302175209b46550c7910bc17000de0c810f20158065d80140026359001b82ed0ec0162822d0db902520b780ea0d4505d8042457d0ad418ea31d85ac8b5a074417081df843a0df41734344041f0bc00cac25281220dfc1bfc56e8b1116ac2dbc6680d3b195632b46d8860c0c2a19441118724194032943948d1c1afa1b8c36602800ad61a5467f0d250e0033b414d880503dc21c445f89b0⟩,
⟨3397,0x92c2fc0fe04001fc0f407103701840b2051,6,0x230845a098619e86d785e9⟩,
⟨749,0x1ac908081e80f006b02e01640aa012,33,0x31c05da0cac6a28dae13601a543c30724137029a85558aa01a9e1bfc3060cfe16ac2e406680ca0194a1ca468e0d251afa1b8c3660ced0ccc1e3c69d8700⟩,
⟨3326,0xf804001e20eb0708304122070,5,0x72110b8219c5470a8f⟩,
⟨3397,0x1bd7057019c09e03e01800bc04c011,3,0x5b82088181⟩,
⟨3502,0x18c075833012008d,4,0x27e05884a8880a⟩,
⟨3514,0x92823809b00e805002200c,4,0x24a071015e04ee⟩,
⟨3515,0x67441580a801d00b8058028,16,0x12b8127c2038c89073635443060d251a7432f065c8cb219da32f465d8a44⟩,
⟨3516,0xd6567fc1820bf05b826c07402e,5,0xc89080c127c4ad08cc⟩,
⟨3517,0xd7c6b242300d606a02600ba0380100064028008,5,0x5fc0c20094806500c6⟩,
⟨3425,0xe083e41d40be05c02dc1600a9053025806c028,12,0x12780ec86b0891108ac114c5ed0be418f631e45f90bf0⟩,
⟨3518,0x1b50d9183e41d20a9,3,0x349c4a0093c⟩,
⟨3519,0x1a42ce883ac05c02c,4,0x80c0f704b30951⟩,
⟨3520,0x375610107c83040d6039,10,0x259077c13701e3c5c48cd00dfc1c042448491⟩,
⟨3521,0x1ac907c83a419206b,12,0xd6c27d84fa06cc0dc6333065287291a3834946768700⟩,
⟨3522,0x359424b05d82a00d6028,7,0xe6c2038484129025701f90416⟩,
⟨3523,0x8c00fc07001f00d8064028008,3,0x3181528241⟩,
⟨3524,0x1a6e075830008003a,4,0x9d0127c687099c⟩,
⟨3525,0x1a6ece8830008002c,5,0xd1d196a12b027604ee⟩,
⟨3526,0x6eac1fc08003381780ae03e01c00a4048008,10,0x6803930dbc130431a0b9015ee1e1866803cd⟩,
⟨1589,0x1ac707f03c018008003381780ae04001f00e807002c014809001c008,23,0x2bc4639816901a20dfc1dd041408303638274049f090837141e50cbb0e4832f431a8d3b1b8c13b837303cd⟩,
⟨3527,0x6eac1fc080037019c0bc03e01c00a4048008,9,0xd007281b802608b9015ee1e1866803cd⟩,
⟨1589,0x1ac707f03c0180080037019c0bc04001f00e807002c014809001c008,29,0xc7315e205a4068837f077410606c703ca09d01c9024f86e9090832906e28729197635c865e86e21a76371c27701b20dcc1b8c1e68635⟩,
⟨1589,0x6b1c1fc0f006002000ce05e02000f807402c014806401c005,21,0x10f082a31cc3c28af115ee03401c986de0c6a00a002d011d053613b8371872a0dcc06c81e68278⟩,
⟨1589,0x6b1c1fc0f006002000ce05e02000f807402c014806402c00e,27,0x13042a6054d1a782e403c30cd01a7632f465d8dc5195832a86408099016600500660635100a07b843888bf03e20a6c27706e6⟩,
⟨1769,0x3755b2118d83e41c20d505e02c01520a40500274118088039019005001c,14,0x1d6893c17b21b0863d0c9c17823290169072911b6222451b8936⟩,
⟨1769,0xdd56b1c1fc0fc07c83841b00c0050019c08003a01600a0038010,68,0x130228084c48a120ea025306a5099418b20f5c5d58c5c18f831ec63c8bdb17b42f606b5093c14f61b0864e0ca40e52290868f06e90f3424d842a081111a824241da83de19681e5827401a01902127c64802d71954121052b0ce419581bf46e28dc4197632f43710d3b100a07b843888bf03e20a6c277075c03641b9836306e3⟩,
⟨3528,0x6f5f6fdb23d2167444960f907b02ec11006e03500f806c02c014009803800e,32,0x18f22f605f203aa08b01f083cb0459087436f849b0c9d190232100b7039b0dfa35ec68e83cf119423304a4095c133820140f70871117e07c414d8cb6⟩,
⟨3528,0x1bd7dbf6b2b3a20f907b036018008803701a80c804001f00e806c02c014009803800e,30,0x63e0c5917b61d406b50a7b1b7c1b0c21d0c9d126c24240b704180dfa0ed01ee074e152432d4274849f1b9013b83ae04ed19da32f465d8dc5⟩,
⟨3529,0x34019d105d826c11202c0140070036010,11,0x1e683cb01a019020e6c6bd8948100a07b843881f1⟩,
⟨3528,0xdebec933a20fe07c83c01b00c004001fc0ce05e02000f807402c014007002000e,56,0xf840ec83ca8bdd18fc316c3a80a7b1b7c1b0c21d0c9d126c242422c816e08301bf41da03dc19061d385490cb509d2127c6e48dc8072811a83a404c10dc81c9035c0ca50e5234706768cbd19763714658829b100a21c445f84ee0eb81b9836306e3172032d8276860c⟩,
⟨3529,0x6c8b58e30b17583f81f20f606002e813c091044021c0ac04001f00d8058028,25,0x4ca08ac2fa85f20c7917b00ea43dd87c2126c2150484841808b20ed41ef0d8e190c32d02740cbb0c4e32f46480ced⟩,
⟨3530,0x1a3e07f03e41ec0c005d028013c09d048822010e03e01b00b0050010,24,0xf5411580da84ca17562fa85f20c7b18f22f685ec03a90f8424d842a08111212106022c83b507bc36386430cb4⟩,
⟨3531,0x3595a6fd2003a01c20d806b82a414009d048823811008702400b8058010,13,0x40507bc215440881b9036c2eb863f0c070aba1f2c4300560⟩,
⟨3532,0xa401a00aa0490230064010005,4,0x1aa01ac13e0576⟩,
⟨3533,0xd656a744cc24b0a703e819c071037017808c00e,5,0x1740b2c16502e00a12⟩,
⟨3531,0x3595a6fd2003e41c20d806b828013a091047022010e04801700b0050010,4,0x1b9624e81cc8560⟩,
⟨3531,0x1bd7d6569bf48197616183e41e40e106c035c19e0a004e8244110087037012007c02c014009802000e,17,0x82c182828045478c790e3e2ea46b6843a02dc10606e587cb10c0158050b87a9⟩,
⟨3529,0x37afb24d63e5d86162eb07f03e81f20f607803841b00c005d028013c09d04401c80dc06a03401900bc05a02b011808003e01b00b005002600c804001c005,32,0x1b9800a46e58dcd0e481ae065287291b1218a068e0cbd197613a06e50dc916482ce064881a009d218303cb0c8103dc21c40f8829b100a22fc277045a⟩,
⟨3529,0x6f5f649ac7cbb0c2c5d60fe07c83c01c20d806002e814009e04e82000fe07d037019c0bc05a02000f805802800c804001c005,37,0xd891b9832f42b00cbb09d032d01da879a0f3604146e487630c6815341ca046a0dc01d2026184c10dcc1b183718b24172018300d00796190207b843881f10536201445f84ee⟩,
⟨3531,0x1b2417583c018007f037819c08002c,14,0x65287290df634706768cbd197613a06c70724082a1b9037306e8⟩,
⟨1589,0x6b1c1fc0fc07c83c01c20d8060028013c08003381780b404001f00e805801c00c805802000e,24,0x1b9200506e58c81093e0b5c655048419c832b06e406ea0f0c1df066806e90c6a20140f70871117e07c414d84ee⟩,
⟨1769,0xda76c840cc064,3,0x29cc36d06c2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 6 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 6 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3528,0x6b1c1fc0f006001f80cc04001d00b0052019,47,0x34785210a370e52329064e06e9079003441dd0724192004ac69306fd005001686c70704002813a0640849f195412106720cac1b8a371057b8cbb0f0a32f43950d3b1abe1e1840281ee10e222fc0f8829b09dc06c81e68278⟩,
⟨3529,0x6dfb647a42ce884a01e00bb04d81a80cc02c0148070036019,23,0x3441e403ba005001686be87240028327464c0c810dfa35ec1e7899c100a07b843881f1079a09e06630cb6⟩,
⟨3529,0x358f9d107e03c018008003f819808003a01600a4038019,36,0x82e10801e406cd077435f43920c9d19301bf43a70a9209d2127c6e48ca50e5236d82768b6f15ee3470306077c19a034946630d3b1a7433b465e8cbb1b8a0a6c45f84ee⟩,
⟨3531,0x1baad7a6b1c6360f907083601780a004e82300fa07103301500700300148090038008,26,0x63c0af606b0034429883c80d9a1b4453986060dd21b6863d8c9c1784329016907291470236c4448a370c1406c81e68d5f⟩,
⟨3531,0x1baad916bd358e31b07c83841b00bc050027411807d03881980700300148070010005,21,0xc7815ec0d60068806f07901b3453986e90db4327065207291ae4186c3078dcb03640f3402d0d5f⟩,
⟨3531,0xdd56b1c63630b07f03f01f20f007083601780a004e823010007f03701a80cc05e01f00bc05201c00c805801c005,32,0x18ec2dcc358844e0c5c0f201bf04c101a203200b70b9015ee2b403bd8dcb07741c90648072a025634986af82870eb806c81e68278008e01680140418⟩,
⟨3534,0xdeb81e00ee07203881b80d406602b00f807002f014809001c008,12,0x18ec2dcc358844e07900df8068816e07740f3420c0af7⟩,
⟨3535,0x1bd7d916a734da32118d8c2c5cc0fe07c83d81d40e106c03001740a004f024411808703901b80cc05a02c815807c02f014806402000e,34,0x265045617de2fa44c18c7e08b2301c1bf055d02dc27d821d07ad0f541b680dc01b619301c7c65287cb10c01e6c394855f0c4e35c86d30c90036432f065c8418⟩,
⟨3531,0x1a9cd3683f81f80f907803841b00c0050027810006e02f016808003e01d00b005201c00c805802000e,56,0x1a881b6c6be8cc61b9e32643920dce0c5c1d2026084c401902e405680cd01b96204446a03de0dfa36386430cb40e0813a06e20cbb050e1d7013c0ce405ae127c24201a00f2c011c02d0028002832046550cac1b92372031a8cbc197207b843881f10536201445f84ee⟩,
⟨3534,0xdeb81f40f007703901c40dc06a033015808803e01d00e00580290120038014008,7,0x33e41e406d20d6631e008a0dce⟩,
⟨1787,0xd3683f81f80f907803841b00c0050027810006e02f016808003e01d00b005201c00c805802000e,47,0x1bec6a187241b9c14ac6c487010c5c329426184c101901ca45c80ad01a381df06680d251a7634e86768cbd1b960a1c08e875c04f0011c02d0028002832046550cac1b92372031a8cbc197207b843881f10536201445f84ee⟩,
⟨3531,0x3755ac717583c018007f037810007402c,13,0x724082e04ac6c706fd09d0371065d8cbd1a76357c0d906ff⟩,
⟨3534,0xdeb8c2c1c20c005d024410e07f03e81c80e206f033010007403801600a4010005,37,0xd580f94182c2b005920b8032443060d2500d801bc21d0ced19ce33e40688cbd07901b443690cbb0d6613a063c0d8e0228174820b88bf023a0a6c27703cd093e016837f8af7⟩,
⟨3384,0xd648c840d4066,6,0x64c86fd0db634e06a18ced⟩,
⟨1787,0x69b41fc0fc07c83c01c20d8060028013c08002f016808003e01d00b005201c00c805802000e,41,0x5108160e206c704e8197632f469c07241b9c13105c80af70ef833406e586ff0df600a03cb00140340320424f8caa090833906560dc91b9009e040281ee10e222fc0f8829b09dc18d465e0cb9⟩,
⟨3395,0x3755b2118d83e41c20d505e02c01520a004e8230110087039019805001c,14,0x1d507c312802f6436d0c7a19382f0465202d20e52236c4448a37⟩,
⟨3528,0x1a6d07f03f01f20f007083601800a003f019808003a01600a0038010,64,0xa20157c2b88cf91ad401bc02f094014e61ba436d0c9c19481ca45210d1e0c14350c3920c900f3424d840888d410a824240958d26076a0f7837e8cb40e081e5800a04e80340320424f82d7195412106720cac1b8a371065d876d0f0a32f43950d3b1abe1e1840281ee10e222fc0f8829b09dc06c865e0cb9⟩,
⟨3395,0xdd56b1c1fc0f907803841800a003f819808003a01600a0038010,61,0xd4a0e262eac3698c4418f631e45ed0bd81ad41f0c3e8894014801b6864e0ca40e52290868f0d4319201e6849b081111a821504848d2608300ed41ef06fd1b1c32d0382079609d0372c0d00c81093e0b5c655048419c832b06e28dc4197632f469d8d5f100a07b843888bf03e20a6c27701b2⟩,
⟨3529,0xd4e69b41f20f207503841b00d7058028012208c044021c090010,5,0x71f03701f2c430055f⟩,
⟨3529,0x3645a9cd368c2c2300f907503841b00b0050024411808804381680ac03800c8058020005,11,0x3206d300291b92189c6b90c90050e32f065c8047⟩,
⟨3531,0x36a1b2308083e41d40e105e02b41520a0048823011007d0388198058010,18,0x431870a03700f5c6200bab18f62f6836686d21ad435f46df0a6714d4242442a0936⟩,
⟨3534,0x6f5f539a6d07c83d81e80e407083601700b0050024411008703e81c40ca05902a8090032010,10,0x62c8c7c0ea006bc37d055f19f209f0295875c⟩,
⟨3534,0x1bd7d4e69b463630b08083e41ec0ea07082f015a0a9050024411808703e81c80e206602d015807002c00c8058020005,37,0xc7c18b206bc3a8055f0df400a467c80c800de373802f06b60bf62a8c5420a7a148428dc3948ca5193a372c6488d251b920a1c3ae0a48197832e45680c9e008e215049b079a⟩,
⟨3531,0xdebe9b747c31b18584041f20ea07082e814009e04e824410e07f03e81c40cc05e02d00f805802800c8058020005,27,0x32943948c9d1a38372c6928ced197a373823382791b941d202608417136429ac2620b900f1e363846a081107bc1e681da8cb4⟩,
⟨3529,0xd916a734dba3e18584601fc0f907503841b00c005d028013c09d048821c0fe07702d00f805802800c8058020005,11,0x372423382791b941d2042a081107bc1e681da8cb4⟩,
⟨1456,0x6b2353624b0bf03f81f80f907803a81c20bc05682a4140091046021c10007f03e81d80bc03e01780b0050010,35,0x16502d8070a130216e849e07c20f920eb41d4871017b40f5861f8c1418f631e863c8bab17542ea46a507a910ca16fc2e1076308261c6426284c11212215049b079a⟩,
⟨1456,0xd3769b42020f9070828013c06a03301780b404001f00e805802800e006402c010,52,0x1a881b6c6be8cc61b9216c065e8c991a701c906e5881111a80ed41ef0d8e19681e5800a04e80340320424f82d7195412106720cac0dfa37146e2080503dc21c445f81f1053613b83c7877c15a02e406680d431b9029205350cbc197229ac53389b2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 6 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 6 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨3529,0x353a30a0bf05382020f907082800fe06a03301800bc05a02000f807402c014007002000e,72,0xa9c05d036c05f90e2617003478d4a18682eac6220c7e18f631e45ee8bda17b035a83e1879a10a81e580d00c810e901b6c6df02d50982327449b0909195a105c20c06fd07680f70657874e152432d4274849f11a0233c15d82b80cb4339040281ee10e222fc0f8829b09dc26c85240a6b0e4834e0533860c194a1ca468e0d2519da32f4262078f⟩,
⟨1297,0xdebebdb595a6f07c83d81e40ea07403601520a6052022010e07d0388194050005,23,0x14442b0057119f201bc3058a380ea031646030c7c18fa31e85ed8bdc17b20eac3ae0cbd197624d8369005e⟩,
⟨3530,0x37afaf6d3783f81f20d8060024010007f03e81c40d406602f010007c03a01600a0038010,56,0x6b201b02b885600f4414443e1805e0f2c005036686d10da406f03a406db1afa36f865584c1193a242465684170dfa0ed01ee0caf0e9c2a4865a84e9093e32b06bd8caa034020140f70871117e07c414d84ee196c13b43060ca50e5234706928ced197a32ec2620b90⟩,
⟨3531,0xd6567441800a802000e8058028,8,0x9d2127c65a894807680e6c65b04ed⟩,
⟨1297,0x1bd7dbf6bdb595a6f07c83d81e40f0075036015208804382000fa06e0350198050005,32,0x19c215802fc8571083e108021d03aa180a2f7463e0c7e18b2316c3a809170a221f0c6df06cd0db635f464e86fd0eb82dbc67687241a7032f465d8936⟩,
⟨2706,0x35959d1075830008003a,4,0x9d2127c549099c⟩,
⟨1297,0x1bd7d7b69bc1fc0f907803a81b00a9044021c10007f03e81b80d406602f00f8050005,13,0x7480a2213043060ca50e5234706928ced197a32ec2620b90⟩,
⟨3534,0x6b2b3a20c002000e805c02c,5,0x49f09d20f3c3a704ed⟩,
⟨3535,0x1bd7d7b69bc1fc0f907803a81b00a9048821c10007f03e81b80d406602f00f8050005,2,0x288879a⟩,
⟨3536,0x37afaf6d37e8001fc0f907803a81b00ae054826c12208003f81f40dc06a033017807c02c0140070036005,48,0xae2158067c87e200de35a830588541470245c3ff07501af631585ec0c8118f631e43cb07920f20373c02f080503dc21c40f8875c0e4834e030609361b7c1b486be8c9d0dfa32943948d1c1a4a13106768cbd19761d202608b90⟩,
⟨3392,0x1bd7d7b69bf3a20fe07c83c01b00c004882000fe07d035019808002c014008403e01c,74,0x1ac8d400a4215c422c856012380e5c3f1060b076435a86418a3810a8242427487500ffc127c62b0bd81af631ec63c8c810f241e4000a00131ba01d2026084170830373836686d10da436f836d8d7d193a1bf454909361b9632c4154080503dc21c445f81f10eb82c103920d38196c13b43060ca50e5234706928ced197a32ec2620b90054a0a9814d84ee⟩,
⟨3536,0xdebeb2b4de0fe07c83d81e40f007503a01ce0d8050024411808804382000e206e03601980ca03e01800bc02000e,19,0x1c4c3698c4418f21ea460101b60aba1c7c3e705600bf215c41cb841f084005b85b78418⟩,
⟨3537,0xd6569bc1f20f2075039c1c20d8058028012208c044021c090010,5,0x71f03701f384300560⟩,
⟨3538,0x6f5c0e80710360194092005,5,0x35900d815c4369005e⟩,
⟨3536,0x1bd7d6569bc2020f907b03c81d40e7070828012208c044021c0e206e03601980ca04801f00bc02000e,9,0xdd0087437443c78a67149029ac4fb0560⟩,
⟨3536,0x37afa6fd2004041f20e1054028013a09104381fc0fa06a033017807c02c014004001c005,33,0x79b1ba015806e906cd0da21b6c6be8c9d0e901bf4260881112a2105c1ce039914d61c9069c0a670c1832943948d1c1a4a33b465e8cbb09882e403c78cb5⟩,
⟨3537,0x6f5f5eda6f08083e41d40e105d02a414009d048822810e07f03e81a80cc05e01f00a0020005,40,0x100221544088c7e037206d8603871f19c215806e907d00f52219436686d10b801b6c6be85d2193a373c37e8a4814d61c9069c0a670c1832943948d1c1a4a33b465e8cbb09882e403c7879a⟩,
⟨3539,0x99c0ee027,3,0xe404c0845a⟩,
⟨3540,0xd656a744cc24b07d03300e2051,4,0xb8416585010592⟩,
⟨3541,0x37afaf6d6483a01b80d806803241700a9050027411808804381fc0ee07402400dc0500270120070032014,16,0x11140eac1690bdd178a31f8603855d097c1f2c10186280718119c13c8397⟩,
⟨3541,0x1bd7d7b6a7449610107d03e41c20c905702a414009d048821c0fe07703a01c80e206c033012007c03001780a004801c00c805001c006,37,0xc7d18b418203a809bf14702224305860f089c2dcc63b0aee0104375440908d91ba8374c1cb841f02dc1d703c78a6714902dbc3060d2519da32f449b079a082e1d20430093a⟩,
⟨941,0x8083e41c206a016008403e019,102,0x603055d18fa1f2c5ee0a2d075a28e048b875018b231f00d7843a1baa24e843007480ac013046e9041700bc1b3436884050d6c0f785488a8114ee25984a88dd10f3424d86e80047002a1e5800a04e91902127c16b8caa090832b06a00dca192237246660ca50e52347030607241a4a34e06768cbd197616c013a080503dc21c40f8875c0ef82ce02620b9019a0350c6e406fb0c6a32f065c82aa030c08ec18e803f14d629205350a6713640aa045f827003800d40152878f054c0a6c2770273⟩,
⟨941,0x4041f20e1016008403e019,33,0x4c30e021bfc1d68b9019a0350c6e406fb0c6a0c741a801c004e008ec15402a6054a061815508bf053613b8139878f14ce29a85240a6b197832e401f89b2⟩,
⟨1456,0x6f5b6420fe07e03c0180080033817808003e01d00e005a029,29,0x39406a213045798b8a18ea31cc5b58b6908400ee01f986e407941c9009586fd1b8832ec65e8d3b0f0a1dec66803f2079a0d8839506e6⟩,
⟨1589,0x6c842e012807f03f01e00c004001f80ce04001d00e005a029,20,0x72610801a883b807e60f28392012b0dfa371065d8cbd1a761db43c303f2079a0d8839506e6⟩,
⟨1787,0x12580a4032009,3,0x33004c8028⟩,
⟨3392,0x4a00ee06701c00a4048008,4,0x1a00e5037003cd⟩,
⟨1456,0x6c841fc0fc078030010006702f010007c03a01c00b4052008,12,0x1a00e4c36f04c11a8018d45c80b6f15ee16c01e68362⟩,
⟨1589,0x1a6ecbb830008001c,10,0x25602b719580b54655029b117e13b86568cb0⟩,
⟨3395,0x1a6ece8830008002e,5,0x95c080a12b065884ec⟩,
⟨3528,0x3c010007103701b00d003801800a4048008,6,0x63a8b6b15e6108006883cd⟩,
⟨3529,0x6bd358e0f3,3,0x34785210a37⟩,
⟨3530,0x1bd6d6383f01e00c0033010007403801680a4038008,49,0x3a06a804b863a0af201a21b441e40a730dd21b6864e0ca40e5237246480ce41a860050640863507700fcc392012b1a4c1bf46e203ea19761dec65e872a1a76357c668080503dc21c445f81f1053613b80d903df07e40fd01e68362⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 6 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 6 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨299,0x6eab58e31b18584a01e006601c00b4052008,17,0x6e919380f2065200d10e520ee06e48724192004ac6930d5f03640fc81e68362⟩,
⟨3536,0x6f5c0fa07703901c40cc05a02b00e005a02900a0048010006,21,0x2030718186c04181eb15e031d863c06b10d660e5c1e400ce01a20ee01ef83f2079a0d8857b83ea⟩,
⟨3537,0x6f5c1f808003e81640aa02d0120050010005,8,0x2ae0074257852b0c20186c5c483ea⟩,
⟨3536,0x358fa6e07f03f01e00c004001b80bc05a02000f807402d0148070032016,44,0x1a881b6c6be8cc619ba374464c87241ba018b826084c40f0c1df009580c8008e005400a0ce419021bf46a186351b880a1c40281ee10e222fc0f8829b07be0fc81b10ad015ee2e406e505b003641bec2770278⟩,
⟨3541,0x1ac9d6384a01e006601c00b4052008,21,0x6b6150229dc37e8c9d1afa33301e40ca501a21ca41dc0d1c0e48349469c0d3a19da0fc81e68362⟩,
⟨3542,0x37afac8d3683841b00a0048823810e07f03e81c40de03801680a4020008,25,0xc7b18082eac2ae81b60f941e6c2af886502c40f1437d05bf026603442e903f3077032e41fa03cd06c42bdc65e83ea⟩,
⟨3543,0x6f5f645a9cd368c846160f907503841b00a0048823810e07d03901980b40590168090032010,26,0x99843a02c406e40db071f07e21f3837486da193032943cd88600e52157c6e48da6192006c865e0cb907e81bf41f903ea⟩,
⟨299,0x1a6d07f03f01f20f007083601800a004001780b404001f00e805a02900e006402c010,53,0xd440db635f46630dd719321c906eb07a80810131006404e80f0c1df0023849f02561e5800a048419c8068064086fd1ba0350c31a8dc4197632f46ea8b9015ee2b406e505b00df60d8813c0287100a07b843888bf03e20a6c27701b2197832e41ef83f2⟩,
⟨1132,0x1baad6383f81f80f907083601800a0035019c08003a01700a0038010,69,0x46c1302116840d0817140428480da87d41a94265062c8bab18b831f063d0c7b18f22f6c5ec8bda17b00ea8485893c14f619e43cd0936193821543d403b5194810201cf8cb40e5213a06e4849f19200b5c3cb048414ac339065601a019021bf46a186351b8832ec65e86e21a7620140f70871117e07c414d84ee0eb806c837306e8⟩,
⟨1456,0x1b24d7b69b72ec2c30bf05c02900fe07c83a81600a9053028011c08804001fc0fa071033817807c02d0140064020005,30,0x6e600290abe32f42fd8d1c148428dc536893a12780eb85ed0c7b18f22eac5d48d6d0bf2178431a054d0dc013041f986e4197832e43740936⟩,
⟨3437,0xf907b03941b00b00548298110028,9,0xc7e17ba316c1d50750127829ec3ae0936⟩,
⟨3442,0x1ac71908c6c1f20d805802a414c08803f81dc0ce028,13,0x729194a35c864c06c30d8435b431a074803641b983630c99⟩,
⟨3530,0xd916a6c6160f907503981c20b005482981400910438138050010,16,0x75c24f05ed0a6d18f631e45d58ba91a9437242df8c9019da32f049b079a⟩,
⟨1456,0x3649a6ed3685f82e014807f03e41e00e106c030014008003f81f40ce05e02000f807402d0140070032010,46,0x3948ca514f41ae06938dca0ba213046b90c990e4816c03cd08550f500ed4204039f196813a024f8c910f2c00502420ce40340320437e8d430c6a371040281ee10e222fc0f8829b09dc32f065c83df07e41b9836306e8⟩,
⟨3442,0x36fdb23cd203e41e40ea07303841b80d806a034019e0cd06482c014009b044021c0d40600240070036010,18,0x63c886818040ae06db855d05aa27004fa01a01a4e352864e871f0dfa07c443887ca⟩,
⟨3442,0x1b7ed91eb281f20f207303841b80d806a034019e0cd06483001600a8050022010e06a030012008003a01700a0038010,15,0x13a424f8405133825986b90cad07660ed414d88bf09dc32cc65b04ed⟩,
⟨3442,0x1bd7dbf6c8f59594807c83d81e40e607083701b00d4068033c19a0c906002c014006a030012008804001d00b805002400e005002000c,22,0x48b87501ad431685ee8c7d18fc3018603855d127424d86b901050f9400743cb0014100a22fc277075c⟩,
⟨1132,0x69b41fc0fc07c83c01c20d8060028010006703001780b404001f00e805a02800e006402000e,87,0x32d465784e9195a127c16a82bb0570196864886281b6e27004fa0d27193a1bf45490cac195432046b905600acc17082ca059e0a5819e0257861b043218706e6836502aa10e86ea05f91b12116821005e10ec618d02a6846a0dc01d2026184c107e61b9039206b8194a1ca468e0ced197a32ec2d8060c07d42e405c48b6f16702c9037507860ef8334023606e80d8c1b980f70871117e07c414d84ee197832e41ef83f2⟩,
⟨1456,0x6eab4da0fe07e03e41c20c005001a80cc05a02000e805c02800e006402c010,70,0xf00c81b4c00a413c855f08b401b843001621404164450901b9036a1f506a509941756317063d8c7917b42f601d509400dd21b6864e079a194821543d403b50e5210201cf8cb41b9213a00238c90093e1e5800a0d260908295867201a019021bf46a186351b8832ec65e8d3b1abe0a1c40281ee10e222fc0f8829b09dc06c865e0cb9⟩,
⟨1505,0xdebed43539a6d07903a81cc0e407082c014009104702200fa0710360198020005,12,0x10c006e42af8ba91ba431e43688a6d0d6a06c865e0cb9⟩,
⟨1505,0x37afb50d7a6b234da0fc07c83d81d40e106c02c01520a6050024411c08804001f40e206601680a0020005,27,0x167830504af14701d042c887500fa831645d58c7c18f62f6c5ed03aa128017841f9875c17120fa849b0d6d197a372465e0cb9⟩,
⟨1505,0x37afb22d368c2c1f80f907b03c01d40e106c02c01520a6050024411c08804001f40e406601680a0020005,37,0x60a0b3c28e02c887500fa831645d58c7c18f62f6c5ed04af07540fc436889400dd21b6864c07240bc2327465287291b923240676875c036432f065c8b8907d41bf41f90936⟩,
⟨1720,0x6f5f647a9cd368c6c1f20f207203841600a9053028012208703e81c80e206c03300a0020005,18,0xd80c061756157c63e8c7b1ba41b445ee0bda1afa0ea864e8940194a3398394879a⟩,
⟨1720,0x6f5f647a9cd368c6c1f20f607083601600a9053028012208703e81c80e206c03300a0020005,17,0xc7c18b206bc3a8093a0abe374836886b615462a1035c075c193c24d86b6879a⟩,
⟨1720,0x37afb23d7b69b46360fc07c83d81c20d805802a414c0a0048823810e08003e81c80e206601680a0020005,33,0x60b0b3c28e02c907500fa831645d584af18f831ec3688bdb17b435f41d50c9d1280329467307291a3832f435c03f30eb82e241f509361ada1e683060d25⟩,
⟨1505,0x1bd7d368c2c1f80f907b03c01d40e106c02c01520a6050024411c08704001f40e406601680a0020005,13,0xd440db635f464c87240d7032446928cc60bc21bf41f9079a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 6 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 6 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨121,0x6f5f4dda6d08083e41c20a004f01fc0fa06602f010007c03a01680a0038010,53,0x79114826244c584cb17560ff05f50c7b18f22f685ec07190754130454607480bc21e6842a87a8076a10201cf8cb409d0005424f87960028121067201a01902350c31a8dc4100a07b843888bf03e20a6c27709b214ce29a85240a6b07be13105c8078f⟩,
⟨1505,0x37ae0f907903a81c20d8067832418c0a0048821c0d804801e00b4048010,10,0x998162087406d86a5071f0f521e6c1fa09e7⟩,
⟨1720,0xd6565dc1800a802000e805001c,16,0x9d232d424f83b4056e32b016a8caa053622fc2770cad076632cc65b04ed⟩,
⟨3302,0x1bd7d37e5204960fe07e03e41d40e106c028013c09104001fc0fa07103301800bc05a01f00b4032010,60,0x406111413c898108b416502cf060b1922351c32d08d00d1e30d061604c118f631e42e90c0418041700509055d0bc21e6c43009f60f9c19e03b18560095e12c86e906d10db635f464e86fd07e42e241f5060c07e632943948d1c1a4a33b465e8cbb09882e403cb004700b6005040288bf⟩,
⟨3366,0xdebe9bf2900fe07e03e41c20d806002a014009e04001fc0fa07103301800bc05a02000f807402d0140070032010,20,0x9d2127c202899c12cc33980d006b8076a07c414d84ee07be18306928ced197a32ec2620b90⟩,
⟨3396,0x6b2b2ee0db060010007401c,11,0x32d465784e9195a127c16a82bb05700a6c45f84ee⟩,
⟨142,0x1bd7d37e5201fc0fc07c83c01d40e106c030014009e04001fc0fa06603001780b404001f00e805a02800e006402c010,65,0x8e107c08e8212843a131629001d706d317c62ecc5ee8c7918fc30086038ce113ce17002e907190a22324432d0d440f441f382b007c31ba41b4436d8d7d1b7c068064e8ce60dfa0a1c0f8829b10e20fd030603f3194a1ca468e0d2519da13105c80796002a005040288bf09dc24d869307241a7032f465d83f2⟩,
⟨942,0x1acad4e83b01d00dc06c03401940c9050024410e048016804001a005,12,0xf5e15740db0c03175431e8607858f0b2400e40b1079b⟩,
⟨1297,0xd7b6b2b53a19c07c83d414009d04881f40ba01c,10,0x2c9059e1024182c1690a381122268865e8678⟩,
⟨142,0xdebe9bf2900fe07e03e41e00e106c030014009e04001fc0fa06603001780b404001f00e805a02800e006402c010,73,0x53106b2181c444861c086a21ac2608a3f0e901d40288868f1786316461a8c7c035e10e809983ae0f36218049d0678034015802578c9105ae32a86e906d114ac339065606b6152428045470a8114ee023849b0d2600b61e5800a01f10536201443888bf09dc1d701fa0b8907d418301f987241a700fc86660ca50e5234706928ced197a32ec2620b90⟩,
⟨431,0x3595979060010007401c,14,0x2748cb5093e32bc15b8cad05ac32ac14d88bf09dc32cc65b04ed⟩,
⟨1505,0x37afaf6d3783f81f20f007503841b00a9050024410e08003f81f40cc05e01f00b4050010,29,0x5e10b801f382e905601b9e374800983ea0c180fcc3920d380db61b441b30d7d193a1bf41f90ca50e52347069284c4172033b465e8cbb⟩,
⟨3302,0x6b2b4de1e00ef07201fc0e807383841b80da06c02a414009e04881800bc048,8,0xcf8274c4eb068f0aba1f884300560⟩,
⟨121,0x2020f9070808403e019,97,0x7480ea008d451c00b904fa18e03058d8901980d486e9057119cc30b462b0c32180431e863c87910f2017840de01af0cf012bc1b306d10da41b6c6be8dbe193a1bf46488a920cb424d86560d440d7032a8640808e194a1ca41f98d1c0c181c906928d3819da32f465d807909880fa85c80b890f0c1df066805b008d804ac1f903df075a00fc5358a4814d4299c4d9078f063a0d4013a01c004e008ec15402a6054a061840282aa03dc21c445f81f1053613b8139875c⟩,
⟨142,0x7103380f807002f014809001c008,10,0x63a8af302d403401dd041406fe10601e683ca⟩,
⟨299,0x1b22cd265dc1ac0d404d816803801b,10,0x68f0cbc192032e432d0cb2057032b016a8caa⟩,
⟨431,0x10007c83941b00b805802a4110028,2,0x48583ac⟩,
⟨940,0x6c8b58e0f3,2,0x68c0dc9⟩,
⟨941,0x3f01a808003e41d00d805c02c0152088,4,0x122e1d446b5075c⟩,
⟨1132,0x6c8b4dc24b06b0350150028,7,0x34786480cbc19c832e46a403b6⟩,
⟨1456,0xdd56c8c0e4066,13,0x6fd0d98327435b06db150829e854807291948331c6660ccf⟩,
⟨1505,0x3c019008003841b00c9058028013a09b048821c0c0010,5,0x81b03701a403cd8860⟩,
⟨3300,0x3f010007c83cc1b00b8,4,0xea62a90551875c⟩,
⟨3302,0xd3767404960c105880e8050010,9,0x3b11910068024f8caa090832b00f8829b⟩,
⟨3366,0xdd56b1c1e6066,3,0x16c01d6072f⟩,
⟨3442,0x4a00ce0300148064010005,6,0x1c900d100a201681e68278⟩,
⟨3530,0x6b2b3a397705602a013603a01600a003801b,9,0x49f056e322416a8cb6195a0e6c1d983dd⟩,
⟨1252,0x2000ff07c83d01b00c105b82c0140040,9,0xc7e17ea316c2720753130c26343ae098f⟩,
⟨3535,0xd6565dc1820bd05600e805801c,8,0x196c0f6c6448cad093e0b544cb88d5⟩,
⟨3536,0x3649ac902d0164092019,3,0x362413e827c⟩,
⟨3326,0x7c02000f10758384182091,2,0x67f0728⟩,
⟨3542,0x19d012586401c20cd0580280110010,13,0xd0b10c606803cb0c81195432b00f7087103e20a6c40288bf⟩,
⟨3543,0x24b07903a81cc0e406b035015c0ac,11,0xaec43587fe18f831ec5380a6f0536201443888bf⟩,
⟨3544,0x92c38010006082ec1700a0,4,0x1a6623304cb88bf⟩,
⟨2387,0x69bb3a20b601d00b0052027,4,0x8b20df84a98a44⟩,
⟨1840,0x1b25ce883c81d6066,5,0x73019861b7069b8a81⟩,
⟨3545,0x6c97593ac7,3,0x349469d0ced⟩,
⟨3341,0x69033fa0eb05b02b8052027,4,0x6fc11642028d0d⟩,
⟨3384,0x3593ac707903c01cc0e403501a40cc029,9,0x6b619980f2065287240e5234e069d0ced⟩,
⟨3546,0x37afb50d6569bc1f20e903e81c40cc005,10,0x2b00dd213ec1b3436886db1afa33b465e8cbb⟩,
⟨3547,0x1b25d63e7441d4066,13,0x7291508329439906dc193a327837e8d64197632f46ec8cc8⟩,
⟨5,0x652000c004,2,0x98005⟩,
⟨3,0x1976045002800c004,2,0x98003⟩,
⟨1303,0x1c407203501980c5,2,0x2988517⟩,
⟨1301,0x1c407203301900c5,2,0x2988515⟩,
⟨1300,0x1c406a03301900c5,2,0x2988514⟩,
⟨1302,0x1c407203501900c5,2,0x2988516⟩,
⟨861,0x22207202b01500a5,2,0x1b7835d⟩,
⟨859,0x21c07202b01500a5,2,0x1b7835b⟩,
⟨860,0x21e07202b01500a5,2,0x1b7835c⟩,
⟨862,0x22607202b01500a5,2,0x1b7835e⟩,
⟨864,0x22e07202b01500a5,2,0x1b78360⟩,
⟨863,0x22c07202b01500a5,2,0x1b7835f⟩,
⟨483,0x20a01d00d8066012,2,0x22501e3⟩,
⟨1155,0x2f008003c81d80d0058,2,0x3ae0483⟩,
⟨18,0x28806402a013008a004,2,0x2988012⟩,
⟨1914,0x3f810007e83e81d80dc,2,0x3be877a⟩,
⟨2,0x12408a009002800c004,2,0x98002⟩,
⟨617,0x3300d8050026412c088,2,0x1438269⟩,
⟨17,0x288054026012008a004,2,0x2988011⟩,
⟨1200,0x2f808003e81e80d805c,2,0x3be84b0⟩,
⟨1333,0x38c0e606b033818e086,2,0x2a70535⟩,
⟨320,0x3180cc056027011a00c,2,0x4010140⟩,
⟨317,0x3180ac04e024011a08a,2,0xb1013d⟩,
⟨1084,0x43c0f205d02d8166032,2,0x439843c⟩,
⟨221,0x3100c80540260120089,2,0x8280dd⟩,
⟨1367,0x3f010007c83d81d00d8,2,0x3ae0557⟩,
⟨938,0x3500e805802a414c088,2,0x1e683aa⟩,
⟨1334,0x38c0e606b03381900c7,2,0x2a70536⟩,
⟨890,0x34c0e605b02b814e086,2,0x1cb837a⟩,
⟨892,0x34c0e605b02b81500a7,2,0x1cb837c⟩,
⟨1102,0x2ec07803b81980ac036,2,0x396044e⟩,
⟨1565,0x2ec07e03c01dc0cc056,2,0x396061d⟩,
⟨1105,0x2ec07e03c01dc0cc036,2,0x3960451⟩,
⟨1103,0x2ec07e03b81980ac036,2,0x396044f⟩,
⟨1104,0x2ec07e03c01dc0ac036,2,0x3960450⟩,
⟨280,0x2940ca02d013809600a,2,0x2c18118⟩,
⟨278,0x2940ca02d013009600a,2,0x2c18116⟩,
⟨134,0x28c06602b012008e006,2,0x2a70086⟩,
⟨133,0x28c066027012008e006,2,0x2a70085⟩,
⟨1335,0x28c06602b0138090047,2,0x2a70537⟩,
⟨135,0x28c06602b013808e006,2,0x2a70087⟩,
⟨132,0x28c056027012008e006,2,0x2a70084⟩,
⟨1307,0x28806402a0130090045,2,0x298851b⟩,
⟨277,0x2940ca027013009600a,2,0x2c18115⟩,
⟨219,0x3100c80540260112086,2,0x8280db⟩,
⟨527,0x4380d404e026012a092,2,0x113020f⟩,
⟨528,0x43c0d404e026012a092,2,0x1130210⟩,
⟨529,0x4440d404e026012a092,2,0x1130211⟩,
⟨1083,0x4340f205d02d8166032,2,0x439843b⟩,
⟨1401,0x3940da067032c11404a,2,0x5008579⟩,
⟨218,0x3100c80540240112086,2,0x8280da⟩,
⟨217,0x3100c804c0240112086,2,0x8280d9⟩,
⟨216,0x3100a804c0240112086,2,0x8280d8⟩,
⟨889,0x34c0e605b02a014e086,2,0x1cb8379⟩,
⟨888,0x34c0e605702a014e086,2,0x1cb8378⟩,
⟨887,0x34c0b605702a014e086,2,0x1cb8377⟩,
⟨318,0x3180cc04e024011a00c,2,0x401013e⟩,
⟨319,0x3180cc056024011a08a,2,0xb1013f⟩,
⟨1332,0x38c0e606b032018e086,2,0x2a70534⟩,
⟨1331,0x38c0d6067032018e086,2,0x2a70533⟩,
⟨1085,0x4440f205d02d8166032,2,0x439843d⟩,
⟨1086,0x4500f205d02d8166032,2,0x439843e⟩,
⟨1087,0x4580f205d02d8166032,2,0x439843f⟩,
⟨1088,0x45c0f205d02d8166032,2,0x4398440⟩,
⟨1399,0x3940ce066032c11404a,2,0x5008577⟩,
⟨1400,0x3940da066032c11404a,2,0x5008578⟩,
⟨531,0x4540d404e026012a092,2,0x1130213⟩,
⟨532,0x45c0d404e026012a092,2,0x1130214⟩,
⟨530,0x4500d404e026012a092,2,0x1130212⟩,
⟨13,0x40806401600a004a004,2,0x1b7800d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 6 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 6 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨14,0x40c06401600a004a004,2,0x1b7800e⟩,
⟨15,0x41406401600a004a004,2,0x1b7800f⟩,
⟨16,0x41c06401600a004a004,2,0x1b78010⟩,
⟨481,0x4040b201d00d8066012,2,0x22501e1⟩,
⟨482,0x40c0b201d00d8066012,2,0x22501e2⟩,
⟨484,0x4200b201d00d8066012,2,0x22501e4⟩,
⟨485,0x4280b201d00d8066012,2,0x22501e5⟩,
⟨486,0x42c0b201d00d8066012,2,0x22501e6⟩,
⟨131,0x24c06601b00b804e006,2,0x1cb8083⟩,
⟨130,0x24c06601b00a004e006,2,0x1cb8082⟩,
⟨129,0x24c06601700a004e006,2,0x1cb8081⟩,
⟨128,0x24c03601700a004e006,2,0x1cb8080⟩,
⟨893,0x24c06601b00b8050027,2,0x1cb837d⟩,
⟨1886,0x7e81fc0fb079036817407a,2,0x548875e⟩,
⟨1885,0x7e81f80fb079036817407a,2,0x548875d⟩,
⟨1172,0x5e80fc07c03d81a80b403a,2,0x3968494⟩,
⟨1174,0x5e81f407e03d81a80b403a,2,0x3968496⟩,
⟨1173,0x5e81f407c03d81a80b403a,2,0x3968495⟩,
⟨1618,0x5e81f407e03e01ec0d405a,2,0x3968652⟩,
⟨1810,0x7b81fc0ef073033815c06e,2,0x5478712⟩,
⟨1809,0x7b81e00ef073033815c06e,2,0x5478711⟩,
⟨1812,0x7b81fc0f0077839815c06e,2,0x5478714⟩,
⟨1811,0x7b81fc0f0077833815c06e,2,0x5478713⟩,
⟨1887,0x7e81fc0fc07d83c817407a,2,0x548875f⟩,
⟨656,0x6f5c0f403e01e00ec06401a,2,0x2558290⟩,
⟨1801,0x7b01f80f0076839015806c,2,0x5470709⟩,
⟨1800,0x7b01f80f0076833015806c,2,0x5470708⟩,
⟨1798,0x7b01e00ed072033015806c,2,0x5470706⟩,
⟨599,0x4800c00400108078038018,2,0x1a80257⟩,
⟨710,0x5700f805d02d015009801c,2,0x33c02c6⟩,
⟨265,0x4680b403a00f0070036012,2,0x8e8109⟩,
⟨269,0x46813405a01d007803600a,2,0xf8810d⟩,
⟨666,0x6681b40ba04f026c12401a,2,0x402829a⟩,
⟨664,0x6681b409e04e026c11401a,2,0x4388298⟩,
⟨665,0x6681b40ba04e026c11401a,2,0x4388299⟩,
⟨663,0x66817409e04e026c12401a,2,0x4028297⟩,
⟨2042,0x6681b40ba04f027013608a,2,0x43887fa⟩,
⟨419,0x4800c00400108070030010,2,0x1a801a3⟩,
⟨420,0x4800c00400108078030010,2,0x1a801a4⟩,
⟨418,0x4800c002100f0070030010,2,0x1a801a2⟩,
⟨300,0x4700b803c010007403400c,2,0x176012c⟩,
⟨294,0x4700b803c00e806802800c,2,0x1760126⟩,
⟨1153,0x5e00f207603a01a00b0038,2,0x3ae0481⟩,
⟨651,0x8180f403e01e00ec06401a,2,0x255828b⟩,
⟨650,0x8080f403e01e00ec06401a,2,0x255828a⟩,
⟨1228,0x6f81fc0c005f82e816c0ae,2,0x26b84cc⟩,
⟨1223,0x5f810007f03d01d80dc03e,2,0x3c384c7⟩,
⟨1217,0x5f810007f03b01b80bc03e,2,0x3c384c1⟩,
⟨1221,0x5f810007f03d01d80bc03e,2,0x3c384c5⟩,
⟨1216,0x5f80fe07a03b01b80bc03e,2,0x3c384c0⟩,
⟨1226,0x6f81fc0c005f82e815c09e,2,0x26b84ca⟩,
⟨652,0x8300f403e01e00ec06401a,2,0x255828c⟩,
⟨653,0x8400f403e01e00ec06401a,2,0x255828d⟩,
⟨654,0x8500f403e01e00ec06401a,2,0x255828e⟩,
⟨1055,0x5c010007103701b00a0030,2,0x394041f⟩,
⟨209,0x4a00d003801800a4048008,2,0x1e680d1⟩,
⟨849,0x4a00d003801800a404c024,2,0x1e68351⟩,
⟨210,0x4a00d003801800a404c008,2,0x1e680d2⟩,
⟨207,0x4a00d00300148098048008,2,0x1e680cf⟩,
⟨206,0x4a00700300148098048008,2,0x1e680ce⟩,
⟨1061,0x6c01e00c005882b8158090,2,0x21d0425⟩,
⟨1059,0x6c01e00c005882b0150090,2,0x21d0423⟩,
⟨190,0x4400600200088038018008,2,0xf000be⟩,
⟨193,0x4400a00300100044018008,2,0xf000c1⟩,
⟨1062,0x6c01e00c005882b81580a8,2,0x21d0426⟩,
⟨1056,0x5c010007103701b00d0030,2,0x3940420⟩,
⟨1057,0x6c01800b105702b0150090,2,0x21d0421⟩,
⟨1058,0x6c01e00b105702b0150090,2,0x21d0422⟩,
⟨1928,0x8002020fc07c03c01c00c0,2,0x3c78788⟩,
⟨1933,0x8002020fe07e03e01e00e0,2,0x3c7878d⟩,
⟨1930,0x8002020fe07e03c01c00c0,2,0x3c7878a⟩,
⟨1929,0x8002020fe07c03c01c00c0,2,0x3c78789⟩,
⟨1932,0x8002020fe07e03e01e00c0,2,0x3c7878c⟩,
⟨1923,0x7f82000ff07d03d81dc0be,2,0x3c38783⟩,
⟨1861,0x7d81fc0f807b839816c076,2,0x5520745⟩,
⟨1860,0x7d81fc0f807b835816c076,2,0x5520744⟩,
⟨1862,0x7d81fc0f807b83981ac076,2,0x5520746⟩,
⟨1931,0x8002020fe07e03e01c00c0,2,0x3c7878b⟩,
⟨1158,0x5e010007903b01d00d0038,2,0x3ae0486⟩,
⟨1416,0x5700f806002e81680a804c,2,0x33c0588⟩,
⟨366,0x6f5c0dc03e01800bc04c00e,2,0x20c016e⟩,
⟨365,0x8580dc03e01800bc04c00e,2,0x20c016d⟩,
⟨363,0x8380dc03e01800bc04c00e,2,0x20c016b⟩,
⟨361,0x8080dc03e01800bc04c00e,2,0x20c0169⟩,
⟨362,0x8300dc03e01800bc04c00e,2,0x20c016a⟩,
⟨364,0x8500dc03e01800bc04c00e,2,0x20c016c⟩,
⟨301,0x8100d803c01800b404800c,2,0x1fa012d⟩,
⟨302,0x8180d803c01800b404800c,2,0x1fa012e⟩,
⟨303,0x8300d803c01800b404800c,2,0x1fa012f⟩,
⟨304,0x8380d803c01800b404800c,2,0x1fa0130⟩,
⟨305,0x8500d803c01800b404800c,2,0x1fa0131⟩,
⟨306,0x8580d803c01800b404800c,2,0x1fa0132⟩,
⟨307,0x6f5c0d803c01800b404800c,2,0x1fa0133⟩,
⟨854,0x8380e806c0340194088024,2,0x3690356⟩,
⟨12,0x85812805400e006002a004,2,0xf7800c⟩,
⟨11,0x82812805400e006002a004,2,0xf7800b⟩,
⟨10,0x81012805400e006002a004,2,0xf7800a⟩,
⟨662,0x6f5c0f405e02e016c09401a,2,0x3320296⟩,
⟨551,0x4780bc03e010007c034016,2,0x18e8227⟩,
⟨1658,0x5f810007f03d01d80dc05e,2,0x3c3867a⟩,
⟨292,0x4400a0030010004401c00c,2,0xf00124⟩,
⟨196,0x4400a0030010004401c008,2,0xf000c4⟩,
⟨1054,0x5c010007103701a00a0030,2,0x394041e⟩,
⟨1052,0x5c010007103601a00a0030,2,0x394041c⟩,
⟨1504,0x5c010007103701b00d0050,2,0x39405e0⟩,
⟨750,0x4f808003f01d00d805c01e,2,0x26b82ee⟩,
⟨1013,0x4f80fc04001f80e806c02e,2,0x26b83f5⟩,
⟨753,0x4f80fc04001f80e806c01e,2,0x26b82f1⟩,
⟨751,0x4f80fc03f01d00d805c01e,2,0x26b82ef⟩,
⟨886,0x6f5c0ec06e034019c08c026,2,0x3740376⟩,
⟨882,0x8280ec06e034019c08c026,2,0x3740372⟩,
⟨881,0x8080ec06e034019c08c026,2,0x3740371⟩,
⟨884,0x8500ec06e034019c08c026,2,0x3740374⟩,
⟨1241,0x60010207e03c01c00c0040,2,0x3c784d9⟩,
⟨1243,0x60010207e03e01e00c0040,2,0x3c784db⟩,
⟨752,0x4f80fc04001f80e805c01e,2,0x26b82f0⟩,
⟨1920,0x7f82000ff07b03b81bc0be,2,0x3c38780⟩,
⟨1921,0x7f82000ff07d03b81bc0be,2,0x3c38781⟩,
⟨930,0x5a00f00690330190090028,2,0x37d03a2⟩,
⟨762,0x67817c0a004f826812c08e,2,0x18e82fa⟩,
⟨764,0x6781bc0be04f826812c08e,2,0x18e82fc⟩,
⟨767,0x6781bc0be050027c13408e,2,0x18e82ff⟩,
⟨619,0x6601b00b8050026412c094,2,0x143826b⟩,
⟨616,0x6601b00b80500264128088,2,0x1438268⟩,
⟨615,0x6601b00b804c8258128088,2,0x1438267⟩,
⟨920,0x4c00e004001880b8058028,2,0x21d0398⟩,
⟨7,0x42009002800c0040012004,2,0x828007⟩,
⟨8,0x43011804c016004001a004,2,0x8d0008⟩,
⟨1,0x65e012008a008002800c004,2,0x98001⟩,
⟨421,0x4800c00400108078038010,2,0x1a801a5⟩,
⟨0,0x420090028008002400c004,2,0x828000⟩,
⟨424,0x4c00e004001880b0050010,2,0x21d01a8⟩,
⟨425,0x4c00e004001880b8050010,2,0x21d01a9⟩,
⟨426,0x4c00e004001880b8058010,2,0x21d01aa⟩,
⟨417,0x48008002100f0070030010,2,0x1a801a1⟩,
⟨1824,0x7c02000f107703a01a00b0,2,0x3940720⟩,
⟨1826,0x7c02000f107703b01d00b0,2,0x3940722⟩,
⟨1825,0x7c02000f107703b01a00b0,2,0x3940721⟩,
⟨1822,0x7c02000f107603a01a00b0,2,0x394071e⟩,
⟨981,0x8701d80bc05802b414808c,2,0x1fa03d5⟩,
⟨1368,0x7201b00d00648318188088,2,0x2bb0558⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 6 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 6 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<56 then (if page<28 then (if page<14 then (if page<7 then (if page<3 then (if page<1 then 0x6800cc0190755075c0f40018002f005c00b4016002b005400a40140027004c00940120023004400846b8001f1b9835c86e884e11abc007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280040009000e34f000280cc000c041c0020003000418a40008000 else (if page<2 then 0x19fa3748037806e00da01b0035806a1a1e01a46ca806100c0017c02f005d00b8016c02d002019f4016402c005700ac01486cb8a2e00a2155435a0cda00a0013c026804c009601280248048008e011831c80450088010c0210040007800ec6b88d5b1ae836402ae007e007400e401c0037006c00d466a8d59 else 0x15c02b405600ab015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011a0230045808a011202200438086010a021004180820102020003f8d4900fa01f003d807a1b3201dc03b007500e801cc0390cdb1bb4339c0388070)) else (if page<5 then (if page<4 then 0x1a637540690d4000cc371c6e30d2b01a2372006800cf019c35bc6ba8d9e1b4e03340de8cdc1b26032c0208d2906b436f406500c919bc34d423e8dc30190031c0630cd1018a023806200c307ec36a466b80c119b0030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2016234a005800af else 0x22c045c08a8114022604480888110021e0438086810c021604280840106020a041008181020202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007986fb01e403c4078005401de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e00d701ac361806a80d4) else (if page<6 then 0x2ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143028405040a0013e027804ec6d5013a027204e009b8136026a04d00998132026204c0097812e025a35a0096012a025204a00938126024a36e80920cd4024604880908120023e047808e811c0236046808c0119 else 0x32606480c88190031e06380c6818c0316367c0c501890310061c0c301850308060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb01751b9a05d00b9817202e205c00b7816e02da05b00b5816a02d205980b401671a7e05940b2016302c405840b0015f02bc05740ae015b02b405640ac0157))) else (if page<10 then (if page<8 then 0x39608380e501c90390071c0e301c50388070c0e101c1038006fc0df01bc037637580dd01b9037006dc0db01b51a8c06d06a50d0c1a1617840d88831036006b80d681ac035603080d50ce6035206a00d381a6034a34400d201a3034406840d00cf5033e06780ce819c033606680cc8198032e06580ca8194 else (if page<9 then 0xf66323803c01fc03f607e80fc8d551aac35500fc01f703ec07d40fa01f303e407c40f801ef03dc0bb40f681ec03d607a80f481e803ce078c0f301e503c807880f08da8009c361008481e003be07780ee81dc03b607680ec81d803ae07580ea8d5d03a8074c0e901d103a0366c0e781ce039a07306a28264 else 0x48008fc11f023d047808ec11d0239047008dc11b0235046808cc1190231046008bc1170c93045a34f4116022b045408a41140227044c0894112022304440884110021f043c36e010e821c0436086810c8218042e085810a820d0418082c10502090410081c10302050aa4080c1010201040007fc0ff01fd)) else (if page<12 then (if page<11 then 0x4ea01e413a02730ea409c8138827019de09bc137026d04d809a86d20d1119d409981328d6719d033c06d9026304c409846d0826004be097812e8d0000a633b812e025b04b4096412c02571a32350812b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241 else 0x5560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c025635e86bd8dca1a82368814d829a052e0a6414c0296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a00191827f04fc37406d3027d04f809ec13d027904f000fc13b8276) else (if page<13 then 0x5be0b7816e82dc05b60af86b482d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05983630165851105940b2416402c7058c0b1431a8d441b9e0b1016182c205820b0015f86b8057a346868d8d4e19d235f06d802bc05760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac else 0x6400c7c6c28d78063c0c7427f831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fc0bf46c582f905f00bdc17b02f505e80bcc17902da05e20bc017782ee05d80bac17502e905d00b9c17302e505c80b8c17102e1)))) else (if page<21 then (if page<17 then (if page<15 then 0x6ac0d641ac035706aa0d501a98352040833641a88350069e0d381a6834c069636b01a5034906900d1c1a3034506880d0c1a10341068036b419f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a35b0196032b06540ca419403271a9835981928064064836e41910321 else (if page<16 then 0x7380e6c1cd0dcb073235446dd8398072e374c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c303851a1a0e101c1838207020e001bf837e12a60df41bd837606e80dc81b8837506e634581b8036f06dc36ac1b6836c06d60da81b4836806ce0d981b2836406c60d881b08cf9 else 0x1b1c1d386a68dbf079e0f3866f8a441b9c0f341e603cb079434e01e483c8078c0f141e203c307840f041e003bf08340ef81dd83ba07720ee01db83b6076a35201da03b308d80ec81d883b0035e0ebc6b683ab07520ea06b983a719f80e986e103a507480e8c1d103a1074035846c8839f073c0e746a80d92)) else (if page<19 then (if page<18 then 0x81610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f81a8635d86de03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c68e83de07ba0f701ed83da07b20f601eb83d61a6c0f501e983d207a237146c683bc else 0x89a334c226044b089411246c38448088e1118222844408861108220043f087c10f421e043b0882334821d0439087010dc21b0435086810cc2190431086010bc217042d085810ac21504290850109c210041f083c107420e041b0832106020b8416082a10502098412082234f82758410081e1038206840c) else (if page<20 then 0x1b801240247848e091a1230245848a091212202438486090a1208240848008fe11f823d847a08f211e023b847608ea11d0239847208e211c0237846e08da11ac235046908d0119c233046519ee00f4232046308c41184230045f08bc117422e045a08b2116022b845608aa1150229845208a21140227844e else 0x99e133826684cb0992132026384c6098a131026184c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1095e12b82568d5308b6369469504ab095412a425404a7094c129469684a40946128825084a0093e127824e849c0936126824c8497092c125424a04931b882a482490491))) else (if page<24 then (if page<22 then 0xa08140c28105010a0013f827e84fc09f613e827c84f81a0a13dc27b04f509e8352c2798d0909e413c427804ef09dc13b427604ea09d213a025604e709cc139469084e31a14138868a84e400d033581700d070fac33d827004df09bc137426e0db609b6136826c84d809ae135826a84d409a6134826884d0 else (if page<23 then 0xa9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c1af2146c28d05190a30144c2890cf80a20143c287050d0a18142c28505090a10141c2830505 else 0xb0a16102c185820b0216002bf857e0afa15f02bd857a0af215e02bb85761aca15d42ba05730ae415c46d985700ade33fc2b7056d0062340c2b6056b0ad435dc2b485680ace15982b285640ac615882b085600abe157838f855d0ab615682ac855619c215506db8db40aa615442a80d6e0a9e15382a6854c)) else (if page<26 then (if page<25 then 0xb8617082e085c00b7e16f82de85bc0b7616e82dc83f70b7016dc2db05b50b6816cc2d905b10b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1636582c505890b1036282c38586 else 0xbfa17f02fd8d6b0c40362466e85fa0bf237506da85f80bee17d82fa85f40be617c82f88daf0be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c4) else (if page<27 then 0xc6418c4318062f0c5c18b4316062b00c4019c31506280c4e189831286240c461888310861e0c3e01541930d980c3a357030e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834305860a0c12182030386060c0a18106c40da01a5c180c30106010c0017fc2ff03c7077a34106710d2f else 0xce019bc337066d0cd819ac33506690cd0199c25806660cca33cc33206631ac0198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca634b032906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d090618ec31c06371b4618d831a0633))))) else (if page<42 then (if page<35 then (if page<31 then (if page<29 then 0xd5c1ab435606ab0d541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068f0d1c1a346ad068c0c781a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d0d470cf019dc33b06750ce819cc3390671 else (if page<30 then 0xdcc1b9437206e30dc41b8437006df0dbc34983980ddb0dba1b7036d86da0db21b6036b86d60daa1b503698ce30b601b4836886d00d9e33b036706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b91a7235f437486b71a041ad835a86b30d641ac435806af else 0xe4c1c946bf87240e46358838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0c1c1c38287041ac836c43818dc11a101c0838087000dfe1bf837e86fc0df41be437c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd4349037406e7)) else (if page<33 then (if page<32 then 0xeba1d703ad875a0eb21d606a787570eac1d503a987510ea01d3c6cd074d0e981d2c3a50d9c0e921d206898cf10e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e6635483990ce50e62357c69d072f0e5c1cb4396072b1a4a1ca869d863a0e5236503940727 else 0xa6a14d0299837a06f20de01bb803e0f2c1e543ca07930f241e443c800db01b4036406c078f0f1c1e1c3c307850f081e083bf877e0efa1df03bd8d201a021de43bc07770eec1dd43ba07731a2e1dc83b88d7e1a3e1dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e) else (if page<34 then 0x9841f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b519e41ed03d907b10f6035603d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e600d98797 else 0x100a360840208031004200440007ff0ffc1ff43fe0d060ff41fec09f813d0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba03743ee07db0fb41f643ec07d71aae15601d68065075435a81348d9d04d0099c3ea87d4))) else (if page<38 then (if page<36 then 0x108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190830105e20b8416882c05fe0bf017d82fa105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a88141026204840888101b5c203c407080d10180f54405880a101220204038806 else (if page<37 then 0x10e221c0437886e10da21b0435886a10d221a010a021304240844108020f10ce2198432886410c62188430886010be217867f085d10b8216c42d085910b033ec42b885610aa2150429849810a42144428084f109c2134426084b132a21284248848108e109421204230844108442308451088210c4210841 else 0x115a22b045588aa115233ac45408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a08931a4622484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f621e813588791a2421e043b887610ea21d04398872)) else (if page<40 then (if page<39 then 0x11d223a047388e611ca239047188e211c223802650d3111be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc119623286c788c91190231c46308c51188230c46108c11180360c45f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae else 0x1240247c48f091d1238246c48d091912300df048b8916122a2450489891212222440487890e121a2430485890a12120d801af835e06ba0d701ad8908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a8d331bb023d047988f211e223c047788ee11da23b047588ea) else (if page<41 then 0x12ae2558266095512a825484a88d3212a0253c698094e129a253069a094b129425244a40947128c25144a20943128434886b18dd71b7c25044a0093f127c24f449e093b127424e449c0937126c24d449a09331a2824c84988930125e24b8496892c125624a849484261250249c49309251248248c4910921 else 0x132226404c7898e19c836004c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a839107210e401c784b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac8958)))) else (if page<49 then (if page<45 then (if page<43 then 0x138c27144e209c3138427044e009bf137c145828a8514137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c03c6078b0f141e243c409af135c26b44d609ab135426a44d409a7134c26943c189a40f021e004d189a2134226804cf899e090826744ce099b133426644cc0997132c26504c98992 else (if page<44 then 0x1404280450009ff13fc27f44fe09fb13f427e403189f813ee27d84fa89f413e636044f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d10a6c27404e789ce139a27304e589ca139227204e38517 else 0x148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145a34785160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a03)) else (if page<47 then (if page<46 then 0x14fa29f053d8a7a14f229e053b8a7614ea29d05398d270cf229c85388a7014de29b85368a6c14d629a85348a6814ce29983c68a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b01de852b8a5614aa29505298a5214a229405278c92149c29345260a4b149429245240a47148c29142ab8a43 else 0x156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7154c33d068e03ac1a3037245528aa4154633805510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0d37152a343854a0a9315222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e) else (if page<48 then 0x15ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7 else 0x166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be457c0af7))) else (if page<52 then (if page<50 then 0x16ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37 else (if page<51 then 0x176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b77 else 0x17ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7)) else (if page<54 then (if page<53 then 0x186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf7 else 0x18ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37) else (if page<55 then 0x197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b047c192a32506488c90191e32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c77 else 0x19a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc10c1833006768cbf036432f86ec8cbd197832ec65d0cb9)))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 28, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<3548) : wantedMask i=outRhs i := by
  by_cases hh28 : i<1792
  · by_cases hh14 : i<896
    · by_cases hh7 : i<448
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
        · by_cases hh5 : i<320
          · by_cases hh4 : i<256
            · have h := outPg192 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := outPg256 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases hh6 : i<384
            · have h := outPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := outPg384 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases hh10 : i<640
        · by_cases hh8 : i<512
          · have h := outPg448 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hh9 : i<576
            · have h := outPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := outPg576 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
        · by_cases hh12 : i<768
          · by_cases hh11 : i<704
            · have h := outPg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := outPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
          · by_cases hh13 : i<832
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := outPg832 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases hh21 : i<1344
      · by_cases hh17 : i<1088
        · by_cases hh15 : i<960
          · have h := outPg896 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases hh16 : i<1024
            · have h := outPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := outPg1024 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
        · by_cases hh19 : i<1216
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
            · have h := outPg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
      · by_cases hh24 : i<1536
        · by_cases hh22 : i<1408
          · have h := outPg1344 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hh23 : i<1472
            · have h := outPg1408 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := outPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
        · by_cases hh26 : i<1664
          · by_cases hh25 : i<1600
            · have h := outPg1536 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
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
  · by_cases hh42 : i<2688
    · by_cases hh35 : i<2240
      · by_cases hh31 : i<1984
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
        · by_cases hh33 : i<2112
          · by_cases hh32 : i<2048
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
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
      · by_cases hh38 : i<2432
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
        · by_cases hh40 : i<2560
          · by_cases hh39 : i<2496
            · have h := outPg2432 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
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
    · by_cases hh49 : i<3136
      · by_cases hh45 : i<2880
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
        · by_cases hh47 : i<3008
          · by_cases hh46 : i<2944
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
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
        · by_cases hh54 : i<3456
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
            · have h := outPg3520 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<3281, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank2547) j)) : ∀ i<3548, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
