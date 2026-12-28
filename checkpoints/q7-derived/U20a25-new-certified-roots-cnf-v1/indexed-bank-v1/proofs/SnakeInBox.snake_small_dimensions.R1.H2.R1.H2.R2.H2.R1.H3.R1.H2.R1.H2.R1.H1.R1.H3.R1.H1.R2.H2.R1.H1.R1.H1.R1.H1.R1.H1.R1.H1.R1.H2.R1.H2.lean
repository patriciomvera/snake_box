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
    let pair : Nat × Nat := if page<56 then (if page<28 then (if page<14 then (if page<7 then (if page<3 then (if page<1 then (0x3c01031c01030c010333d21c030c0d1c4c380b040a022d33b1040c04080601290f0a3f1b1d0308100133982c360a0c04030c3d090204b5328a431d14040f05070901060101061ad20202061ad102023c0102202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807021b028301804e1210010707410a02318a018040201818060214090818040315070201e0130c032d050301c137071011050235db7c0324042809100803713402082608020208070c090c0d021b02a2019940160a010f040b090b0201af260a0c1a05043793010603d2010603ce010603ca010603c6010603c2010603c02010030436bf401424070508040309010205020031be018602010183010101e0100807040201f008040341050103aa010503a6010503a2010503a03804032105010382010602f6010602f040380403110601018040201c0309060101804020100f0306070101c020100807050601338c04852010080604070132c2010204c50102018501021501020189010331ec018002030878020408010331e8067a0604050201c02018070302040700,419) else (if page<2 then (0x32d458281f30050236e30305071c44060110100202180103080802021c01030c0103040440030131b87710390f083c070132a420018040010f0f050c330a01018037091f081824070101c11e110f0321060101b11ab6020201b31ab50202400102200102319801c03008285a0907020801020420020133e504087418251f0701318a0180400f08211b0701318a0180410e08220602318a0180370a1f18011a08012d32cf018060170b2d0702318a0180410e082418070102e81f023f0406120303150a0136a01f40200107070703713e03230a0c010410090201f0080703045729040f05030d0702391f29240a2913050909030a1f240a290a0702050306070c0204b532ae38040105120106090236a01b043c071905170304140b01318a01801f2216220911080101b11ac6020201b31ac502024001023001020801020410020104b531eb1f241c1c0401170c0a023384502010370917091f090336bb043c0417210304050f0a010e01012f30871b028301804e121001460a0201e00b0c080339060233983c3003040c14300802318a7b085d01180603318a0180600117010e070232d05c643e0d050201c01b24030337241b0a0e09030c080201c02118060805020180572803050c060133e5040801c80402380102202002021801023001031010020208010233e5091728030185060333e50642030e770408050900,509) else (0x100102380103180802023e01031e0103060210030101c0201807050d06010c0101380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e0102380103180103080802020602020136d1010703900107038801070384010702fc40201008060107080002e8010702e4010702e0010702dc010702da010702d420100806010181070101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090101bb2518071105010180402018070503018040201e0404018040380305018060180601050c0701042c040802051d070202b1396c0a410203100a090201804020100f0503018040201e0404018040300305018060100e01050407010180402010080703070102ea48240a4102030407050a0202060e00018701865b32f6106c0c0b61090135f37003090318060236835b180c084806012d30b51b01ff0180520e0b051245050c00,386))) else (if page<5 then (if page<4 then (0x18070080703023c070102339f38018a2e0b0421080101c0300807031e060101b1102f0304502f050309101709080435ad7e12070920060535ad7e19090719060f08030e720e412906010509090301c00106700f030204300807050902018040300f040401c038020501f0080703021c0601318a7b083d2018060202eb33b5373f0a050632db01913f030707070504180a0102b301c020180106110701018040201807030e070101c11e1907140d060131b80180370c1d240602318a01804020180c0602318a0180600117010b07020180371808091f06031e621e411906010519090310570a0f1030270a0e050b0b032f33b142023c3b25070501804020180404018a1f43190401130705101f1206380302040709030180370a370106060301d04c3d1f2006010d10130901070c0704100301d907190402050602018040201f040401804038030501e0180703020c060101e0011806053309070101806019040205050708010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e601804020100e06070233b62f0208018e08111f080301c020100f040301cf1101100e050602018040201f040401804030030501e0100f03020406010a764019120f050901050202080d0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e010306022003010180780601050910120801300102202010070400,536) else (0x18070020401e0100e030301807c020141050103ac010503aa010503a4010503a20105039c010503980105300c022220300c02220901018040201c03110601018040201e04040180403c03050180601c02010908070101804020100e0105070101804020100c03030a0800018001011010020218010308084003012001035919fa02045b19f91e030308023e030120010310043c030138082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180802025c5a33940f12300e14050a020c0e0e04080710120140010308020e03014004020202020c0301083802022020020220180202300103101002023001031008080301400103200103211ab20204231ab11e02060501400103200402020202040904002c9401800201018060100807033e07010180601003050180610f0807050602018060100f0404018060180703023c080800,351)) else (if page<6 then (0x1001020420020102a432a302020818020110300202201002023c0410030140010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c0403014001032001031002020d040001c020100f040201c0300c0301810501018060100c03033e07012d32cf0180610f18060233d1611b0c0402018060100c03090602018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070136eb010603aa010603a8010603a2010603a00106039a01060398300c030918060133af02a007150410303b0908030904140e0101c0201c03030e060133aa6f1c0438191c0c08020180402003050180411f030501c708111c0309060201c0201f030401fc03030608050102ae01817e090305060101c020100f03020c070002a531b70187030101800101600101400101300101240101220101100101080101040101020b0200018070020401e0100c03410a0600,361) else (0x1001030208020204043803014001021001020220020108180201103002022020020208180202201002023e0210030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100103020e020f040001c020100e01057c070101c020100f040401c0201e030501c030020601e0100e0105047807012d30b51b01fd0180540c1001130a02018060100e01053c07012d30b71b01fd542c5d0310180a02018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603a8010603a6010603a00106039e01060394300e010918060101c70811071701110701018040201e01050c070131b2018040201e0a060201c0201e010905020180403e030501e01e0105040806010180400f140d030c030e090001800101700103101002027c01031c01030c044003010180010320023e0301200103100103040838030140200d0300,360)))) else (if page<10 then (if page<8 then (0x1030020230b801c038070355060320200202200103101010030140010320020e030140010320040c03012f8602ac7d043c1236070240010320080202020602020404081104002d31b902022f2d8604b30180040101c020100f03027c07012f8501bb01af141d1018070201c3041910030c09070201c020100f0306060201c020100f05050301c0201f030501c030020601e0100f0302047807010a01b60d040f0a10050a0a0a020289083007080505070201af121f03062f8501bb019f2404072f8501bb01c0031d100f0901770a015001901f090f191003020a0a27500d01018060100f03023c070132b601f00f050401261008390a0138019711071805083801a807090f19100f09013f0b02018060100f0505030180601f03050180700f0302043807010e01cf210105040505040146310c0101c0300f03021c0601019e2f85038a107712060201c0300f0306050201c0300f0504030180403f03050180700f03020418070101c0201f03020c060102a52dfe03a22071050201c0201f0306050201c0201f05040301c03f020501e01f03020408060131e67e0202318a1c03110c03090416025c1a02100e000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032008380f0400,477) else (if page<9 then (0x36960a3e050c2709010e050a02338d02ea5f0d330911031009010c3303020406020c040c0a01318a018708022f21180b0801018040201c0303060701318a0180370a1f180a07020180402018070302140800368f010135e1010132e301012f33f10201c10401018001016001014801014401014201012001010801010401010213020004b00180020133c80187020d0f030443080103a6010503a00105039e0105039801050394010503900105180402422018040242090103d0010402e4010502e2010502de010502d4010502d078020403a20105039e38040321050132d618061940021d070101c0201c02010912070001800101101040030120010310023e03012001031004020202023c030120010310080202020602020404380301202002023398670203301020030140010310021e030140010310041c0301348d01034001031008020202060202040418030136a94718110e01091508012f8503ea4010110500,356) else (0x204040301201e02023808020238010318010302060217040001c020180601057c070101c0201807040401c0201e030501c038020601e0180601050c7007013681010702c2010702bc010702ba010702b4010702b2010702ac601806011130070136a13607210119072108014001883601051c1e06041820400c05018040380601051c070101c00137070403018040380601110602018040380704040180403e0305018078020601c0380601050c10070101c0201e0105041607000180010160010108010204400201103002012801012401011e010110010130ff03e016370905013801023c0408030140010304020603013c010238080202040402014002021504002d2c890180030102b0571c0904043683010702c4010702be010702bc010702b6010702b2010702b060180403113007015b1206050403110309240a0136964803020c2709070436e3010603a2010603a00106039c0106039601060392010603903804060e10140700,363))) else (if page<12 then (if page<11 then (0x2018080301081801c00303400103200206030132ef40030504014001032004020202020419040030a201a21001c0012e01910701328a01027131e102022d31df018003012ed702f4407f0401308a01c0192c7b050133a5200e127105012ed701b3019f22371806022f8501b301c01709220e070201e0180703020c700701308a01c020030631b0180202021c18030c0a6f0b01029c0312131c041f030e0c640b0132c401b11e01c017181011010e025f0c01180708042907030e340902018060180703023c070102b5010b01b20d0f17180703020d39360b01050304030e1f030e4009020180601807030e060201e018070504030180601f03050180780703020c3007012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b012f85028b43250b370c02083f030608180e0102d0403807030e10070137040c04080703020c640c0b012f8503b479060401328801047331db047c040201c0201f0302040601329f037a030431d90c0804030c1f116c020103180d000180010103f0600201200102080102024002011030020104a82802014040020278010338082003010180010340010308041c03010180010340010308100202040c100301200103081802023e02080301400103200404170400,468) else (0x8180201403c020220200202600103201c02023e01031e02040301403e020220200202600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc611e0502018931bc206f10050201f95a31cb040d610e040c09024331dc020431df407d02011b060004b1010101c0201c03040301e01c02010978060101c0201e030401c03c02011170060136dd010602be010702b8010702b2010702ac010702a8601c02011130070136dd0106039c0106039a01060396010603920106038c010603883c0201091806012cd6067a030201cf27e20604bd06067406061a0a00018001011808400301338701f80a023c5f060320010308023e0301338701f80d3b5f050320010308043c030101f807050c1f05022001030801035b34ef02045b34ed01100402020e0202040c30030140010208200201021e02011010020133ac019f020208380202202008190400,345)) else (if page<13 then (0x40010204200201021e020110100201202004030104ac010201c03f146804024001032002021d0400328601027131dd02022d31db0180030101c0201c03030678070101c0201c03030e060201c020020601c11f1c03090503308601e01c030531a24206081006060401c0201f030501c03c020601e01c0303060870070101bb05201f126f060104892ed802ca0d1225021a02050f0e600d012c2d328101a30455030c1420410b010180601c0303063807010909101a2202430d3109010180601c03030e06020180601c0309050301e01f020501807c0303060830070101f731b7018024040102d3319c1b0180061e060102d331b6041172050302da010702d8010702d4010702d0010702ca010702c8403c03030e10070102d331b7186806120c07012f8504ad02022eef0390019d030231f920087b040231d9401003033299080873040202d32eac03e0030330ff02f0704d021c060003af0102202002023c01031c0402023e01031e010302020180030120010201807e010908130602040102024002011030020101f731b7061e015b2507014001024020020204010202201b0300,418) else (0x1807f020601c03f0302040503028a6060450308100701028b01c03f030f06092008002ed70390019c030101800101328108087204011e0240030133ad01fe0d355f050320010302043c0301200103020838030120010302100202040c020208083003013e0220030134e8437e0a080d060334ad018001850e0a23060201807e0102071b1d1f080102041c0301400103020818030140010302100202080810030120200202021e02030134eb3f0404397f050418090235ab601e2207190706020f011f0c0032b2010245328702021732850180030130b201c01d0a1706060301c0201e01050478070130b201bd062421050301c0201e01090870070101bd032718146d06010283111e0f01090503066a0a0130b201bd0624170613070230b201c32426040330b201c31d2804040f3003020418010504050a690c010180601e0105043807010180601f030501807e010504083007012a01b607090f05061e01090f26192a0e0101c03e01050418060101c03e01050c050201c03f020501fe01050408101e07000180010133af01fc0d375b05031c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e02020808301d0400,449))))) else (if page<21 then (if page<17 then (if page<15 then (0x39a010635f3010702b4010702b0010702a6010702a2010702a0700804032120070135f36403090804031019180a0102cd3e0503092709010e090201c0270901080605070101c0300807030224070001800101308401e00718050c2d4008010180010320023e0301018001032001032f8501cd01fe01140a04070202023c030101800103200802020206020204043803010180010320100202020e0202040c02020808300301404002022f8503ea020320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040001c0201f03020478070101c0201f03020c060201c0201f0306050301c0201f05040401c03f020601e01f030204087007015f30700504030180601f0302043807010180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e0708020180601f0c05030429080135901d019b030204080f21090131b2018d020826061d031b09010180403f030204180701018040013e05051707010180403f030e05020180403f05040810200800,426) else (if page<16 then (0x32d201042f32a5047c040230d601f0080406021c5c080201f932911868060e0602339801047132a97a030332a5046e0c040301c0300f0302042807000180010103f05002013c1a9802023c1a97020210010208010202400201202002014040020278010338081003010180010340010308040c0301041ad00202041acf020240010210010230080202020802014332923508018505023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e10106039e010603940106038c010602b2010702a87008060121200701018040013707110601018040380601050c2608000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040035f3670c09032120240800,329) else (0x349001026f33a302020187338d02027131e601bd0302713296018d0302318001c03f0505170f5112090234b20103019d3397020301f932910180060c022c070001800101080840030110010308023e03010233d5020a027a01033d090110010308043c030110010308200202021e0202041c20030140010208100201020e02010838020233fd0103301002023008080301400103100206030140010310040429040033c4010232d40102019d01032d32a902022f3293020201b430a302f5022c0180060101c030080703027c070132ff1020690401018101d011030d200f070307140d20080721070231c401c32d080a050303110d2807031e070201c0300f030501f0080703021c060201a201b20e310e030d030e600a0131c401b70c240a30060231c401f001070c1c060330d002c4200107171107033288380401050203190c015f0b0130ff0390133d43050101f0080703023c06010180700807031e0602018070080705050301f00f02050180780703021c200701070d0d021518101246190a0101c80f2c060107070310600e0b0132cf301001830402339701046f32aa02043389010571329a1020040332d8300107070907050d5906280c00,444))) else (if page<19 then (if page<18 then (0x3e0102301002020e022f03003390010201c932d302024332d102024332cf02022ed9010301cb2e980203452e9604b90180040102c0010702be010702b8010702b6010702b2010702ac300e0109186007010180700e0105043807010180700e01051c06020180700f030501807e01050418200701019d3291018012040134ab040f030101cb32be02081c610c070101c03e010504082e0700018001010c044003013e0101100103040838030110010304200202081820030101891ac60202018b1ac50202400102300102041002010e01012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c040201022d02002fb30390018f030132d0010201df32bf02022d32a5020245328f0180030102c2010702c0010702ba010702b8010702b2300c0309186007010309030c0920020a0222020e500d010180700c0303063807010180700c03031e060201f00f020501807c03030618200701019d329101801404013592051a400402018701e332bb0e161a020e052c0a00,386) else (0xa3503020505121908030a350307170b0e470a360a00018001014201014001010a010101a50102400102040802010601014040020278010338080202040433030002bc010502ba010502b6010502b0010502ac010502a83804030181050104b00180020103ad041d0201093207000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c020208182003014040020210301003010180010340020e0301018001034004020202020c03010180010340080831040001f00f03020438060101f00f03021c050201f00f020501f106080306050301f00f05030401ff030204182006010180403f03020408300800018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c01014001030208082f0400,322)) else (if page<20 then (0x35aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020004b00180020102b63807030e1060070101f80703020c30060101f80703021c05020180780705040401ff03020c10050201807807050d0f20070101f807050c111f060101807807031e031d070101ff031509031409070101980801fa02060103020804040804140838100003af01023808020206020180030140010308047c030140010308100202040c70030140010308010302200202041c020210106003010602400301080103021030030101ff03020c10210601080103022002021010020201ff050c100120060101e2349e36110b1f060134ad018001850e2a050234ad01807e1514160a0701400103083802023e02080301020404030140010208010278060237040004b1010104b00180020101c0380601050c70070101c0380601051c060201c038060111050301c03807030501c03e020601f80601050c1060070101c0380601052b51070101f806011130050101f8060121040201f807020401fe01111020360600,403) else (0x40400202023e023f040004b00180020101c03e01050418060201c03f020601fe010504081060070101fe0105040830060134ad019d02401f152d070101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810050234ad018001880b0d203e070001800101308601c736144e050104023e0301380101020e3003011010200301404002023c040201018001034002023d040002a8010702a23c03030e1060070101807c0303060830070101807c03030618060201807c0309040401ff0306081020060134af018001910f07193c070001df33b002012f850102432eac049003012eef02f001a003010180010133920271030132ff10086e04017c0402027e0103020240030130010103f0010204010302202003013c01023e0204030104023b030004b00180020102b4010702b2010702ae010702aa010702a4010702a03c0201091860070101807c0201090830070101807c03030401807e020501fc020111040301807f060803102007013383010401f931e62b0180063a0600018001013c390200,397)))) else (if page<24 then (if page<22 then (0x40200202021e0202041c020208180202101060030102023c0301020602020404380301020e0202040c0202080830030134af01807c0c092a060101807f03020309270701021e0202041c020208180202101020030135af7c060618050201ff09090f1b050101807f0503091017070134ad01800184010b100716080135af018912140c05010803030c040b081810123f0b0330043401971110040404030809180f09010f300403411500048a01010187338302022d338102022f81010301892ed602032f2ed404ab01800401019d3291067a040101c03f0302040870070101c03f03020418060201c03f030e040302a4070f1019070a070301c03f0206030603052b05060501ff030204040402a416101907020807030106051c170a071060090133cb0859030131d301993f090a0e060301ff03060b0d0f5107013f03020c0703021c080232ec490e1011050231d20201be02201f070a4809010a0c2905020305120705030703470e01030306082b0306180803030306082b030717240902030306082b031e071d3c0a0101807f0302040830070101f93291552b040101ff03020418050201807f03020c050301ff0306030401807f05040810204008000180010102043c03010404380301040c02020808300301041c0202081802021010203f0400,483) else (if page<23 then (0x2200201200102080102021002016020020270010310100202100802027e01030e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e01008040305012001031001030802024504002d32cf0180600b0c05060802018060100c0303060701018057091001080605080101b70802040c040b41013f040b010180601008070302440800038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870410400,307) else (0x1800101181b02d1018d22050120010120010204010202100201602004030160200202700103101002020c01030202024b040001f00c03030301f00e020401fc020141404a0600018001012f34bd02730403080820030110010308021e030110010308041c030101f00708060a18060110100202180802022eea1c01b27c73222c0210090120010308020e030101e2349e361c0d05013585060199030320010308040c0301081802021b03d119030310100202100103080808030120010310020603012001031004020202020449040033d201025b33a702022f33a50180030101e010080703027c07010198070812040601e0100807033e060201e010080705050301e0100f030501e0180703023c400701510291100f30080a070201e10f08072021013f0801018070080703021c0701070505070106052440090207030207050304291809031b6b1801ce12070302130326071128180f01018060180703020c070131fe01e0030d5001261009090133fc0540390403018060100f030204480800018001011001020820470300,398))) else (if page<26 then (if page<25 then (0x20e024f040004b1010133f801022d33cf02022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a08050435034008010180700e0105041807010180601e010504084e080003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e522e03010c042003011001030408180301600103101002021c0410030120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa01022d33d102022d33cf0180030101e0100c03030678070101e0100c03033e060201e0100c0309050301e0100f030501e01c020601f00c0303063840070101e0100f09393f0601181b03d12e04010180700c03030618070101e01c0303060806012d33ba100183040233fa01042f33cd027e024c0600,366) else (0x349e01042f33f302042f33f1027e0402018933e1731d040201e134e40f03025b34ef02035b34ed020331d902e015027a0402540800018001012d30b71b02d12e5b06022d30b71b02fd540920070110021e03011004020202021c030110080202020602020404180301602002021001031b03d109101005010180010320020e0301018001032004020202020c030101800103200802020206020204040851040001e0100f03020478070101e0100f03023c060201e0100f0306050301e0100f05040401e01f020601f00f0302043840070101f00f0302041806010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100e024f0400,337)) else (if page<27 then (0x34ad01807e06010b0d0a08011801021e020803010401011e0102338701f80a023c57060318080202060257030035c8010134ad019d0201349c01022d33f302022d33f10180030102ba010702b4010702b2010702ac010702aa010702a4180601113040070107030e0a060111301e220a0101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f80601111056060035cd0186020101800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010218080202040402010255020031a902f001870301349e01022d33f502022d33f30180030102bc010702b6010702b4010702ae010702aa010702a818040311304007015b34b63f030118070804111f03020d330a017804030308010312080102a4010702a00107029c010702960107029201070290780403030e100701359c01022d34f302022d34f102023481019d02022f33ce1808018302540700,368) else (0x41c0403011c03eb0202018001032002025d040001e01c0303060870070101e01c03030638060201e01c03030e050301e01c0309040401e01f020601fc030306083040070101fc03030e10050135af7c150f5c05002f8503f00201348101980201018001012f33f1027904012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b030004b00180020102b6010702b0010702ae010702aa010702a4010702a01c0201113040070109090d031f1f031e2209015b34d419030101807c020111105a07000180010108021e03010804020202021c030108100202020e0202040c10030160200202081808030101800103200206030101800103200402020202045904002d2ec50180030101e0180703020c70070101e0180703023c060201e01807030e050301e0180705040401e01f020601f80703020c3040070101f807030e1005012f2ec1047c045806000180010106022003011c01d201f90603021d07011c0101080103021010570400,379)))))) else (if page<42 then (if page<35 then (if page<31 then (if page<29 then (0x3900104080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030102021c0301020602020404180301020e0202040c02020808106104001c03ea020104b00180020101e01f0302040870070101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff03020408300602110304060b07080918400a0101e01f03060833023b080101a91f060b141c03112c090146019a1f07020902131a0509082a0d01030207050304032618280a01030105080b03020c30241c0b011b6b01e01f05043813131a0a0101807f03020408106008000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001e01e0105040870070101e01e01050438060201e01e01050c050301e01e0109040401e01f020601fe010504083040070101fe010504081006010201fd05020505020529023e025e0d000180010104021e030104080202020618030104100202020e020208081003016020045d0400,421) else (if page<30 then (0xc01010801020e02080301040101018735b902022d5a35b70304010e010208080202060267030001e333d4018d030102d431df07018504015e01f631e70184040134d701022d34bf02022d34bd02022d34bb02022d34b90180030102ba010702b6010702b0010702ac010702aa010702a4080601212040070134ab060c026c120601018735b10c66040001800101080102041002010e0101048931c5080854080c07010801020c040803010601016f19e802077119e7086806020e07020c01020808020204040201026502005935c102011734c102022d34bf02022d34bd02022d34bb0180030102b8080403100c2045080102bc010702b8010702b2010702ae010702aa010702a808040321200602031203090f040d18400901339e427d0604012d35bd02022d35bb02022d35b9020201b234bb04018004022f34bd02042f34bb027e040203a6010403a20104039c0104039801040394080402640500,349) else (0x20602020404020235b07a06020871060004b00180020101f00f0302041860070101f1060805040137070201ff03020418050301f00f05051720060201f00f0302071c1940080101f00f050429103f7008000180010102040c03010404080301020e026f040001f00e0105041860070101f00e010938050201f00e0121040301f00f020501fe01091820406e07000180010104020e0301040802020206080301040c0403011002026d040001f00c0303061860070101f00c030938050201f00c0321040301fc0309030401f00f03061820406c08003481010133d30101019d32e60201028f32d002010180010133d010205e040132ff10083e040133e3200201100101080101040101026b020004b0018002015934bb7c6a04000180010108020e03010804020202020c030108080803011002060301100402020202046904006f2ee50202592ee30180030101f0080703021c60070101f0080703023c060201f00807031e050301f0080705040401f00f020601f80703021c2040680800018635be02010235bc020101800101060210670400,403))) else (if page<33 then (if page<32 then (0x1fe01091820407a0700018001010202047904001735990202358701022d3585020233d1010230da01032f30d804ab0180040101f80703020c30060201f80703021c050301f80705030501ff03020c1005035201ff050c010f2040080101f80304030e313f0701338701f80d124821060134ff0d1229040607061b201807030e10090134ff0d1229040607050a21111807050d09022202af11010f3f11010f780a000180010132e102c9040184040232c401b101f50f09130f0e080202060277040001f80601111060060101f806011130050201f8060121040301f807020601fe01050c102040760800018001012c34fe023e04022c34fe10304c05010402060301040102023e3c020402040701080202750400432fc90180030102b4010702b0010702ac010702a6010702a2010702a00403030e106007015b2fab067a0674060035d901012d35b2020134ff01015b34d6020101e301020234d402010180010103dd2ed80391460401080101040101027302000235b10201018735af020101e134d7020101e134d5020104b00180020101e334b4217204000180010102020c710400,419) else (0x1e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f008060121050133da0c020131be0102039c0103039801030394010303900103038c010303880804030101c020100f040201c02018030301c030020401e01008070301860600018001810200308101800180030001807f020035ad01022d35ab0180030101fe010504081060070101fe01050418050301ff0504081020060201fe01141419407e070001807d020035af01022d35ad0180030102a4030a070c1450070101ff03010d2b45060101fc030306083006022d33ad01fc0c092f060201fc03030618050333af01fc0d17040301fc0309030501ff0306081020060233af01fc0d261140060133af01fc0d0235050301fc03090f09200f31080133af01fc0d12251f21070101fc031111400502338702a40d091d1f131f080101fc0309081740190701338f029c0d262d07030e0c090135ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc0201090810600701181b02ff52040101fc02010938050201fc03091820407a0700,459)) else (if page<34 then (0x1d6070d130a150a030601880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003012001023010020238010308080202221ab60203221ab502033e01030e0103060220030101b001c3320a0403010c122003071818080101c007191e04043f050507010f010513090130010220200202100102380103180802023e01031e0103060210030101b001c03e010509130702010c1526010e0a090f090101c020180705050202a937040c0c0703020d09010c01010c0804030c0a150a0a090138010220200202180102300103101002020801023e01031e01030e020803010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020130a201b101dc1d0f0906020401170303010d040101870a00,329) else (0x10010101c0201f0909050108010104010102018b020002c4010502c2010502bc010502ba010502b4010502b0300c0222050102ba290709081f060101c0201c020111060101b001c0201e010908070101c0201c030301e0100c0303018a060010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040001e70c0804033e060101f0080703023c06015001a807111020080721090101a708120807031f1f080101c03807031e050101c0300807051c060101c03807030301d72404030e050101c020180705050201c0201f03020c060101e01807060b050101c31d100f030601880700,354)))) else (if page<38 then (if page<36 then (0x40010210010202200201081802011030020220200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02018f040001e0100e01050438070101c0201e01050c060101c0201f030401c03e020501e01e01050408018e0700101002021c01030c0440030120010310023e0301200103100103040802020206380301400102100102042002010818020110300202201002023c0410030140010320010304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030401400103200103100202018d040001e0100c03030638070102b0300c030918018c070033e1010160010140010130010124010122018b0200,288) else (if page<37 then (0x8010101c01b24060401040101020193020002be010502b8010502b6010502b0010502ac010502a818040242050102da010502d6010502d4010502ce010502ca010502c83804030301920600101040030120010310023e03012001031004020202023c03012001031008020202060202040438030101f00f060a2030060120200202301020030140010310021e030140010310041c0301338d010340010310080202020602020404180301103002022f85038a020320200202200103101010030101c30c300306180f070140010320020e030140010320040c030132af010340010320080202020602020404080191040001c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418019007001e01030e0240030120010310010302043c0301200838018f0400,307) else (0x20180803014001032002060301400103200404030101c01907190602019907002001020801020240020110300201380820030140010308041c030140010308100202040c10030120200202200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d1806010197060001c0380601050c100196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202040402014001030802020301524201bd030e300111100101950b0002ba010602b8010602b4010602ae010602aa010602a83804060e10060101c0201807030201940700358d010134df01015b34b4020160010148010144010142010120010101c3102903101501930700,295))) else (if page<40 then (if page<39 then (0x3e022003010390010202041c0301400103020818030140010302100202080810030120200202021e02019f040001c03e01050c10060101c03f09090f019e06001c0440030120010304023e0301200103040838030120010304100202020e0202080830030140010204200201101002012020040301200202019d04002001020401020240020110300201400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030120200202201e02023c01031c0402023c01031c0103020202019b040003b1010102070830030918019a0800180840030120010308023e030120010308043c030120010308100202020e0202040c30030140010208200201021e02011010020131ef4002020838020220200801990400,288) else (0x100102300802020208020130100202300e020238010308080202380103080602030101c03008060101a7060050010108010204400201202002011801011401010e0101400102380102040802010c1ad802020c1ad702023c0102380802020404020102ca010402c8010402c2010402be010402ba010402b8380403040140010308020201a5040020023e030102023c03012008020202060202040438030120100202020e0202040c02020808300301202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c03f0302040602018b01c03f060318060101c03f030204081001a008001e0240030120010302043c0301200103020838030120010302100202040c02020808300301202020019f0400,299)) else (if page<41 then (0xe0201af03006f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e010101f00e010939050110010304083803015001fc0309182d060110010304200202081820030101f00e011e0401400102300102041002010e01013c010237199202053919910208360502301002020c0402010201ad020001fc0303060731060101f903032120050102d90804020e02260201ac09002d34aa100302080840030110010308023e03014519d202034719d1020310010308043c030110010308200202021e0202041c20030140010208100201020e02010838020232fd01033010020230080803017d19d202037f19d1020340010310020603017d19d202037f19d1020340010310040401a9040001c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400801a70300,320) else (0x21e02021010200301380802010401b9020001f807061b20050101f80703022b1101b8070006024003010801030210300301080103022002021010200301083802023e020803014001030204040301400102080201b7030003b101b602004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e03014004020202020c030102060801b1040001f00f03020438060101f00f03021c050201f00f0306040301f00f0504182001b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010140010302080803013e010230100201af0400,306))))) else (if page<49 then (if page<45 then (if page<43 then (0x200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040002023c0301020602020404380301020e0202040c02020808300301021e0202041c02020818020210102001c10400038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe010c15040201fe01050c040301fe010908102001be070004023e0301380101020e300301021e2003013c04020140020201bd04002f8503900201020240030130010104010302202003013c01023e02040301040201bb0300018501fc030918050201fc02010908102001ba08003c0101020e3001b90400,337) else (if page<44 then (0x181b02d12e01cc0500200101200102040102021002011010040301101002021c0402020c010302020201cb04002d34a61003020808020202b307080120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c03010818020210100202100103080808030120010310020603012001031004020202020401c90400100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c70600100102080102042002012001020801020410020110100202100802021c01030c0408030101e010080701c50500,273) else (0x1c010108010302101003011801021e020803010401011e010218080202060201d70300080102042002011e0101101002011801021c040803010601011c010218080202040402010201d502002d33f302022d33f10201d4040010021e03011004020202021c030110080202020602020404180301101010030120020e03012004020202020c0301200802020206020204040801d104000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b101ce02000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030120010310020201cd0400,276))) else (if page<47 then (if page<46 then (0x5934c00201080102041002010e01010801020c040803010601010c010208080202040402010201e502002d34bd02022d34bb020202be010402ba010402b4010402b0010402ac010402a808040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040004021e030104080202020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030034c401da020008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020401d9040001f807030e1001d8060006022001d70400,317) else (0x28901010281010101ff010101f9010101f7028d0200028d0101028501010281010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040033ff01015b33d602015b01022d2e02022d33d402010801010401010201f302005f348001f2030002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04000234b802013381010132d3010101c932960201019d31e602011001010801010401010201eb02002c2c2c34e901ea050008020e03010804020202020c0301080808030110020603011004020202020401e9040006021003010c01010801020e020803010401010e010208080202060201e70300,310)) else (if page<48 then (0x1ed010101eb010101e5010101e1010101df010101db02a9020001ef010101ed010101e7010101e3010101e1010101db02a7020001f5010101f1010101ef010101eb010101e7010101e302a1020035b8010101f7010101f3010101f1010101ed010101e9010101e3029f020035ba010101f9010101f5010101f3010101ef010101e9010101e7029d020001fb010101f7010101f5010101f1010101eb010101e7029b020035be010101fd010101f9010101f7010101f1010101ef010101eb0299020001ff010101fb010101f9010101f3010101f1010101eb0297020035c60101028501010281010101fd010101fb010101f7010101f302910200028701010283010101ff010101fd010101f9010101f3028f0200,276) else (0x1c3010101bf010101bd010101b9010101b302cf0200358a010101cb010101c5010101c1010101bf010101b9010101b702cd020001cd010101c7010101c3010101c1010101bb010101b702cb0200358e010101cf010101c9010101c5010101c1010101bf010101bb02c9020001d1010101cb010101c7010101c3010101c1010101bb02c7020001d3010101cd010101c9010101c5010101c1010101bf02c502003596010101d5010101d3010101cf010101cb010101c7010101c302c1020001d7010101d5010101d1010101cd010101c9010101c302bf020035a0010101df010101dd010101d9010101d3010101d1010101cb02b7020001e5010101e3010101dd010101db010101d7010101d302b1020035ae02a90200,278)))) else (if page<52 then (if page<50 then (0x18b02f9020001a10101019d0101019901010193010101910101018b02f7020034e6010101a7010101a30101019d0101019b010101970101019302f1020001a9010101a50101019f0101019d010101990101019302ef020001ab010101a7010101a10101019f010101990101019702ed020001af010101ab010101a5010101a10101019f0101019b02e9020034f6010101b7010101b1010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a302df020001bb010101b5010101b3010101af010101a9010101a702dd020001bf010101b9010101b7010101b1010101af010101ab02d9020001c7010101c1010101bd010101bb010101b7010101b302d102003588010101c902cf0200,280) else (if page<51 then (0x1890101018701010183039902000197010101910101018b010101890101018303970200019d0101019901010195010101930101018f0101018b03910200019f0101019b0101019701010195010101910101018b038f020001a10101019d0101019901010197010101910101018f038d020001a5010101a10101019d010101990101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018302ff020034da0101019b01010197010101930101018f010101890101018702fd0200019d0101019901010195010101910101018b0101018702fb020034de0101019f0101019b01010197010101910101018f02f90200,278) else (0x5703c502006d01016b01016701016301015f01015b03c102006f01016d01016901016501016101015b03bf02007701017501017101016b01016901016303b702007d01017b01017501017301016f01016b03b1020001850101018301017d01017901017701017303a9020001870101018501017f01017b01017901017303a70200018d01010189010101870101018301017f01017b03a10200018f0101018b01010189010101850101018101017b039f020001910101018d0101018b010101870101018101017f039d020001930101018f0101018d010101890101018301017f039b02000195010101910101018f03990200,242))) else (if page<54 then (if page<53 then (0x4901014701014301013f01013b03e102005101014b01014901014501014101013b03df02005301014d01014b01014701014101013f03dd02005701015101014f01014901014701014303d902005f01015901015501015301014f01014b03d102006101015b01015701015501015101014b03cf02006301015d01015901015701015101014f03cd02006501015f01015b01015901015301014f03cb02006701016101015d01015901015701015303c902006901016301015f01015b01015901015303c702006b01016501016101015d01015903c50200,214) else (0x2048f020002048b0200020487020002048302002f01012701012301011f01011b048102003101012d01012901012501012101011b03ff02003301012f01012b01012701012101011f03fd02003501013101012d01012901012301011f03fb02003701013301012f01012901012701012303f902003901013501013101012b01012901012303f702003f01013b01013501013301012f01012b03f102004101013d01013701013501013101012b03ef02004301013f01013901013701013101012f03ed02004701014301013d01013901013701013303e902004f03e10200,222)) else (if page<55 then (0x2b34c302002b34c1020041348102004133ff02004133fd02001533eb0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702001530b702002b2ff102006d2fc90200152df7020030dc01012d30da02012d30d802014330aa06a3030030b201012d30b002012d30ae06a1030030b801012d30b602012d30b402012d30b20201712ffc08030130b001022f30ae02022f30ac02025b2ffe06069b0400308f01012d2fe602012d2fe4069103002d2fec02012d2fea02012d2fe802012f2fe402022f2fe206068b04002d29ac02015929a805ef030001872ed802012d2ed602012d2ed405eb03002ed7010101c92e9a0201432e980201432e9605e703004528e80605e304002d2d8605c303001804e702003504ca02000204af02000204ab02000204a702000204a3020002049f020002049b020002049702000204930200,336) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d302002b36d102002b36cf02001536bd02002b36a502005901012b36a302002b36a102002b35f902002b35f702002b35f502002b35f302005901012b35cb02005901012b35c902005901012b01015c0235c703002b359d02002b359b02002d01012b34ef02002d34ed0200,129))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592).symm
def seedValue (i : Nat) : Nat := bankIn (if i<3548 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<3548, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨860,0x6781bc0be050027c134096,2,0x1bd035c⟩,
⟨2087,0x7f82000ff07d03d81dc0de,2,0x4150827⟩,
⟨2086,0x7f82000ff07d03d81bc0be,2,0x4150826⟩,
⟨398,0x4780bc02000f806802c00e,2,0x1bd018e⟩,
⟨628,0x6f5c0ec05e02c015c08c016,2,0x3628274⟩,
⟨622,0x8080ec05e02c015c08c016,2,0x362826e⟩,
⟨623,0x8200ec05e02c015c08c016,2,0x362826f⟩,
⟨624,0x8280ec05e02c015c08c016,2,0x3628270⟩,
⟨492,0x6401a00b0050024411c088,2,0x10c01ec⟩,
⟨738,0x8480f405e02e016c09401a,2,0x37882e2⟩,
⟨735,0x8080f405e02e016c09401a,2,0x37882df⟩,
⟨737,0x8300f405e02e016c09401a,2,0x37882e1⟩,
⟨739,0x8600f405e02e016c09401a,2,0x37882e3⟩,
⟨591,0x6f5c0e805c02c0154088014,2,0x352824f⟩,
⟨586,0x8180e805c02c0154088014,2,0x352824a⟩,
⟨571,0x4700b803c0100074034014,2,0x1a5823b⟩,
⟨585,0x8100e805c02c0154088014,2,0x3528249⟩,
⟨590,0x8600e805c02c0154088014,2,0x352824e⟩,
⟨587,0x8280e805c02c0154088014,2,0x352824b⟩,
⟨588,0x8400e805c02c0154088014,2,0x352824c⟩,
⟨589,0x8480e805c02c0154088014,2,0x352824d⟩,
⟨1315,0x5f010007d03a01b00b803c,2,0x4118523⟩,
⟨1316,0x5f010007d03d01d00b803c,2,0x4118524⟩,
⟨1786,0x7701f80e006e83681a809c,2,0x38386fa⟩,
⟨339,0x4700b803c010007402800c,2,0x1a58153⟩,
⟨418,0x63815c09e048023c10c00e,2,0x45e01a2⟩,
⟨401,0x4780bc03e010007c03400e,2,0x1bd0191⟩,
⟨421,0x63819c0ae04f023c10c00e,2,0x45e01a5⟩,
⟨419,0x63819c09e048023c10c00e,2,0x45e01a3⟩,
⟨420,0x63819c0ae048023c10c00e,2,0x45e01a4⟩,
⟨210,0x4400a00300088038018008,2,0x10c00d2⟩,
⟨209,0x4400a00200088038018008,2,0x10c00d1⟩,
⟨2085,0x7f81fe0fa07b03b81bc0be,2,0x4150825⟩,
⟨2018,0x7d81f00f7073035816c076,2,0x5d407e2⟩,
⟨632,0x6581ac0b604f025c10c016,2,0x49e8278⟩,
⟨1340,0x6f81fc0c005f82e816c09e,2,0x2a3853c⟩,
⟨1338,0x6f81800bf05d02d815c09e,2,0x2a3853a⟩,
⟨1339,0x6f81fc0bf05d02d815c09e,2,0x2a3853b⟩,
⟨957,0x8600e806c0340194088024,2,0x3b303bd⟩,
⟨1050,0x6a01d00b805802a414c0a4,2,0x21b041a⟩,
⟨1710,0x8801ec0de06c035c18c096,2,0x36286ae⟩,
⟨1712,0x8a01ec0de06c035c18c096,2,0x36286b0⟩,
⟨1714,0x8c01ec0de06c035c18c096,2,0x36286b2⟩,
⟨1488,0x7201d00d8068032418c088,2,0x2f805d0⟩,
⟨1418,0x5200d0058028012408c044,2,0x2f8058a⟩,
⟨625,0x8400ec05e02c015c08c016,2,0x3628271⟩,
⟨626,0x8480ec05e02c015c08c016,2,0x3628272⟩,
⟨627,0x8600ec05e02c015c08c016,2,0x3628273⟩,
⟨673,0x5600c005902b0150090018,2,0x36e02a1⟩,
⟨1290,0x8781f40be05e02ec16409a,2,0x28e050a⟩,
⟨1761,0x8781f40de06e036c19409a,2,0x37886e1⟩,
⟨2005,0x8781f80f807a83901a8074,2,0x5d387d5⟩,
⟨1679,0x8781e80dc06c0354188094,2,0x352868f⟩,
⟨686,0x6601700a004c8258128088,2,0x16a82ae⟩,
⟨256,0x5200d00500248118088008,2,0x2f80100⟩,
⟨255,0x5200b00500248118088008,2,0x2f800ff⟩,
⟨260,0x5200d0058028012408c008,2,0x2f80104⟩,
⟨223,0x4600b003800c8058028008,2,0x16a80df⟩,
⟨222,0x4600b002000c8058028008,2,0x16a80de⟩,
⟨238,0x4600b0038010006402c008,2,0x16a80ee⟩,
⟨229,0x4600b00380100064028008,2,0x16a80e5⟩,
⟨257,0x5200d00580248118088008,2,0x2f80101⟩,
⟨245,0x4a00d00380148098048008,2,0x21b00f5⟩,
⟨259,0x5200d00580280124088008,2,0x2f80103⟩,
⟨953,0x8100e806c0340194088024,2,0x3b303b9⟩,
⟨956,0x8500e806c0340194088024,2,0x3b303bc⟩,
⟨1678,0x8701e80dc06c0354188094,2,0x352868e⟩,
⟨1681,0x8a01e80dc06c0354188094,2,0x3528691⟩,
⟨1683,0x8c01e80dc06c0354188094,2,0x3528693⟩,
⟨1680,0x8881e80dc06c0354188094,2,0x3528690⟩,
⟨1682,0x8a81e80dc06c0354188094,2,0x3528692⟩,
⟨676,0x5600f006002c8158090018,2,0x36e02a4⟩,
⟨2035,0x7e01f20f607a03a01b00b8,2,0x3ff07f3⟩,
⟨819,0x6701b80bc0500274134094,2,0x1a58333⟩,
⟨818,0x6701b80bc050027413408c,2,0x1a58332⟩,
⟨2037,0x7e02000f907b03d01b00b8,2,0x3ff07f5⟩,
⟨2036,0x7e02000f907a03a01b00b8,2,0x3ff07f4⟩,
⟨2038,0x7e02000f907b03d01d00b8,2,0x3ff07f6⟩,
⟨2076,0x7f02000fd07d03d01b80bc,2,0x411881c⟩,
⟨2078,0x7f02000fd07d03d01d80bc,2,0x411881e⟩,
⟨2074,0x7f02000fd07a03b01b80bc,2,0x411881a⟩,
⟨817,0x6701b80bc050027412808c,2,0x1a58331⟩,
⟨2073,0x7f01fa0fa07a03b01b80bc,2,0x4118819⟩,
⟨1138,0x8901dc0be05802bc14c08e,2,0x2470472⟩,
⟨1140,0x8b01dc0be05802bc14c08e,2,0x2470474⟩,
⟨1137,0x8801dc0be05802bc14c08e,2,0x2470471⟩,
⟨1139,0x8981dc0be05802bc14c08e,2,0x2470473⟩,
⟨1141,0x8b81dc0be05802bc14c08e,2,0x2470475⟩,
⟨1136,0x8681dc0be05802bc14c08e,2,0x2470470⟩,
⟨1869,0x8701e80ec07403941880a4,2,0x3b3074d⟩,
⟨1870,0x8781e80ec07403941880a4,2,0x3b3074e⟩,
⟨1871,0x8881e80ec07403941880a4,2,0x3b3074f⟩,
⟨1872,0x8981e80ec07403941880a4,2,0x3b30750⟩,
⟨1873,0x8b01e80ec07403941880a4,2,0x3b30751⟩,
⟨1874,0x8c01e80ec07403941880a4,2,0x3b30752⟩,
⟨1898,0x8801ec0ee074039c18c0a6,2,0x3c0876a⟩,
⟨1901,0x8b01ec0ee074039c18c0a6,2,0x3c0876d⟩,
⟨1902,0x8c01ec0ee074039c18c0a6,2,0x3c0876e⟩,
⟨954,0x8180e806c0340194088024,2,0x3b303ba⟩,
⟨955,0x8280e806c0340194088024,2,0x3b303bb⟩,
⟨958,0x6f5c0e806c0340194088024,2,0x3b303be⟩,
⟨1097,0x8901d80bc05802b414808c,2,0x2338449⟩,
⟨1098,0x8981d80bc05802b414808c,2,0x233844a⟩,
⟨12,0x43011804c016007001a004,2,0xa1000c⟩,
⟨811,0x6701780a004e826812808c,2,0x1a5832b⟩,
⟨812,0x6701b80a004e826812808c,2,0x1a5832c⟩,
⟨813,0x6701b80bc04e826812808c,2,0x1a5832d⟩,
⟨489,0x6401a00a00488238118088,2,0x10c01e9⟩,
⟨490,0x6401a00b00488238118088,2,0x10c01ea⟩,
⟨491,0x6401a00b00500244118088,2,0x10c01eb⟩,
⟨495,0x6401a00b0050024411c08c,2,0x10c01ef⟩,
⟨488,0x6401600a00488238118088,2,0x10c01e8⟩,
⟨1096,0x8781d80bc05802b414808c,2,0x2338448⟩,
⟨1100,0x8b81d80bc05802b414808c,2,0x233844c⟩,
⟨1043,0x6a01700b00548298148088,2,0x21b0413⟩,
⟨1099,0x8b01d80bc05802b414808c,2,0x233844b⟩,
⟨1044,0x6a01d00b80548298148088,2,0x21b0414⟩,
⟨1765,0x8c01f40de06e036c19409a,2,0x37886e5⟩,
⟨1925,0x7a01f00e907303901900a8,2,0x3c98785⟩,
⟨979,0x8380ec06e034019c08c026,2,0x3c083d3⟩,
⟨980,0x8600ec06e034019c08c026,2,0x3c083d4⟩,
⟨1979,0x7c02000f107703b01d00d0,2,0x3e087bb⟩,
⟨1485,0x7201d00d00648318188088,2,0x2f805cd⟩,
⟨1486,0x7201d00d80648318188088,2,0x2f805ce⟩,
⟨1487,0x7201d00d80680324188088,2,0x2f805cf⟩,
⟨1490,0x7201d00d8068032418c0c4,2,0x2f805d2⟩,
⟨468,0x4c008003101700b0050010,2,0x25481d4⟩,
⟨469,0x4c00e003101700b0050010,2,0x25481d5⟩,
⟨1805,0x7781fc0e006f836819c09e,2,0x38b870d⟩,
⟨1804,0x7781fc0e006f835819c09e,2,0x38b870c⟩,
⟨1806,0x7781fc0e006f83681ac09e,2,0x38b870e⟩,
⟨2690,0x7e81fc0fc07d83c81b40ba,2,0x5c98a82⟩,
⟨916,0x6801c00c00508278138098,2,0x1da0394⟩,
⟨914,0x6801c00c00508278130090,2,0x1da0392⟩,
⟨913,0x6801c00c00508270130090,2,0x1da0391⟩,
⟨912,0x6801c00a104f0270130090,2,0x1da0390⟩,
⟨911,0x6801800a104f0270130090,2,0x1da038f⟩,
⟨422,0x63819c0ae04f024011e00e,2,0x45e01a6⟩,
⟨1816,0x60010207e03e01e00e0060,2,0x4160718⟩,
⟨1354,0x60010207e03e01c00c0040,2,0x416054a⟩,
⟨1352,0x60010207c03c01c00c0040,2,0x4160548⟩,
⟨1357,0x60010207e03e01e00e0040,2,0x416054d⟩,
⟨1482,0x5a00f007003481980c8048,2,0x3c985ca⟩,
⟨1034,0x5a00f00700348190090028,2,0x3c9840a⟩,
⟨1035,0x5a00f00700348198090028,2,0x3c9840b⟩,
⟨1032,0x5a00e00690330190090028,2,0x3c98408⟩,
⟨851,0x5780fc06002f81680ac01e,2,0x38b8353⟩,
⟨849,0x5780c005f02d015809c01e,2,0x38b8351⟩,
⟨1586,0x5780fc06002f81680ac04e,2,0x38b8632⟩,
⟨850,0x5780fc05f02d015809c01e,2,0x38b8352⟩,
⟨680,0x5600f006002c81580a8018,2,0x36e02a8⟩,
⟨1478,0x5600f006002c81580a8048,2,0x36e05c6⟩,
⟨674,0x5600f005902b0150090018,2,0x36e02a2⟩,
⟨475,0x5400c00510270130090010,2,0x33b81db⟩,
⟨1475,0x5400e00600288138098048,2,0x33b85c3⟩,
⟨481,0x5400e00600288138098010,2,0x33b81e1⟩,
⟨477,0x5400e00600288130090010,2,0x33b81dd⟩,
⟨476,0x5400e00510270130090010,2,0x33b81dc⟩,
⟨307,0x46813405a00f007003600a,2,0x1170133⟩,
⟨306,0x46813403a00f007003600a,2,0x1170132⟩,
⟨308,0x46813405a01d007003600a,2,0x1170134⟩,
⟨143,0x45812c05601b007802e006,2,0x116808f⟩,
⟨142,0x45812c05601b006002e006,2,0x116808e⟩,
⟨141,0x45812c05600f006002e006,2,0x116808d⟩,
⟨140,0x45812c03600f006002e006,2,0x116808c⟩,
⟨137,0x43811c04e017007801e006,2,0xa18089⟩,
⟨134,0x43811c02e00f004001e006,2,0xa18086⟩,
⟨136,0x43811c04e017004001e006,2,0xa18088⟩,
⟨305,0x43811c04e017007802000f,2,0xa18131⟩,
⟨135,0x43811c04e00f004001e006,2,0xa18087⟩,
⟨304,0x43011804c016007002000d,2,0xa10130⟩,
⟨133,0x42009002800c0040012006,2,0x978085⟩,
⟨1762,0x8901f40de06e036c19409a,2,0x37886e2⟩,
⟨1763,0x8a01f40de06e036c19409a,2,0x37886e3⟩,
⟨1760,0x8681f40de06e036c19409a,2,0x37886e0⟩,
⟨1764,0x8a81f40de06e036c19409a,2,0x37886e4⟩,
⟨1288,0x5e81f407e03e01ec0d403a,2,0x3e50508⟩,
⟨1709,0x8681ec0de06c035c18c096,2,0x36286ad⟩,
⟨1711,0x8881ec0de06c035c18c096,2,0x36286af⟩,
⟨1713,0x8a81ec0de06c035c18c096,2,0x36286b1⟩,
⟨736,0x8180f405e02e016c09401a,2,0x37882e0⟩,
⟨1291,0x8901f40be05e02ec16409a,2,0x28e050b⟩,
⟨1292,0x8a01f40be05e02ec16409a,2,0x28e050c⟩,
⟨1293,0x8b01f40be05e02ec16409a,2,0x28e050d⟩,
⟨1289,0x8681f40be05e02ec16409a,2,0x28e0509⟩,
⟨1294,0x8b81f40be05e02ec16409a,2,0x28e050e⟩,
⟨858,0x6781bc0be050027c12c08e,2,0x1bd035a⟩,
⟨793,0x8100f804001e80e805801c,2,0x2988319⟩,
⟨794,0x8180f804001e80e805801c,2,0x298831a⟩,
⟨795,0x8300f804001e80e805801c,2,0x298831b⟩,
⟨796,0x8400f804001e80e805801c,2,0x298831c⟩,
⟨797,0x8500f804001e80e805801c,2,0x298831d⟩,
⟨798,0x8580f804001e80e805801c,2,0x298831e⟩,
⟨669,0x8200f004001c80d8050018,2,0x280829d⟩,
⟨1093,0x5b01d807c03801b409802c,2,0x3cb0445⟩,
⟨1091,0x5b01d8070036819009802c,2,0x3cb0443⟩,
⟨1540,0x5b01d807c03801b40c804c,2,0x3cb0604⟩,
⟨1094,0x5b01d807c03801b40c802c,2,0x3cb0446⟩,
⟨1134,0x5b81dc07e03801bc09c02e,2,0x3cb846e⟩,
⟨1132,0x5b81dc070037819809c02e,2,0x3cb846c⟩,
⟨1135,0x5b81dc07e03801bc0cc02e,2,0x3cb846f⟩,
⟨1587,0x5b81dc07e03801bc0cc04e,2,0x3cb8633⟩,
⟨1977,0x7c01e20ee07603a01a00b0,2,0x3e087b9⟩,
⟨2051,0x7e81fc0fc07d83c81b407a,2,0x5c98803⟩,
⟨2019,0x7d81fc0f7073035816c076,2,0x5d407e3⟩,
⟨2004,0x8701f80f807a83901a8074,2,0x5d387d4⟩,
⟨2007,0x8a01f80f807a83901a8074,2,0x5d387d7⟩,
⟨2008,0x8b01f80f807a83901a8074,2,0x5d387d8⟩,
⟨2009,0x8c01f80f807a83c81c80d4,2,0x3f087d9⟩,
⟨1317,0x5f010007d03d01d00d803c,2,0x4118525⟩,
⟨1319,0x8901f80c005e82e815809c,2,0x2988527⟩,
⟨1318,0x8781f80c005e82e815809c,2,0x2988526⟩,
⟨1133,0x5b81dc07e037819809c02e,2,0x3cb846d⟩,
⟨1266,0x5e010007903a01a00b0038,2,0x3ff04f2⟩,
⟨1926,0x7a01f00f007483901900a8,2,0x3c98786⟩,
⟨1927,0x7a01f00f007483981900a8,2,0x3c98787⟩,
⟨630,0x6581ac09e04c025c10c016,2,0x49e8276⟩,
⟨631,0x6581ac0b604c025c10c016,2,0x49e8277⟩,
⟨629,0x65816c09e04c025c10c016,2,0x49e8275⟩,
⟨633,0x6581ac0b604f026012e016,2,0x49e8279⟩,
⟨1736,0x7601c00d906b0350190098,2,0x36e06c8⟩,
⟨1738,0x7601f00e006c8350190098,2,0x36e06ca⟩,
⟨1739,0x7601f00e006c8358190098,2,0x36e06cb⟩,
⟨1737,0x7601f00d906b0350190098,2,0x36e06c9⟩,
⟨1740,0x7601f00e006c83581a8098,2,0x36e06cc⟩,
⟨569,0x4600b0038010006402c014,2,0x16a8239⟩,
⟨1897,0x8681ec0ee074039c18c0a6,2,0x3c08769⟩,
⟨1634,0x7401e00e006883381980c8,2,0x33b8662⟩,
⟨1807,0x7781fc0e006f83681ac0ce,2,0x38b870f⟩,
⟨1629,0x7401c00d10670330190090,2,0x33b865d⟩,
⟨1802,0x7781c00df06d035819c09e,2,0x38b870a⟩,
⟨1803,0x7781fc0df06d035819c09e,2,0x38b870b⟩,
⟨1633,0x7401e00e00688338198090,2,0x33b8661⟩,
⟨1969,0x7b81fc0f0077839819c06e,2,0x5c887b1⟩,
⟨915,0x6801c00c00508278138090,2,0x1da0393⟩,
⟨1269,0x8b81f00c005c82d8150098,2,0x28084f5⟩,
⟨1928,0x7a01f00f007483981c80a8,2,0x3c98788⟩,
⟨1632,0x7401e00e00688338190090,2,0x33b8660⟩,
⟨1631,0x7401e00e00688330190090,2,0x33b865f⟩,
⟨1741,0x7601f00e006c83581a80c8,2,0x36e06cd⟩,
⟨1924,0x7a01e00e907303901900a8,2,0x3c98784⟩,
⟨1929,0x7a01f00f007483981c80c8,2,0x3c98789⟩,
⟨1630,0x7401e00d10670330190090,2,0x33b865e⟩,
⟨802,0x5700c005d02d015009801c,2,0x3838322⟩,
⟨805,0x5700f806002e816809801c,2,0x3838325⟩,
⟨804,0x5700f806002e815009801c,2,0x3838324⟩,
⟨807,0x5700f806002e81680a801c,2,0x3838327⟩,
⟨1669,0x8101e807c03c01d40c8054,2,0x3e40685⟩,
⟨1670,0x8181e807c03c01d40c8054,2,0x3e40686⟩,
⟨1671,0x8281e807c03c01d40c8054,2,0x3e40687⟩,
⟨1672,0x8401e807c03c01d40c8054,2,0x3e40688⟩,
⟨1673,0x8501e807c03c01d40c8054,2,0x3e40689⟩,
⟨1674,0x8601e807c03c01d40c8054,2,0x3e4068a⟩,
⟨1782,0x7701c00dd06d035019809c,2,0x38386f6⟩,
⟨1784,0x7701f80e006e835019809c,2,0x38386f8⟩,
⟨1785,0x7701f80e006e836819809c,2,0x38386f9⟩,
⟨1787,0x7701f80e006e83681a80cc,2,0x38386fb⟩,
⟨1954,0x7b01f80ed072033015806c,2,0x5c807a2⟩,
⟨1958,0x7b01f80f0076839019806c,2,0x5c807a6⟩,
⟨1783,0x7701f80dd06d035019809c,2,0x38386f7⟩,
⟨1899,0x8881ec0ee074039c18c0a6,2,0x3c0876b⟩,
⟨2006,0x8881f80f807a83901a8074,2,0x5d387d6⟩,
⟨1900,0x8981ec0ee074039c18c0a6,2,0x3c0876c⟩,
⟨3466,0xcbb6524124012,2,0x1158d8a⟩,
⟨496,0x32f19490490240024010,2,0x11581f0⟩,
⟨555,0x6c801c0060,2,0x6ce0726⟩,
⟨3482,0xd916bd41c0060,2,0x3930d9a⟩,
⟨3483,0xd926bdc1c0060,2,0x3930d9b⟩,
⟨3478,0x1b24d7a8c2c1c0060,2,0x3930d96⟩,
⟨1830,0x1b22d798c2c1c0060,2,0x3930d95⟩,
⟨3473,0xd37690417403a,2,0x2878d91⟩,
⟨3472,0xd3668fc17403a,2,0x2878d90⟩,
⟨3474,0xd65690c17403a,2,0x2878d92⟩,
⟨1380,0x1a6c06002e808003a,2,0x2878564⟩,
⟨1378,0x34dda3f06002e808003a,2,0x2878562⟩,
⟨1295,0x3595a4106002e808003a,2,0x2878563⟩,
⟨1379,0xbe45e6c17c03e,2,0x29e8d94⟩,
⟨1341,0xbf85e5c17c03e,2,0x29e8d93⟩,
⟨3475,0x6d4c1e0070,2,0x6d407bc⟩,
⟨3476,0xdbf6d441e0070,2,0x3de0da7⟩,
⟨3477,0xda88c6c1e0070,2,0x3de0da0⟩,
⟨3484,0xdbe6d3c1e0070,2,0x3de0da6⟩,
⟨3487,0x1b7eda78c6c1e0070,2,0x3de0d9f⟩,
⟨3486,0x1b7cda68c6c1e0070,2,0x3de0d9e⟩,
⟨1980,0x1b7ad8f8c6c1e0070,2,0x3de0d9d⟩,
⟨3471,0x68f816c036,2,0x6c784cb⟩,
⟨3469,0xd2167fc16c036,2,0x2658d8d⟩,
⟨3468,0xd2067f416c036,2,0x2658d8c⟩,
⟨3470,0xd65680416c036,2,0x2658d8e⟩,
⟨1144,0x1a4005b02b806c02e,2,0x2658478⟩,
⟨1142,0x34859fd05b02b806c02e,2,0x2658476⟩,
⟨1143,0x35959ff05b02b806c02e,2,0x2658477⟩,
⟨1227,0xd926bdc1b405a,2,0x3730d99⟩,
⟨3480,0xd916bd41b405a,2,0x3730d98⟩,
⟨3479,0xd906bcc1b405a,2,0x3730d97⟩,
⟨3478,0x3649af507003680c005a,2,0x3730d96⟩,
⟨1766,0x3645af307003680c005a,2,0x3730726⟩,
⟨1830,0x6dfc1e4072,2,0x6d607c3⟩,
⟨3481,0xdd56df41e4072,2,0x3e18dab⟩,
⟨3485,0xdd46dec1e4072,2,0x3e18daa⟩,
⟨3488,0xdc86d341e4072,2,0x3e18da9⟩,
⟨2040,0x1b7d07c03c80f0072,2,0x3e187f8⟩,
⟨3489,0x1b90d8f8c6c1e4072,2,0x3e18da1⟩,
⟨1987,0x3755b7b07c03c80f0072,2,0x3e187f7⟩,
⟨2039,0x1796ba88b8c170038,2,0x27b0d8b⟩,
⟨726,0x5e6ad962e305c029814009a01c009804001a,2,0x27b02d6⟩,
⟨1270,0x6d4c1d406a,2,0x6d28795⟩,
⟨3467,0xdbf6d441d406a,2,0x3ca8da4⟩,
⟨3491,0xdbe6d3c1d406a,2,0x3ca8da3⟩,
⟨3490,0xdbd6d341d406a,2,0x3ca8da2⟩,
⟨3477,0x1b5107803a80e006a,2,0x3ca8d95⟩,
⟨3487,0x36fdb4f07803a80e006a,2,0x3ca8d9f⟩,
⟨3486,0x36f9b4d07803a80e006a,2,0x3ca8d9e⟩,
⟨1980,0x36f5b1f07803a80e006a,2,0x3ca87bc⟩,
⟨1941,0x3721b1f07903a80e406a,2,0x3ca8da1⟩,
⟨2039,0x2f2d75105c02c8070032,2,0x25587f7⟩,
⟨726,0xbcd5b2c1700b20530280134038019009804001a,2,0x25582d6⟩,
⟨1195,0x40a127,2,0x6be0bf4⟩,
⟨3060,0x40a17f,2,0x6be0c93⟩,
⟨3131,0x40a14f,2,0x6be0c3b⟩,
⟨3079,0x40a137,2,0x6be0c07⟩,
⟨3047,0x40a11f,2,0x6be0be7⟩,
⟨3008,0x40a10f,2,0x6be0bc0⟩,
⟨3021,0x40a117,2,0x6be0bcd⟩,
⟨3034,0x40a11b,2,0x6be0bda⟩,
⟨3086,0x40a13f,2,0x6be0c0e⟩,
⟨3105,0x40a147,2,0x6be0c21⟩,
⟨3118,0x40a14b,2,0x6be0c2e⟩,
⟨3156,0x40a15f,2,0x6be0c54⟩,
⟨3180,0x40a16f,2,0x6be0c6c⟩,
⟨3193,0x40a177,2,0x6be0c79⟩,
⟨3206,0x40a17b,2,0x6be0c86⟩,
⟨1855,0x20503901a80cc064,2,0x6be073f⟩,
⟨311,0x40a06a01d00b805800a,2,0x6be0137⟩,
⟨548,0x40a07202d01580a8012,2,0x6be0224⟩,
⟨541,0x40a0b201d00d8066012,2,0x6be021d⟩,
⟨728,0x8140f403e01e00ec06401a,2,0x6be02d8⟩,
⟨403,0x8140dc03e01800bc04c00e,2,0x6be0193⟩,
⟨981,0x8140ec06e034019c08c026,2,0x6be03d5⟩,
⟨622,0x8140ec05e02c015c08c016,2,0x6be026e⟩,
⟨735,0x8140f405e02e016c09401a,2,0x6be02df⟩,
⟨160,0x102821808c02600b0038010007,2,0x6be00a0⟩,
⟨3151,0x41215d,2,0x6be8c4f⟩,
⟨3041,0x41211d,2,0x6be8be1⟩,
⟨3213,0x41217d,2,0x6be8c8d⟩,
⟨3125,0x41214d,2,0x6be8c35⟩,
⟨3004,0x41210d,2,0x6be8bbc⟩,
⟨3035,0x41211b,2,0x6be8bdb⟩,
⟨3100,0x412145,2,0x6be8c1c⟩,
⟨3119,0x41214b,2,0x6be8c2f⟩,
⟨3175,0x41216d,2,0x6be8c67⟩,
⟨3207,0x41217b,2,0x6be8c87⟩,
⟨1856,0x20903901a80cc064,2,0x6be8740⟩,
⟨312,0x41206a01d00b805800a,2,0x6be8138⟩,
⟨549,0x41207202d01580a8012,2,0x6be8225⟩,
⟨18,0x41206401600a004a004,2,0x6be8012⟩,
⟨542,0x4120b201d00d8066012,2,0x6be821e⟩,
⟨729,0x8240f403e01e00ec06401a,2,0x6be82d9⟩,
⟨344,0x8240d803c01800b404800c,2,0x6be8158⟩,
⟨586,0x8240e805c02c0154088014,2,0x6be824a⟩,
⟨28,0x82408802400a0030010005,2,0x6be801c⟩,
⟨954,0x8240e806c0340194088024,2,0x6be83ba⟩,
⟨736,0x8240f405e02e016c09401a,2,0x6be82e0⟩,
⟨794,0x8240f804001e80e805801c,2,0x6be831a⟩,
⟨577,0x8240e803c01c00c8048014,2,0x6be8241⟩,
⟨1670,0x8241e807c03c01d40c8054,2,0x6be8686⟩,
⟨3154,0x42a15d,2,0x6c00c52⟩,
⟨3044,0x42a11d,2,0x6c00be4⟩,
⟨3165,0x42a161,2,0x6c00c5d⟩,
⟨3031,0x42a119,2,0x6c00bd7⟩,
⟨3135,0x42a14f,2,0x6c00c3f⟩,
⟨3128,0x42a14d,2,0x6c00c38⟩,
⟨3115,0x42a149,2,0x6c00c2b⟩,
⟨3018,0x42a111,2,0x6c00bca⟩,
⟨3051,0x42a11f,2,0x6c00beb⟩,
⟨3012,0x42a10f,2,0x6c00bc4⟩,
⟨3025,0x42a117,2,0x6c00bd1⟩,
⟨3038,0x42a11b,2,0x6c00bde⟩,
⟨3058,0x42a121,2,0x6c00bf2⟩,
⟨3103,0x42a145,2,0x6c00c1f⟩,
⟨3109,0x42a147,2,0x6c00c25⟩,
⟨3122,0x42a14b,2,0x6c00c32⟩,
⟨3142,0x42a151,2,0x6c00c46⟩,
⟨3148,0x42a159,2,0x6c00c4c⟩,
⟨552,0x42a07202d01580a8012,2,0x6c00228⟩,
⟨738,0x8540f405e02e016c09401a,2,0x6c002e2⟩,
⟨589,0x8540e805c02c0154088014,2,0x6c0024d⟩,
⟨626,0x8540ec05e02c015c08c016,2,0x6c00272⟩,
⟨31,0x85408802400a0030010005,2,0x6c0001f⟩,
⟨3219,0x44218d,2,0x6c18ca7⟩,
⟨3239,0x44219b,2,0x6c18cc4⟩,
⟨3268,0x44219d,2,0x6c18cca⟩,
⟨3274,0x4421c5,2,0x6c18d00⟩,
⟨3328,0x4421cb,2,0x6c18d12⟩,
⟨3346,0x4421cd,2,0x6c18d18⟩,
⟨3352,0x4421dd,2,0x6c18d30⟩,
⟨3376,0x4421ed,2,0x6c18d48⟩,
⟨3400,0x4421fb,2,0x6c18d66⟩,
⟨3430,0x4421fd,2,0x6c18d6c⟩,
⟨2098,0x1108248114086,2,0x6c18832⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2926,0x22107903a81cc0e4,2,0x6c18b6e⟩,
⟨2530,0x22107202b01500a5,2,0x6c189e2⟩,
⟨2359,0x4420f206d03581a8092,2,0x6c18937⟩,
⟨2230,0x4420ea05d02b815808a,2,0x6c188b6⟩,
⟨1197,0x4420f205d02d8166032,2,0x6c184ad⟩,
⟨2353,0x4420d404e026012a092,2,0x6c18931⟩,
⟨1290,0x8841f40be05e02ec16409a,2,0x6c1850a⟩,
⟨1761,0x8841f40de06e036c19409a,2,0x6c186e1⟩,
⟨2005,0x8841f80f807a83901a8074,2,0x6c187d5⟩,
⟨1679,0x8841e80dc06c0354188094,2,0x6c1868f⟩,
⟨2379,0x8841e80bc05c02c8148094,2,0x6c1894b⟩,
⟨1870,0x8841e80ec07403941880a4,2,0x6c1874e⟩,
⟨1096,0x8841d80bc05802b414808c,2,0x6c18448⟩,
⟨1318,0x8841f80c005e82e815809c,2,0x6c18526⟩,
⟨3062,0x41a127,2,0x6bf0bf6⟩,
⟨3201,0x41a179,2,0x6bf0c81⟩,
⟨3029,0x41a119,2,0x6bf0bd5⟩,
⟨3113,0x41a149,2,0x6bf0c29⟩,
⟨3068,0x41a129,2,0x6bf0bfc⟩,
⟨3081,0x41a137,2,0x6bf0c09⟩,
⟨3000,0x41a109,2,0x6bf0bb8⟩,
⟨3023,0x41a117,2,0x6bf0bcf⟩,
⟨3101,0x41a145,2,0x6bf0c1d⟩,
⟨3107,0x41a147,2,0x6bf0c23⟩,
⟨3146,0x41a159,2,0x6bf0c4a⟩,
⟨3170,0x41a169,2,0x6bf0c62⟩,
⟨3195,0x41a177,2,0x6bf0c7b⟩,
⟨1857,0x20d03901a80cc064,2,0x6bf0741⟩,
⟨546,0x20d01d00d8066012,2,0x6bf0222⟩,
⟨550,0x41a07202d01580a8012,2,0x6bf0226⟩,
⟨19,0x41a06401600a004a004,2,0x6bf0013⟩,
⟨15,0x83412805400e006002a004,2,0x6bf000f⟩,
⟨982,0x8340ec06e034019c08c026,2,0x6bf03d6⟩,
⟨624,0x8340ec05e02c015c08c016,2,0x6bf0270⟩,
⟨587,0x8340e805c02c0154088014,2,0x6bf024b⟩,
⟨29,0x83408802400a0030010005,2,0x6bf001d⟩,
⟨955,0x8340e806c0340194088024,2,0x6bf03bb⟩,
⟨578,0x8340e803c01c00c8048014,2,0x6bf0242⟩,
⟨1671,0x8341e807c03c01d40c8054,2,0x6bf0687⟩,
⟨161,0x106821808c02600b0038010007,2,0x6bf00a1⟩,
⟨3279,0x43a19f,2,0x6c10ccf⟩,
⟨3309,0x43a1b7,2,0x6c10ced⟩,
⟨3244,0x43a18f,2,0x6c10cac⟩,
⟨3256,0x43a197,2,0x6c10cb8⟩,
⟨3267,0x43a19b,2,0x6c10cc3⟩,
⟨3291,0x43a1a7,2,0x6c10cdb⟩,
⟨3315,0x43a1bf,2,0x6c10cf3⟩,
⟨3333,0x43a1c7,2,0x6c10d05⟩,
⟨3345,0x43a1cb,2,0x6c10d11⟩,
⟨3357,0x43a1cf,2,0x6c10d1d⟩,
⟨3381,0x43a1df,2,0x6c10d35⟩,
⟨3405,0x43a1ef,2,0x6c10d4d⟩,
⟨3417,0x43a1f7,2,0x6c10d59⟩,
⟨3429,0x43a1fb,2,0x6c10d65⟩,
⟨3436,0x43a1ff,2,0x6c10d71⟩,
⟨2097,0x10e8248114086,2,0x6c10831⟩,
⟨2925,0x21d07903a81cc0e4,2,0x6c10b6d⟩,
⟨2358,0x43a0f206d03581a8092,2,0x6c10936⟩,
⟨2229,0x43a0ea05d02b815808a,2,0x6c108b5⟩,
⟨1196,0x43a0f205d02d8166032,2,0x6c104ac⟩,
⟨1136,0x8741dc0be05802bc14c08e,2,0x6c10470⟩,
⟨1760,0x8741f40de06e036c19409a,2,0x6c106e0⟩,
⟨1709,0x8741ec0de06c035c18c096,2,0x6c106ad⟩,
⟨1289,0x8741f40be05e02ec16409a,2,0x6c10509⟩,
⟨1897,0x8741ec0ee074039c18c0a6,2,0x6c10769⟩,
⟨154,0x10e831814c096047022010e006,2,0x6c1009a⟩,
⟨3063,0x422127,2,0x6bf8bf7⟩,
⟨3189,0x422171,2,0x6bf8c75⟩,
⟨3134,0x42214f,2,0x6bf8c3e⟩,
⟨3127,0x42214d,2,0x6bf8c37⟩,
⟨3114,0x422149,2,0x6bf8c2a⟩,
⟨3069,0x422129,2,0x6bf8bfd⟩,
⟨3017,0x422111,2,0x6bf8bc9⟩,
⟨3001,0x422109,2,0x6bf8bb9⟩,
⟨3006,0x42210d,2,0x6bf8bbe⟩,
⟨3011,0x42210f,2,0x6bf8bc3⟩,
⟨3076,0x422131,2,0x6bf8c04⟩,
⟨3102,0x422145,2,0x6bf8c1e⟩,
⟨3108,0x422147,2,0x6bf8c24⟩,
⟨3121,0x42214b,2,0x6bf8c31⟩,
⟨3141,0x422151,2,0x6bf8c45⟩,
⟨3171,0x422169,2,0x6bf8c63⟩,
⟨3177,0x42216d,2,0x6bf8c69⟩,
⟨3183,0x42216f,2,0x6bf8c6f⟩,
⟨1858,0x21103901a80cc064,2,0x6bf8742⟩,
⟨314,0x42206a01d00b805800a,2,0x6bf813a⟩,
⟨20,0x42206401600a004a004,2,0x6bf8014⟩,
⟨405,0x8440dc03e01800bc04c00e,2,0x6bf8195⟩,
⟨346,0x8440d803c01800b404800c,2,0x6bf815a⟩,
⟨959,0x8440e806c0340194088024,2,0x6bf83bf⟩,
⟨30,0x84408802400a0030010005,2,0x6bf801e⟩,
⟨979,0x8440ec06e034019c08c026,2,0x6bf83d3⟩,
⟨162,0x108821808c02600b0038010007,2,0x6bf80a2⟩,
⟨3065,0x432127,2,0x6c08bf9⟩,
⟨3097,0x432141,2,0x6c08c19⟩,
⟨3045,0x43211d,2,0x6c08be5⟩,
⟨3032,0x432119,2,0x6c08bd8⟩,
⟨3071,0x432129,2,0x6c08bff⟩,
⟨3019,0x432111,2,0x6c08bcb⟩,
⟨3084,0x432137,2,0x6c08c0c⟩,
⟨3052,0x43211f,2,0x6c08bec⟩,
⟨3078,0x432131,2,0x6c08c06⟩,
⟨3002,0x432109,2,0x6c08bba⟩,
⟨3007,0x43210d,2,0x6c08bbf⟩,
⟨3013,0x43210f,2,0x6c08bc5⟩,
⟨3026,0x432117,2,0x6c08bd2⟩,
⟨3039,0x43211b,2,0x6c08bdf⟩,
⟨3059,0x432121,2,0x6c08bf3⟩,
⟨3091,0x43213f,2,0x6c08c13⟩,
⟨316,0x43206a01d00b805800a,2,0x6c0813c⟩,
⟨545,0x4320b201d00d8066012,2,0x6c08221⟩,
⟨733,0x8640f403e01e00ec06401a,2,0x6c082dd⟩,
⟨407,0x8640dc03e01800bc04c00e,2,0x6c08197⟩,
⟨348,0x8640d803c01800b404800c,2,0x6c0815c⟩,
⟨16,0x86412805400e006002a004,2,0x6c08010⟩,
⟨32,0x86408802400a0030010005,2,0x6c08020⟩,
⟨581,0x8640e803c01c00c8048014,2,0x6c08245⟩,
⟨798,0x8640f804001e80e805801c,2,0x6c0831e⟩,
⟨163,0x10c821808c02600b0038010007,2,0x6c080a3⟩,
⟨3311,0x44a1b7,2,0x6c20cef⟩,
⟨3234,0x44a189,2,0x6c20ca2⟩,
⟨3258,0x44a197,2,0x6c20cba⟩,
⟨3263,0x44a199,2,0x6c20cbf⟩,
⟨3293,0x44a1a7,2,0x6c20cdd⟩,
⟨3299,0x44a1a9,2,0x6c20ce3⟩,
⟨3329,0x44a1c5,2,0x6c20d01⟩,
⟨3335,0x44a1c7,2,0x6c20d07⟩,
⟨3341,0x44a1c9,2,0x6c20d0d⟩,
⟨3371,0x44a1d9,2,0x6c20d2b⟩,
⟨3395,0x44a1e9,2,0x6c20d43⟩,
⟨3419,0x44a1f7,2,0x6c20d5b⟩,
⟨3425,0x44a1f9,2,0x6c20d61⟩,
⟨2099,0x1128248114086,2,0x6c20833⟩,
⟨2927,0x22507903a81cc0e4,2,0x6c20b6f⟩,
⟨2531,0x22507202b01500a5,2,0x6c209e3⟩,
⟨2360,0x44a0f206d03581a8092,2,0x6c20938⟩,
⟨2354,0x44a0d404e026012a092,2,0x6c20932⟩,
⟨1198,0x44a0f205d02d8166032,2,0x6c204ae⟩,
⟨1680,0x8941e80dc06c0354188094,2,0x6c20690⟩,
⟨1871,0x8941e80ec07403941880a4,2,0x6c2074f⟩,
⟨2380,0x8941e80bc05c02c8148094,2,0x6c2094c⟩,
⟨1711,0x8941ec0de06c035c18c096,2,0x6c206af⟩,
⟨1899,0x8941ec0ee074039c18c0a6,2,0x6c2076b⟩,
⟨2006,0x8941f80f807a83901a8074,2,0x6c207d6⟩,
⟨156,0x112831814c096047022010e006,2,0x6c2009c⟩,
⟨3253,0x452191,2,0x6c28cb5⟩,
⟨3408,0x4521ef,2,0x6c28d50⟩,
⟨3235,0x452189,2,0x6c28ca3⟩,
⟨3241,0x45218d,2,0x6c28ca9⟩,
⟨3247,0x45218f,2,0x6c28caf⟩,
⟨3294,0x4521a7,2,0x6c28cde⟩,
⟨3300,0x4521a9,2,0x6c28ce4⟩,
⟨3306,0x4521b1,2,0x6c28cea⟩,
⟨3330,0x4521c5,2,0x6c28d02⟩,
⟨3336,0x4521c7,2,0x6c28d08⟩,
⟨3342,0x4521c9,2,0x6c28d0e⟩,
⟨3348,0x4521cb,2,0x6c28d14⟩,
⟨3354,0x4521cd,2,0x6c28d1a⟩,
⟨3360,0x4521cf,2,0x6c28d20⟩,
⟨3366,0x4521d1,2,0x6c28d26⟩,
⟨3396,0x4521e9,2,0x6c28d44⟩,
⟨3402,0x4521ed,2,0x6c28d4a⟩,
⟨3414,0x4521f1,2,0x6c28d56⟩,
⟨2100,0x1148248114086,2,0x6c28834⟩,
⟨2928,0x22907903a81cc0e4,2,0x6c28b70⟩,
⟨2532,0x22907202b01500a5,2,0x6c289e4⟩,
⟨2232,0x4520ea05d02b815808a,2,0x6c288b8⟩,
⟨1139,0x8a41dc0be05802bc14c08e,2,0x6c28473⟩,
⟨1872,0x8a41e80ec07403941880a4,2,0x6c28750⟩,
⟨1098,0x8a41d80bc05802b414808c,2,0x6c2844a⟩,
⟨1900,0x8a41ec0ee074039c18c0a6,2,0x6c2876c⟩,
⟨157,0x114831814c096047022010e006,2,0x6c2809d⟩,
⟨3255,0x462191,2,0x6c38cb7⟩,
⟨3284,0x46219f,2,0x6c38cd4⟩,
⟨3314,0x4621b7,2,0x6c38cf2⟩,
⟨3266,0x462199,2,0x6c38cc2⟩,
⟨3272,0x46219b,2,0x6c38cc8⟩,
⟨3320,0x4621bf,2,0x6c38cf8⟩,
⟨3278,0x46219d,2,0x6c38cce⟩,
⟨3302,0x4621a9,2,0x6c38ce6⟩,
⟨3237,0x462189,2,0x6c38ca5⟩,
⟨3243,0x46218d,2,0x6c38cab⟩,
⟨3249,0x46218f,2,0x6c38cb1⟩,
⟨3260,0x462197,2,0x6c38cbc⟩,
⟨3290,0x4621a1,2,0x6c38cda⟩,
⟨3296,0x4621a7,2,0x6c38ce0⟩,
⟨3308,0x4621b1,2,0x6c38cec⟩,
⟨3326,0x4621c1,2,0x6c38cfe⟩,
⟨2102,0x1188248114086,2,0x6c38836⟩,
⟨2534,0x23107202b01500a5,2,0x6c389e6⟩,
⟨2234,0x4620ea05d02b815808a,2,0x6c388ba⟩,
⟨1201,0x4620f205d02d8166032,2,0x6c384b1⟩,
⟨2357,0x4620d404e026012a092,2,0x6c38935⟩,
⟨1141,0x8c41dc0be05802bc14c08e,2,0x6c38475⟩,
⟨2383,0x8c41e80bc05c02c8148094,2,0x6c3894f⟩,
⟨1100,0x8c41d80bc05802b414808c,2,0x6c3844c⟩,
⟨1294,0x8c41f40be05e02ec16409a,2,0x6c3850e⟩,
⟨1269,0x8c41f00c005c82d8150098,2,0x6c384f5⟩,
⟨159,0x118831814c096047022010e006,2,0x6c3809f⟩,
⟨3254,0x45a191,2,0x6c30cb6⟩,
⟨3283,0x45a19f,2,0x6c30cd3⟩,
⟨3265,0x45a199,2,0x6c30cc1⟩,
⟨3391,0x45a1e1,2,0x6c30d3f⟩,
⟨3271,0x45a19b,2,0x6c30cc7⟩,
⟨3236,0x45a189,2,0x6c30ca4⟩,
⟨3242,0x45a18d,2,0x6c30caa⟩,
⟨3248,0x45a18f,2,0x6c30cb0⟩,
⟨3277,0x45a19d,2,0x6c30ccd⟩,
⟨3289,0x45a1a1,2,0x6c30cd9⟩,
⟨3331,0x45a1c5,2,0x6c30d03⟩,
⟨3337,0x45a1c7,2,0x6c30d09⟩,
⟨3343,0x45a1c9,2,0x6c30d0f⟩,
⟨3349,0x45a1cb,2,0x6c30d15⟩,
⟨3355,0x45a1cd,2,0x6c30d1b⟩,
⟨3361,0x45a1cf,2,0x6c30d21⟩,
⟨3367,0x45a1d1,2,0x6c30d27⟩,
⟨3373,0x45a1d9,2,0x6c30d2d⟩,
⟨3379,0x45a1dd,2,0x6c30d33⟩,
⟨3385,0x45a1df,2,0x6c30d39⟩,
⟨2101,0x1168248114086,2,0x6c30835⟩,
⟨2362,0x45a0f206d03581a8092,2,0x6c3093a⟩,
⟨2356,0x45a0d404e026012a092,2,0x6c30934⟩,
⟨1682,0x8b41e80dc06c0354188094,2,0x6c30692⟩,
⟨1764,0x8b41f40de06e036c19409a,2,0x6c306e4⟩,
⟨1713,0x8b41ec0de06c035c18c096,2,0x6c306b1⟩,
⟨158,0x116831814c096047022010e006,2,0x6c3009e⟩,
⟨744,0x3340da05d027813601a,2,0x49f82e8⟩,
⟨743,0x3340ba04f027013601a,2,0x49f82e7⟩,
⟨13,0x21804c016004001a004,2,0xc5800d⟩,
⟨361,0x18c06602b013808d,2,0xc58169⟩,
⟨360,0x18c066027012008d,2,0xc58168⟩,
⟨1966,0x3dc0fe077839819c0ae,2,0x3da87ae⟩,
⟨1965,0x3dc0f0077839819c0ae,2,0x3da87ad⟩,
⟨1968,0x3dc0fe07803bc1cc0ae,2,0x3da87b0⟩,
⟨1967,0x3dc0fe07803bc19c0ae,2,0x3da87af⟩,
⟨2982,0x36a3af2,2,0x5d70ba6⟩,
⟨1915,0x6eab646067,2,0x3be077b⟩,
⟨461,0x65d8120010,2,0x11b01cd⟩,
⟨1758,0x6c8b58e073,2,0x37606de⟩,
⟨1895,0x6eab646072,2,0x3bd8767⟩,
⟨3441,0x65db292092,2,0x11b0d8a⟩,
⟨2959,0xdebeeaf6a60ea,2,0x6eb8b8f⟩,
⟨4,0xcbb002800c004,2,0x38004⟩,
⟨1914,0xdd46def642067,2,0x3be077a⟩,
⟨699,0xce80184042019,2,0x15e82bb⟩,
⟨1909,0xd92e7441d6066,2,0x5c90775⟩,
⟨1908,0xd92eb1f3a2066,2,0x3ba8774⟩,
⟨546,0x10680e806c033,2,0x1178222⟩,
⟨1909,0x1b7f08083fc182075,2,0x6ed07e0⟩,
⟨3,0x8a009002800c004,2,0x28003⟩,
⟨2016,0x18c056027012008d,2,0x45d88b0⟩,
⟨321,0x14a065016809c04b,2,0xa48141⟩,
⟨319,0x14a065016809804b,2,0xa4813f⟩,
⟨2015,0x1b7f08083c4182075,2,0x6ed07df⟩,
⟨317,0x14a065013809804b,2,0xa4813d⟩,
⟨2224,0x21c06a0270130095,2,0x49e0930⟩,
⟨1523,0x1ca06d033819604a,2,0x46185f3⟩,
⟨2225,0x18c06602b012008d,2,0x45d88b1⟩,
⟨1199,0x22805d02d8166032,2,0x53584af⟩,
⟨1200,0x22c05d02d8166032,2,0x53584b0⟩,
⟨1521,0x1ca067033019604a,2,0x46185f1⟩,
⟨1522,0x1ca06d033019604a,2,0x46185f2⟩,
⟨2352,0x22806a0270130095,2,0x49e0933⟩,
⟨543,0x21005900e806c033,2,0x117821f⟩,
⟨544,0x21405900e806c033,2,0x1178220⟩,
⟨320,0x14a02d013809600a,2,0x2fe8140⟩,
⟨318,0x14a02d013009600a,2,0x2fe813e⟩,
⟨539,0x21001d00d8066012,2,0x25d821b⟩,
⟨1660,0x1b50d6383980e6056,2,0x351067c⟩,
⟨540,0x21401d00d8066012,2,0x25d821c⟩,
⟨541,0x20505900e806c033,2,0x117821d⟩,
⟨542,0x20905900e806c033,2,0x117821e⟩,
⟨1197,0x22105d02d8166032,2,0x53584ad⟩,
⟨2353,0x22106a0270130095,2,0x49e0931⟩,
⟨1196,0x21d05d02d8166032,2,0x53584ac⟩,
⟨545,0x21905900e806c033,2,0x1178221⟩,
⟨2354,0x22506a0270130095,2,0x49e0932⟩,
⟨1198,0x22505d02d8166032,2,0x53584ae⟩,
⟨1201,0x23105d02d8166032,2,0x53584b1⟩,
⟨2355,0x23106a0270130095,2,0x49e0935⟩,
⟨2356,0x22d06a0270130095,2,0x49e0934⟩,
⟨2048,0x3f40fe07d836817407a,2,0x5d48800⟩,
⟨2047,0x3f40fc07d836817407a,2,0x5d487ff⟩,
⟨1285,0x2f407e03e01ec0b403a,2,0x3cc8505⟩,
⟨1287,0x2f40fa03f01ec0b403a,2,0x3cc8507⟩,
⟨1286,0x2f40fa03e01ec0b403a,2,0x3cc8506⟩,
⟨1757,0x2f40fa03f01f00f605a,2,0x3cc86dd⟩,
⟨2049,0x3f40fe07e03ec17407a,2,0x5d48801⟩,
⟨1957,0x3d80fc07803b41c80ac,2,0x3d607a5⟩,
⟨1956,0x3d80fc07803b41980ac,2,0x3d607a4⟩,
⟨1955,0x3d80f007683901980ac,2,0x3d607a3⟩,
⟨537,0x23405a01d007803801b,2,0x1170219⟩,
⟨309,0x23409a02d00e803c01b,2,0xa28135⟩,
⟨741,0x3340da04f027013601a,2,0x45f82e5⟩,
⟨742,0x3340da05d027013601a,2,0x45f82e6⟩,
⟨2227,0x3340da05d027813809b,2,0x45f88b3⟩,
⟨129,0x37ae079030815409a005,2,0x3528081⟩,
⟨2021,0x3ec0fe07c03dc1cc0b6,2,0x3f507e5⟩,
⟨2020,0x3ec0fe07c03dc1ac0b6,2,0x3f507e4⟩,
⟨2022,0x3ec0fe07c03dc1cc0d6,2,0x3f507e6⟩,
⟨14,0x40805400e006002a004,2,0x131800e⟩,
⟨1,0x32f0090008002800c004,2,0x38001⟩,
⟨418,0x31c0ae04f024011e086,2,0xe581a2⟩,
⟨421,0x31c0ce057027811e086,2,0xe581a5⟩,
⟨419,0x31c0ce04f024011e086,2,0xe581a3⟩,
⟨420,0x31c0ce057024011e086,2,0xe581a4⟩,
⟨2018,0x3ec0f807b83981ac0b6,2,0x3f507e2⟩,
⟨632,0x32c0d605b027812e086,2,0x14a8278⟩,
⟨12,0x21804c016007001a004,2,0xc5800c⟩,
⟨2357,0x3f40fe07e03ec1b40ba,2,0x5d48a82⟩,
⟨422,0x31c0ce057027812008f,2,0xe581a6⟩,
⟨307,0x23409a02d007803801b,2,0xa28133⟩,
⟨306,0x23409a01d007803801b,2,0xa28132⟩,
⟨308,0x23409a02d00e803801b,2,0xa28134⟩,
⟨143,0x22c05601b007802e006,2,0x14a808f⟩,
⟨142,0x22c05601b006002e006,2,0x14a808e⟩,
⟨141,0x22c05600f006002e006,2,0x14a808d⟩,
⟨140,0x22c03600f006002e006,2,0x14a808c⟩,
⟨137,0x21c04e017007801e006,2,0xe58089⟩,
⟨134,0x21c02e00f004001e006,2,0xe58086⟩,
⟨136,0x21c04e017004001e006,2,0xe58088⟩,
⟨305,0x21c04e017007802000f,2,0xe58131⟩,
⟨135,0x21c04e00f004001e006,2,0xe58087⟩,
⟨304,0x21804c016007002000d,2,0xc58130⟩,
⟨1288,0x2f40fa03f01f00f603a,2,0x3cc8508⟩,
⟨1093,0x2d807c03801b409802c,2,0x3d60445⟩,
⟨1091,0x2d8070036819009802c,2,0x3d60443⟩,
⟨1540,0x2d807c03801b40c804c,2,0x3d60604⟩,
⟨1094,0x2d807c03801b40c802c,2,0x3d60446⟩,
⟨1134,0x2dc07e03801bc09c02e,2,0x3da846e⟩,
⟨1132,0x2dc070037819809c02e,2,0x3da846c⟩,
⟨1135,0x2dc07e03801bc0cc02e,2,0x3da846f⟩,
⟨1587,0x2dc07e03801bc0cc04e,2,0x3da8633⟩,
⟨2051,0x3f40fe07e03ec1b407a,2,0x5d48803⟩,
⟨2019,0x3ec0fe07b83981ac0b6,2,0x3f507e3⟩,
⟨2004,0x4380fc07c03d41c80d4,2,0x3f087d4⟩,
⟨2007,0x4500fc07c03d41c80d4,2,0x3f087d7⟩,
⟨2008,0x4580fc07c03d41c80d4,2,0x3f087d8⟩,
⟨2009,0x4600fc07c03d41c80d4,2,0x5d387d9⟩,
⟨1133,0x2dc07e037819809c02e,2,0x3da846d⟩,
⟨630,0x32c0d604f026012e086,2,0x14a8276⟩,
⟨631,0x32c0d605b026012e086,2,0x14a8277⟩,
⟨629,0x32c0b604f026012e086,2,0x14a8275⟩,
⟨633,0x32c0d605b0278130097,2,0x14a8279⟩,
⟨1969,0x3dc0fe07803bc1cc0ce,2,0x3da87b1⟩,
⟨1669,0x40807c03c01d40c8054,2,0x3f08685⟩,
⟨1672,0x42007c03c01d40c8054,2,0x3f08688⟩,
⟨1673,0x42807c03c01d40c8054,2,0x3f08689⟩,
⟨1674,0x43007c03c01d40c8054,2,0x3f0868a⟩,
⟨1954,0x3d80fc07683901980ac,2,0x3d607a2⟩,
⟨1958,0x3d80fc07803b41c80cc,2,0x3d607a6⟩,
⟨2084,0x3fc10007f83ac1ae0be,2,0x4150824⟩,
⟨2690,0x4fe1fa07f03ec1b40ba,2,0x5d48a83⟩,
⟨99,0x2500300148098032005,2,0x1618063⟩,
⟨1092,0x2d807c036819009802c,2,0x3cb0444⟩,
⟨2598,0x3d80f007683901ba0ac,2,0x5c80a26⟩,
⟨2613,0x4941fa07f03ec1b40ad,2,0x5d48a35⟩,
⟨2079,0x3f80fd07d03e41d80c1,2,0x411881f⟩,
⟨73,0x23004100c8058022005,2,0x16a8049⟩,
⟨2068,0x3f810007e83b01b609b,2,0x4118814⟩,
⟨857,0x33c0e106f02dc13e08b,2,0x1bd0359⟩,
⟨810,0x3380e106e02f013a08b,2,0x1a5832a⟩,
⟨1513,0x2e007903881ac0c2049,2,0x39405e9⟩,
⟨38,0x25006701800a4032005,2,0x188026⟩,
⟨2341,0x3e00f10758384182091,2,0x5538925⟩,
⟨995,0x34819fd07582d8052027,2,0x52703e3⟩,
⟨1670,0x41207c03c01d40c8054,2,0x3f08686⟩,
⟨2005,0x4420fc07c03d41c80d4,2,0x3f087d5⟩,
⟨15,0x41a05400e006002a004,2,0x131800f⟩,
⟨1671,0x41a07c03c01d40c8054,2,0x3f08687⟩,
⟨16,0x43205400e006002a004,2,0x1318010⟩,
⟨2006,0x44a0fc07c03d41c80d4,2,0x3f087d6⟩,
⟨2226,0x9283340da05d027013608a,2,0x49f88b2⟩,
⟨338,0x4700b603c010007402800c,2,0x1a58152⟩,
⟨2066,0x7f02000fd07a03b01aa095,2,0x4118812⟩,
⟨1284,0x5e81f407b03a81b40b403a,2,0x3cc8504⟩,
⟨776,0x5f810007f03b01b80b601b,2,0x4150308⟩,
⟨1974,0x7c02000f107603a017e0af,2,0x3e087b6⟩,
⟨1262,0x5e010007903b01600aa038,2,0x3ff04ee⟩,
⟨592,0x8100fa06102c0154088014,2,0x3528250⟩,
⟨816,0x6701b60bc050027412808c,2,0x1a58330⟩,
⟨1976,0x7c02000f1076039c1a00b0,2,0x3e087b8⟩,
⟨960,0x6f5c0fa0710340194088024,2,0x3b303c0⟩,
⟨337,0x4700aa04d01e008003a00c,2,0x12c8151⟩,
⟨2080,0x8902000fd07983b01c00cc,2,0x4118820⟩,
⟨1261,0x5e00f20760308154082038,2,0x34d04ed⟩,
⟨1395,0x5e00f207603a01c40d0041,2,0x3ff0573⟩,
⟨1388,0x5e00f207403881a00b0041,2,0x3ff056c⟩,
⟨130,0x6f5c0e8071034019409a005,2,0x3b30082⟩,
⟨950,0x4a00d004101b80bc052024,2,0x26703b6⟩,
⟨1264,0x5e010007903a019c0b0038,2,0x3ff04f0⟩,
⟨211,0x44008202f00f8044018008,2,0x10480d3⟩,
⟨117,0x4a00e20680248104052005,2,0x21b0075⟩,
⟨2033,0x7e02000fd07c83d81d00b7,2,0x3ff07f1⟩,
⟨1731,0x99849417803f81e40e8057,2,0x36206c3⟩,
⟨39,0x5200d00550248118032005,2,0x190027⟩,
⟨799,0x6b2b2ee0c105e80e805801c,2,0x517031f⟩,
⟨2154,0x8003fc1e60e106082dc13e087,2,0x4df886a⟩,
⟨219,0x8c00e003e01b00c805001e008,2,0x16a80db⟩,
⟨1875,0x11603d01d80e807283541920a9,2,0x3b30753⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1975,0xf804001e20ee07603941920b0,2,0x3e087b7⟩,
⟨396,0x88014008202d010007402200e,2,0x10c018c⟩,
⟨1047,0x8003e41ca0d805c02c0152088,2,0x21b0417⟩,
⟨2034,0x12507e01f20f4074039c1b00b8,2,0x3ff07f2⟩,
⟨486,0xf083601a00a004c8244118087,2,0x10c01e6⟩,
⟨875,0xbf02000fe07d03b016c07c01f,2,0x415036b⟩,
⟨2070,0xfe04001fa0f4072837015a07c,2,0x5180816⟩,
⟨1484,0x12507e41d00d80648264122087,2,0x2f805cc⟩,
⟨233,0x8c018409204101c0064028008,2,0x16a80e9⟩,
⟨194,0x9b02d807c03701900a4032007,2,0x16200c2⟩,
⟨1675,0x7a01f00f007503501a40cc054,2,0x3e4068b⟩,
⟨2143,0x13306d81ec0b705902a412c087,2,0x50a885f⟩,
⟨1483,0xe4039c1b00d006482a4110087,2,0x2f805cb⟩,
⟨493,0xc803341920b00500274122088,2,0x10c01ed⟩,
⟨510,0xce806601b009904b0104042011,2,0x1da01fe⟩,
⟨226,0x8c01840ae02000f8064028008,2,0x16a80e2⟩,
⟨2067,0xdd588902000f306682b813607c,2,0x5c90813⟩,
⟨1420,0xa401c40d005802b813c092044,2,0x2f8058c⟩,
⟨485,0xc8038419e0b00500244110087,2,0x10c01e5⟩,
⟨1978,0xf803fc1f20f107603a01ce0b0,2,0x3e087ba⟩,
⟨902,0xb0038010006102a8134092020,2,0x2eb8386⟩,
⟨214,0xcbb04401200500180080018008,2,0x11b00d6⟩,
⟨942,0xce8092c2fc07f03581840ba021,2,0x1d783ae⟩,
⟨554,0xd6484040f407803581700b2055,2,0x118022a⟩,
⟨513,0xdeb819c09e03e01800bc04c011,2,0x2470201⟩,
⟨1045,0x7c83d81ca0d805802a414c088,2,0x21b0415⟩,
⟨2030,0x10007c83cc1b00b8050026412c088,2,0x3ff07ee⟩,
⟨2142,0x10007f83cc1bc0b7054827c12c087,2,0x50a885e⟩,
⟨26,0x1bd702c011004001900a0030010005,2,0x16a801a⟩,
⟨2112,0xbc05b828013a09a04c8230110087,2,0x4c20840⟩,
⟨1759,0xfd07a03ac1bc0db05e027413407c,2,0x37886df⟩,
⟨1868,0xfd07d03a01ca0dc06683241780a4,2,0x3b3074c⟩,
⟨806,0xfd07a03ac1b60c104f827409a01c,2,0x3788326⟩,
⟨2027,0x24a11403e41d00e706c0264110087,2,0x3ff07eb⟩,
⟨1048,0x24a0e483e41ca0d805c02a4110028,2,0x50e8418⟩,
⟨340,0x1ac608e02b412208d02a80f0040014,2,0xc58154⟩,
⟨80,0x1a6c04c01a00ca06102a8104022005,2,0x3528050⟩,
⟨1489,0x19107c83c81d40d8068032418c088,2,0x2f805d1⟩,
⟨1039,0x1a6c10e036016e0b004c822010e028,2,0x4c2040f⟩,
⟨1088,0x1b24d4ee6e80fe07102d810407e031,2,0x22b0440⟩,
⟨75,0xb704001700820370148074022005,2,0xfb804b⟩,
⟨101,0x1bd705b816007003701800a4032005,2,0x16a8065⟩,
⟨2185,0x1f80d404001f20e806c02c0152088,2,0x50b8889⟩,
⟨1368,0xff07c83d01b00c105b82c0140040,2,0x5578558⟩,
⟨866,0x375614008083f41f204101e00e004001f,2,0x5570362⟩,
⟨84,0x37ae09802e016008202000e8064028005,2,0x1a58054⟩,
⟨856,0x3c20de06682bc14009f04b024411001e,2,0x4768358⟩,
⟨95,0x37af9a203a00f006e032010007c032005,2,0x162005f⟩,
⟨1360,0x2000fd07d03d01d80c105f02e0140040,2,0x4118550⟩,
⟨102,0x40809c03e81ec0700320100074034005,2,0x19f8066⟩,
⟨1359,0x2000fd07d03d01d80c105f02dc140040,2,0x411854f⟩,
⟨1358,0x2000fd07d03d01d80c105f0280132040,2,0x411854e⟩,
⟨1031,0x1f20e506c03581820a904c821c082028,2,0x5be0407⟩,
⟨2384,0x4941f80db03e41ec0e805b829812c095,2,0x4ae0950⟩,
⟨1042,0x4941a807b03a016e0a9053026412c088,2,0x21b0412⟩,
⟨952,0x37ae08003e81d00d80680328154078024,2,0x3b303b8⟩,
⟨1371,0x1fa0fa07a03c41d80c105c02c0140040,2,0x546855b⟩,
⟨100,0x2320a8035019c08802e01680a4032005,2,0x22d0064⟩,
⟨584,0x1a807903381840b80550220104070014,2,0x34d0248⟩,
⟨484,0x33a024b0c803c419a0b00500244110087,2,0x10c01e4⟩,
⟨1708,0x2000f907b03a01bc0d806b831812c078,2,0x36286ac⟩,
⟨951,0x4080b703c81d00e206802080dc052024,2,0x26703b7⟩,
⟨483,0x33a024b0c8034019a0b00500244110087,2,0x10c01e3⟩,
⟨1823,0x1f20e5070836c1a00c906082e0140060,2,0x578071f⟩,
⟨583,0x37ae0c103c81d80e806802080c8048014,2,0x27c8247⟩,
⟨480,0x358c190050024411808804381840a2049,2,0x10c01e0⟩,
⟨58,0x34d80d405401a00b805802a8124018005,2,0x351003a⟩,
⟨2028,0x2000f907a03a81920b80500264128087,2,0x3ff07ec⟩,
⟨1676,0x1e80dc06a83341920b804c825810e054,2,0x4aa868c⟩,
⟨677,0x1aa0d0066832418c0b804c8258110048,2,0x16a82a5⟩,
⟨681,0x1e80dc06a83341920a004c8258110054,2,0x16a82a9⟩,
⟨1819,0x1c20de06a834019a0c90630280110060,2,0x583071b⟩,
⟨1481,0x1d00e106e035c19e0c906202800c0048,2,0x57105c9⟩,
⟨246,0x10007103701b00d003801800a4048008,2,0x3e080f6⟩,
⟨37,0x37ae0fc04001f40b20550168050010005,2,0x370025⟩,
⟨94,0x6f5c16e09802e01540780370100074032005,2,0x1a5805e⟩,
⟨668,0x3cc1780b805602a014009904b0250110024,2,0x16a829c⟩,
⟨42,0x99849614803d01a00b00570280124010005,2,0x2f8002a⟩,
⟨678,0x6741d60de06782e014009904b025010e04e,2,0x16a82a6⟩,
⟨679,0x8801d60de06782e014009904b025010e04e,2,0x16a82a7⟩,
⟨1818,0x3f41f40f907a03b01c20de06e0340140060,2,0x411871a⟩,
⟨865,0x6ea41fc09e04001780ae03701880bc04001f,2,0x23e8361⟩,
⟨97,0x4641c00c103a01a808202e0148080032005,2,0x16a8061⟩,
⟨228,0x50416e05501e00e006e0240100064028008,2,0x16a80e4⟩,
⟨575,0x6f5c1820b703c81d00d004101b80a4048014,2,0x267023f⟩,
⟨232,0x4d82300b602b80f80700370190064028008,2,0x16a80e8⟩,
⟨60,0x6b181e80d806a83241780a000e004401a005,2,0x352803c⟩,
⟨1419,0x6a41e40ea07403901b00d4064822010e044,2,0x2f8058b⟩,
⟨683,0x8702000fd07583601780b804c825811007c,2,0x16a82ab⟩,
⟨251,0x2a00f207403881a00b004101c00a4048008,2,0x3ff00fb⟩,
⟨227,0x2a00f206703080a404c0240100064028008,2,0x16a80e3⟩,
⟨248,0x4d82500b603380f807003701900a4048008,2,0x21b00f8⟩,
⟨487,0x6683200da06683241740b0050026c122087,2,0x10c01e7⟩,
⟨1024,0x69001d00b805b82c01520a004c825010e02e,2,0x21b0400⟩,
⟨85,0x6a702300c805401840b004101c0064028005,2,0x16a8055⟩,
⟨1480,0x3a01c20de06a834019a0c905002200c0048,2,0x58305c8⟩,
⟨230,0x6be359211806b03500ba0380100064028008,2,0x16a80e6⟩,
⟨1030,0x7041f20ea05f02e016e0b0054829812c036,2,0x21b0406⟩,
⟨808,0x6bdb53a19c07c83d414009d04881f40ba01c,2,0x6e50328⟩,
⟨478,0xe406401d00e106c03241600a0048822010e010,2,0x2f801de⟩,
⟨852,0x8003c41820be05e02e014009f04d0258122087,2,0x1bd0354⟩,
⟨207,0x8d044013405a02080bc04001b0088030014008,2,0x11700cf⟩,
⟨474,0xcf06401820a004f826812c091046022010e041,2,0x10c01da⟩,
⟨479,0xe406401f20e807083241600a0048822010e010,2,0x2f801df⟩,
⟨682,0xdd5899c36c19806c0304152099044021c0f2077,2,0x16a82aa⟩,
⟨662,0xcdd03841aa0cd064831817409b00f0070036018,2,0x45f8296⟩,
⟨1800,0xf007781c20dc06a834019c0c905002780c005e,2,0x5980708⟩,
⟨35,0x133092c25209002800c005e02000e0044010005,2,0x2410023⟩,
⟨1820,0x1e00cd04001c20da06c033c19a0ba050026c114060,2,0x49f871c⟩,
⟨132,0x24a07001d00d4029013809004001900a0028010006,2,0x16a8084⟩,
⟨460,0x1976076034019a0bc05802b41480a00450220058010,2,0x11b01cc⟩,
⟨96,0xc105b81d00d404101b80c005c0290130080032005,2,0x16a8060⟩,
⟨231,0x12808c030416e0a8034010406e0290120064028008,2,0x16a80e7⟩,
⟨1385,0xf207383901b00d406483041520990438120088041,2,0x5c18569⟩,
⟨1095,0x10007e83d01e20e506e02f01740b0057023011402c,2,0x4118447⟩,
⟨482,0x1e00c804001c20d806482c013a09b048821c0c0010,2,0x48881e2⟩,
⟨1361,0x2000f607503041780ba05b82c8132094048822810e040,2,0x4868551⟩,
⟨36,0x2320a803a01c80d404401e00e80700300148074010005,2,0x2c0024⟩,
⟨848,0x39019e07403841b00c906202f814009f04b021c0c2048,2,0x1bd0350⟩,
⟨342,0x37561fc06e03541800bc03e0104070030016809004000c,2,0x2338156⟩,
⟨1260,0x8602f007e03e01d80ea07203801a00c806002c0150080038,2,0x64f84ec⟩,
⟨1479,0x9984961e00e403e81d00e106f03701920c60500264110060,2,0x2f805c7⟩,
⟨620,0xff06f826c10007f83e81bc0c005d02d813c03e01c00dc064016,2,0x415026c⟩,
⟨59,0xd656a741d80e806e03601a00ca064828012208702400b401a005,2,0x1f003b⟩,
⟨280,0x3645ac6d3603601920b704381e40ca06002b015007402c0140080032009,2,0x2f80118⟩,
⟨225,0x4200f405b82600f007203881900a804101c00dc06002400e8064028008,2,0x60b80e1⟩,
⟨1384,0xfc072038819007c83a01b00d406803301920c105c02801220880438120088041,2,0x3ff0568⟩,
⟨2691,0x25208003c81d80d003e01c00dc04c016,6,0x27a026a1904301c5fe8bfa⟩,
⟨3452,0x8b01e20ea06082e816208a,3,0x22e45200a29⟩,
⟨3453,0x4580f305e02e0148094,3,0x25385358ba7⟩,
⟨3454,0x6b2353619e07f82f814009f04b00bc02200f,5,0x9c40c760d680d601cb⟩,
⟨3455,0x22208003c81d00e40680308168070012,7,0x1a6811384f209de32045e48bc8⟩,
⟨3456,0x19a406c02e014009b04b0070030004,11,0x254c4a48334056832f86b888320030005c45f893f⟩,
⟨3457,0x3755a6f,6,0x3e687c51b8637106e08dc2⟩,
⟨3458,0x1b607f839c17c0b805b82c812c087,3,0x25884398a78⟩,
⟨3459,0x34800c105881ac058028,3,0x1e6c1fd848c⟩,
⟨3460,0x43a0ff05f02b814009f04d0258120086,6,0xd209c411d00d706560ccf⟩,
⟨3461,0x6eab2ec07201d00b8058004,13,0x47908a0364446008c2118200606b887c21b86370021c8d81⟩,
⟨3462,0x8841fe0f206f835013e092,3,0x24dc4e409c6⟩,
⟨3463,0xd805f028013e09a04c8258122087,6,0x65f8cd1110a23a04218851⟩,
⟨3466,0x3640086,5,0xdc01b8620e06e38948⟩,
⟨3489,0xd9165d81d6086,7,0x25186e18d711b8020dc5cb88c4⟩,
⟨3492,0x1baacbb02180e406b,8,0xf8435c46e188371b801e683d08d81⟩,
⟨3493,0x1b00bc05c02c414009d04d026412c090,10,0x45888da11b80ccc1958cc4192632f84a48953⟩,
⟨3494,0x21504d00f007402000f007402800c,5,0x13502a4053c5ef0be4⟩,
⟨1940,0x6deb64206a,4,0x170636883ca0dd0⟩,
⟨3495,0x1b2204981680ac054,5,0xd980cfe250c4a20942⟩,
⟨3496,0x49610006c030417c0b80500274132096,6,0x6608cfd129227304a989a9⟩,
⟨3497,0x33fc0f106082c4058028,3,0xffc5148a12⟩,
⟨3498,0x34d80c105d02c4074028,3,0x284c6c80420⟩,
⟨3499,0x17003c81c40d006703080c005e011,4,0x926122810b8728⟩,
⟨3500,0x6eab6f60f806d01e00ce05a,11,0x1d546cb8da3175c2df05c907c30ff41dfc3ac877c⟩,
⟨3548,0x5c022007903881a00c20300178080022008,5,0x1bc01b2124c10b8728⟩,
⟨3549,0x12580a4022009,3,0x20053802e⟩,
⟨3550,0x3755b7c06d01cc0cc05a,10,0x5cb8da31b801d246e18d970f9c1f403cc0763⟩,
⟨3551,0x6eab6f60f806d01e00cc05a,13,0x75f1b461d143b80d97175c2e185be0b920f8637786eb07fa⟩,
⟨3552,0x1baad9083e00f0067,10,0x3aa8da316f82e483e187fa0efe1d643ca077c⟩,
⟨3553,0x4a00700300148098022005,3,0x3cc017006d⟩,
⟨3554,0x34800c105880b8058028,5,0x45008f2282450683fb⟩,
⟨3555,0x6deb642066,4,0xebe1d243ca0dd5⟩,
⟨3556,0xdbe6c841e6066,8,0x1b461d7c3b80745170c2df05c90dd6⟩,
⟨3556,0x1baad9083e00f0066,12,0x172e37006d18dc30e921f383cc07630f8637906f187fa⟩,
⟨3557,0x1b2009400e807003701800b0052011,8,0x7b810e46f08dc0002e370c6c50dc7⟩,
⟨3558,0x65d8280128040010406e03001780a4040011,10,0x5380f300080f286f0837e07b812000a384ce⟩,
⟨3559,0x17809401e40ce06102080dc060029,8,0x79e13d01da843409b815c026703df⟩,
⟨3560,0xdbf6b1c1e6067,7,0x1d586c58bac16f82e483ac877c⟩,
⟨3561,0x6df369b94809403c017606701c00c0052026,8,0x76a01b421980181b3c2308544877c⟩,
⟨3562,0x1b7cd9083c00e0067,7,0x1d545bc8d9c1b3c1d643be0dd0⟩,
⟨3563,0xa004a00e2067030810407c03801800a404c020,5,0x3ca076a0df8219856f⟩,
⟨3564,0x6c841f00f007501e00e0067,10,0x5be07550ff036786e8077f0eb2367c3fd877c⟩,
⟨3565,0x690b3a20c105880b8058028,5,0x44e08f4282450683fa⟩,
⟨3566,0x1b7ed9183c00e0067,7,0x1d585bc8d941b3e1d643be0dd1⟩,
⟨3567,0x1bc0d8067832417c0a004f826412c087,6,0x65f8cd1110a0d684250856⟩,
⟨3568,0xd9267441820b104881c00ce028,10,0x3930dee175a37246e20dc2083c248c48e077f⟩,
⟨3569,0x3601780bb05c02c414009f04e826412c090,2,0x4c98da5⟩,
⟨3570,0xa002000c204101f00e006001d,3,0xdf819f033b⟩,
⟨3571,0x1b24d6483c00e0067,5,0x7261bdc2eb46e4877f⟩,
⟨3572,0x4a00d006701b80c0052024,3,0xed41ef8429⟩,
⟨3573,0x19d012584400e206101800a403a011,13,0xd6007a085c1000ddd043000606b88db11b6624fc45f8991⟩,
⟨3574,0x4a00ce03701800a4022005,3,0x37841ef8429⟩,
⟨3575,0xbc04a010007903380dc060029,6,0x27a03cf09b837d021a042b⟩,
⟨3576,0x12584a00d006701c00c0052008,5,0x800da031407b80fd⟩,
⟨3577,0xd9267441820b105681c00ce028,6,0x6e20dc21be610785148a09⟩,
⟨3578,0x1bab08e030417a061010007402800c,5,0x3491044054c5468531⟩,
⟨512,0x1babce8092c2380c105e818403a011,11,0x37e801e820000b000606b88db11b6624fc45f8991⟩,
⟨3579,0x19d107c01e00cc064,17,0x7f81b461b785d607490e94362c5ca07fb0f3e37086e207f91b8e370c6e00db9⟩,
⟨3580,0x1b2107c03c01d407803901c00d4066,7,0x2e183b807f81b3e36783fd8dd0⟩,
⟨3581,0x33c0be050027c12c08b,3,0x23a045e08bf⟩,
⟨3582,0x7d036017c0bc05d82e01640a004f8274132096,5,0xcc10a1a25244c98953⟩,
⟨3583,0x36fdb2307803a80e0066,5,0x75f1b3e1d286e88d94⟩,
⟨3584,0xa001f40c204101f00e0060020,3,0xdf82950571⟩,
⟨1677,0x6c93592093,7,0x132c34f0b2b0d1a250c4a20942⟩,
⟨3585,0x6dfb6460f003c81a40cc029,4,0x1b281d2821a8431⟩,
⟨3586,0xd6383c01d407903501a40cc029,10,0x39306de17581d286cf8d950e9210d42188dc7⟩,
⟨3587,0x1acacdd80e805c02c,6,0x226847b145a29106c9043d⟩,
⟨3588,0x6dfb6462670bc05c02800ea03c81c40d00660308104060027,16,0xf2e124c6c583a40e940df83b2052e0d8e15cc1f703f614da13382660570⟩,
⟨3588,0x6dfb6462670bc05c028012807803a80f20660308104060029,21,0x49007481e5c3cb037e1b16134c3a504f409e40f101e783ca076a38106ff8e0114da13382660570⟩,
⟨3589,0xd926b2758e2670bc05c028012807803a80f20660308104060029,5,0x7261c081f345d68dc9⟩,
⟨3590,0xda86b1c1e60e4,3,0x2dd05d60b86⟩,
⟨3591,0xd3767441820ba05880e8058028,5,0x44e1b7828246c8841e⟩,
⟨3592,0x2f007903b01c40ca041,3,0x15cc3ad8764⟩,
⟨3593,0x69081e20c105880b8058028,3,0x11e86d48a40⟩,
⟨3594,0x34019bb06082c4058028,4,0x1412113420e0dba⟩,
⟨3595,0x3e81b00be05e02ec1700b2050026412c093,5,0xcbf1292142c49e093f⟩,
⟨3596,0xb8044010007903881940c20300178080022005,7,0x53401601bc1bb8124c3ad8217⟩,
⟨3597,0x68033a20f106082c4058028,3,0xff85148a12⟩,
⟨3598,0x22d11287f036c19e08003fc1fa0fa07502f81780b805b82c814009f04e826812408a,15,0x20704d80b7e12742dbc5d409621390271842b835c11d036084318833⟩,
⟨3599,0x690b3a20f106082c405c02c,4,0x8f411385200a29⟩,
⟨3600,0x25007903280c0052008,4,0x1ee10c41e2042b⟩,
⟨3601,0x3649ac90bc02000f207403401840b4038,4,0xcf41a6827784f2⟩,
⟨3602,0x68033a20c10588244058028,3,0xff848e091f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨3603,0x2210ff07782000ff07d03801b40d606a02f813c092,6,0x58c870a152a2a505d40937⟩,
⟨3604,0x19a2088027012006102480c0010005,7,0x35010801f8007a073419b0db1⟩,
⟨3583,0x1b7ed9183c00e0066,4,0xee22e0c6ca0dff⟩,
⟨3605,0x6a734da19007882c014009104700a4012005,5,0x9290ba607b001a012f⟩,
⟨3606,0x1a6c06082f415c02c,4,0x8a028f85170a84⟩,
⟨3607,0x1babcd1030417a06102080f8070030,8,0x676380019b082213522a3460d0ddb⟩,
⟨3608,0x34dd9d106082f407402c,5,0xdbc089c36445170a84⟩,
⟨3609,0xd402e016e0b00548290132087,3,0x104c424886d⟩,
⟨3610,0x1a6ece8822c07402c,5,0xdbc089c364446008c2⟩,
⟨3611,0x3300d805c0280132093,3,0x252449e893c⟩,
⟨3612,0x5e010007903b019c0c2049,3,0x1b1c2f385ed⟩,
⟨3613,0x6601b00c905b8280132087,3,0x22144250861⟩,
⟨3614,0x88433c0ff079035017c0a004f825812408e,2,0x6c3035a⟩,
⟨3615,0x8b444a2210cf03fc1e40da06c035017c0b7050027c124087,7,0x1ac442c8a761c3c361849c0863⟩,
⟨3616,0x5e0100079034019c0c2057,3,0x1b1c36006b9⟩,
⟨3617,0xd6566ec1d602c,3,0x11345ca8a39⟩,
⟨3618,0x43a0ea07302f81700b7054829814a096,6,0x5d40b6d12c427a44f78ced⟩,
⟨1017,0x6b2b3a20a801d00b8058028,4,0x1b2428b41fd03f9⟩,
⟨3619,0x3e010007883ac1d00b0,3,0x29545c88b90⟩,
⟨3620,0x36fdb2311083d01ca0c405681e40d2067,6,0x51b0dee0e9c1de03c989ed⟩,
⟨3621,0x6a01ca0c905c02c0152087,4,0x110c286042609e9⟩,
⟨3622,0x6a01d00b805802a4148087,3,0x212c20d0886⟩,
⟨3623,0xd4e03200d404d01d00b805802400a0030010005,6,0x3c001d0ba604e421c8038⟩,
⟨3624,0x49421d07f83a81820bd050027c12c087,13,0x9c811640d684740855116a28b854209a9137e333c6618850⟩,
⟨3625,0x8743820ff06c02f81700b7050027c132087,16,0x1750258870f084b108425544ad888510ba32fc67d0cfb199e33b442d8860⟩,
⟨3626,0x7f82000ff073836c17c09b,5,0xb85104c2a4c4d289a4⟩,
⟨3627,0x4a00f20650148098010005,4,0x1ea10c4038842b⟩,
⟨3628,0x4a00f206502080dc05e029,3,0xed821883c4⟩,
⟨3629,0x5e01000790328184092038,4,0x9e417ac2f38764⟩,
⟨3630,0x874136086,3,0x20c449f88bf⟩,
⟨3631,0x1c008003fc1c00c105e02e01600a0,6,0x5b30a6d0b1229c82ae09ca⟩,
⟨3632,0x4a007002f0148098022005,2,0x6f08203⟩,
⟨3633,0x8b43e0100073838019c0b005682981400960488238110087,14,0x52a866211bc2b7456e087903d002780f608800032005c65b0d27⟩,
⟨3634,0xdd56df758e066,3,0x36643e70776⟩,
⟨3635,0x43a0ff07502f81700b7054829412c087,5,0xd821c4427bc676886d⟩,
⟨3636,0x1bd713383041000790328104052005,13,0xe2b00600fd811f84f408621d9027c84cc14da3000642806d⟩,
⟨3637,0x43a0ea06082f415c08a,3,0x22d45170a84⟩,
⟨3638,0x11283fc1ec0f1073832418c0a6,3,0x1dac5c20af1⟩,
⟨3639,0x1b607f839c17c0b805b825810e036,3,0x132053c0873⟩,
⟨1364,0x2000c105f02f01600a9052025c10e040,3,0x15504328848⟩,
⟨3640,0x1bab0fe04001e80e505681840ba01d,4,0x104420581a48707⟩,
⟨3641,0x37ae1a805802a414c0690328050018005,6,0x978021110e16983c98071⟩,
⟨3642,0x36fdacad3788941fe0f6075039c14c08703c81a80d2065,10,0x71b08790ba8367c2f5875b1ba237246e20dc2⟩,
⟨3643,0x5e00f207403401840ae037,2,0x26b86b9⟩,
⟨3644,0x36fdb230f804001d60b003c81a40cc065,4,0x1bfe388c3ad8793⟩,
⟨3645,0x21d0e004001fe0ea07003041700b0050027c12c087,5,0xe280b1238bc2af09bf⟩,
⟨3646,0x36fdb2307503981c8066,5,0xd8b0ebe1d186eb8771⟩,
⟨1991,0x6c976460ea,4,0x9ec1f443cc07c7⟩,
⟨3647,0x36420f807803a80f006701b80c0052024,6,0x6fa0c000866376c6f60de0⟩,
⟨3648,0x8741d40c105d02c412208a,3,0x22d4490891f⟩,
⟨3649,0x4940e004001a00c203b01800a4022005,11,0x2ff460b80f706fa00b80fe84ce09982d982b3806d⟩,
⟨3650,0xcf565dc13609800f0070036018,4,0x6140d7c14c82b4⟩,
⟨3651,0x12584a00f206701800a4022005,4,0x1bf000b82158434⟩,
⟨3649,0x24a07002000d006101d80a4022005,3,0x39041020567⟩,
⟨3652,0x6df73a20f807501e00d4066,10,0x3fc0e060ecc1d8c6c58dfb0ff6370c6e00db9⟩,
⟨3653,0x12505001c008003080ec052011,7,0xdf410201fd099c13305b30567⟩,
⟨3633,0x45a21d0f804001d40e7070033817c0ba05802981400960488238110087,8,0x8e02b7445a809e1c62214000c8017⟩,
⟨3654,0x1bd713382000f206102480e0052005,9,0x3f601ea1b1c01a05e7085e01b46000c85⟩,
⟨3655,0x1b24d6485e010007903381840b4029,6,0x351867a1c22388021a042b⟩,
⟨3656,0x9b02d80f206701f00dc064029,4,0x7a20f7c26e042b⟩,
⟨3657,0x8743500ff07883a81ce0c105d02c0152087,12,0x8e0291445a884213ce221c7130b841440214050b086e⟩,
⟨3658,0x35959bb05b00d805c02c,5,0xa27089a11dc6c70db6⟩,
⟨3659,0x1a40078830416203b,3,0x146c5200a29⟩,
⟨3660,0xd926b1c126073,8,0x99619f437606c20d4425084a20943⟩,
⟨3661,0x24b07c03a81c008603c01980c001e,25,0x6e605f00c38175835e1ba436dc7220dc20ebe37106fd87f905d236cc6d88d71106e22fc6e30dc31b8020e049f8991⟩,
⟨3662,0x1a6e07f03801b00c0050026410c080033018008203801780a003c018,42,0x49c896512aa221444181d203ee0e0c2418c1a1052376c7190dd217541b986cb02f8067c0c384c182eb06bc10786db82e9106832f47170dc60ee836cc6d88d71106e22fc6e18dc0107024fc4c88aa6⟩,
⟨1667,0x6bdb59205b,3,0x1a0c35e069e⟩,
⟨3663,0xd926b241c0060,7,0x2cac59d0b301b2c1a0c6e40d9b⟩,
⟨3662,0x1fc0e006c030014008604001980c004101c00bc03c018,35,0x108c2478e4e09060ad06da033e105230686ed8e321ba41b9817c02eb1b8c0c381af0db71b84371072787741b6636c46b88837117e0ba46e18dc0107024fc4c88aa6⟩,
⟨3662,0xfe07c03a81c00d8060028010c06603000b003c018,35,0x10f86c8851e1c9c15e44148e321ba41b9817c030e137c13e4175835e088436dc6e10dc41c9e39343ba02e91b6636c46b88837117e37186e18dc0107024fc4c88aa6⟩,
⟨3664,0xd3783800ce060,5,0xe4f0f0637106c08dc2⟩,
⟨3662,0x7f03e01d40e006c030014008603000b003c018,66,0x4430a1c1306224c6f7041e03e011f821184a903ee123c1c189ed0af213e45b907260ff02ea82418c1a1b2c20a46ed87820ef6374845b86e6091c0be019f030e137c10e015a0db205d60d7828f0db4088436dc72807810efe393811702e9106c20cc6708e2e1b6636c46b88837117e37186e18dc0107024fc4c88aa6⟩,
⟨3665,0x4380b005782b01520a004f8270132091,7,0x5a40f40880112623b46590ca6⟩,
⟨3666,0xa0030010004101c00b403a011,4,0x70007dc103845b⟩,
⟨3665,0x21c05782b01520a004f8270132091,2,0x728891b⟩,
⟨3667,0x7f03e01d40e006c0300140086033018003c018,71,0xfdc07984c5025e256c4428949130825906c604d10a8e123c21083c2083c39440f80e520af2306860008291bb638c86e906e6116e364417c030e061426f815a0db209f2116c175835e1b6811ac6db8dc21b88393c7268774045c0ba44198cbd1c5c33c441a8dc61b86370041c0db81b6636c46b88837117e24fc4c88aa608b411482338e4e⟩,
⟨3662,0x3f81f00ea07003601800a0043018003c018,65,0x964110a36300978df701ee108421a03c2083c39440f80e520af213e43fc0baa190a30686000d961052376c3c1077b1ba41b9845b8d9105f00c3818509be056836c8175835e1b6811ac6db8e500efe394c233845208b4393811702e9106632f47170dc61b86370041c0db81b6636c46b88837117e24fc4c88aa6⟩,
⟨3667,0x35e9ac708c02dc13e09703c8080032014,6,0x16906b3047225b814a82c6⟩,
⟨3667,0x3f81f00ea0700300140086033018003c019,74,0x3f30b3c170a13201ad0e5308e227dc50a88ed083c07c02108e5208f210f823e8547095236301c18380070415e460d0bd91052376c7190dd205720cf86cb06e61b22158417c0253061c26f86d902eb06bc14786da0db71b8437101630e4f1c9a1dd011702e91064357841b0cd1106633c441a8dc61b86370041c0db81b6636c46b88837117e24fc4c88aa6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨3662,0x1fc0f807503801b00c005002180c001e,64,0x83427a44fb8a15143810786f7042108ac11e421f04a91b1811f41c00382070615e45b907260ff02ea860d0d961052376c3c1077b1ba40ae419f02c50dcc36442b082f8061c26f8175835e0a3c36dc72807810efe394c72702e9106c33847170dc61b86370041c0db81b6636c46b88837117e24fc4c88aa6⟩,
⟨3667,0x1fc0f80750380180086033018003e019,67,0x1d8c3a507261b2a37fc51d08c6119a279c0f8041e08fc08242118822089c10e0254852a08b614c41c0838306dc30682bc88291bb639107190baa1ba43658373030c066836c815e02c51b7836d019082ee0f3e36dc6e10dc41c9e1dd01170e2e1b6636c46b88837117e37186e18dc0107024fc17902fc05fc0ba44c88aa6⟩,
⟨3667,0xfe07c03a81c00c0043018003e019,42,0x34102d2059e13c029703830af21fe05d5036e190a30686cb08291bb61e083bd8dd20dcc0c3019a02bc058a36d01908db71ca01dfc7298d71106e22fc6e30dc31b8020e049f82f205fc0ba44c88aa6⟩,
⟨3668,0xd3705001b00c0050021810003e01c00b403e018,27,0x220c0e90983083c10840fc848f0706116c65e8e2e1b6636c4190895306680bc817482b41b6836dc6b88837117e24fc4c88aa6⟩,
⟨3669,0xa0030010004101f00bc03e011,3,0xe0410481f9⟩,
⟨3670,0x1a6e12583601520a004a0218030010,13,0x88303a4260c65e8e2e056836d06db8d71106e22fc49f8991⟩,
⟨3671,0x1fc0f807503801b00c005002180cc060,81,0x88512ce04bc6c60e101c581d2849c8d8b13601c9841105360a540be8247837c0846107872b0331119a07c072a89a8089c10e072a036e1932306860004f90af220a46ed8e441c642ea86e90d960dcc0c304a98334056836c86de0db406420bb83cf8db71b8437107278774045c20d065e8cc91c5c37186e18dc0107036e06d98db11ae220dc45f893f05e40bf017f02e913222a987298e4e⟩,
⟨1922,0xfe07c03a81c00d8060028010c060,52,0x6f8107817d0e560a68395424584381ca813e43c005790ff02ea81b70c99183436584148ddb0f041dec6e906e60618254c19a02b41b680c846db8e500efe395c72982fe05f80bc872702e91b6636c46b88837117e37186e18dc0107024fc4c88aa6⟩,
⟨3662,0x1b7ed9188901fe0ea05f02c015e0a904701c00d4066,6,0x23909f817081dc46ff8d8b⟩,
⟨3671,0x6bd358e073,3,0x1a0836106a2⟩,
⟨3672,0xdbf6c8f4dd94911205001fe0ea060027c10006601c00b404001d,30,0x72708ed083c07c02108456095239481c0022e05d21e7c6d90db4067c15844dd047908a436e06d98db11b2226f828f0db71ae224fc4c88aa6⟩,
⟨3673,0xcbc092c22010007883b81ce0be05782a413e08602080b404001d,19,0x6300f8067711da072c5298474141c28804fc022e05d220dc41a893f117e354c7170991⟩,
⟨3674,0x1b7ed91e9b81fe0ea060027c10c07903300b403a019,45,0xe100238108420f0e591bfe15d44160e58149a26e823c8452106636e06d90db41b2214786db82c5057215844df0bcc180030686ed8e321b86370041c0dd20e941dc46c5879f1b6636c46b88837117e24fc4c88aa6⟩,
⟨3675,0xa0030010004101e00e005e020,3,0x11f41c00383⟩,
⟨3676,0xf804001e20ee076039c15a0a9,3,0x29545050a20⟩,
⟨3661,0x69b81fe0f80750380180086033018003c019,60,0x1c200470211841e1cb828e85c208221bfe15e02ba882c1cb6113821c0e5a0ee21d2860d0c001bb638c87268d531c5c0b1419f02b90ac236f06c889be0a3c37486c587261cae2ea86cb07c70dcc371817c02eb061c0d786db82e91b86370041c079f1b6636c46b88837117e24fc4c88aa6⟩,
⟨3674,0xdd5eb235360f107683940ba01d,5,0x3430c1a20885860b7a⟩,
⟨3677,0xdd5edfb647ac8d4de9bb2921f007f83941800af040019c082038016808003a014,35,0xd0c306882212582e943dc8a551cb42870527841e02a637b80f8042102fc11582548e52070008b81748db31b6235c449f8991154c36c86da0db7067c2f9860d0ddb⟩,
⟨3678,0xf804001e20ee076039415e0a9,3,0x295450e0a0e⟩,
⟨3677,0x3757b7ed91eb23537a6ed2065243e00ff07283000f206702080b403a019,29,0xf70238108421a03c2083c39785bd0a4f104437b82bc05751058397423c84521b7036cc6d88d71127e26445530253058a0ae46000ddb⟩,
⟨3661,0x34dc0ff07c03a81c00c0043018003c019,75,0x3f408e043407cc10781bf8a0a095223180c581530e0e20585bf0a30146c20886f705780aea20b04f68e5b089c10e072e8c1a18002f983ab0ddb0eb21fe03b38e4d1b161c9872b8baa1b2c393c3e38dd21b780ae419f02c50dcc36442b082f804a60c384df02eb06bc14783cf8db705d2354c6b58e2e1b6636c46b88837117e37186e18dc0107024fc4c88aa6⟩,
⟨3664,0x1ac7d37e7441c0060,5,0xe4f0ee837107280dc2⟩,
⟨3677,0xd3765244381780a004a01b00c0050027c13208003c819c05a01d,35,0x22144b2012f1b1803dc6fb842108680f0820f0e5103e039481170cbd1b6436d018502e909f21584233847908a436e06d98db11b2226f828f0db71ae224fc4c88aa6⟩,
⟨3677,0x1babdbf6c8f4dd94910e03fc1ca0d8060028013e09903c819c05a01d,40,0x12c822146c6012f1be803dc21084340784107872f0b7a149e20886f705780aea20b072e847908a432f46a98db81b2214786db84f90ac226f86d98db11ae224fc4c88aa6180030686428ddb⟩,
⟨3679,0x34dc24b07903601520a004f8218030010,19,0x24e44b28955110a39580e90834197a38b815a0db41b6e35c441b88bf127e0c381748991⟩,
⟨3680,0xd3705e028012807903601800a004f821810007903380bc03a018,32,0x110a25900978d8c1bf037dc21a0423083c397c0fb8e5b197a38b86dc02b41b68364428f0db7067c13e42b089be1b6636c46b88837117e24fc4c88aa6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3681,0x69b849610007903c41ca0dd06c02f015a0a9050027c10c018,16,0x2d0239452908c6043028705050e5f194c354c717030a05d226444f68a36⟩,
⟨3677,0xdd5edfb6a1b23d3703fc1e40d8060028013e08603c819c03a018,55,0x12001330d8c12c80a5444283c8025e0ed46fc03dd0868108c20f0e61102c2df851808221bdc15e02ba882c1cc0113821c0e5d0eac1d6465e8d6b1c5c36e015a0db41b78364428f0db709f215844df0db31b6235c441b88bf127e26445530c00181a30686428ddb⟩,
⟨3672,0x6c8f5e9a6e07f83a81b00c0050027c10c08003c80b403a018,57,0x96e1b18221435983eb025e13bc27a03b51c2010c42108246083c095872f8e581ca40ba44198cbd1c5c36e015a0db41b2214786db833e09f215844df0c00183432146ed8764078c1d2872e87671b161c9872b8baa1b86370041c079f1b6636c46b88837117e24fc4c88aa6⟩,
⟨3673,0x34dc24b08804001e40f1077039c1b00be054828013e08602080b403a018,19,0x7dc72f8e591b6436d023c84521b7036cc6d88d91137c14786db8d71106e22fc49f8991⟩,
⟨3672,0x6c8f5e9a9cd3703fc1d40d8060028013e08603c80b403a018,62,0x70a892211e800200f808850158377409783b51c2010c4210841e1cb237fc2ba882c1cb029344dd0479078c114811702e9196432f47170db81b640ad06da0d910a3c36dc27c8561137c2f306000ddb0e941dc472e87671b161c9872b8baa1b86370041c079f1b6636c46b88837117e24fc4c88aa6⟩,
⟨3673,0x69b828012807903601800a004f821810007903280bc03a018,22,0x1f303b5091e0f102188423083c397c0fb8e5b067c13e42b089be1b6636c46b88837117e24fc4c88aa6⟩,
⟨1377,0xf807503801b00c005002180c001e,71,0x22144b2012f1b1838407160423083c397051d0b84104437fc2bc05751058396422704381cb01dc43a50e5d183430006c58ddb0e4c1fe03b38e57175437106cb0e4f0f8e37486de06e61b22158417c030e137c0ad0175835e1c9a0ba465e8d531c5c37186dc07820f3e36d028f0db71ca036cc6d88dc31b8020e06b88837117e24fc4c88aa6⟩,
⟨3672,0xdbf6c8f4dda40ce886a02800e506002000ce04101c00b404001f,18,0x20d0a1c13d227dc50a841e1bdc3630210845609520da01c0038308b611e42290db8⟩,
⟨3673,0x1babdbf6c8f4dda40ce887c03500ff07283000f206702080b403e019,23,0x37e008e04210868107872f0b7a149e20886f705780aea20b072c047908a42a986dc04f9180030686ed82bc⟩,
⟨3677,0x3757978ca488701ca0c0056827410004101c00bc04001f,20,0x118c28dc466882203e012a42950e550702396c11702e9127e26445530c1a1bb60d984d409ed⟩,
⟨3673,0x1b50d91ebd358fa6eca488701fe0c003c819c03e019,53,0x11c01ca1078167825514141a5046309b011ae20585bf0a36104437b82bc0575105839744f689a8089c10e072c87560eb233846a98d6b1b6636c46d903341b6836f0177051e1b6e1c985d504f917b2376c3b38e5705780c8417902e91ae224fc4c88aa6⟩,
⟨3677,0x6dfb647a6e0a003fc1ce0c004c021810006601c00b404001f,41,0x97604ec1db42640a2014f027dc50a841e1bfe3630210845606d0151c1c0038319e220d465c883206f4116c1908a4d08f211486dc0db31b620bb8179051e1b6e35c441b88bf127e0ba44c88aa6⟩,
⟨3679,0x1af4d6381e40b2019,3,0x1a0816902cf⟩,
⟨3677,0xdbf6c8f4dc14007f839c1800a904c022010c07903300b404001f,27,0x221c5070a2013f037fc2ba8e5d08f211486708e2e1b7036cc6d882ee0a3c36dc27c832105e40ba46b88837117e24fc4c88aa6⟩,
⟨3680,0x1babdbf6c8f2f194910e030015a0a404e82000cc04101c00bc04001f,21,0x8c6147423346ff882203e011f8254852a1caa0e0472d822e05d224fc4c88aa61834376c1b309a8⟩,
⟨3673,0x36a1b23d7a69b81fe0c004301e403e019,53,0xe5c14742e104110dff0af015d44160e6013ce113821c0e5d083c047009780ef1cbe1dc472c82bc05aa354c7170db31b6236c819a0db41b780bb828f0db70e4c2ea827c832105e40ba46b88837117e2f6460d0ddb0ece395c6e18dc0107024fc4c88aa6⟩,
⟨3672,0x6dfb647a6e0a003941b00c0050021810006701c00b403e018,19,0xbe472c0e5419c238b86d98db105dc14786db832105e40ba46b88837117e24fc4c88aa6⟩,
⟨3672,0x6eaf6fdb23d3703fc1ca0d8060028010c07903380b403e018,47,0x26104418d8c025e37d06fc042108680f0820f0e5e16f4293c4110dee0af015d44160e5808f2114865e8d531c5c36e06d98db105dc147827c8321180030686ed895305680cd017902e91ae220dc45f893f13222a986da0db7⟩,
⟨3677,0x1a6e0a004a01b00c0050021810007903380bc03e018,27,0xf281da848f07ba10d0211841e1cac39546d98db109f2254c15a03341b6836dc1b3032105e40ba46b88837117e24fc4c88aa6⟩,
⟨3672,0x3757b7eda86c8f4dc0ff06c030014008603c819c03e018,51,0x37e06ee843403e010784900a0a0952231846b881616fc28d84110dee0af015d44160e5d13da26a022704381cb01d583ac822e1ad638b86d98db11b640cd06da0dbc05dc14786db84f906420bc81748d71106e22fc49f8991154c300060d0ddb⟩,
⟨3677,0x34dc24b06c028012808602080c405a018,11,0x395820f0207084236cc6d88d71106e22fc49f8991⟩,
⟨3668,0x69b82800d8060028010c08001c00b403e018,19,0xbe41c00e5408b639744a982b4066836d06db832105e40ba46b88837117e24fc4c88aa6⟩,
⟨3680,0x34dc14008804001e20ee07383601800af054828010c03c01c00c003e018,29,0xd9036419dc1bf812f14a607e44418a20141c39584c18cbd1aa638b8190895305680cd017902e91ae220dc45f893f13222a986da0db7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3668,0x6dfb647a9cd37050025011007f839c1b00c005002180f206603280b403e018,56,0xeda2bc44bb0b3e0ba609e001a09840010220c44280ac07ee04bc1da8e10086210787300dff0aea20b072a0e5d149a11e41e3045b08a420d441c0cbd1c5c32e44190db81b6636c41bd02ee0a3c13e4190895305680cd017902e91ae220dc45f893f13222a986da0db7⟩,
⟨3677,0x1a40cfe86602500d80500264128079032810405e029,7,0x220c4c2012f1b1838407160423⟩,
⟨1377,0x7c03a81c00d8060028010c060,77,0x9ae0c1a0cc44110173031615e006800d9025e39540d4020903f2220c72b0983083c39744d40366089c10e072a07710e9439604a982b41cb230686000bcc1b16376c39307f80ece395c5d50dc41b2c393c3e38dd20dcc0c306de033406420bb817f02f20ac214786da079f1b6e39403c10db81b8c36cc6e18db11b8035c46648cbd107020dc71702e9117e24fc4c88aa6⟩,
⟨1922,0x1b7ed91ebd3539a6ece883fc1d40d8056026c10e08003c819c070019,49,0x9a1103c22d453e0a0e0828221c43a0d6e19c417383a687500e9c343c55e075316f42e944f4884c0ba637b820f05ed0ef010d03c986c70d801a0834a08220d461f743f084f01cbe22fc6e18dc01b7232146ed877b0eac362c3cf8759⟩,
⟨3664,0xdbf6c8f2ec0ff07282bc1520a604382000f406702e010406202d,20,0x1aaa338c52a888716f42e944220822149e28700e686f51bdc081c22b8456095232486ed877b⟩,
⟨3668,0x1fe0f107282f81600af054829811c088,5,0xce308e4221c5278a1c⟩,
⟨3672,0x37afac8d4d86401600a0048823811007101e00c005a024,6,0x230815d0c1a062c44001e8⟩,
⟨3664,0x6dfb647ac8d3767441fe0e506002a414008704001e40ce05b02080b403c019,52,0xba6176850c063b0926221c52587b519c611c065a0cb21cb01de06f70e541236214842201cd03e8151c1c0048f1ca011e42018d91062c0bac17c0309060c0ba44c88aa6058a36dc6dc0dc01b721168229045b00dc005c6e20c1a18f0376c3bd8436⟩,
⟨3664,0x1b7ed926c8f5eba6ece883fc1ca0e006002a414008704001e40ce06002080b403c019,36,0x1bdc395042908440a8e115825481cd07060e0023c84031b62394815c8d9106bc0ba8187830e1b2c394021b02e913222a981628db71b701168229045b1c9e30686ed877b⟩,
⟨3680,0x4a00ce04101680a4032005,2,0x130421⟩,
⟨1922,0x6dfb647a6ece883fc1d40e006c030014008704001e40ce06002080b403c019,19,0x39403ab07821b16264455302c50f3e119c6e20e4f0f8e1d6420f0e601800376c3bd8017⟩,
⟨3664,0x1b24d6383cc1c0060,7,0x1bc06cb0baa167e2d4859a0d9b⟩,
⟨1922,0x3647a6ece883fc1d40e006c030014008704001e40ce06002080b403c019,8,0xe4c1e083bf8e500f8e370c6e00db9⟩,
⟨3681,0x1b7ed91eb234da0ff073836015208704001e40cc06502c00f007002d,33,0x460c1a057457084a90b96221c6858ce10ed22e1042608791bfe174c3f5075b0bd61d683c984f309e401b800b8dc4190a376c7190dc31b8037483b2086e⟩,
⟨3682,0x6dfb649b23d7aea6c1fe0e707003601920a904381980c005602a010406202d,36,0x2c417d46cb063b0c1a2cc02d48ae315c219dc33e85ce0b962cf86878769170833946708dff110e115c0bf04560952366c7278c3a1bb638c86e18dd210dc21e450c884c⟩,
⟨3682,0x1b7ed926c8f4dd9d107f839c1c00d806002a410e08003c81980ca06002080b403c019,44,0x19c6221c239091b10a4293423c8d91039a0c5817581f40572151c1c0048f1cc4213050c85d31cbe0b3016902cf1cc221b81748991154c0b146db8db808b4114822d8dc41c9e30686ed8e321b8637006dc8dd2⟩,
⟨3682,0x36fdb23d3767441fe0ea070036018008704001e40cc06002080b403c019,18,0x708011c0842107873107710e94362c553079f0f8e30006ed8e321b8637006dc8dd2⟩,
⟨1922,0x1b23d3767441fe0ea07003601800a004382000f206002080b403c019,19,0x91825d87c80e4c39886ed8e320f04015c162845b00dc005c6e90e500f8e370c6e00db9⟩,
⟨3682,0xd3767444960ff078839416009f044021c05a028,11,0x39504dd085508f2100c6c889be1b701168229041e⟩,
⟨3683,0x337424b08c02a411208702c010403c019,12,0x39a0bac0fa02b901ca211009782e91322015c00b82c5⟩,
⟨3682,0x69bb3a224b07f83c41ca09f044021c05a028,9,0x479141c364473109be1b701168229041e⟩,
⟨3684,0x1a9cd36e68823010007883b01d00b0054828011008702c0104040019,18,0x42b888703d8339865b8d5814a424a40e685d3005a01ac07282d500ae005c1628db1⟩,
⟨3684,0x6a734dd9d112584602000ff07883b01ca0b0050021c0b004101680a003c019,21,0xd551cbc338c527888708f2100c6c88316057239906dc0db908b4114850e035e1cc4398c20f0db7⟩,
⟨3684,0x3539a6ece8892c23010007f83c41d80e5050021c0b004101680a003c019,15,0x3940fa002d039a24747320db106bc39887318057002e0b146db841e⟩,
⟨3685,0x2000f107603a01920b00548280122087,9,0x857110e07b06730cb71ab02948494884c⟩,
⟨3686,0x5002300c003f010406602d00f0064022005,13,0xc0f043c0d34144837f009207d010382c508b4114822d84bd⟩,
⟨3682,0x1b23d4e69bb3a20ff07903a81800a004382040f206702080b403c019,43,0x399448e81cd1ccc36c41af0e621098174c12302cc0db4399050e041e1cc02de83ab0c1a18002f646cf8d8b1044376c393077b0eb21dfc5530057058a36dc6dc879f1054116c03700171ba220b02ba8578⟩,
⟨3684,0xd4e69b737424b08c02a411208703c810403c019,4,0x598174c731884c⟩,
⟨3687,0x1a6ecfe892c1fe0f107703a01520a604f822010e02d,11,0x338c44384721374215450704791b2226f822d0452⟩,
⟨3687,0x6a734dd9d1125852023010007f83c41ce0a904381e40ca0410168078032010,25,0x2cc020601e82f580320ba624a433b8a531aaa338c443891d039a36c41af0e671cc8288043700171b6e36e06dc8b84⟩,
⟨3687,0x1b7ed91ea734dd9d108003fc1d40c004381e40e006602080b403c019,30,0x708011c084210787338e66048c1d903b8874a1bfe362c5530057058a1e7c415045b00dc005c5ec8c00183430b46ed8e321b8637006dc8dd2⟩,
⟨1922,0xd91e9bb3a20ff07503801b00c0050021c0f206002080b403c019,24,0x48c12ec3e407261cce376c7190e620aea20b03c10057058a116c03700171ba437107278e500f8e370c6e00db9⟩,
⟨1922,0x6c8f4dd9d107f83e01d40e006c030014006002080b403c019,12,0xefe1fe072207821ca01f1c6e905610f3e370c6e00db9⟩,
⟨1687,0x3645ac712583800c0054,6,0x35e06e60d041a5c6e30d9a⟩,
⟨1687,0x1b22d63892c1c0060,8,0x16741b98595069e0d4a1a5c6cd0dc6⟩,
⟨3682,0x34dd9d1cbb850018008002080b003c019,11,0x396c19f02b908700bac28f02e913222a981628db7⟩,
⟨3687,0x22507403601a00c905802a4110087,5,0x8740ba0221c6868ce3⟩,
⟨3688,0x1e20e806c03241600a90500244110087,10,0x6878ce50ba0221c42c885703d832d07338929⟩,
⟨3689,0xd3767442800c005b02b810004101e00e0058020,7,0x134023b04380706396c6df8db8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨3689,0x34dd9d10a003001520a70438200082038016008003c011,16,0x90036301c08d9104120c5821c033e060039a4436086d05d22a986db8db8⟩,
⟨3690,0x34dd9d10a0030010004101e00e0058020,6,0x18084380706396c1748aa6⟩,
⟨3691,0x3757a6ece883fc1e20ea07283001600a9048022010e08002080b003c019,38,0xb408e111ae1d38224081a16f42e945bf08b7091c208818b04380a540cf818005311cd435986498ce319c4221c73481f4039a0ba445f8991154c0b146db8e621834376c4f48a1c⟩,
⟨3692,0x1babd4e69bb3a20ff07883a81ca0d806002c01520a004382000f206702080b003c019,32,0x1aa81d3852905a90cee2de85d28101020820882e087dd0fc21b1c16682cc006417b42e98e681cd6005c6168c851cc82f646ed8db91b6e2a984f48a1c⟩,
⟨3692,0xdd5ea734dd9d107f83c41d40e506c03001520a004382000f206702080b003c019,21,0x316067c364472d848203e811e86de01cd089c24745070a0a1cd82a981628dbf1b6e398860d0ddb⟩,
⟨3693,0x1af4d6385e0100079034019c070019,6,0x34106c00d461b1c2780e5f⟩,
⟨3694,0x3941b00d006683241600a90500244110087,10,0x4438ce610ae34400f605cf19682ae47338a18⟩,
⟨3695,0xdd5eb234da24b07f83941b00b0054828012208804382000f2071033810405e019,32,0x10142088302861005281f7431f06c701be0b342ed02cc0064174c737060d0c2e19dc24a849308fc122802b8017058a37006e20bd918f032146ed8778⟩,
⟨3696,0x6c935eb9ba12583800c003b,3,0x365828e8515⟩,
⟨3697,0x3757a6ece883fc18008003881440820300160064022005,18,0x40508220c0a1840147852a0c7c0e047350216009207d010a0aa6058a2f6460d0ddb⟩,
⟨3692,0x34dd9d107f83a81c00d806002a414008704001e40ce06002080b003c019,48,0x5f0365818b030f1b2236f0227091a1cde0734738849308fc122821c0e701cda1de06f70e6c1cc80ba44c88017058a36dc6e20e4f17b231e064287561b161c983bf8e500f8e1e7c3ac8e621834376c3bd86971b8637006dc8aa6⟩,
⟨3692,0x1a6ece883fc1d40e006c030014008704001e40ce06002080b003c019,21,0x4381ce0108c7368026086810787360017058a36dc3e38c00190a376c3bd86971b8637006dc8aa6⟩,
⟨3695,0xd2167f426c0a9053821c0f206701f00e006402e,6,0x1e884dc08ec21b043683f7⟩,
⟨3697,0x35214808003d01e20ec07283201600a90338160092008,10,0x33b810214a416a46aa874e19c633884f48a1c⟩,
⟨3695,0x1a6ece884d81c00a9053821c0f206701f00e005c02c,5,0x4b91cde10e06df8db8⟩,
⟨3695,0xd4e69bb3a224b0bc052026c11807a03c41d80e507003201600a904382040f206702080b003c019,28,0x9b60f4826e0d8c1b221208737886d07ee221c7388316073e0ae407282cc006417b42e98057002e0b146dc082c1cc836e46db8a1c⟩,
⟨3698,0x1b24d63e6e849611807002400f206002080ec032005,9,0xe503e800b472f81cd1ce0147802b82c5⟩,
⟨3699,0xd926bd737597712583800c001e,8,0x1b2c0c3817c035e05d636c41748991⟩,
⟨3700,0x69bb3fa24b05b00e806c02c,5,0xd9108a236306c68dbf⟩,
⟨3701,0x6f5f4dd9fd06002a414e08703b010407403801800bc058020,10,0x25d037f07a2120073a086d07ee2a986068c1a⟩,
⟨3702,0x1b24d7aea6c4961a90a604001fa0f107283801920b00548180022005,23,0x58001f8305060c19dc3068d9614a42ae42d488141aaa1d386b30ce319c40ba44c88e4f16fc2de84f48a1c⟩,
⟨3702,0x1bd7d926a6f4dd9fd07e83c41ca0e006483001600a9048022010e08103c81800b204101780b003c019,19,0x39d444381f41cec08240e68e731cbe1b6c1628c3a105828707390bd91b8636dc00b8aa6⟩,
⟨3703,0x10007a03c41d80e506683241600a9,7,0x35503a70a5215722b844f48a1c⟩,
⟨3704,0x6f5f649ac7cdd65dc4960e003001600ac04d0208078032005,10,0x1a0068200a80ae473982eb05d2264416a8057⟩,
⟨3705,0x2300580208064022005,5,0xe503e800b402b82c5⟩,
⟨2066,0xd9269bb3a20f107283801b00c005802a414008704081e40ce06002080b003c019,51,0x20486b686910ea01d3c55e06940e0e1a6002a02b91cf039cc17581cd1cf2183473b8e76087039c87340e6f05d2264416a8057002e36e06068c2d190a20b05bf0b7a104415e07320bd91bb61dec34b8dc31b8037107278db91b6e2a984f48a1c⟩,
⟨2066,0x6c934dd9d107883941c00d806002a414008704081e40ce06002080b003c019,29,0xe791cbe07346cb0db105f00d7818b030f137c36446de0e72089c2474505081205d2264400b8db717b2376c3bd86971b8637006dc8aa6⟩,
⟨2066,0xd3767441fe0ea07003601800a004381e40ce06002080b003c019,35,0x39c072f843801ca108c1cc0026023810784090d9f0aea39b03ab0c0017b2362c6ed87260ef61d643bf8057002e0b146db879f1ba239403e38697154c370c6e00db9⟩,
⟨3691,0x3647a9cd3767441fe0f207883a81ca0d806002c01520a004382000f206602080b003c019,25,0x4f30f921f2016607260ba6362c734074a1cd628703b302c50f3e32147320bd91bb638c86e18dc01ba436e46db8aa6⟩,
⟨3692,0x37afa6ece883fc1e40f107503901b00c906002c01520a0044021c10004101d00b003c019,26,0x50a8e3716da33b473a0ce10900151c4438381052a39a4104804903e807347340a1a154c005c1628db817b2398860d0438⟩,
⟨3695,0x5e01000790328160092038,3,0x13c82f58764⟩,
⟨3702,0x6b1f37424b075038010007903501980c00490208078032005,24,0x1b2c395c37607261b161d2873782ea05720394166003205d2264402b82c51ca01f1c5ec8c851bb638c86e90697⟩,
⟨3691,0x69bb3a20ff07883a81c00d806002c01520a004382000f206002080b003c019,25,0xe721cd839a07358e501cc82f646ed8e321ba428682e98e7610241e7c6db80171b88393c3e386971b8637005530db9⟩,
⟨3691,0x34dd9d107f83c41d40e006c03001520a004382000f206002080b003c019,28,0x67c0c587350d9103e836f00e68e72089c24745050e6b002e0b146db87c717b2398860d0ddb1c6420486e906971b8637006dc8aa6⟩,
⟨3692,0x1b24d6383800e6060,9,0x67d16742cc06cb0e570dd81b083510d9b⟩,
⟨3706,0x1a90b803d81ce0d806482a411008704001c40d0030,11,0x19dc24985cb0f6a343c3b48ce519c221b843c8a19⟩,
⟨3707,0xd926bd737424b07002ec0c001e,6,0x17c0d96062c0c3c1748991⟩,
⟨3691,0x1a6ece883fc1d40e006c03001520a004382000f206002080b003c019,58,0x24003811ce807d050a81cd082824684f3844e1b78364473d88871cf411f821c0e701cbe1fa82790e080eb628646ff85d31cd639d87310017058a36e060d0c78190a1d903a50e6417b2376c3b38dc41c9e36dc43707711b161c987360e500f8e1e7c34b8dc31b8036e45530812⟩,
⟨3708,0x3649a6ece8892c1e20ee07403801b00b0054829814008704081e40ca06002080b003c019,41,0x35e137c36c46c881cd1ce439a073c85d30db017ac1df007c1b7818342270b0e14741eb052a8d5519c6221c3b20071002e39905ec8ddb1b88393c6db882c104415e03b38e6c0d2e370c6e00db9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨3691,0xd3767441fe0ea07003601800a9050021c0f206002080b003c019,40,0x39a39e46d88e5f06bc39ec4df0d911b7839c8227091d141439f05100b841b3e15d4735886e002e36dc6e88bd91bb61d9c3a507711b161c987360e500f8e1e7c34b8dc31b8036e45530812⟩,
⟨1922,0x1a6ece883fc1f00ea07003601800a0030010403c019,35,0x91818004b90870108c708011c083c39ac03887640e9420483c102e900ae005c2b082c50ff037486c587261ca01e7c6000ddb0ece39b03e386971b8637006dc8aa6⟩,
⟨2066,0x50018008002080b4032011,5,0x38003e8081c162845b⟩,
⟨3691,0x5e010007903b019c092019,3,0x1b1c16605ed⟩,
⟨3708,0x1b50d9269bb3a224b07883801b00b0054828010e07f03c819c0c00410168078032010,53,0xce60ea4221c55e04030d281f8472d0d9109dc13c00a989be1cbe0ae4021835e1ce60bac6d881cd1cd0174c7358a1c13d21d583c0075905d2264402b8017058a2f986428579086c39905ec8ddb0ece39b034b8dc31b8037107278db91b6e1168229045b⟩,
⟨3704,0x69bb3a224b07883a81c00d805802a414008703f81e40c00410168078032010,42,0x73c06c40c1a13cc5708e5f0b9639cc68781cd19ca39a044385d3144021b83b20e760ee21d2873e0017058a362c3930e500f3e32142bc8e6417b2376c3b38e6c1b88393c3e386971b8637006dc8db7⟩,
⟨3704,0x1a6ece883a81c00d806002c01520a004381fc0f206002080b403c019,59,0x2dc84f48b800826221c6718470196e32d06590e58142a21486c60479080636440e6831605d60ae426885470700123c22b0d9f1cf00ba44c882c51b701e7c6e887261ca010d87320bd91b88393c6db845a08a4116c0370017102415e460d0ddb0ece39b03e386971b8637006dc8aa6⟩,
⟨3704,0xd3767441d40e006c03001520a004381fc0f206002080b403c019,30,0x23c891b1b22073418b02eb05720e002548e781024116c229045a05d226441628db71b7030686ed87671cd81f1c34b8dc31b8036e45530579⟩,
⟨3708,0x36a1b23d4e69b42f00f106c02c01520a0048822010e08003f81e40ce019,7,0x39a02e98a1c1cd61d583c00759⟩,
⟨3709,0x69b737424b07883a81c00d805802a414009104381fc0f206a030010403c019,23,0x39a02e98a201cec1dc473e00171b161c987280c850af239905ec8ddb0ece39b06e20e4f0f8e1a5c6e18dc0⟩,
⟨3698,0x3649a6ece8e5d81c00c004801fc0f206002080b0032005,19,0xe04241820903e810e00e68e721b6e2f6460d0ddb0ece39b034b8dc31b8036e45530579⟩,
⟨3710,0x3649ac70bf05e01c008003f81e40e206703000e0036019,14,0x33e8b3a16600b483518d960d8e13d073683080ef01df43c00d9b⟩,
⟨3684,0x34db9ba12583a81c00d805802a414009104381fc0f206a030010403c019,39,0x343c2e58ce5124c221c3068a190104174c437075b0ec839d83b8874a1cfc367c73e82e9002e0b146e88d8b0e4c39406428c990af239905ec8ddb0ece39b06e20e4f0f8e1a5c6e18dc0⟩,
⟨3698,0x69bb3a20ea07003601800a9050021c0fe079030010403c019,32,0x67c0c582478d910906120823d0dbc089c12a448d091b1cc839c87310e78002e0b146df8db70f3e30686ed87671cd81f1c34b8dc31b8036e45530579⟩,
⟨3702,0x36a1b2309401e408202d0148064010005,4,0x1c201d282108e60⟩,
⟨3704,0x3649a6ece8892c1c008003c819c0c004101600a4032005,17,0x4381ce0108c736802608680b146db8c00190a376c3b38e6c0d2e370c6e00db9⟩,
⟨1922,0xd3767441f00ea07003601800a0030010403c019,38,0x73804381cbe108c2790e1008621d903a50e781cec047020f0e720af220a43c10c851800362c6ed87f80e4c1d9c7360e500f8e374834b8dc31b801e7c6dc8aa6002e15841628db7⟩,
⟨3698,0x36a1b23d7a6b1f53817807f83c41b00be05d02c01520a0048823811008704001e40ce04801d00e005c019,11,0x395023e04041b20174c73407930eac39b43ac8436⟩,
⟨3681,0xdebedfb647af4d646b1c4cc0ff075036017c0ba054828012208e044021c100079024011008203c01d00c405c02d012006402e00c,32,0x19da217c6c78ce10fd40a2825e8d901c7213cc1230e6110dc0ef83b207710e9439c86cf8d8b08ae11582328057002e0b146e88dc41cbe321414a84a9⟩,
⟨3698,0x36fdb23d7a6b1f53817807f83a81b00be05d02c01520a0048823811008704001e40ce04801d00e005c019,7,0x367c73907781b1639b43be0dd1⟩,
⟨3704,0xdbf6c8c2f00ea03c81a80cc05802080e806202e01600a002000a,8,0xeb615b00ea876418021d2809b8d8b⟩,
⟨3709,0xf106c03241600a90500244110087,2,0x7340a1a⟩,
⟨3710,0x1af4d6385e01000790340160070017,5,0x6820d460a4c27906c7⟩,
⟨3711,0x6f5c10007e03c81d00b003f01e00e807002e012007802e014,8,0x181e08781a6828a097a13cc1230c85⟩,
⟨3681,0xdebedfb647af4d646b1f3a024b07f83a81b00a9050022010e08003c818008203f01880b803c019,71,0x32d0733888015be05880d08603010c31485e18c1218220d34149027e0d041a8c3ee8e7f093e37fc73e85fd0f321e5c3cb0e781ce4174c6e004391cc220a80a280190a3e1bcc545833e1b8810d861d0c4100d605e002a02d505d200d401980e5051e12a42a38851039a39e46d88db306c01e4c73f023917b20ae418b8057002e321472f82c5⟩,
⟨3698,0x68f81fc0e8070036817c0b0054828013e096047022010e02e,15,0x1c3c56d0ad806b411c004d0d35199e3384443847c0808006400b8436⟩,
⟨3704,0x6f5c10007f03c81d00b003c01d00e006c02400f005c028006,8,0x11e2f38362021e097a13cc1230c85⟩,
⟨3681,0x1b23d63e7433740ea07003601800a9050021c100079030010403c019,57,0x2920e121a083c806a31cf01e643cb8e641b2039c81c108291cc21e4c73f08510a8e12a414a8033039a0e0c1c00e5b0472039473c8e631932321460d0bd91bb61c983b38e5f1cd8394000c8057002e0b141b0051f151636c46d982b9067c0c5c7278d960f8e1bcc5aa0aa6⟩,
⟨3684,0x3647a9acbb03a81b00c0054828013008704001e40e404101e00e8070020,25,0xb74170c2df03930d951b3e39f40e684561098081c25484390baa0e0072d807f18342f646ed8767002e37443d08dc0⟩,
⟨3681,0xd91e7433740ea07003601800a9050021c100079030010403c019,29,0x43900dc396c1230c1a1bb637686c5874a09761f203bf87631cc81e846e00dc31cc20b5402b8017058a147c6d88db305720cf818b8aa6⟩,
⟨3684,0x36fdb23d4e03fc1d40d805d02a414009f048822010e070035012007402e,19,0x221c5100ce316e811c872a0a4f137411f02020d900ba639f448e8d9f1b16374421b0851⟩,
⟨3704,0xdbf6c8f5380d8054828012208804381c00d6048,6,0x73e891d0ba637fc3d0877c⟩,
⟨3712,0x6bd3591ac7d4de8f823810007e83c41ca0dc05d02b815a0a9048822811008703e00f005802000e806402e00c,16,0x1b1e09f84368682110e0544673060d1ae0234040b044716fc287048e8a30⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3684,0x1b23d7a6b1f3759a212584001d40e006c02e81520a004f821c0fc07c03c81c00c004101d007803a019,55,0x33986ac08871cb828805c2086e16e83a0051d04501b2028f82ea85d3091c114873e891d1cc8367c6c58e78039a05e0383823900d639e4731805417cc2f6441488221bb61d9c3930e5f1cd8394017488bf13220b5402b8017058a36c415c833e1ba2371072787c7⟩,
⟨3712,0x1fe0f106482f81600af054829811c088,5,0xce308e4221c5278a1a⟩,
⟨3713,0x36460f007501c80e006a,7,0x2dd05c30b7c0e4c36546cf8dd1⟩,
⟨3714,0xd1f03fc1e20c9054827c10e02e,8,0x1d0028384dd085508f8101021b084c⟩,
⟨3715,0x3647a9ad1f65d81d40d806002a414009f04381f80f2072038010403a019,30,0xdd80d006fe00f4104802d039a39f4505045008a43a08740884c0baa01fc60d0bd9179820a46ed8767002e0b5416282b9067c1e846e00dbb⟩,
⟨3681,0x6c8f3a19ba07503801b00c0054828010e079030010403c019,57,0x1bb01a00dfc10481cd1cfa2828426045008721754019804500dc01fc1230c1a17b22f306ed8dda1b2a362c3a504bb0f901dfc3b18e831b7636403d08dc01b8639902bc85780aea20b073082d500ae005c16283600a3e2a2c6d88db305720cf818b8d960f8e1bcc5aa0aa6⟩,
⟨3684,0xd91ebd358fa40cd103a81c00d806002a014009f04382000f206002080f0040019,55,0x2af05ba0b2a10f22b682e785d006b434346678cb4196407b04948d8b1d02174c22b04650f2610801fd88510a8e12a473f0295023804bc0e683830700396c11c80e500d639e46428c1a17b2376c3b387261cbe39b07280aa605aa015c00b82c51b62371072787c7⟩,
⟨3684,0x1b23d7a69033440ea07003601800ba054028013e08704001e40c004101e00e8040019,20,0xe94362c708077b1bb42ff06ed8c1618340e00213811c1b2010803d08dc01b86399055302c5⟩,
⟨3715,0x6d436460ff07903c41b00c9057828013e0960490244110087,18,0x5ba0abc111421c843a0e1e1a1a11c06678cb4196632c80f60a4f124426e84288929⟩,
⟨3716,0x3647a4008003fc1fa0f207503701b00c9054028013e096049024411008703901c00d4028,23,0x2dd05bf07b8103435606b30cb7196607b04900a3014740ffc22904791d0624a46c58e811b781c9820f8851⟩,
⟨3716,0x1b23d2004001fe0fd07903a81b80d806482a014009f04b024812208804381c80e0028,4,0x7f612302328e84⟩,
⟨3716,0x3647af4d63e90334424b08003a81c00d8054028013e08703f01f00f2070030010403a019,32,0x1d08174c21001cd052a0470097870700d639e411c80e500a82f6441488221bb61d9c72f8e6c1ca024fc4c882d500ae005c1628db10572371072787c7⟩,
⟨3717,0x6f5c10207901c00c00520240100064028008,5,0x6d801ee03946000bd9⟩,
⟨3681,0x6c8f4819d0cdd03a81c00d8060028010e079030010403c019,38,0x3b1874a1b161d9c3bd8dda1bb63a14213806d0238364021007a11b80370c74205790af015d44160e641cc236583e38057002e0b146d983600a3e1bcc5aa0a8b05720cf818b8aa6⟩,
⟨3684,0xd7901e40b2019,3,0x1a1016902cf⟩,
⟨3711,0x37afb4ed90ebcb47c0ff06482c01520a6050027c11c08804001e407e03c01d00e005c02400f006402e014,22,0x5af84c806b411c06768ccf142a33846c7888704fc286034207550d461d9073f882a1cc80a5423e0547⟩,
⟨3711,0xdebec875e5a9ad1f66eb2ec0ea07003681b00c0054828013e08704001e408203c01d008003c019,39,0x2dcc50c8a181ce439fc6cf84561cfa21442a384a9080810e40e68295006617541c183801cb639e411c8e6301ca01fc60d0bd9154c0b5402b8017058a1c985d707d00f4237007320436⟩,
⟨3716,0x34d99bacbb030015208904382000b004101d007803a019,12,0x872394872d8c1817ae07347318844154c0b1415c833e⟩,
⟨3718,0x36f9b21d6368fb2ec11807503601800a9050022010e08003c816008203c016808003200c,26,0x73709260c1e1d54230846302b030541c004561b3c39f448f01cd0baa39e403f8dd005aa0b146d187a11b80370c0370017⟩,
⟨3718,0x36f9b21d6368fb2ec0ea06c03001520a0044021c10007903001680b004101d00b803a019,37,0x7dd0c0613c003c80780e92008873780320baa39f46cf01cd08ac12a4729038002a6320c60c0be1189e2f5c5ea0e86008610e46e80057002e0b1415c833e1b461e846e00dc3⟩,
⟨3719,0xd7905e0100079038819c0b0038,6,0x36006840d8e1a8c3bc04f0⟩,
⟨3711,0x6bcb58da3ecdd65d81d40e006d03601800a9050027c10e08003c81800b404101d007803a019,35,0x15b03ad87640e923a1c6cf0e7d123c07342ea8e7900fe2f546408c161cb63a187420da31b32376c73f8dd00456005c16a82c505720cf85d707d00f4237006e18e64⟩,
⟨3718,0x34d811903e01c009204101e00e805c0140088030010005,11,0x18100ac007800f4081c037002208721e846338bd4⟩,
⟨3720,0x6a6b37597606002a411208703e01c00b004101d007803a019,23,0x6ec1bf80d004123a1860c0bc9007a2f5c5eb05d5039a398c4260844025e2a9802b8017058a0ae419f0dc0⟩,
⟨3721,0x1a906d03241740b0056028013809b0488238110087,9,0x16903d0079c65b0c93198633946710ce1⟩,
⟨3722,0xdbf6c841d40da06c03241740b005602a414c0a004e026c12208e044021c0e006a,7,0x2dcc50c8a18110e3a246cf8e7d⟩,
⟨3723,0x36fdb21d4d66881d40da06c02e81520a004e026c12208e044021c0f807003001680b004101d00b803a019,26,0xa9860317c2313c03c807817a8008803580320baa3a280218467080810e416a8057002e0ae419f07a1086c24786c80dc0⟩,
⟨3724,0xd796b1823810007e83941b80c905802b415209103e00f0040014,13,0x696157805503a7844c1ada35c040b0a3716fc28604f38a30⟩,
⟨127,0x3643af2d6304602000ea06c03001600ad054828012208e044021c0f8079038010403a019,36,0x19ca02784438a1910f221b85b98e8c0e0e01505f308221bb636646cf8d9e1cfa0a542ea823900fe374000c82d500ae005c16282b9067c1c985d707d00f4237006e18e64⟩,
⟨978,0x6d3b643a3e0bc052026c10007e83c41d80e506402c015208804381e40b004901f00e004c008,12,0x7a413c426e0d8f10da221c2f68e710e922df850e0766⟩,
⟨3725,0x21410885b00f807903801940b00490178050010005,10,0xc38486003c040c1de007a0bd601c43b20c2a⟩,
⟨127,0x1b21d796b1b34410007503681b00c005d02a414009f048822010e07c03c81c00c005a02080e803a019,54,0x2400d8f07a421b41fb88871ce22df850e07550e923a3401905d5147439f46cf0da31b32320c6150c67180e20846ed8bd717ac2f505e98bd900fe11402290e8b123c21446e80057002e0b1418502e913222a983930bae0f8c1f403d08dbb1b2037006e18e64⟩,
⟨3718,0x3535a3e08c83fc1e20a904f821c0f807002080f007402e00a0044018008,5,0x5d51d043a1800b8dc0⟩,
⟨127,0x35e5ac6cdd66881d40e006d03601800ba054828013e08703c81800b404101d007803a019,41,0x1bb06fe03401048e861b3c366460c0bc91050376c5eb8bd617b200f473c802d039a01fc74405790af015d44160e7f1ba0015c00b82c51b620ae419f0bae0f8c1f4011587a11b2037006e18e64⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 6 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 6 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨127,0x34819d0cdd03a81c00d8060028010e079030010403c019,37,0x7491b4638400130d9917fa376c5eb0bd901ca109c08e042000fe39906c807a11b801f405d70dc30dcc1a5c730822b00ae005c1628db306c0147c3798b5415160ae418b8aa6⟩,
⟨3681,0x6b1c4960f807503800f0060,6,0x3fc0e6c1ca01f1c6e90697⟩,
⟨3711,0x6bd01f00e006d01e00e406002d0164092019,7,0x374837307f80d081a0416382c8⟩,
⟨3718,0xd9083e01e00ea03c01c80e006a,2,0x6fe0dec⟩,
⟨3720,0x1b50d9183e00f0072,5,0xb74170c2df03fc0dd2⟩,
⟨3723,0x32ec0f807503801b40d806002e81520a004f82000f007203001680b204101e00e8040019,39,0x3a280e6885508ac2048233847c080812a442604391cb60e0060d0ddb0f862eb83730e880baa39fc2b082c506140ba44c88d900f2808ac6cb0dd31b161e846e00dc31cc22a983fd8436⟩,
⟨3726,0x36a00e006d01cc0c005a,5,0x6e60e941f403bf8763⟩,
⟨3716,0x1a6e07c03a81c00d806002a4140080030010403c019,56,0x1d14215422b04670baa073423e0404087212a40358e791d08396c1c00e8b002e0b541628db11b660c281b002e913220ae419f03171b202f6460d0ddb0f862eb83730e880f2808ac7470d8b0f4237006e18e610ff601fc6c88a8b0a3e36dc2b08b540de61e085530436⟩,
⟨3723,0xdebed3b643a6c06d03241740a90500270136091047021c0e203c01d00c005c01d,16,0xeaa2860231888702ba3a24021806e08ce101021c8017086c213048f0d90⟩,
⟨3723,0x6c874d80f807903a81b40d806483001740a9050027c12208704081e00e404101d00e004001d,54,0x40f08de16c42cd80f404c806b4387865b0d6619da333c6728ce219c2104c431886d142a28c04f38d8f08a012002290e8b0a8e20881bf88290aec12742bb8e861cfa2478428893f06140ba44c88aa6067c36ec6c80da30ff030686ed87c30f281e84416084c⟩,
⟨3711,0xcbb03e01d40e006d03601800ba054828013e08103c01800b405902080e803a019,32,0xd080a4434c80490098073474585d51cfe005c2b082c5057236586e98bd917cc376c3e18bae0dcc3a203ca022b1d1c362c3d08dc01b86398455307fb⟩,
⟨3711,0xd3703e01d40e006c03001520a0030010403c019,40,0x1d1617540e6806b1cf239fc742001705aa0b141b00db11b660ae418b8bd91bb61f0c5d706e61d101e501158e8e1b161e846e00dc31cc21fec03f8d911516147c6db856116a81bcc3c10aa6⟩,
⟨127,0x69b81f00ea07003601800a0030010403c019,56,0x860574045875a07cc0a183a4837f01ba03dc0318026084e01b408e04201cfe30686000bd91bb6368c3e187f8175c1b987440e8e1b161e506c807a11b80370c73087fb00fe364419f02b915162d5018b86f30a3e1e086db814505d22a98115801900ae005c2b082c5⟩,
⟨1377,0x69bc1c0060,6,0x7278dc51b8637106e08dc2⟩,
⟨1922,0xd7a6a734da19008c03c41600a004882380ba05901c0080032014,11,0x7b0494812f0ba6037416402910d041a646e18dc0⟩,
⟨1922,0x36fdb4fd7a6a734dda6dca4864028011c08c03a81800a0040010403c019,43,0x24a42e981ec006404bc00400e501721e0847681531b3e07c00bf0456102411e42548e621cb60e001170db21b680b1412982b9067c0bac1748db80f3e36cc6c889be06bc36c428f0d71127e26446db8aa6⟩,
⟨3711,0x1b50d91ebd358e1f808003e41b00a9,9,0xb3d16542dd059a8b7d0fe82d045118a17⟩,
⟨1922,0x1d40e006c0300140086030010403c019,65,0x438084610841bf853e10522d005a08af30ba60b1c359868205220374072811c083c39fc416078218342f985ec8ddb1b161d9c3930dc41cd839406cb0e4f0f8e3744187079f0d2e0cf815c82f804a60d786d98dc305d614786d88dc01ae2357c6590838106a20dc71702e9117e24fc4c88aa61b6e0b1403f8561⟩,
⟨3716,0x35e9a9cd37674449611807c83c41d00e006d036017c0b0054828010e05d02c80e807002e0100078032010,44,0x10c60d683f1870f0fe629305250d6208e0356469a8ccf1d0033906708855110e11e42018d91137c0d786d881cd1cfa04bc2e980dd05900a4459a8b2c0d041a5034c8db700ae005c6dc0dc31b8036e421b0a17⟩,
⟨3716,0xd9267444960f907883a01c00da06c02f81600a9050021c0c005d02d010407402e0100078032010,46,0x387887614940d6804d04701a6a333c7400ce110aa221c23c84031b2226f81af0db1039a39f42e98295006408e473180e51d0836586db8561058a006402b80171b7037107278bd91bb61d9c73606971b8637006dc8436⟩,
⟨3716,0x19d107503801b00c00548280100060020807803a019,61,0x67d058e0b2003585d31cd021100e68e7306bc2ca81870b3a16603a100a98d9f02fc11584090547095239a81c18e5b07000cf815c82f805ec0ba44c88db705aa0b1402b80170f0437446cd8dc41c9e2f645f30c1a1bb61d9c5118d8b0e4c394073607c70d2e2a986e18dc01b721e7c03f8561⟩,
⟨3723,0x1af4d638164092019,3,0x1a0816382c8⟩,
⟨3727,0x34819d107403681920ba054828013809b048823810e02e,10,0x4438e891236119c23c8403087c36e021b084c⟩,
⟨3727,0x36a1b23d7a6b234819d107c83a81b40d806483001740a9050027c12208704001c80d4041,60,0x147a0d6859e0a7510c82ca855e07f317681d485be88220eac18883100494091018ec493867711bc183473f81ec03d0079c23f0d62196c33cc6618ccf1d0233986720ce519c239a0713091a13ce113824704521d1e21446e18dc01b7231e06ed8767142e288c6de084c06140ba44c88aa6⟩,
⟨3728,0x34dd9d10a0046022c0c0040016408203a00f0064022005,10,0x1c08209090010e00478291102401240fa0019⟩,
⟨3729,0xd91eb234819d107503a01b00c9054828012208703901a808202e,22,0x72c0cb608ac339474088871cd0214848d806e08b611e4201843e002e36e06e00db91bb61d9c21b084c⟩,
⟨3728,0x36a1b23d7a6b234dd9d108b03e41d40d806002a414008704001c80b204101d0078038019,53,0x488092818ec33b885303d607a03d6047e196c11207408ce519c439a071308cd135024684f3844e08a43a4419b035e1d1e0734748084c0ba63a2c00b879f1b8637006dc8dc417b2306863c0ddb0ece285c51182eb05d426441748dbc1b220c586db8aa6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 6 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 6 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨3730,0x69033a20e80548280138091047022010e02e,15,0x5a444001e8196c324c6728ce2110e246c2338479080610f86dc0436⟩,
⟨3730,0xda86c8f591a40ce8892c42214807403201700a9050027c1220880438160028008,30,0x1e6074a003c040c08100780cee18340c581ec110007a065b0ce51c4c24684f3844e08a43a48428830a05d2264400b8dc01b78174c6e20db9⟩,
⟨3731,0x37afac8d2067441d00a9050024411008702480b8028008,20,0xf00084306818b110007a065b0ce5110e214848d806e08f2100c21f00171b7037006dc8436⟩,
⟨3730,0xda86c8f5e9ac8d20674737424b10883e41d40d806402a414008704001c80d40580208078038019,51,0x125023f04881d0218ec594067710a639fc0f581e80f58358865b044819c833946710e26119a26a048d09e7089c1148749833606bc3a4801905d300ae370c6e00db91b8830b463c0a17144636f073181cd1cf22f646ed8767002e0bac1748991⟩,
⟨3727,0x33a20ea07003601800a905002000c005a02080e803c019,67,0x122024a063b0cee214c0f581e80f5811f865b04481d0233946710e681c4c23344d4091a13ce113819b045206bc3a447478e92039a39e47318e90179e2f705ee8d960432005c3c10e4f17b231e06ed8767142e288c6c587261ca039b03e386971b8637006dc879f00fe0bac175099105d236f06c883161d0836dc2b08aa6⟩,
⟨3728,0x1ac8d4d86402980b0050024411c08802e0128092005,8,0x2c001e033b860d031607b044001e8⟩,
⟨3728,0xdd5edfb69fac8d2067441d40e806d02e81700a9050026c12208704001e80d405e02e0128092019,40,0x1b3e28e8244082203401bd433b87ac03d6112046689a80c7622cc429885103963a4065b0cc319ca33886708e261234279c22704521d2600c802b80171b8036e461d0c411924376c6de0844⟩,
⟨3730,0xd646a6c3901900a705301d00d806603241600a0048823811007102f017009402f,13,0x5c20b54173824405a90c7605804938677031607b00f4060d⟩,
⟨3728,0x1b7ed91eb234819d107503a01b40d805d02e01520a004d824410e08003d01c80d405e02e0128082019,35,0x68024406770c761740429885903963a480f38d0f196c330c7408ce519c239a0713091a13ce11382290e910ba63a404220dc01b7237446e20c3a1882376c3b38dbc⟩,
⟨3729,0x4cc24b03d0144092011,4,0xc7c1814107820e⟩,
⟨3689,0x19d107503801b00c0054828010006002080e803c019,62,0x6790d6409901fd053c8bb41b1820a424004830a8e2ec01c0856e041214b87348438052a39a8409004903e807347480307060a0c241830e8f1b220b1400b87821b70393c5ec8c1a1bb61d9c50b8a231b161c987280e6c0f8e1a5c6e18dc01b721e7c03f82eb05d4264417483161d0836dc2b08aa6⟩,
⟨3727,0x36a1b23d2167444961a907c83681920ba05802a414009f048821c0f402e,32,0xea42df45ba0ab110f20268431840114da200858788de124e07a00f601e713ce32d86618e8919cc33946708019002e10d8511884406140ba44c88851⟩,
⟨3728,0x36a1b230d403a01920b805802a4110087,4,0x10dc2dd04438e25⟩,
⟨3730,0x37afaf4d6388841b80d804a016408a03c01c00c8028005,7,0x1a3c3f08694048c168c03805a9⟩,
⟨3730,0x37afb50d91ebd358e24b07c83a81b00cc06482e81600a9050027412208e04381e80b203c01c00c8028008,34,0x4a584e816fa10543ab007107a000847490a6d099821b040108b5161e234c46b88d6119a062c49381e803d822fc4c8801719c2338865b0ce51d2021105118a17⟩,
⟨3731,0x1b50d91892c1f20f207503601980c905d02c015209d048823c10e07a,32,0xfe62cd453b858b16e82b2453684481350279c40105a9119422dc58785ce0ba021484298859117e26446710ce31a1e33946b10ce41d2021105118a17⟩,
⟨3730,0x37afb50d91ebd358e24b07c83a81b00cc06482e81600a9050027412208e04381e80b203c01c00c8042019,4,0x1d24046802b8017⟩,
⟨3732,0x6bd358e21d064829811c08804380dc032017,7,0x21d8359809a04fc0a5400c8017⟩,
⟨3727,0x37afb50d91ebd34859d112583e41e40ea06d03601920ba05802a414009104381e807803801900b8042019,47,0x253471104ea09d029dc27187f30fc2091801980df1d283a4853684cc10d8200845a8b0f11a62358466892703d007b074981e71166358865b0cc31d1e33906728ce11d2022fc4c88057002e370c6e00db917b2285c5118844⟩,
⟨3728,0x1bd7da86c8f591a9b0c803201600a004882381100580248050010005,13,0x74a07980084081010300f0062c33b860d03d007b04400c2d⟩,
⟨3730,0x1b50d9186a01d00b805802a4110087,5,0xb7410dc27a44438e26⟩,
⟨3689,0xce883a81c00d806002a4140080030010403c019,83,0x1d942928756104428c851a066216501eb022401eb119a26a04f388b71166214842988511cfe3a406b10d27196c330c6720ce319ca33886708e921d1600c82e98e8f1088073425481f4091e39a8738030306020c0025c848208b439a418b02ea05d63a1017488bf132236fc6db82c500ae005c3c10dc41c9e30686490ddb0ece285c5118d8b0e4c394073607c70d2e2a986e18dc01b721e7c03f8561⟩,
⟨3716,0x6eaf6a1b2307c83601600a9044021c102041,15,0x15e84148822170e2ec05a087f41ac42dd067204171d24285c511882c⟩,
⟨3727,0xd20674415c0ac,5,0x452089c11e46de0db8⟩,
⟨3731,0x3591a9bcdd092c3f811c08003f41e80bb0208078032005,14,0x22060d02a62c2c383881c103c0cf815c83161342267c4c88057⟩,
⟨3731,0x36a1b23d646a6f37424b07c83a81b00a9048821c102072035010403c019,24,0x11743a4c6b30d601ac81fd05d808220aec3a0448d091b123a3a1042208bf1322005c5f30ddb0ece285c511882c⟩,
⟨3733,0x6d436461a908003e41e40e806d0360170092,10,0x59e893616e82cd45be8b410fe835886720ce1⟩,
⟨3734,0xdebed436479fece882a414a04900a0044010005,8,0x4200f803d044e0eac279c4f483d0⟩,
⟨3735,0x1b50d9267444960f907003601740b0054824010e081030010403c019,40,0xcfa2ce85980e951c4c3a586de01cd1b2239cc7380e8b058e0b202e98e63109804bc742093f132236dc2b08057002e366c7280dc41c9e2f646ed87671cd8285c51186971b8637006dc882c⟩,
⟨3736,0xdd5ed436479ba0d483e41e40e806c030017008102080c003c019,24,0x105238a829f054716e80dfc5be833e05721fd01750d621ad83a546720ce105d224fc4c88aa6058a30686ed882c⟩,
⟨3737,0x1b50d91e9bb3a21a807c83a81c00da06c03241800ba05882a411008704081c808203a01c00bc040017,43,0x1bd84ab8ac6157220684a5874e1acc34602588d601ac81fcc5be828a10441fa85ba0d8c0aec39d4437086d1d0210505160a281414279c227045213222a986dc079f1bb61d9c50b8a23105812a46de0d91⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 6 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 6 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3738,0xd91e9033a397607502c415209004081c80d40410170080010005,16,0xce63a0406b015d141c01b801f045b08f210f86dc0bcc1bb61d9c25481cd⟩,
⟨3701,0xda86c8f539a6ece8e5d83500f907503801b40d806002e81620a9048022010e0810390104074019,37,0x47020003502e087790ee2084473a886e1d02105050509e70ba6113874c84521d3401240fa002d039a0b1400b8db81b721e7c5e60bd9185a376c3b38a17144612a46de0d91⟩,
⟨3737,0x34819fd0db03fc1f20be054827c10e036,6,0x53c84c810c621b46c60a17⟩,
⟨3737,0x1a40ce8e5dc1f20ea07003601800b1054822010e081030010403c019,54,0x23187561d0227a40ae8a0e082801b80218479080610f82400e99105233c829f05471ac80dfc73f833e05720d7873982eb1b620ba44c882c5002e36e060d0ddb086c20b074c04a91446285c6c587260f3e1d9c7360e500f8e1a5c6e18dc01b722a986db8561⟩,
⟨3701,0xce883e41d40e006c03001740a9044021c10206002080e803c019,42,0x34c804c0cfa0a441750b3a1660012473c8e75039a3a641748991002e366c6e20bd917cc376c74c04a91d2e3a4c7278a23142e362c393079f0ece39b072807c70d2e370c6e00db9154c36dc6c88561⟩,
⟨3683,0x19d107503801b00c005d02a414006002080e803c019,82,0x4de0e1e116629b458389ae0c0a20681848d66199033506cb0d601ac818f830682ea0fe806b001f803d1760036406a0822105208442bb05771d0228b05140a0a089c114874d01f4039a39cc74585d31cc621304210848025e39d46de0d9105d224fc4c880171b882f305ec8ddb0ece285c511882c09523a5c7498e4f1b6e39a46c587261ca039b03cf87c70d2e370c6e00db90f0401fc2b08aa6⟩,
⟨3683,0xce883a81c00d806002e81520a0030010403c019,32,0x3e807341bf851e06020c0073184a91d2e0ba41628c1a1bb61d9c7498e691b161c987280e6c1c9e1f1c34b8dc31b8036e43cf878200fe36dc2b08aa6⟩,
⟨3683,0x67441d40e006c03001520a0030010403c019,36,0xd041a64148804c009239e40e68db106bc39ec18b09be1cc63a4c7348db700fe005c3c10e4f1b161c98728079f0ac22f645f30ddb0ece39b03e386971b8637006dc8aa6⟩,
⟨3689,0x36fdb23d4e69b439012807503a01b0091044021c0d403801800a4032008,15,0x174049488791b3e174c218042c0ee21d2807b80261ba2362c0368017⟩,
⟨3701,0x34dd9d102080e8062029,3,0x10e02118421⟩,
⟨3689,0x6dfb647a9cd3684a01d40d8058028012208c044021c0d403801800a4032008,17,0x1eb196e344073487931252367c2180dd10ba610b007b806d0e94009800b8d8b⟩,
⟨3689,0x6f5f6fdb23d4e69bb3a20f907903a81b00ba050024410e04101d00a4032008,31,0x3a3c49008fd1cd207a42e88845031624a443c80211b3e174c2d3043008581dc43a500f7004c39d46c882c500ae36e46e88d8b0f3e30000368017⟩,
⟨3731,0x45a0f107403601920b00500244110087,6,0x42c81ec0ba024a465b0d0f⟩,
⟨3735,0x1babda86c8c3f00f907883a01b00b804001e80ea03e01c00a4048008,17,0xf507e41ddc3a505390eca20a441107ea17482e8c3f987f4180032646ed87e1⟩,
⟨3736,0x36a1b23d7a6b1c26c12808c02d80ea03e01c00dc0640290120064028008,5,0x6a10d041d2807400f8⟩,
⟨3736,0xda86c8f5e9a42ce884d825011805b01d407c03801900b80580290120064028008,9,0x44e144e363423b0e981b70370c6e00db9⟩,
⟨3737,0xdd5ed43647af4d6469b41f20f107503a01b40d805d02e01600a004d824411008704001e80ea03e01c00a4032008,33,0x74a0858040808180780c1a24b033b81eb119a22d4459885210a23a4074585d31d26332065b8d631abe359074b88bf00ae370c6e00dc4185a376c0368017⟩,
⟨3738,0x1b50d9183e41e20e9,3,0x2dd05bb8b81⟩,
⟨3739,0x36a1b23d646a6c2900f1068832012205802480a4010005,8,0xe9410b0081010300f018344960677⟩,
⟨3735,0x67441f20ea07003601800ba050024410e0800300104052019,75,0x2e9007c8a5205242c30341060d0eac1d2803c807800f400840c581ef1d36037c74585d31aac32dc42288421ac4359074c8e971d3429bc74c0d9f084c12a424782461ce014741818301060012e4241045a1cd20ba44c88dbf1b6e0b1402b8dd11b88393c6c587261ca01e7c2b08bd91800303460d0c2d1bb61d9c73607c70d2e370c6e00db902382a980368017⟩,
⟨3682,0x1a6ece885001800900400104074030016009c03c019,6,0x1c081f407cc073421c0e62⟩,
⟨3682,0x37afb50d91e9bb3a20c0048020008203a0148078032005,22,0x17581cd0086204873100210b4c1d2807b80f3004c39d417489911b6e0b1402b8c0018340470553006d⟩,
⟨3682,0x1bd7da86c8f4dd9d106002401000410148078032005,12,0x3e80734735051e0600116873102e9154c36dc1628c1a⟩,
⟨3735,0x67441d40e006c0300140080030010403c019,30,0x1c0033e057239d418b051c1d2e39886db82c500fe005c3c10d8b0e4c39403cf8c1a1bb61d9c73607c70d2e370c6e00db9154c10787318561⟩,
⟨3736,0x6f5f6fdb23d4e69bb3a20f907903a81b00c0050024410e04101d00a403c019,26,0x21c03e600860dfc010833e057216983a5031601ee03cc0130e691cea36dc16280571b161e7c6000c1a02382a980368017⟩,
⟨3737,0x36a1b2309401d40700300148064010005,5,0x75c0e9403dc013006d⟩,
⟨3740,0xda86c9358e24b07002040c004101d80a4032005,24,0xd040a4434d80dd01ca0e6074c82461ce00c0025c82e91b6e1584162805717b230006ed87671cd81a5c08e006d⟩,
⟨3741,0x34dd9d108c02040f0060024010407a03a014809c03c01b00c8050010006,17,0x69e0b8c08646240bdb179a2f38047829107b803740728438073a0cf822d82c5⟩,
⟨3742,0x66e8496090020808403c019,6,0xe682eb03e80ae41748991⟩,
⟨3683,0x33a20ea07003601800a0030010403c019,54,0x5e8821c011e0a24148837f01ba039474f02461d3a10b03a50e9901ee03cc0130e981cea3a7074b806d023810787318c1a18002f646ed8d8b0ece1c986e20e6c1ca0393c3e386971b8637003cf8db9045c0ba45530db7058a1ff803f85610032015c00b8782⟩,
⟨3735,0x1babda86c8f5e9ac8d63e9033440f907903801b40d805802a414009f04e0260124091043810407e03a017008003a014,47,0x218c1ad04780e1e134449388290ba62ed00338b2c10441a0834a034302a218346e00439144e119c0a98169031607b044001e8196c324c69a8ccf1d2a33946710ce11d2421105118a17002e0cf86e2085117b22f986ed8547⟩,
⟨3736,0x1af4d6384600ba0380100064028008,5,0x68205221a6406e80e5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 6 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 6 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3715,0xdbf6d43647af4d63ea7348011c08c03e41e40ea07003681b00be054028013e092048821c08203101700a003a019,33,0x70f1d060d6843b087510ce34d466785d1196407b049485d3006404bc74c0d9f02a61158021846508f20fec210041f058a015c00b82b9067c374442884a9⟩,
⟨3735,0x3757b7eda86c8f5e9ac8d63e9033440f907903a81c00da06c03001740a004f824410e08002080e803a019,44,0x124c174430681e810ec2114022018b0d66174c6e0015305223a2c6c80e9801ba0394213811c1d063a5c2a384a91cb60e0c1c0093f05aa0b1402b801706140ba44c88aa605720cf86e2085117b22f9860d0ddb⟩,
⟨3743,0x6eaf6a1b23d7a6b1c1f20ea06c02e8152091045021c102041,8,0x1174246848d8d641d0839fc422082c⟩,
⟨3744,0x37afaf4d6380fc07803a01c008003c01d00c8048010005,17,0xbd10438023c14482460d360114341015305223a6006e80e50032015c5ec8be6⟩,
⟨3745,0xd7a6b2358fa9b0a704001f20f606c03241700b0050024411c08803701740b200e,14,0x31d819e124e19dc0f60cb71ac81fd42de06b8166a1a0834a0699⟩,
⟨3746,0x6f5f5e9ac702e815807803a01c00d804801e00b8050024006,6,0x10e024617a21a800478682⟩,
⟨3745,0x37afaf4d646b1f537a40cfe84001fe0f906c03241600a0048823811005d02080fc07803a017809004001e00c8050024006,25,0x63b033c249c33b81ec196e35903fa8b350d280a4014906981d4408e47508a7914de363024201bb09000b145ec8c41⟩,
⟨3746,0x6c8f591a9b075034419209103901b40d402d,5,0x4611d0218344948926⟩,
⟨3745,0x3647af4d646b1f48010007f83e41e40ea06c03241600a8050027c12208804381c80d405d02080fc07803a01800a004802000f006402400c,29,0xb5f08e82d041ad087410ce2bcc6b08ccf0ba232d865a0cb203d83a880ae847907f63a8400c8057002e21446ed87670a8e107c6e00420⟩,
⟨3747,0xd91e9001f20ea06e03241620a804882040e406a02080fc05e028,23,0x35846b68a7a10342ec041105761d0229e45378a2c145024806c603ff090011486de082c105214f83b3841f⟩,
⟨3745,0x1b50d91ebd3591ac7d2003e41e40ea06c03241500a004f824411008704081c80d405d02080fc07803a01800a004802000f006402400c,33,0x9f110341d386b30d0c0b9e2ae4578060d0eac2ec0230846310443a0475107030f5824880ae847907f63a8c7508ddb105820a429f0767083e37002100707⟩,
⟨3745,0xda86c8f5e9ac8d63e9001f20f207503601920a8050027c12208804382040e405d02080fc07803a01800a004802000f006402400c,4,0x7f612302328ea1⟩,
⟨3745,0xda86c8f5e9ac8d63e9001f20f207503601800a8050027c12208704081c808203a018007803a019,24,0x1d42174c0a98420006400cc016011c025e3a801bf822e05d22a981628057002e0ae419f0dc417cc30686ed8767⟩,
⟨3747,0x1b7eda7eb234819d012583e41e40ea06c035c1600a8050024410e0700260120058028,13,0x5d1124c07906cf8876108a183424605d31b800fec2100dc4⟩,
⟨3747,0x1b7eda7ebd3591ac7d20674049611c08c03e41e40ea06c02a0140091047021c0e00410188074032008,29,0x5d11100249843b08450c1a174c6e00d90084e3a8c022017e0d66054c1488e8b1d30037407282c500ae005c28f8a8b05720cf86e204a9⟩,
⟨3748,0xdbf6d436479fe08003e41e40ea06c03241600a8050024411c08804381c005e028,15,0x2dd051b087914a417446ab81ec1d2624a474d0d9f07fe12302290dd1⟩,
⟨3715,0xda86c8f5e9ac8d63e9033a00f907903a81c00d80600280122087039010403c019,45,0xd571d26294c4948e9a1b3e1194524047907f63a0c75205d30840107c019011c025e3a8c24e84a91d423a7c4160e97117e24fc4c880171b66147c18b8b5415162a986de0dd11b8821441b0072617b22f986ed8767⟩,
⟨3735,0x10e86a02000f907903a81d00d805802a4110087,5,0x86e16da221c20b8a17⟩,
⟨3743,0x6eaf6fdb23d7a6b1f539a4007c83c81d40d806002e814009104381ac08203a018007803a019,37,0x8b51234246c74b8ce61abe35903fa0bb0104415d850d8e78142e174c1fd8032023804bc750082c06fe0e0011702e9117e264455302c5002e0ae419f0c1a1bb6119424607a1⟩,
⟨3745,0x3591a9b0a60344192091036012808800c,4,0xc1a05884930677⟩,
⟨3748,0x3591a6dd20092c2980f906c02c0140091047021c0d804a01700b0032009,15,0x32d00f60e671d42286c2e983fb006a00c8016011c025e005c6e20dc0⟩,
⟨3704,0xd91eb1c1d40e006c0300140091030010403c019,53,0xe781d46211424e85d307063a2c75000e51d4812a474f87a10bfa1e5824604651b163a0c61d0c1a17cc2f646ed87670e4c39b0728022e05d20b1403f8057002e0ae419f03171b222a2c2b0851f1ba236585aa06f3154c371072787c710a20d807318782⟩,
⟨3715,0xdd56c8c1d406a,6,0x3b1874a1b161d9c3bd8dda⟩,
⟨3743,0x10007f83e41ce0d805802a4110087,7,0x35886720b41110e2e1c510886e⟩,
⟨3747,0x6eaf58c10007c83cc1c00da06c02e01600a004e024411c08801e008003a014,20,0x11ba206c1a1815302d21bd8307818b110007a06b30d18195632dc6b00d6414f62cd05f30ddb⟩,
⟨3748,0xd91eb1b47c0ff07c83a81c00da06c02a414009c048823810e081020808003a014,19,0x1d183bf87630e4c3a8c74f8d8b082e3a1048f0844142e0cf827b0e830f4237006e1882c⟩,
⟨3749,0x6c8f58da3e07c83a81c00da06c030014009c048823810e041018007803a019,35,0x2fdc5e80095011e0a441f3028601ba0394079802600da047020f8ea4105214f81bf8380154c0b1400c8057002e0ae419f0dbb17b2300060d0ddb1d061e846e00dc3⟩,
⟨3698,0xd4d68f82300f907883801b40d805f02c01520a6050027c12208701c00b8040019,16,0x1ce40a5452780dd08e000c867085d5110e39f45110057002e2144422047c⟩,
⟨3750,0x3647a9ad1f03e41d40e006d03601800a004f824410e080030016808203c01d00c4040019,20,0x1d1c3a046ca8e7208ac101021c85471cb60e0c1628bd91834376c74187a1095210802138dc0⟩,
⟨3704,0x6c8c1d40e006c0300140091030010403c019,55,0x33984438d6410dc1fd03a30bb00efe1d8c4110a220e4c15e86ca8d8b10523a8c20b8e841d4812744160ea61088285c210042709523a9474184f61b201e846e00dc31cf0214403f856100ae005c3c1051f0de62d50545830a06c00ba44c882b9067c0c5c7318aa6⟩,
⟨3715,0x6eab6460ea,3,0x1e607418767⟩,
⟨2066,0x34d8140060020008203c01d0080032011,4,0x872204872d82c5⟩,
⟨3747,0x65d8280110087030012004101e00e006002000f0030010006,7,0x2240d701bb06fe035806801cd⟩,
⟨3748,0x1a6c02080e8062011,3,0x10e41038209⟩,
⟨3704,0x36460ea07003601800a0030010403c019,51,0x9183e40e6600dc089821c8bc20a7c06ec751837f01a03a904090dc01b863a6014886990098012473c8c1a17cc2f645e60ddb1d0600f401681cd1cf036583e3822e05d20b1400c8057002e1e0828f86f316a836c46d982b9067c0c5c7318aa6⟩,
⟨3749,0x37afaf2d6368fb34410007f83e41d40d8054828012208e043810403a019,28,0x59001ac34205d502a2286c307818b111222000f40d5f19c232c85b68e9f082e24784220a1705aa005c15c833e1b862eb85ec8be6⟩,
⟨3750,0x3757af2d6368fb3440f907503601800a0048823810e041018007803a019,32,0x17ee2f4004a808f05220f9814300dd01ca03cc013006d0238107c75288290a7c20b01bf8380154c0b1400c8057002e0ae419f0dbb17b2300060d0ddb⟩,
⟨3751,0xd7966882300490208080032005,5,0x684058e0b2003582d5⟩,
⟨3752,0x69b01d00da06482e81600a004e026c12208e04380e805c028,8,0x1d12221c2338404087236404220420⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 6 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 6 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3749,0xdd5ebcb58d9a207c83a81b40d806002e814009c048823810e04101d007803a019,36,0x17601fd04110d620af433904148e261d4a279c41604501cb611487540a1b0baa3a9c50b8420084e12a47530c1a17b2376c4c88aa6058a005c15c833e1b7636406e00dc3⟩,
⟨3750,0x6f5f5e5a9acd103e41b40c005d0280138091047021c10004101e00e8040019,17,0xa1b08403aa021384a90baa396c1c00ea718342f644c88aa6058a005c6c80dc0⟩,
⟨3753,0x6f5b753b7cda6ebcb58c17e08e03e41d40da06c03241740a90500270136091047021c10004101d008003a014,45,0x5340c8c120c41407ea17681fcc3fa048810422cd431e83430d2c1a100a989270c1e05500c581ec110007a06b10cb619c8339471309e708a011486cf0ea81cfa286c48f0a17086c0cf83d08dbb1b2037006e18845⟩,
⟨3754,0x3643af2d6366881f20ea06d03601800ba050027012208e043820008203a018007803a019,47,0xa14047824105221d703a480dd01ca03dc079802600da047020f8ea90baa3a9c5fe0bd517c22f345fa0c16182a30501c00991154c3740162801900ae005c3e30dbb1b20368c6cc8ea50fa02eb83d08dc01d4c370c19f02b9⟩,
⟨3698,0x36fdb7cd90eb182800f907503801b40d806002e814009f048821c10004101d00c403a019,42,0x307888000f032d800e0ce500642f5044385d51ce428887450d9e08ac01b80218467080810e42a38e5b070637401628057002e0c281748991154c0ae419f07a110a212a44220420084e36406e00dc3⟩,
⟨3698,0x1b21d796b1b3440f907503801b40d806002e814009f048821c10004101d007803a019,33,0x5d51d4e3aa45ea8be117e8305860a8c141ce410802138eaa1d4c374002b801705720cf83e307261b2037006e18d991d4a214418502e913222a983e80bae⟩,
⟨3722,0xda76c8747c10007c83c81b40d80548248122087,16,0x126e2cd459e87f4168235886720ce2110e28844370b73082e24784220a17⟩,
⟨3750,0xdebed3b6420c003501040740300148074032005,25,0x430042022c1f305a6050c1d241bf80f701e6009806e8c1a18002f640a282e9058a006402b82b9067c0470553006d⟩,
⟨3753,0x6bcb5359a208c04001fe0f9075036013e0870208080032008,18,0x57986ac0d6227185a008760d6a0a4414a85d501ba039475382c50ffc015c00b8bae⟩,
⟨3754,0x6d3b64211905401c80d403c01d00e006002900e8064010005,9,0x240b4c1d703a480f7004c2ff45eb006d⟩,
⟨3698,0xd90ebcb58d9a207c83a81c00da06c03001740a004f824410e04101d007803a019,54,0xc581e90038174460a892906fe367843b05a30a7c15dc35a8684108a20a014885d51d5203740728ea71d543a9803684270238107c745082c1ce4368c6cc8ea510a224fc6e802c500ae005c18502e913222a9815c833e175c1f183e807a11b7636406e00dc3⟩,
⟨3749,0x6bc828204100e8064022005,10,0x34202910d32012473c804c17aa2f8460b0c15⟩,
⟨3755,0x6f5f5e404100e8064022005,8,0xd081a64148804c009239e45f30bd9⟩,
⟨127,0xea07003601800a0030010403c019,44,0x1d462f245e00bd617a63aa44140eab0a7c20b01bf88121d4a3a9001e802d039a1f186e00e720fa0370c19f02b91b620064373069715162d5018b86f30a3e0d806d980171cf0398c3c1007f154c08ac2b082c5⟩,
⟨1922,0x36a1b2307c83c81c00da06c030416e0a9050027c122087,25,0x70f15aa2b680f6035a155e32d804d0d35199e3a546728ce11d2424704368a23108829b842d8019002e26ec4318851⟩,
⟨3683,0x1b7ed91ea734dd9d107c83c81d40d805d028012208702080e8052019,5,0xe690062005c6ed8e83⟩,
⟨3689,0xdebeb233fd9d10c802c014009d048823811007d03880f0060005,11,0x5740370622089c1834466818b110007a06e00db9⟩,
⟨3698,0xbf02000fe07d037016c09e03e,3,0x14d432406ed⟩,
⟨3683,0xd91eb234dd9d107c83c81d40e006d03601820ba05b828012208703901040740370108078038019,53,0x76e14ee1dc41f28198091011e43d7863b10a4214c42c81cb1cd23a044110aab155c2abc65b0d4d066c3a546730ce519c20d78749078210da288c4220419083c398c6de0d911b6e29b842d80171bb63a0c6e20db81b8036e46c587260f3e0e641cf03a0⟩,
⟨3704,0x37afb50d91899c07803801800a4032005,10,0x1f6024601e63a640368031099829b402b8c00⟩,
⟨3689,0x6f5f591a42ce886401600ae050027412208e04402000fe07d03880f0060005,12,0x9281234311047a0c1a19dc734888003d831e06e00db9⟩,
⟨3683,0xd91eb234dd9d107c83c81d40e006d03601820b7054828012208703901040740370108078038019,49,0x959129a24dc7110a7514ee2ebc4b108541cd23a04411082915562ab855783361d2a0d783c10a6514e02a105220e631b7e36dc42d80171bb63a0c1cc83a3073c21b46710ce419da338465b0ce51d24288c6c587260f3e2110537091c⟩,
⟨3756,0xcf036c1820b7050027c122087,6,0x4d208e806b4214443189bb⟩,
⟨3757,0x1b23d6469033a21c00c803e41d40c105b82c014009d048823811007203500f0060005,17,0xe81155639604e5006e1484113874788cd03d029b86ed8e831b8036e44d48dbc⟩,
⟨3757,0x6d43647ac8d3767444940f9075036c1b00c105d02dc1520a004e824410e08003900f0074030,42,0x24a048a1d021dc455587f20fe825843d60677066011200f588cd13ce11e445a88521d5a3644428001718f0376c7418db80f3e33846620ce2196c339467d8ce31ac433907490a23108829b848e09a9⟩,
⟨3683,0x1b23d6469bb3a226707c83c81d40e006c030414009104381c808203a0108078038019,71,0x1d4855a0b6d0f4817403f90859119c23284ad09611cd20cc81998e81104420a45a78aab155c2abc28489ca14ca265c5380a2d14883ab44d4833606bc3ab05980e631ac433ec6878cb61a6033286620ccf19cc33906718ce519c43384749091c1446211020f0e78073c0e8c1cc8dbf1b6e0b142c484cc14dc29b400b8ddb1d06362c393079f⟩,
⟨1922,0x1b50d9183e41e40e006c030416e0a9050027c122087,9,0xcd319ca3ab074907821238288c4220a6e⟩,
⟨3689,0x1b50d91e9bb3a224a094038008203a0148080032005,11,0x2100798e991cea01b401882c5003200e002b879f⟩,
⟨3757,0x3647a6ece884041f20ea06082000e404101d00e006e020,16,0x87011f822b037e0a541344740882210522aac5570aaf1834376c741879f⟩,
⟨3683,0xd91eb234dd9d113383e41e40ea07003601820a0048821c0e404101d0078038019,33,0x4ea1682272875689a91ac433ec19b0ce419c60d787420e920f0424705118844083c39a47318db7058a16242660a6e14da005c6000ddb1d06362c393079f⟩,
⟨3758,0x6d43647a9cd3686a02f00b805802a414c08804382000f2019,10,0x2e982cd14321d905ba075613d21e4c2098e92⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 6 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 6 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3624,0xd91eb2353624a112088443a1d00c803c81d40e006082dc1520a004f824410e08003c81c80d4030,50,0x7120b6d0ee2124445a8a6514d82ac443c862208e425883310e8110442d845b18aad156038bc714070f0c1a19dc56a8ada110007b01ad0eac0134214443189bb14dc214000c801718f0376c7418d8b0e4c2110436891c199e33b469a8cfb⟩,
⟨3759,0x1b23d6469033a221d0c804041d40be058029814009d048823811007203500f0060005,15,0x3a0472c0b2900dc11c02270e8f119a07a00f60ddb1d0637006dc8dbc⟩,
⟨3759,0x6c8f591a40ce8888443a19008083a81820ba054829814009d048821c1000720350104078030,28,0x92812207408b280f5819dc22401eb119a279c23c88b50c7621484298eaf0b10214000b8c781bb63a0c6dc0dc01b72211048e09a9⟩,
⟨3760,0xda86c8c2f017004001fc0f2071028010406e030,6,0x249877d0ef01d2870404de⟩,
⟨3761,0xdd5ed4364610106081e40e2050026810406e021,15,0x1d283ad8777092212503110822156020a47580c78190a376c1cc83a3⟩,
⟨3761,0x1b50d91eb234da19008083a81b00c1054828012208e04381e40e406a02080dc042019,19,0x3a4016600320ba639f47408eb10c1a19dc44001ec00ae005c6ed8e831b883700422091c⟩,
⟨3762,0xda86c8f591a6d0c805e02e00b0050027412208804001e40ec0710278104060019,12,0xc1a18480f684930ba6193073587780e9438206e20dc0⟩,
⟨3761,0xda86c8f591a6d13383a81b00c105d82a414009d048821c0f20720350104042019,43,0x1d282f582cd0fba39f02e98822105239f448a0aad1d023ac831d87e810a6215075889ca14ca29c02660c781b800e646768ce1196c339467d8ce31d5c0e8c48e086d108832146ed8e831b8829b853689a9⟩,
⟨3708,0x1b23d6469bb3a226707903a81c00d806082a414009104381c808203a0108078038019,61,0x76e0ee22c905938e7c1d023ac033b8859089007ac0f408cd13ce22d42750a42105227287178eaf1b223ac44d4833606bc38a067d8d27196c33986718ce519c43384757039e07460e646db8589099829b84280dc418f032146ed8e831b8036e46c587260f3e1fe07318dd2108821b4536891c⟩,
⟨3761,0x4600f204901c0080032005,4,0x1ca0b300190057⟩,
⟨3763,0x34dd9d10388104074031,3,0x10e023f0456⟩,
⟨3759,0x1b50d91eb234819d1110887432010107503041740a9053028013a09104381e40e4071035010406e030,19,0x3ac033b882903d62ac04668822089c14a822d8eaf18f032146ed8e83108824702ba8dbc⟩,
⟨3759,0x1b50d91eb234dd9d1110887438019007503801820ba05b82a414009d048821c0f20720388104074037,24,0x3d619dc4668eb0116a20a45210e2f13943abc6c88a6e10a031e06428ddb1d061e7c422086d123815d475989a9⟩,
⟨3764,0x6eaf6a1b23d6469b432010106883241820b7058028013a09104401e40e204101b80c0040019,18,0x295037e1044134c5580eb2105218ec75809270cee0b1460d0c78190a376c6e00575⟩,
⟨3708,0xd91eb234dd9d113383c81d40e006c03041520a0048821c0e404101d0078038019,53,0xa180ba02db442c85cb03d83ad04e50a701d5e26a419b035e1c503acc67d8d271a1e32d86718ce519c4338475705751d0239f42e98eb11cf8247043688441b6e0b142c484cc14dc29b400b8dc417b232146ed8e831b8036e46c587260f3e1fe07318dd2⟩,
⟨3683,0x36479d107503801b00a0048821c0c004101d0078038019,28,0xe9438400130e750062107873e07f81cc6362c3930e6c1ca0370c6e0079f1b721584393858900fe005c6e90e4f0f8e30006ed8e83⟩,
⟨3708,0x68f815c0ac,4,0x8f811482280dbb⟩,
⟨3759,0x1b50d91e9b03500be05c02dc1600a904b0238110087,14,0x6788962013c2e0856e0b7413de105874904100032005c21b086d⟩,
⟨3764,0xce806a41d40e006082dc1520a004e824410e01e,34,0x5b084700e1e22dc4668ad515b4264c4e501e803d80d68474035619f632d804d0d35199e338c6728ce114dc214000c80171376218c428836013522110436891c⟩,
⟨3765,0x3647a9c0d403c81d40e006c030416e0a9050027c12208703901a8082019,24,0x1d0215d45100eae0ff02dd075787821b161c986e90c851bb63a0c4dd886310a2221c4f4841314dc2470422086d⟩,
⟨3766,0xf307503a417c0b805b82c01520a5050027c122087,23,0x2b54565835a15a0334c04e8d0803d833c46780cb212c438885d40b86167e006400b886310a2211043689ef⟩,
⟨3767,0x1b23d4e67401d40e006c030416e0a90500274122087039010403c019,25,0xcf112c402785c10adc1c7c1df075a87261d6c27a44f78413110e3ad048e086d108829b800c80171376218c4288360⟩,
⟨3768,0x19d00d483a81c00c105b82c014009d048822010e01e,31,0x1c3c56d0ad816c202682380871116e23344c989ca03d00d68474035619f632d869a8ccf19c633946708a6e10a0006400b89bb10c621441b009a9⟩,
⟨3769,0x11683e41e40e006f83681b00d1063830417c0bc05b82c0140092,13,0xd6119f61fd44e50a79155e2cd4387893a15aa2b685370d39⟩,
⟨3770,0x1a6ece808b42500f907903801b00c105b82c01500a004e824411008701d00c003c019,26,0x229040207fe018c1fb809e1d7236f06c88993119a0d68474035603d007b06698cb610b6006400b89bb10c621441b009a9⟩,
⟨3771,0xda86c8f591a6d0c805c01600a0048823811008003f81f40e2030,16,0xba617a8493874a0c761df43270494092218883068677110007b06e20dc0⟩,
⟨3772,0xbf02000fe071033817807c037,3,0x14d03be84dd⟩,
⟨3771,0x1b23d6469bb3a026707c83c81d40e006c03041600a004e824411008704001c80d404101d00c003c019,49,0x4bd12c4091853b88730eca01c43b8874a1d781c5c1ad0ccf19643aec2100e780a541344740882210522aac5570aaf139433f46788eba058a13305370057002e300063c0c991bb63a0c4dd886310a20d804d48eb71b8829b46c58726⟩,
⟨3773,0xda86c8c45a10107903801be0dc06d03601a20cc0638304128087,14,0x599869216e82ac443c8662155a1c3c49d0ad515b4216c6938d39⟩,
⟨3774,0x1a4009402dc1580a8053821c060019,7,0x114820103ff00c60fdc00b8dbc⟩,
⟨3633,0x3647a6ece808b43200f207503801b00c105b82c01500a004e824411008704001e40e406a01d00c003c019,48,0x9261de07408771149e1ed471884701aac22d467e0cf913941c3c75e8ad515b4027875f0d9111a6235c4c9835a11d00d5869c8cd314dc214000c8017180031e06ed8e831376218c4d48d8b0e4c220033b81ec119a07a04288360⟩,
⟨3773,0x6d4364610107783a81a208003c81c80d4030,11,0x1d283bc075b09263a0459487b518f0376c7418677⟩,
⟨3775,0x45810107c03b81d40be05e02e016e0b0056029814009f04e8238110087,19,0x1f9856f0adb01382ecc668850d11d025884c98a65117211d04280019002e218c6788d5d⟩,
⟨3633,0x6c8f591a6ece806401f00f207503801b00c105b82c014009d048822010e08003901a808203a01b80c003c019,37,0xeb20c763a0449389290ba6370073584dc1b7c1dc475f08731d7e3af44e50cfd1c6223340f401ec14dc300063c0c851bb63a0c4dd885106c026a475b8dc41b161c983fc0dd2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 6 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 6 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3762,0x6d43647a4011607782020fe07c03a81c00df06d031c17c0bc05c02dc1600a8053028013e09d047022010e08003c810406e030,20,0x7f637dc233848b0ee23afc29a087b15b01378268870f105230006428c991bb63a0c38b8ada⟩,
⟨3762,0xda86c8f48022c114088443a0f807903a81c00da06082dc1600a8053028013e09d048822010e08003c810406e030,38,0x29187ac0e0e112019889ef119a1f7429509621d7e20885b18b6115603ac84ac893915b4026842d8019002e32486ed8e8319da34d4662035a199e218c42889ca19f826a44dd8a6e⟩,
⟨3633,0xd91eb234dd9d013383c81d40e006c03041600a004e824411008704001c80d404101d00c003c019,49,0x5ce15922dd82e984481cd613704f68420119a1dc45b880631d7c21cc43a03f71d6436444c988e806ac34346678cb6196a32d06598cb21c621fe075d84cc002e37486000c851bb63a0c4dd886310a20d804d48eb71b8829b46c58726⟩,
⟨3762,0xda86c8f3a022d0c803e41e40ea07003601820b7058028013a091044021c06e01e,33,0x9f30fe625285be8d6416e822d445d087309cc1390438809e1d72234c4c9835a11d00d586698a6e10a0216c00c80171376218c4d481ec119a07a04288360⟩,
⟨3771,0x69b81580a80388104074031,9,0xa441b2211e81fd83ff08fc11582130dbf⟩,
⟨3762,0xda86c8f3a019007c83c81e20ea07003601820b7058028013a091044021c06e01e,8,0x139433f45558eb214dc26ec1b009a9⟩,
⟨3623,0x1b23d6469bb3a019007903a81c00d806082dc1600a004e824411008703901a808203a01b80c403c019,35,0x389c211806d1cec00c430684200baa174c75887f81d6424a47408ebb119a062c44001e803d80b1402b80171ba42f646000ddb1d0621441b00eb71b88362c3930399⟩,
⟨3762,0x1a4005401c4082031,4,0x7f611f822b0426⟩,
⟨3623,0x6c8f591a6ece8099c1e40ea07003601820b0050027412208804382000e406a02080e803c019,61,0x4671d7e04e443982260ee21bb43bb847f0f6a0b4816785370a6813cc27a04de0fba20a43fc0822155a2aac48a0e811d64364438b899313940d684740cfc199e32d865a8cb21c4e127071882c5099829b801c0053002e37486428c991bb63a0c4dd886310a20d804d48eb71b8829b46c58726⟩,
⟨3623,0x3647ac8d3767404ce0f207503801b00c1058028013a091044021c0e406a02080e803c019,38,0x52784731d7c20a474088b81b2215e42ba88cd13261fe00f408e81d7432d86678cfc19fa33e44e5049e1058389c53708501ba430006ed8e831376218c428836013523adc6e20a6d⟩,
⟨3633,0x37ae07d0388194092005,3,0x1f83b00765⟩,
⟨3773,0x6d43647ac813386402020f907503201820b0054028013a09104702000e406a02080c0032005,26,0x467060d03de176033b84930bd81df43a50e310ba637002100e780a5420884148e81155c2abc55582c51b8831e06ed8e83⟩,
⟨3776,0x7e036c10007c83d81b00be05c02dc14c096,3,0x29b03fa8962⟩,
⟨3773,0x36a1b23d64099c3200f907503601900c105802a014c0a004f827412c09104702000e406a02080c0032005,29,0xe9a1d021fd075e0b7d09a21dc45ba082914ee29e4760071706b435846768ccf19f633e44e50ebd099829b864c8ddb1d0626ec53689a9⟩,
⟨3777,0x1b50d9183e41d40d806082f81780b7058029814009604081c80d4041,18,0x74d07f41d022df42bb8b74105229dc53c8ec01ac233b467d8cf9139420b05370e83⟩,
⟨3771,0x34dc0a80388104074031,4,0x1b2228b47590ebb⟩,
⟨3778,0x1b50d9183e41e20d806082f81780b70580298140096,13,0xb7416fa29dc3fa0ec01ac233b467d8cf913943a685558a6e⟩,
⟨3773,0x1b50d91eb234dc26707c83a81b00c806082c01500a6050027c13a09604882380e406a02080e8032005,34,0x2e98e3108401d2873c0ebc0a5413444110829155c2abc38b89ca06b433f06678cb519643af475d8e811d843b0416284cc14dc371064c8ddb1d0626ec53689a9⟩,
⟨3779,0x6d4364617e0bc02000fe0790388178082037,5,0x74a1c103af026f04d1⟩,
⟨3780,0x6f5f6a1b23d4e099c1900a804001f40f207102080c0032005,9,0x2cd0bdc174c2100e780fba14a81628c85⟩,
⟨3781,0x6eaf6a1b23d4e099c49410106402a00f207102080c0032005,14,0x2e984201cd637dc3a50e080fd2208876204cc180032146ed882c⟩,
⟨3781,0xda86c8f53826708083a81900c105401e40e406a02080c0032005,22,0x2e985e8084013cc27a0e780fba14a826f082210522ab05568e811d8a20b01628589099832146ed8e83⟩,
⟨3780,0x1babda86c8f53826711688842000f206f83601900bc054028013e09d048821c1000790388104060019,26,0x3d18ac9119a233840d0692066226c059b09591b0c20a44110ec31d881f04266085b002e321464c8ddb198834c06b30717⟩,
⟨3782,0x6eac44221d0c803f81e20ea070037c1b40be05e02e81700b7058029814009d04b024411c08a04001e4082037,28,0xdf628e8198844812b627bc4b10b3c16581c3c497092c03de233445a84700f6a14d026f04d1105232646ed8ced1a6a331068c0717⟩,
⟨3783,0x1babda86c8f53826711083541900bc05802b41500a004e824410007902080c0032005,23,0x1d584f685eb059a11202e987ac0840148c73c07dd0a5420884d80707066223341628c851924376c6620959⟩,
⟨3780,0xd91ea704ce22d114888443a10007903a81c00da06c032017c0bc05c02c01500a6050027c13a09104382000f20720350104060019,23,0x293c23988b51d8e36187630e811d881330428085b002e3a0c6c58726196c0d684c988e8199e21444318a6d⟩,
⟨3780,0x6c8f5399d013383c81d40e006c03201820b0053028013a09104381e40e406a02080c003c019,28,0xba610807588e78074614ac7620356199e33f067e8cfa19f2272876282c514dc005c5ec8ddb1d0626ec1b009a91d6e29b46c58726⟩,
⟨3623,0x1b23d6469bb3a026707903a81c00d806082c014009d048821c0e406a02080e803c019,29,0x439084639d821005d31d620e6476207f81d7a2114425812f1c4e0b1400b8dd217b230006ed8e8310c621441b00eb71b8829b46c58726⟩,
⟨3702,0x10e83a81820be058828013e09d04b024411c08a,4,0x132623a07200ccf⟩,
⟨3773,0x3f019f08003e41e40ea06c03241700a604b0238110087,10,0x5be8b710fe821e4579809c19a6334400c8017⟩,
⟨3773,0x6d43647a6e08003e41e40ea06c03241820be05c02c414c0a004f827412c091044021c074019,22,0x3b88879004c027820c88b91b22264c4740ebd0032005c6000ddb1d0612a448f89211abe39d84288850⟩,
⟨3780,0x1a9cd3704a01900c105d02c412207101d00e0032005,12,0x85c03dc03680310ba610646c80d91095239f048f8921⟩,
⟨3773,0x6d43647a9cd3703e41e40ea06c030416e0b1053028013e09d048822010e07102080e806e019,36,0xaee14e43be84d10ee220a453b8a790fd43b004058cef0a14334466808e8132629947620ebd058a16245370017180032646ed8e831352160c6af8e7610a2218c4dd8850⟩,
⟨3773,0x36a1b23d4e69b81f20f207503601820b7058828013e09d048822010e07102080e806e019,15,0x2de05ba07f5168221cc2730ebd14dc160c6af8e7610a2218c4dd8850⟩,
⟨3781,0x9401e40e203801800a4032005,4,0x86a03dc0368031⟩,
⟨3782,0x6eaf6a1b2311283ec1f00be05d82e016e0a604b023811008704001e40e2038,19,0x1f7427a08220ef02a283b887e615bc2b6c3f509620138006400b8c851bb629946778d5b⟩,
⟨3773,0x36a1b23d4e69b81e40ea06c030416e0b1050027c13a091044021c0e407102080e806e019,41,0x5390efa13444148a8a10441f7427a077809b81dc44398ec6101614286688cd011d0264c5328d9108323b142ba87f81d7a0b142c48a6e002e37486000c851932376c74189bb10c621444d484a9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 6 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 6 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨3623,0xd91eb234dd9d013383c81d40e006c030414009d048821c0e406a02080e803c019,56,0xa721df4268857510521fe03b88a7614ea29d03f5093712c42d3c4058cef0a1425646688cd006640cac474099314ca3b10446884510963af46648e761d02248c7138d8b0e4c0b142c484cc14dc214042d80171ba437106000c991bb63a0c4dd886314da21441b009a9⟩,
⟨3773,0x23107983a817c0b805b82c014009f04e8244110087,15,0x22e84388993119a258847401e819e4335065b885010c621445d40a6b⟩,
⟨3780,0x6d4b6460e607201e40d2029,3,0x1d1821a0431⟩,
⟨3623,0xd91e7401d40e006c028013a09104381c80d406002080e803c019,49,0xebd1cec212c4b10cf21abe35903f987fb1d881e4c073806d006210806e00d8b1b862dd07280a6b17502e9c5c30b7c1c4e15842660a6e10a0015c00b8b8f17b230006ed8e831376218c42883601d6e371072787c714da1c9c2c4807f⟩,
⟨3773,0x6eaf4dd9d007c83c81c00d806082dc1600a8050027412208804381c40d604101d00dc03c019,29,0x7ea0fe614e43f084d10f2615d04148495155c2abc41609ca19fa358c75d0ebb14dc300063c0c921932376c4dd836013521e583cb8799⟩,
⟨3773,0x1babdbf6c8f591a6ece803e41e40e006c030416e0b0054028013a091044021c0d604101d00dc03c019,36,0xf000842e9806d006218340c5892907f622000f401ec1b2232d84c98cfd06a827285558dff1d7a29b802b80171bb637104dd886310a20d804d4846509181df06e007a1⟩,
⟨3782,0x2e008003881ac092030,5,0x5df092a12503cb0797⟩,
⟨3783,0xdd5e9b81f20d806082f81780b705802a0140071035812408203a,16,0xfea358453c8bb019f620a441109ca0aee15d84160ec61d7629b863c0ddb⟩,
⟨3773,0xdd5edfb647ac8d3767401f20f207003601820b705802a014009d048821c0d604101d00dc03c019,32,0x9a220a42990a790fd41c5c760035a1ac233b46678cfb19f227285558dff1d8e174c422884b1d7a29b86e20c991bb626ec431885106c026a43be07a1⟩,
⟨3783,0x34dc0a801d00b8058028,7,0xffc23d0a2d148836441fd8dbf⟩,
⟨3773,0x6eaf647ac8d3767401e40e006c030416e0b0054028013a09104381c80d604101d00dc03c019,33,0xcfd13943a4c4228aad0ba6380421784d50ff03af45370dd21b8832644dd836013521df03d087260f26039c5ec80571800376c03680311d8e12302328017⟩,
⟨3623,0x6c8f3a00ea070036014009d048821c0e406002080e803c019,55,0x15d01d18bb00fc203743fa07f80510357c70080f31cec248c2c184a91d7a1e4c073806d00623b1c3930e501b8637003d0877c091811947138eb70ac20b142660a6e10a0015c00b8dd21b88393c3e38bd9180032486ed8e831376218c53687270b1201fc4288360⟩,
⟨3767,0x1b52d91e9b03500f905c02dc1600a9044021c0cc064,6,0x3a30a21082c221c4368436⟩,
⟨3773,0x6f5f4d80c105b81d008203701900a4032005,9,0xf10a5612681cf024600da00c41628057⟩,
⟨3623,0x1b2307503801b00a0048821c0c004101d0078038019,41,0x24707a01fec3c984101d6e221c75a086d108810642100ebd1b7c37006c58dc30e9439b025d87c90f901e603bf87631c4e0cd86d98e63171e376c74187c7099829b853687270b1201fc02b8017⟩,
⟨3683,0x6bd358e0db,3,0x2ca859d0b30⟩,
⟨3784,0xd916b1c1c0060,7,0x1a0835e069e0dcc398c6e30d9a⟩,
⟨3785,0x1a6c0d403e41e40ea07003601820bc05b82c01520a0048822010e01e,22,0x75c835a06ac07b004f0cd3196c2dc45108416110e21b421b0a6e10b6006400b89bb10c621441b00db9⟩,
⟨3786,0x1babd3603e41e40ea07003601600a6050027412208804381c80e206002080e803c019,76,0xa14264c65988b903d011d00c5880b0f6a057429b853408cc1ae027408290d1617183f98aaf0d361f841d1846713943af406e846a0272312067e8d6307d80fb814403dc07ec1d0439f8eba00ca03cc2198430085c3aec2b082c514dc214001c07a1137621441b007fe19321e4c0738bd90998015c6000ddb00da00c42100ec91d7036e44d48a6d0e4e162400b807f⟩,
⟨3787,0x1a6c02080e8062029,3,0x10e42118421⟩,
⟨3770,0x6eaf4d80f907903a81c00d8058028013a091044021c0e406002080e803c019,40,0x1b3e1d24555875c13943af47650cfd07d80fdc75d00f3004c039c6000bd91bb608ac2b082c5099829b802b87a113760d80393003100da005c76584201d923ae06dc89a914da1c9c2c4807f⟩,
⟨3786,0x1ba907f02000e2067030010406e0300148078032005,22,0x1a886eb0b6c16f429c849307a83af03be84dd09a231d062a0bf410502ffc5fe0bfa180010cc1ef8026⟩,
⟨3788,0x6ea769db2108083e4182071030010406002900f0070032005,29,0x32200f816903768523077414943b007650a543234627882110502fec60000f708601d247650aae155e20b016284cc0e4e1624018806d⟩,
⟨3769,0xce807041f20f207503801b00c105b82c014009d048822010e01e,24,0x10e2027845a88cd1d72264c0f401ec06b423a01ab0cb6199e33f467c885010b6006400b89bb10c621441b009a9⟩,
⟨3768,0xf907903a81c00d8058028012208804381c80c004101d0078038019,32,0x1b3c3b3055589ca1d72368c6cc8eba1d9610807648dd014dc005c3d089bb06c026a43e3022b1d700cd86d98db91b80370c7640e2714da1c9c2c4807f⟩,
⟨3769,0xd9103cc1c0060,5,0x6e60de42eb85a90d9a⟩,
⟨3770,0x1bd7dbf6c874d80f907503601820be05e02dc1600a805001240820370180064010005,24,0x19fc35904e507f415561f846cf8ebd0e920fb0216042e0f2603cc01300e718002f641628a6e00ae1e840368420⟩,
⟨3785,0x37adba9da76c841f20d806082f81780b0053028012c071030010406002900f0070032005,18,0x76505770ee020a053b8a791d8035846768cfb19f2272876604cc14dc29b43938589⟩,
⟨3768,0x3e41d40e006c02c014009104381c80c004101d0078038019,50,0x3fa0b7716fa2dcc53b8ec01ac233b467d8cf913942aac6cf0ec91b4636646ed8eba1d96175421008451088212c0978eb81ba0133053700170f4226ec431836014da1c9c2c489a9066c36cc6dc8dc01b863b2003f87c604561c9875c8e27⟩,
⟨3770,0x6f5f4d81f808003e41b00c105b82a008203701800a4032005,14,0x3f08ebd0fe80fb03c980f301ce30005ec82c514dc015c018806d⟩,
⟨3785,0x6f5b753b4ed90899c1f20f703881800820300148078032005,8,0x1d9415dc3b8082814ee29e42660a6d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 6 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 6 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨3768,0x1f20ea070036014009104381c80c004101d0078038019,53,0xb7116fa21cc3fa8ec01d9236786d18d991bb63ae86778cd319a223a04c98d901abe39f020c8e7612462470490891f0b0612a475c0dd0099829b842800171b7c1e8419b0db31376218c53687270b1201fc42883601b7237006e18ec81d72389c3e3022b⟩,
⟨3785,0x3e01e40f007503a41cc0e405802981400960488238110087,10,0x568078903d8350404f0cb616da2dc400c8017⟩,
⟨3775,0x2020f807503a41ce0be05e02e016e0b0056029814009f04e8238110087,7,0x3afc04f0b8015b8006400b8863⟩,
⟨3775,0x4041f00f207503a41c80be05e02e016e0b0056029814009f04e8244110087,8,0x3d82c9865b0ec916e23afc4318851⟩,
⟨3775,0x34d80f807903a81c00c105b82c01520a004e824410e01e,26,0x56f096216da02686768cf913943afc4f389ef082010584438eb410da211021b0a6e0032005c4dd886310a20d806dc89a9⟩,
⟨3781,0x1b2109403e01e40ea03901c40d403801800a4032005,9,0xda30e921fe02180ec5004c03dc018806d⟩,
⟨3785,0x6f5b75217808083040f207103381800820300148078032005,11,0x1f7441085731560137076504cc0e4e16244160435⟩,
⟨3785,0xd9084041f00f207503040e407103501800820300148078032005,29,0x39e0482037425a82941c101d9039f8ec90f8632085eb8ddb17fa2ff85fd8bfa18003b1416284cc14da1c9c2c480570f281f18018806d⟩,
⟨3788,0x6f5f643a6c07c03c81d40c105b81c808203701800a4032005,16,0x1b461fe03a486d60eb83af41f600f3004c03dc0328c00058a1e84018806d⟩,
⟨3789,0x10007903b01d00ce03801800a4032005,5,0xc8209e82ff421a0026⟩,
⟨3785,0xdeb6c842020f807903a818207203501800820300148078032005,28,0x190413d05fe84311c201d2476687dd09bc20844140aac155a3678764882c1ba00b1426607270b121f1801887c30f28368c6cc8ddb⟩,
⟨3790,0x369db2111688a443a0f2075037c1b40d805f02e816e0b005002741360960488238110087,24,0xd242ccc5588b7312742b2c56e8ada162202682398871116a234c46b88cd03d007b0428085b0032005c6828cb6⟩,
⟨3775,0x1a9a07c03c81d40e006c02c014009d048821c0e406002080e803c019,54,0x36382940746037c7588c8217ae2ff45ff00f7059810bc2ea88451d9c264c1ad08e806ac333c67e0cfd19f227287648da31b321f0c6ed8ecc1d9601b401884201d7e0b142660a6e00ae005c3ca07a1045626ec4318a6d0e4e162442883601b7237004d4807f⟩,
⟨3785,0x6f5b7520fb05d81e40e2067030010406e0300148078032005,8,0x10421f745450ecd09b83b281628575⟩,
⟨3768,0xea070036014009104381c80c004101d0078038019,59,0x25883f508731c101dc03a48ec9190433bc2850bfd19a2334076288e81b3c368c4c98a651b321f0c6c80ddb1cf83b3020c89231242247c2548ebf1d701f186e802c5099829b800b8dbe0f281e8411589bb10c629b4393858910a20d804d483361b6636e46e00dc31d9001fc75c8e27⟩,
⟨3623,0x7503801b00a0048821c0c004101d0078038019,11,0x19fc59d0b300dcc1f4037606c20d443ae06cd0e27⟩,
⟨3768,0xd910380126060,9,0x67f0d781a783730d9a128425104a18947⟩,
⟨3775,0x36fda6c07c03c01d40e006082a010c0720300104060019,26,0x8a84f2047e0f1070807640e9437dc6428c00086a15d46ed8e881d023a0c75c0d8b084020e03d082c5099829b43938589⟩,
⟨3785,0x36fdb2307803a81820b703c81c80d404101b80c0052019,17,0x11509e408fc1e20e100ec81d286fb84350aea3a046c582c5180032146ed8e83⟩,
⟨3785,0x1b7ed9183c01d40c105b81e40e404101b80c0052019,11,0x15d424a8e011bfe1e5c3cb077c1d9231e06ed8e83⟩,
⟨3775,0xf807903a81c00c1058824410c0720300104074019,32,0x1b2c2ca83780943128825086b88837118436c46c88db3083210787648d9b0ff01f1c6e90ec81b86370075f87260ac2133053687270b1212a448e0923⟩,
⟨3785,0xf3075038010c060,7,0x370c7280dc00f8e20e075c8945⟩,
⟨3786,0x69b0250093038819c07403801b80c0052019,10,0xa38439000a0f0805503b501fa10cc1ef8026⟩,
⟨3790,0x1a6c07803a81c00a804301c80c004101d00dc060019,23,0x5180028439006202a81db00f7078810c03a50eca1800376c7408e831d70362c21008380f420b143930ec9⟩,
⟨3791,0x1b50d91ea734da10007c83a81b00bc05c02dc15c0ac04301c40ce03801b80c0052019,24,0x129e24f05328836117435903fa0af0000e174c1e800aa02362df41da80fd0eac10cc1ef80260eb230006ed8e83⟩,
⟨3791,0x6dfb647a9cd3684001f20f0075036017c0bc05c02dc15c0ac04301c80d403801b80c0052019,28,0x12c424f45328836117433c86b20b4115e4001c2e983f7006202a808d83b501ee29dc1e204300ee21d287678e811b1630006ed8e83⟩,
⟨3792,0x1b24d638380126060,7,0x365859506f0128625104a10d9b⟩,
⟨3793,0xd37024810c06b,6,0x6d88d711b6620dc3cf879a⟩,
⟨3775,0x7503801b00c1058824410c0720300104074019,36,0x106e35c44610db11b2236cc20c841e1d9e3b447680dc41c9e1f1c7640dc31b803b3875f89231238248448f85810b04160c2548561058a13305370a6d0e4e16243930ec9⟩,
⟨3791,0x1bd706081e40ce04101b80c0052019,16,0x22e136c13283c8079e14fc1da80fd09b837dc21a03df058a30006068c85⟩,
⟨3794,0x6c8f643a6c07c03c81d40c105b824c0e404101d00dc052019,17,0x146000a10e40550e2c1c201d287678ecc1d10362c3d087261800376c7418ecb⟩,
⟨3790,0xd3603a81c00d806082f81780b005002180e406002080e8052019,25,0xd61168233ec27309ca1d843a685558ed21d9c3b2c21b022b099829b853687270b12362c3d087261d9224f475c0838⟩,
⟨3794,0x1b50d91ea682f00bc05c02c81600a904a02440f2071033810406e019,15,0x3388443094b143022603f085d513d215cc735875609b81de03ac8575⟩,
⟨3794,0x6d43647a9a0bc02f81780b805b82c81600a904b0250122079038810406e019,17,0xce4110e33c050c889812c417543f502cd13f638203ad87640ee21d287690575⟩,
⟨3795,0xcd104001d00c105f02e01600a9052028013e09a04b025012201c,11,0x223044308e819c6333c67d8cf9065c27284d48336⟩,
⟨3796,0xdd5ed436479a207883801b40d606a03041600a9050027c13409604a02440f20670300104038019,33,0x6ed1b2c14e433f877705a40b3c27a04f009a21f74411082915582ab44160ed3143827a43ab04dc0eb20b142660a6e137629b439385891ba6321464c8ddb⟩,
⟨3797,0xcd104001d00c105f02e01600a9053028013e09a04b025012201c,11,0x223044388e819c6333c67d8cf9065c27284d48336⟩,
⟨3794,0x36a1b23d4d66881d40e006d03581a80c105902c01520a004f826812c09404881e40e406a0300104038019,40,0xdd2365829285230cfe1d6816902cf09e813cc29504de104420a45560aad10583b5451009fb0ec81dc43a50ed41d023b4816284cc14dc26ec53687270b12374c4d48336190a32486ed8e83⟩,
⟨3796,0x7c83a01ca0d805e02e016e0b205802a4128037,9,0x4e608341fcc6710d641296253c4f48b7d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 6 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 6 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3790,0x1a6c07503801b00a004881c80c004101d0078038019,50,0x37d88ce06660cac68c0cc419dc2ab84b10ed514ee27ec5ba0ed414461fe076904201d9c370c76809a91ba4374c4dd83361d70250449e893c1286251049f89421b160d806d988380f4236e42660a6e14da1c9c2c487261d923afc713807f⟩,
⟨3791,0x1bd706082dc0f206702080dc052019,19,0x39c08b83cf04c409a836384f40938127876784dc08680f7c1628bd9180030346428436⟩,
⟨3794,0x1bd713381e40ca03801800a4032015,10,0x27883f6022a0ed47080c00190a1d9021883c4⟩,
⟨3794,0x1bd7da86c8c4ce0c103c8104052019,18,0x7a811507ec13c827a049e1da408fc1e204310ec81d2876782c5099829b46000c85⟩,
⟨3798,0x6a734dda6d09b04a01f20e506c02e0124086034019c08203a01b80c0052019,27,0x120013284380fd408b46d987f3000636c46af814c1ae220c45780009000e174c055011b07840f2007e8df4058a0f7c5be8026⟩,
⟨3799,0x6c8f539a6d07c83d01d40d806082e01600a0049024410c07203501a40ce029,14,0xf788bc117620d865b8d640fe824a455585d31d0210b42198793⟩,
⟨3798,0xda86c8f539a6ed3683e41d40d806082dc1600a0049024410c07203381040740370148078038019,26,0x67f0d6413941fd04d48e9a155626ec19b0e8106c036cc75d8e751dac3b5c5be87560eb229b87688c00181a376c7418436⟩,
⟨950,0x6f5f539a6ed3683e41ce0d805c02dc124086034010407403701800a4048019,27,0x91822d87e108701fcc1160db31abe000c6d88831029835c457900070012174c018811b07d802b007b83b5076c0b146000a77⟩,
⟨3799,0x3647a9cd3683e41ec0ea06c03041600a0049024410c07203501a40ca029,14,0xf788bc117620d865b8d64168224a455585d31d0210b02180793⟩,
⟨950,0x1b23d4e69bb4da26707903a81b00c1058028012409104301c808203a0148078038019,33,0xcfe1ac827285a089a91d342aac4dd83361d020d806d98ebb1cea0ed876b8a7707881dc43a50ed60ff03b4821b04cc14dc29b46e90ddb1d06362c7688726⟩,
⟨3798,0x34dc0a80490218074028,14,0x22903ff08f236f06c888c01184230441b8d711b6236cc20f841e⟩,
⟨3799,0xe506482e01600a90500248122086,11,0x7a045e08bb196c20c46728ce1110c286044c09e9⟩,
⟨3800,0x6eaf6a1b23d4e69b41c00c105c02c01520a0049024410c079033810406e019,27,0x20c467c80071c5e2a3405c882910443ac413105790af00e8c41604f11cd617b416605d31dae1d5826e0759058a2f646428ddb⟩,
⟨3801,0xe706482c01520a60500248122086,10,0xf408bc117632d84188ce519c2221c50c8898⟩,
⟨3802,0x1b2313383a81ce0c105802a412408603c81d00e406a0340124082019,23,0x20c46708007110e02ac0978a2001dc3ac47408294074615b027882cd058a2f646428ddb1d0627ec53682cc⟩,
⟨3800,0x6d43647a9cd36899c1d40e006082c01520a0049024410c07903901a8082019,13,0x5eb1db4174c76c89fb0ec81dc43a50ed8099829b85368e83⟩,
⟨3802,0x4380f907403941b00b805b82c0152037,7,0x13983f9841a1abe33845be89e9⟩,
⟨3803,0x69b81f20e807283601820b705802a414009204300e806e01e,20,0x1ac433903f9841a09c6137c6fe89bb06c03a3c6c888c0118423044188ccf1db427a45be8a6e⟩,
⟨3804,0x21c07c83d81d00d805c02c01520a6,5,0x9f50fe610686af8ce1⟩,
⟨3805,0x3d41d00bc05c02c01520a6050027413408c,6,0x6668ce5065610684b089f5⟩,
⟨950,0x7503801b00a004881c80c004101d0078038019,51,0x256820d032f19cc33386b207f21dba26a419b0db31d1e364445d88c0118423044188e2e1db829dc4fd8b741db6288c3fc0ed81dac0ed86c58ed11b883b4072787c71ba43b206e18dc01d9c3afc3930561099829b853687270b1201fc7648e27⟩,
⟨950,0x3a81c00d805002440c004101d0078038019,17,0xd960cfe250c4a20942107037006e18e6c0fa213d83cc06ec0d841a881db0e27⟩,
⟨3623,0x3643a6c13383e01e40ea06081c808203a0148074032005,30,0x1bf06da182c09045fe0bfb00c60a20145828f01ba03947550da31b321f0c6ed8ecc058a1330536825305720cf83ca07a1086c3b2c018806d⟩,
⟨225,0x6c844ce0f907903c01d4072035019c0820300148074032005,30,0x70869b16fa09043aa828b1b3c368c06e80e51b322f5c6ed8bfd17fc2fec60000260eb20b546e802c5099829b412982b9067c00c403687fe⟩,
⟨3788,0x13381c80d406603200e00600290100064028005,10,0x144006301ba2fe85eb073f0e8413305368031⟩,
⟨3790,0x4001f20e8073836017c0b805b82c812c087,6,0x6af8ced1682258853b8873⟩,
⟨3806,0x6c874d810007c83c81d40e607203601820b7039019808203701800a4032005,9,0xddb1d7436646af8da316da1dc03d08436⟩,
⟨3806,0x3643a6c13383c81d40d806082f8162096048821c0e404101d00a403a019,40,0x516090406e87e117ae1fd45ff0bfb1abe03dc676879312c43b3853b88731dbc1d9876600e114ca364073e09231242247c2c182c5099829b8536825305720cf83d08ecb006201b47138017⟩,
⟨225,0xd90899c1f20f207503801b00c1058028013e08703901a80ce04101800a403a019,44,0x1c7a20a067f057a1abe359034307f40d362ddc5be824106fc1d54145828f1b4603740728d99182c2f5c6ed8aab17f82ff85fd8c0001c200983ac82c5099829b812982b9067c1f184318a6d006201b400b87fe⟩,
⟨3807,0xda76c844ce0f907403601820be05802800e406a03281040740300148074032005,35,0x272867f0a8d1ac820b041087f206fc1d943f08c1604822ff05fd8c0000c60a20145828f01ba2dcc75502c50b1213305370a6d04a60ae419f07c6086c00c40368766⟩,
⟨3808,0x1bd713380e00600290100064028005,8,0x510018c06e8c0017b213305368031⟩,
⟨225,0x3643a6c13383c81d40e006c030414009f048821c0e404101d00a403a019,48,0x19fc35904e507f5151a20b0410837e0eca1f8460b024117f82fec07b828b051e1e4c53b80dd1dbe2dcc7550da31b32376c77007661d98038476f0e2700da00c47658436058a1330537025305720cf83e300170f4226ec4318a6d⟩,
⟨3623,0xce809283520be05b82c014009c048822010e01e,18,0x5168169116422000f408e806ac32d86498cc3199e33946710ce110a0218c4288360⟩,
⟨3806,0x10e02c01580a004e024411c088,5,0x169110007a06530cb2⟩,
⟨225,0x1b2207503801b00a0048821c0e406002080e803c019,34,0x5c1096216da33b476f09e713de221c20b04101c4e21b4422041908400384428886313760d806dc8dbe1b80370c75c8ec8045629b853687270b1201fc1a583b6⟩,
⟨3807,0xdbf6c8c1d407803501a40c806002c81580a803a01700b005200a,6,0x2e3042d18981d2809d8d8b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 6 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 6 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3807,0x36460ea0700360140087039018008203a014807803a019,64,0x1c7a33f86af8d640fe820a455585391bfe1e643cb877c1dbe1c983fc0e500eb81a6c36b07e11b8609186e0036005160a5014882950f263b2c21184211d7639d424e049e0952037407280e71dc001b401884360ac20b142660a6e14da1c9c2c4807f04a60ae419f0038002e37483e38bd9180032646ed8e83⟩,
⟨3765,0x1b23d4e69b01d40e006c030416e0a004e024410e07202080a003c019,16,0x1d6c221c2080eb51c4e26ec436884406c0106421007a11b7236f82c48a6e⟩,
⟨3809,0x6f5f4dc26705401e40e407103001040740300140074032005,28,0x189c180c112046608c205480ae8153006600b016902cf1d8e037411c8480051e0df82ba82c50998094c15c833e00a62f645f30c1a⟩,
⟨3810,0x3757b50d926c8f58f9d012504001f20e8070036017c0bc05d82e01400910438180078038010007803a019,32,0x69036584110e98103800b0383814f0476268418808e806ac359866a0d601ac81fd05be8b741d9c094c00b8bd917cc376c532886314da1c9c4288360⟩,
⟨3811,0x1babd4e69b44ce10007c83a41ca0d806082ec0e20410180074032005,27,0x35986b0081f0fea2a2853c8822105215d82bb837e051e037401905d315e02dd85be82c514dc29b412982b9067c2f6460d0ddb⟩,
⟨3810,0x1d40e006c02c414009104381c80d406002080e803c019,56,0x17601fd44110d5f1c6233b42e9896215e429dc4398b740eac3b8c77107f81dc23a046c582c514dc0ae419f00171ba4376c74187261ca0370c6e00eb51b88393c1a587c70952160c2c10581124629946c8841910c60d8020f091c1dbe03841db056114da1c9c2c4807f⟩,
⟨3810,0xea07003601620a0048821c0e406002080e803c019,10,0x763848c08ca3b8848e056100fe3b7c07083b6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 6 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 6 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<60 then (if page<30 then (if page<15 then (if page<7 then (if page<3 then (if page<1 then 0x6a385401a0033006400c4018002f005c00b4016002b0054385074d8e2b005200900140e991d543a4074680251d40008c74b00220042008000f801e003a007000d801a0032006000b8016002a361400a0013002400446c00010001e0038006000d001600280048008000e00180020005000600080008000 else (if page<2 then 0xc43a9c7588e6900c2018002f8e621d4c3b8402f005d00b8016c02d005900b0015c02b00551dc03b3002a005300a401440280e411c8637d86f08e301c18013c027004d0098012c73c804a1ccc3aac75280490090011c023003b008a011002180420082010001f803e007a00f001d0e39007200e001b8036 else 0x12a0250049809201220240047808e011a02300448088010e0218045808a010a3a7475180840106020804080801c6201f803e807c00f601e803c807800ee01d871a00751c8c01d0039807200e201c0037806e00da01b0035806a00d201a00338066004e3a7075e80261d8a3b3473c0eba00ca39800320063)) else (if page<5 then (if page<4 then 0x1aa035006980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c20182030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096 else 0x21c0434086010b021404240840107020c0414738810402060408080810001fe38406fc00fe07a403f407e00fb01f403e407c00f701ec03d407a00f301e403c40780ea901de03b807680ec01d603a807480e801ce3a6007300e501c83a1407180e201c0037c06f00dd01b8377006d80da01b2036006b80d6) else (if page<6 then 0x2a205546fd015302a436980a8014f029c05340a6014b029405240a40147028c05140a201430284050009f013c027604e809c8138026e04d8097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a045008981121bba0444088010f else 0x32a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c18182030206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e02da04c00b6016b02d4059c0b3016502c83a840b1816202c205800af815e02ba05700ad815a02b205600ab8156))) else (if page<11 then (if page<9 then (if page<8 then 0x3b0075c0eb01d503a8074c0e90e5603a207400e781ce03e0072c0e501c90390071c0e301c50388070c0e101c1038006fc0df01bd037806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad1afc06b00d581aa035206a00d38131034206800cf819e033a06700cd819a033206600cb8196 else 0x438086c10d0218042e085810a82140426084874882110420083c107020d0418082c752020a041236ac10402071c8a08181028204040608086f2820103fe07f80fe81fc03f6379872a81fa03f208007290df503f007dc0fb01f503e820480f981f2039a07c40f701df03bc07880f081dd03b8076c0e601d9) else (if page<10 then 0x4c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e1d18055011e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045208a01138226044a08901118d7f else 0x5460a8815082a0053e0a7814e829b05340a6414c0296052e390814a829405260a481488290051e39f8147028d05180a2c145028905100a1c143028505080a0c1410281050009fc74a027e04fa09f013d827a04e809cc139027104e009bc137026d04d809ac1350269150609a0133826604ca09901318262)) else (if page<13 then (if page<12 then 0x1d5c399072f82d405a60b4816882d0059e0b381668e6b1d160b3016582ca05920b201638ed81d7e0b181628e6d05883af876902c31d9e3b2816102bb05820b0015f8e591ca60af815e82bc1c9a01fc0708ee21d6a3a7815d02b905703b7c1db02b7056c0ad415a02b305640ac415802af055a0ab015402a4 else 0x61e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c813505f00bdc17b02f505e80bcc17902f105e00bbc177013405da0bb017582ea026604c810c82e905d00b9817282e705c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d5) else (if page<14 then 0x6a40d4476d834f069c0d341a6034b1cb40d2871c034906900d1c1a3034506880d0c1a1034106800cfc19f033d1be40cf019d833a06720ce019b8336066a0cd076a8ed3065e0cb81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310 else 0x71a0e301c5838a07120e201c38386070a0e101c183821d5a0e04700038006fe0df81be8e5b1cd40df06f5837b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ad835806ae0d5875a03551c4e39cc73d8353)))) else (if page<22 then (if page<18 then (if page<16 then 0x7a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c105380f001df03bd07780efc1dd83ba07720ee072c03b71c7e37d01da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca838e else (if page<17 then 0x1dac10142020403080410047540e0a1b5238341ff83fe1c240ff46c18e0707f837886f68e0907f60fe876383f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f501eb83d307ac0f541e88de9 else 0x87410e421c0e03086e392821b0ec4086a10d02198e010864380821884301c8e10bc217042d085810ac21504291c9010a021384261d9639d42128e041c0a37dc6f38e5d1c58109021184220842108020f841e083a107020d8419083010582088410081e10382068df91be01030205840a081210202038daa)) else (if page<20 then (if page<19 then 0x8fa11f023d847a08f23a08200046f08dc11b4236046b08d411a423c047708ec11a0233846608ca3a88232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a438842288e1608a0113c227044d088e111822284440886110870c0e1a1ce8110421f843e087a10f021d8e0f else 0x43e087810e84b1096012bc25704ad095812a83fb84a90950129c25304a50948128c25104a10940127c24f0eb2093a127024d84400934126424c0eb31d76125c24b0e281cf4125424a0493092412442480ec61c2e123c758048e091a1230245848a091212202438486090a121024184820902120023f847e) else (if page<21 then 0x9ca139027184e209c2138026f8ed409bc137426e04db09b4136426c0e3b09ae135826a8ec309a8134c26904d11d78134026784ce099a13306c78d8e1b1a363026504c90990131c26304c5080c131071b84c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096408881108220 else 0xa42148028f851e0a3a1470725851b0a34146428c05170a2c39c028a85140a26144828885101b2436446c805080a0e141828285040a0614082b2050f0ac4140428004ff09fc13f427e04fb09f413e427c04f709e8384427984f209e213c074384ef09dc38b473784ed09d813ac27504e909d0139c76d04e6))) else (if page<26 then (if page<24 then (if page<23 then 0xad0159c2b305650ac015402af854f0abc15742ad855c0ab415642ac05570a9c15582aa85530aa415502a8854d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f05630a7a14e429c05370a6c14d429a05330a6439c829885300a5e14b8296852c0a5614a829485280a4a14902918522 else 0xb48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c5858e0b1a16302c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec0ed0e840af415e42bc05770aec15d42ba0ec10ae638202b905710ae015bc2b7056d0ad815ac2b50569) else (if page<25 then 0xbd238702f405e70bcc17942f205e30bc417842f005df03c017782ee85dc0bb617682ec85d80bae17582ea85d40ba60a942e503500b9217202e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a5 else 0xc4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e40a085f80bee17d82fa85f4027e04f42f985f20be217c02f785ee0bda17b02f585ea)) else (if page<28 then (if page<27 then 0xcd419a433406670ccc199433206630cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c680a9c15306330c6418c4318062f0c5c18b4316062b0c5418a43140627 else 0xd6e1ad835a86b40d6619f035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d3208a834c06960d2a1a50154868c0d161a2834486880d0e1a1834286840d041a04340067f0cfc19f433d867a0cf219e06d386770cec19d433a06730ce419c4338066f0cdc19b4336066b) else (if page<29 then 0xe021c0037f86fe0dfa1bf037a86f40d061bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c2658d981b2e1b746d60ddf1bbc36583730e8e0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706c70d8c1b1436206c30d841b0436006bf1c401af835e86bc0d761ae835c86b8 else 0xe721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca0393822b1b3636687278ec80ac21a5c75c8e500e4a1c90391871a0e441c84390071f0e3c3ae0768071d0e381c6c2e38ec90e32398473607180e2e1c5838a87140e261c4838887100e121c2038387060e0a1c103818702))))) else (if page<45 then (if page<37 then (if page<33 then (if page<31 then 0xefc1df43be0e240ef21de03bb8de31c641dd03bb07730ee41dc43b8076f1c7c37903b40dff1c8839386fe07660eca1d903b187620ec21d803af875e0eba1d703ad875a1c741d6471e07580eae1d583aa87540e961d283a487480e8e1d183a28eb71bf61d103a187420e821d0039f873e0e7a1cf039d873a else (if page<32 then 0xf7e1ef83de8d931b2836703da87b40f661ec83d607ab0f541ea43d407a70f421e803cf879e0f3a1e703cd879a1da21e643cc0da40f2e1e583ca04f61b16368c6d107951b2a367c6cf07bc1d023a183c987920f221e403c7878e0f1a1e303c5878a0f061dec3bd0de80f0237803c0077f1bdc37a86f98dec else 0x101420244040807100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43f806ac0fde1fb43f507e90fd00aa83f387e10eea1f7c3ef07dd0fb81f6c3ed07d30fa41f443e807cf0f9c1b7872b87cd0f981f2c72607ca0f921f203b387c60f8a1f103930d991b3a36803e10e880ff01f0c3e087c0)) else (if page<35 then (if page<34 then 0x1d2639f47340e6e1d5e3a244200d8a1b4220fc41f083d107820ec41d08391c5c09e013b827604ea20e076b8ed91b0806940d201a3034420dc41b0835106820cc4190831106020bc417082d105820ac41508291050208c4110821103a206c40c0816102e205440986df05562044408080f101c2034406080b else 0x10cc2194432086310c421844300d821d9c217c719885e1c7a37bc42e87ec10b8216c70f8e651d581e0875b085a03ce17301aa0d871d14216442c085710ac215442a085310a421440f30850109e2138426884c109621284248848108e21184228844108621082e58e971d3e399c74907eb108207940f201e3) else (if page<36 then 0xba2174044585cf0b9c17344450889082e22204438415110c10502098412110a1fb8442088311040ab844081ed1ca83a000f608801dbc21fc0f581ea03d207a043f087d10f821ec43d087910f021dc43b08751c92389443a087310e421c4438086f10dc21b44360e2610d621a843488681c3238747148867 else 0x3de231446208c3118423044600359065422fc6fe88be117a22f045d8d7c1c6a22e845c88b8116e22d845a88b4116438387200e76115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c))) else (if page<41 then (if page<39 then (if page<38 then 0x34c23b023a847408e611c8238847011d60d6847508e911d0387847388e611ca239047188e211c2238046f88de11ba237046d88da11b223600b488d711ac235446a08d311a4234446808cf119c233446608cb116205a03f008ca11922320463844c089611282248448118c0cc876e833106600cb4196032b else 0x123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c1216394433086600cbe197832e890a12122420483890607260e481c88390071e37c46d289051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed) else (if page<40 then 0x126024c849888b012a425444a806930d241a44348068f0d1c35f44a7894e129a25304a5894a066625244a409470d1a25184a28944128625084a08940127e24f870d893d1c1624f06b8893b127424e449c0937126c3a546c30e13125e24b8496892c125624a84948928124e24984928924124624884908920 else 0x12f825ec4bd06cc0d961b2836486c809ea0e504bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c609e435906b10d601abc35706ad1d8025887110ec206b836a06ff096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4998934)) else (if page<43 then (if page<42 then 0x134c1be837c86f80dee1bd82938526134a20504d209a3134438a84d089a0133e26784ce899c133626684cc8998132e26584ca89941326264845989910dca1b9037186e20dc21b804c8050e0a1a1430285850a0a12263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d else 0x13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e58e2f139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c1c38386870c0e161c2829e09b50a7614e84da09b3136426c44d809af135c26b44d609ab135426a44d409a7) else (if page<44 then 0xf101e1c3c307850f0828205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f60edc1db43b6076b0ed41da471b0edc13ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef87520ea21d403a7874e0e9a1d3020d09de else 0x147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a051387a5144c1e9051287a20f4639f07478a24144628885108a20143e287850e8a1c1cfe286c50d0a1914301d4c50b8a16142a28505098a12142239dc72f0a10141e28385068e5c1418282c5050a09)))) else (if page<52 then (if page<48 then (if page<46 then 0x14de29b853687e50fc81f8c3f10a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8e230f7429505298a520f721ee03db8a5114a0293c5270a4d1498292c5250a4914901ed85238a46148a29105218a421482290051f87b00f5e1eb83d68a3e else (if page<47 then 0x15442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a544130a9415262a48412882415222a405478a8e151a2a3040f081c103420645458a8a15122a205438a86150a2a10541093515022a0053f8a7e14fa29f03fb07f514f61fd03f987f214f429e43f88a7814ee29d853a8a7414e629c85388a70 else 0xd9a198856f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab10ba42ac05578aae155a2ab0555881f15542aa45540aa7154c2a945520aa3)) else (if page<50 then (if page<49 then 0x16302c5c58b0b1516282c4c5890b1116202c3c3d8870f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff0f4c208037d8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8789 else 0x16a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc3f30b36166a2cd05998b3216622cc05978b2e165a2cb03ec87d80fae1f583ea87d416562ca85948b28164e2c985928b2416462c885908b20163e2c7858e87bb16382c6c58d0b19) else (if page<51 then 0x17183a685c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea38185ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc209c5ae8b5c16b62d685ac8b5816ae2d585aa8e6316a82d4c5a90b51 else 0x17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f1d061f1c5c70b8d))) else (if page<56 then (if page<54 then (if page<53 then 0x181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa84ab17e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc else 0x189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c) else (if page<55 then 0x191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c else 0x199633106648cc8198e33186628ca7198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8192632986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c9417e832486488c90191e32386468c8c)) else (if page<58 then (if page<57 then 0x1a1634286848d081a0e34186828d041a0634086808cca19fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc else 0x1a9635286a48d301a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d181a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d121a2e345868a8d141a2634006888d101a1e34386868d0c) else (if page<59 then 0x1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46c48d881af635e86bc8d781aee35d86ba8d741ae635c86b60d701ade35b86b68d661ad635a86b48d681ace35206b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c else 0x376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b982e986e58dca1b9237206e38dc61b8a37106e18d811b8437046e00dbf1b7c36f46de0dbb)))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 35, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<3811) : wantedMask i=outRhs i := by
  by_cases hh30 : i<1920
  · by_cases hh15 : i<960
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
      · by_cases hh11 : i<704
        · by_cases hh9 : i<576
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
            · have h := outPg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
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
            · have h := outPg896 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
    · by_cases hh22 : i<1408
      · by_cases hh18 : i<1152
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
        · by_cases hh20 : i<1280
          · by_cases hh19 : i<1216
            · have h := outPg1152 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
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
      · by_cases hh26 : i<1664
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
        · by_cases hh28 : i<1792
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
            · have h := outPg1856 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
  · by_cases hh45 : i<2880
    · by_cases hh37 : i<2368
      · by_cases hh33 : i<2112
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
            · have h := outPg2304 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
      · by_cases hh41 : i<2624
        · by_cases hh39 : i<2496
          · by_cases hh38 : i<2432
            · have h := outPg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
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
        · by_cases hh43 : i<2752
          · by_cases hh42 : i<2688
            · have h := outPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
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
    · by_cases hh52 : i<3328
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
      · by_cases hh56 : i<3584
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
        · by_cases hh58 : i<3712
          · by_cases hh57 : i<3648
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<3548, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank3592) j)) : ∀ i<3811, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
