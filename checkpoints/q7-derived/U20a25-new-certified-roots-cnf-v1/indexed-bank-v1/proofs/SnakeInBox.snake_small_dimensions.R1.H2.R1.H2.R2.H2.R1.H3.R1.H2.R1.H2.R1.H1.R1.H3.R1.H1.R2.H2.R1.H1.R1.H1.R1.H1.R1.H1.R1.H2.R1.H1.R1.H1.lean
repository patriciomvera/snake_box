import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<60 then (if page<30 then (if page<15 then (if page<7 then (if page<3 then (if page<1 then (0x3c01022f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807021b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f20210c0201af143c031e0502318a0180402018180602713402082608020208070c0b031409081804031507022d33fb01b33d08071007032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e030301a501f003090b0d0f1a1b0a0335db7c03240428190c080201e32d358803020218020104070a0c021b02a201994020010f040b090301872d02a52d32a8045c3503090a0201af260a0c1a05043793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508040308010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a5010503a038040321050131cc201805057a0414080103c5010503b9010503b038040311050101c020100f040201c0201c0309050101c020100807050601338c04852010080604070132c2010204c501020185010215010232ec01030189010378010408010331e801800604040201c02018070302040700,467) else (if page<2 then (0x5729040f05030d070202d0318a01cf08210503019f30111804032d01b5019d2f8702a248019f07110904391f4d0a2913050908030a430a290a0702050306070b0204b532ae380505120106080201872d01b5019d329130103f180b050b0201892d34e15629070a070c090302e9308703bf2f0701111f070a080b0c0336a01f3c071905170304140a01318a01801f2216220911080101b11ac6020201b31ac502024001023001020801020410020104b531eb1f241c1c0401170c0a0233845020470917091f080332f004af020703f50804022c08070907090336bf3c0417210304050f09010e01012f30871b028301804e121001460a0201e00b0c080339060233d43003040c1430070202ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050260019007080c0431010f0f0a02318a7b085d01180603318a0180600117010e070232d05c643e0d050201c01b24030337241b0a0e0c0c070201c01728030301c021180604032858423d0e060f05080301e535b1020533b10280240408050201d72803050c050133e5040801c804023801022001032d33b1040c04080601290f0a3f1b200e021801023001031010020208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080234af01f807033d045108080204b5328a431d14040f05070901060101061ad20202061ad104050400,544) else (0x1c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090101bb25020401c0201807040201c0201e030301c038020401e018060111050101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c020100807030601019d31b901970918180704031102090302050c100230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701865b32f6106c0c0b61090136e303090318050236de180c084805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c44060110100202180103080802021c01030c0103040440030131b87710390f083c070132a420018040010f0f050c330a0132f003a641071424060301b7091f0818050232f003e7071818110f24080101c11e110f0321060101b11ab6020201b31ab50202400102200102319801c03008285a0907020801020420020133e504087418251f0701318a0180400f08211b0701318a0180410e08220602318a0180370a1f18011a08012d32cf018060170b2d0702318a0180410e082418070102e81f02430612030315090101e0130c032d05022c5d30fc02eb5f211f0612090302eb33ab0a43330a0509080301c137020433f93006087801073208050703020d2f050501872d31bc04ab0408060402eb30f401f80721170a0f670a0a0536a05f20010707060301c126140304713e032316010410080201f807030d14050600,554))) else (if page<5 then (if page<4 then (0x33b62f0208018e08111f080301c020100f040301cf12100e05050201c0201f030401c030020501e0100f03020406010a764019120f050a050202080c0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e010306022003010180780705091012070130010220200202100102380103180802023e01031e0103060210030101c0201807050d06010c0101380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e0102380103180103080802020602020136d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100806010181070101e0100807040201e0100e030301e018020401f008060141060600,304) else (0x3001031008080301400103200103211ab20204231ab11e02060501400103200402020202040904002c940180020161480c0305071d1807420f0f410d0101e0100807033e060101e01002050180610f080705060201e0100f030401e018020501f0080703023c060101af1435030302a301c0012f0807060202339f38018a2e0b042108012d01e331c6301236030c05071d180721010e210f0b0612150201c0300807031e060101b1102f03042f050309101709070435ad7e12070920060535ad7e19090719060f08030e724f2906010509080301c001060f03020430080705080201c0300f030401c038020501f0080703021c0601318a7b083d2018060202eb33b5373f0a050632db01913f030707070504180a015801f8318a1801060f1239184621070d0202b301c02018010611070101c0201807030e060101c11e1907140d060131b80180370c1d240602318a01804020180c0602318a0180600117010b070201b71808091f05031e625f1906010519080310570a0f40270a0e050b0a032d33af01bb03062f33b142027725060501c020180304018a6219040113060536d6084108070506052f12063803020407080301b70a370106050301d90719040205060201c0201f030401c038020501e0180703020c060101e00118060533060260019708090731010f0f090a0101e019040205050707010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e601804020101404080800,553)) else (if page<6 then (0x1c708111c0311060101c0201c03030e0601358f5b045c41050401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc03030608050102ae01817e090305060101c020100f03020c070002a531b70187030101800101600101400101300101240101220101100101080101040101020b020001f00c03030201f00e0141040103af010503aa010503a7010503a20105039f0105039b0105300c022220300c02220a0a00018001011010020218010308084003012001035919fa02045b19f91e030308023e030120010310043c030138082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180802025c5a33940f12300e14050a021a0e04080710110140010308020e03014004020202020c0301083802022020020204a2010320180202300103101008090400,331) else (0x3a30106039e01060397300e010918060101c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e0109050201c03e020501e01e01050408060101c00f140d030c030e080001800101700103101002027c01031c01030c044003010180010320023e030120010310010304083803014001021001020420020102a432a302020818020110300202201002023c0410030140010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402018060100c030906022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070136eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140c0e00,358)))) else (if page<11 then (if page<9 then (if page<8 then (0x19e2f85038a107712060201c0300f0306050201c0300f05040301c03f020501f00f03020418060101c0201f03020c060102a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f0302040806012f31b7027e021006000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201002023e0210030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e020230010310100202300103100103020e02030101c020100e010f06002d30b51b01fd0180540c1001130a02018060100e01053c07012d30b71b01fd542c5d0310180a02018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6300e0109180e0700,372) else (0x3da010403d6040321040132d618061940021d12080001800101101040030120010310023e03012001031004020202023c03011b03d1290303200103100802020206020204043803012020020233986702033010020234ab07092004014001031002020201f70809010631011e080140010310041c0301028a60601f26120602348d010340010310080202020602020404020233f801ee020107040318080136f018110e01091507011030020230b801c03f0355050320200202200103101010030130b61801a83f0a070106090f0a010180403f030f10060240010320020e030103db2f8502af5b045c4407020180403f090b1006022f8502bb019f1031070c070240010320040c03012f8602ac7d043c123607024001032008020232ac0180403f05021a0708020206020204040811040031e601022d31b9018003012f8501bb01af141d101878080138019711071805073801a807090f19100f0901770b015001901f090f1913020a0a27500c0101e0100f03023c060101e0100f05040301e01f020501f00f030204380601318a1c03110c03090416025c0b0201c0300f03021c100700,421)) else (if page<10 then (0x8010204400201103002012801012401011e010110010130ff03e016370905013801023c0408030140010304020603013c010238080202040402014002021504002d2c890180030103871c09030436e3010603a4010603a10106039c010603990106039501060390180403113006015b1206050711030924090136964803020c270f070336e3010603a5010603a00106039c0106039901060395010603903804060e050236960a3e050c270a0e050902338d02ea5f0d330911031009012c33aa1c031809131903041815400d0333aa6f1c0438191c07020c3303020406020c040c0a01318a018708022f21180b080101c0201c0303060601318a0180370a1f180a070201c02018070302140700368f010135e1010132e301012f33f10201c10401018001016001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b01050397010503930105180402422018040242090101910705020a07072226120a00,366) else (0x1e0180705040301e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b479060401328801047331db047c040201c0201f030204060131d90c0804030c1f7d0804329f01067331dc037a0201031808000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c03010180010340010308100202040c100301200103081802023e0208030140010320010302040403012d31aa02d423180601500803201e02023808020238010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a13607210119072108014001883601051c1e060418600b05018040380601051c070101c0013707040301804038030501a907030e2a0601110802018040380704040180403e0305018078020601c0380601050c10070101c0201e0105041607000180010160150200,403))) else (if page<13 then (if page<12 then (0x2d01872f31c53001c00807031e010707600e0134f901032d34ce2003021808400301338701f80a023c5f060320010308023e0301338701f80d3b5f050320010308043c030101f807050c1f050201f807030f1e05022d34ee02032001030801035b34ef02045b34ed01100402020e0202040c3003012d01872f308602fd0a1f1107090e010b0d0708292812010a081710200b14121f07210b01400102082002012d32cf01f80711012f1f0801021e02013298710b0401205717080101872d31bc03a6483818070210010236960a3e12260a0e070232c40195220a2d02010707100a0133ac019f020232ef400202083802022020020220180803012d2f018632ef3f3a0d5a0802060e0a203a26410702081801c00303400103200206030132ef070e0a203a264208020a081820401f23070234b80a083804090a0827110f0a15121f071c0b0201873033820a08170a17040b0a1531190a0f022eef03bb4f2003050601400103200402020202020234b90a08381915121f07110b01040d010a08380f311f071c0203190b0030a201a21001c0012e01910701328a01027131e102022d31df018003012ed702f4407f0401308a01c0192c7b050133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020030631b0180202021c18030c0a6f0b0101e0180703023c060101e01807030e30180700,512) else (0x202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002011030020101f731b7061e015b250701400102402002020401020220020108180201403c020220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f10050201f95a31cb040d610e040c09024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a030201cf2c93060c060662060c06061a0c000180190200,337)) else (if page<14 then (0x1e01f020501fe0105040830060132f511030d170a0707090e0c4c03190e0101c03e01050418060101c03e01050c050201c03f020501fe01050408101e07000180010101e32d33aa04080188060233af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e0202080830030140010204200201021e020101c01f2003060813070110100201202004030104ac010201c03f146804024001032002021d0400328601027131dd02022d31db0180030131a21827030608070306090731a218270306080705040105040203750f01308601e01c030531a24206081006060870090104892ed802ca0d1225021a02050f0e600d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b7018024040102d3319c1b0180061e060102d331b60401830403039d0106039801060394010603900106038d010603883c03030e10060102d331b7186806120c07012f8504ad02022eef0390019d030231f920087b040231d9401003033299080873040202d32eac03e0030330ff02f0704d021c060003af01801b0300,465) else (0x180601f0302043807010180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e0708020180601f0c080429070135901d019b030204080f21090131b2018d020826061d031b09010180403f030204180701018040013e0505060201b5019d31d0080f29410e31070201170d010180403f030e050201c31c20030605030180403f05040401807f020601c03f0302040503028a60604503081007010180403f0504090f0701019d31910180403f05040c0c0901028b01c03f030f060907011801b70a0620030608070306200c002ed70390019c030101800101328108087204011e0240030133ad01fe0d355f050320010302043c0301200103020838030120010302100202040c020208083003013e0220030134e8437e0a080d060334ad018001850e0a23060201fe0102071b1d1f070102041c0301400103020818030140010302100202080810030120200202021e02030134eb3f040401b8050418080235ab601e22072006020f011f0b0032b2010245328702021732850180030130b201c01d0a17060478080130b201bd062421087007010283111e0f010905096a090130b201bd0624170613070230b201c32426040330a701bf0a1f0a0e09030c090330b201c31d28050a06022f8601a101eb070710040b0901690b012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e010504381e0700,533))))) else (if page<22 then (if page<18 then (if page<16 then (0x180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136da0c09030436e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c0300807030224070001800101308401e00718050c2d4008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c02020808300301404002022f8503ea020320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c02020808102104005f3070050438200700,343) else (if page<17 then (0x33c6160c4c12050132cf301001830402339701046f32aa02043389010571329a102059050233840e110f0a1004010a03074d0c060e014531fa0204328d01052f31e030100185050232d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f0402019d3290070977050301f932911868060e060232ff0105713290020532d1301001830403339801047132a97a030333c6010501f932a96e0c040301c0300f0302042807000180010103f05002013c1a9802023c1a97020210010208010202400201202002014040020278010338081003010180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1010603a20106039e0106039b010603970106038f08060121200601018040380601050c07012f048530a03835542f080703260b00,378) else (0x318001c03f0505170f5112090234b20103019d33970203028f3381020301f932910180060c0502028f3285018008022c0600018001012f34bd026b100502080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080110010308200202021e0202041c20030140010208100201020e020101803d122907050907010838020233fd01033010020234ab0104019d33900709040230080803015b31bc020d5b0230e001ef083018380671130520110e025001a807123005035001af1206200a070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a902022f3293020201b430a302f5022c0180060132ff1020690401018101d0140d200f21070231c401c32d080a1e60070131c401b70c240a30060231c401f001070c1c060330d002c42107171106033288380401050203190c015f0b0130ff0390133d43050102d3329010043d050302d33290102021093f070101f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c200601140d02151810124619090133ab07097712280600,462))) else (if page<20 then (if page<19 then (0xe022f03003390010201c932d302024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe010918200501019d3291018012040134ab040f030101cb32be02081c610c0701338a010401cb32c902044532c70878040201c03e010504082e0700018001010c044003013e01015b2d33b11908381f05033d0a01100103040838030110010304200202081820030101891ac60202018b1ac50202400102300102041002010e01012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c040201022d0200028f31d001bf03012fb30390018f030133ab040f0182040132d0010201df32bf02022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32910180140401019d32900401830402019d32c6510e0401712fb203957c040a06013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e030100183022c0700,413) else (0x2de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d0201090601452d99067a063206000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301404002023398370203103010030101800103400103018701e332bb0e161a020e0801018001034004020202020c0301019d32e0020433c6373007090501018001034008083104005b2d30d12603044d40019e080a1f0a0e09010e0a070707083a1701397a0f0f0f202101070f090b0201f00f03020438060101f00f03021c050201f00f020501f106080306050301f00f05030401ff0302041820060101f00f0622190501048931e1045c20030607020180403f0302040807012d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c010140010302080803013e01023010022f0400,386)) else (if page<21 then (0x8100202040c70030140010308010302200202041c0202101060030111030d1c0401050207155d0b010602400301080103021030030101ff03020c10210601080103022002021010020201ff050c070a050201ff050c100120060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090234ad01807e1514160a0701400103083802023e0208030101fe010e0a0920070701020404030140010208010278060237040004b101013388010201c932cb02024332c902024332c70180030101c0380601050c70070101c0380601051c060201c038060111050301c03807030501c03e020601f80601050c050301c80f2c060107070310600a0101c0380601052b060201b718290601210f51080101f806011130050101f8060121040201f807020401fe0111102005010a3503020505121908030a350307170b0e470a360a00018001014201014001010a010101a501024001020408020106010140400202780103380802020404020103d3010302e7010402e2780403330500,387) else (0x34af018001910f07193c070001df33b002012f850102432eac049003012eef02f001a003010180010132cf301076040133920271030132ff10086e04017c0402027e010302024003013001012f02bb2eef02eb018025060103f0010204010302202003013c01023e0204030104023b03000187338902022d338702022d33850180030101807c020141050101807c03030301807e020401fc020121040201807f0608132006013383010401f931e62b0180040233ac01040189338102042f32ff067a063a0600018001013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020001f80703020c3006015b32d101f807050c070722090101f80703021c050201f80705030401ff03020c10050201f807050d040332fa01f807080a0f20070101f807050c111f060101f807031e031d060101f807140418050201f807140d0f11060101ff03150c1409060101a001fa020601030208040408041408380f0003af01023808020206020180030140010308047c030102a311030d20010707720901401070370400,414)))) else (if page<26 then (if page<24 then (if page<23 then (0x30043401971110040404030809180f09013f0403411400048a01010187338302022d33810180030101c03f03020408700701030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a071060080133cb080202030306082b031e0759090131d301993f090a0e060301ff03060b0d0f51070132ec490e1011050231d20201be02201f070a4809013f03020c07050d1008020a0c29050203051905030703470d0101ff0302040830060101f93291552b040101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010102043c03010404380301040c02020808300301041c020208180202101020030140400202023e023f04002d2ddd0202592dd90180030101fe0105040830060134ad019d02401f152d070101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810050234ad018001880b0d20060101fe01020f130c113e080001800101308601c736144e050104023e0301380101020e3003011010200301404002023c040201018001034002023d040001fc0303060830060101fc03030618050201fc0309030401ff03060810203c0700,484) else (0x80102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040001b70802040c040b4101430a012d32cf0180600b0c05060802018060100c030306070101d7091001080605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c02020818020210106003010e01cf2101050405050401460b015b2d34aa212807210106400a0102023c0301020602020404380301020e0202040c0202080830030134af01807c0c092a06012d34aa0f1217030205070a060a150f0829100101ff0302030927060101ff03050c240501021e0202041c020208180202101020030135af7c060618050201ff09090f1b050101ff0503091017060134ad01800184010b100716080135af018912140c05010b030c040b081810123f0403410d00,391)) else (if page<25 then (0x1f708060a040201f807030f0618060110100202180802022eea1c01b27c73222c0210090120010308020e030101e2349e361c0d05013585060199030320010308040c03010818020232b601f00f0504012607031b03d119030310100202100103080808030120010310020603012001031004020202020449040033d201025b33a702022f33a501800301050304030e1f030e40090101f0080703021c06012a01b607090f05061e01090f26190d0107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d5001261009090133fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e01030e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e01050446080001800101100102080102042002012010450300,360) else (0x1001030440020208384003012e522e03010c042003011001030408180301600103101002021c0410030120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa01022d33d102022d33cf0180030101e0100c03030678070101e0100c03033e060201e0100c0309050301e0100f030501e01c020601f00c0303063840070101e0100f09393f0601181b03d12e040101f00c030918050101e01c0303060806012d33ba100183040233fa01042f33cd027e024c060001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c010302020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012f34bd02730403080820030110010308021e030110010308041c490400,339))) else (if page<28 then (if page<27 then (0x20020e0301018001032004020202020c030101800103200802020206020204040851040001f00f0302041806010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f801022d33cf02022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012040404d0400,327) else (0x35c8010134ad019d0201349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f80601111056060035cd0186020101800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02022f33ce180801830502349e01042f33f302042f33f1027e040201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f390402540500018001012d30b71b02d12e5b06022d30b71b02fd540920070110021e03011004020202021c030110080202020602020404180301602002021001031b03d109101005010180020e510400,379)) else (if page<29 then (0x80810030160200202041c0403011c03eb0202018001032002025d040001fc03030e10050135af7c150f5c05002d34ee02012f8503f00201348101980201018001012f33f1027904012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b03002d349d02022d349b02022d34990180030101807c02012105012f35831e62110d06012f35831e621205022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c10030160200202081808030101800103200206030101800103200402020202045904002d2ec50180030101f807030e1005012f2ec1047c045806000180010106022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011801021e020803010401011e0102338701f80a023c570603180802020602570300,354) else (0x2027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030102021c0301020602020404180301020e0202040c02020808106104001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f0302040870070101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b0708091840090101e01f03060833023b080134c201035d33e74d33040101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce120703021303260711280e01090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a681806015d33e76d13040101ff03020408106007000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe010504081006010201fd050705020529023e025e0c000180010104021e030104080202020618030104100202020e105d0400,410)))))) else (if page<45 then (if page<37 then (if page<33 then (if page<31 then (0x801020e020803010401015b328202ad0f2117341008020e01020808020206026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134d701022d34bf02022d34bd02022d34bb02022d34b9018003015b34b904027e0501018934a90180030234ab060c026c1206015b34b301800a040103ac31d90e720e05025b31ff02a5152c0e01061b1e0a0334a90806720602060466090001800101080102041002010e0101048931c5080854080c07010801020c040803010601016f19e802077119e7086806020e07020c01020808020204010201b45b30ca02a6090c03411f0e0f01040d010201015b32b301f0153b37100301650a005935c102011734c102022d34bf02022d34bd02022d34bb01800301339e427d0604012d35bd02022d35bb02022d35b9020201b234bb04018004022f34bd02042f34bb027e04022f01b731c401af410107072101210b0231d9018012030203a6010403a20104039f0104039b01040397010403930104080402720804026408000386010202ea0180020120027e030120047c610400,400) else (if page<32 then (0x20602020404020235b07a06020871060034e301022d34e102022d34df01807004000180010102040c03010404080301020e026f04000180010104020e0301040802020206080301040c0403011002026d04003481010133d30101019d32e60201028f32d002010180010133d010205e040132ff10083e040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b7020134e901022d34e702022d34e502022d34e3018003017134ad087808050134e101042f34df02042f34dd02045b34af067a040234b30678030334a90806720602066a08000180010108020e03010804020202020c030108080803011002060301100402020202046904006f2ee50202592ee30180680400018635be0201018735bc02012d5a35ba030101b733d4018c030101800101018934a9018011040106021003010c01015b34b302035b34b102035b33d90180030234a90806720809670700,350) else (0x2020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a0600018001010202047904001735990202358701022d3585020233d101800201338701f80d124821060107030e0a060111301e090134ff0d12291807030e10090134ff0d12291807050d0f780a000180010132e102c9040184040232c401b101f50f09130f070332c401b11e01c017181011010e0a020206027704000180010134fe023e030234fe10304c04010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035d901012d35b2020134ff01015b34d6020101e301025b01022d01020234d402010180010103dd2ed803914604015d34b420030108010104010102730200018735b10201018735af020101e134d7020101e134d50201358d01022d358b02022d358902024334db0180030101e334b42103012d34ab01800302358501042f3583067a067206000180010102020c710400,399))) else (if page<35 then (if page<34 then (0x2bc09100f1910060419010809100f03070d0803041907090f0909022d01b731c401ea0601070713080a0301cf110f0a040c04010a03060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da0c02011c1108070905041e190703060e010b0801029e41100e010504060a090101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001810200308101800180030001807f020035ad01022d35ab01807e040001807d020035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060101fc03090f092f060233af01fc0d02350f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e0801029c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf01807b0300,467) else (0x20200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c03f0509130602029e152c06010e040f0802010c15270e0a06035d01c001150a1f09081001090b020609060b1e0106030f090101c020020507050a2111180705080202a937040c0c0703020d09010c010108040183019f0d180204160717010d0b0e010f05041f1907090f080201c31a0a1704042d34aa071208170a0e09090409012b060107070405010e0b020c0804030c0a1507030a01b60d040f0a10050a0902510291100f300806020f300302041801050409031a1e010501030507022d01e332be070718022f17010a0b0138010220200202180102300103101002020801023e01031e01030e02080301028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101e10f08072005037501a8070708021007050106120f28050402bd1008071905042d32fb01c03008072107022202af11010f3f11070230a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d100f090101870a00,445)) else (if page<36 then (0x198070812040501e0100807040301e70c0804033e060101e010080705050201e0100f030401e018020501f0080703023c06015001a807111028060307140d20080721070101a708120807031f1f080101c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060101a201b20e310e030d070301c038020407061b201807060301d72404030e050101c020180705050201c0201f030401e0180703020c060101e01807060b050101c3041910030c0907010e0c2703070e280b0e01060318080201c020020501c31d100f040302ec040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f03020401880700018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003017501a90e070326070a080301c31c1108072206012001023010020238010308080202221ab60203221ab502033e01030e0103060220030101c0300807051d060101b001c3320304010c12200a1818070101c007191e04043f050507010f010513090101f0010707050b060201c00f12170705025c01c2271a0601170106120a01301001870300,447) else (0x1c020100f0302018c070033e1010160010140010130010124010122010101bd03271814050101bb05201f12050110010101e01e01090b050101c0201f0909050108010104010102018b020002bb0729070927060102b329040f24050102c7010502c2010502bf010502ba010502b7010502b3300c0222050102ba290709081f060101b001c0201e0111060108294618019e010203102c02040105120102030808140102b32907092007060102b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c020100807050140010320010310020603014001032004020202020401890400,339)))) else (if page<41 then (if page<39 then (if page<38 then (0x1c020100e01018f060001e0100e01050438070102c3010602be010602bb010602b6010602b2010602af300e010918060101c0201e01050c060101c0201e0109050201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e0301200103100103040802020206380301400102100102042002010818020110300202201002023c0410030101c020100f040140010320010304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608018c0700,347) else (0x10041c0301338d010340010310080202020602020404180301103002022f85038a020320200202200103101010030101c30c300306180f070140010320020e030140010320040c030132af010340010320080202020602020404020202ed030309010303080191090001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060101c0201f03020c060101c0201f0306050201c0201f05040301c03f020501e01f0302040806011c0103071101020408031c040711030301030601900a001e01030e0240030120010310010302043c0301200838030140010210010202200201081802011030020220200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02018f0400,342)) else (if page<40 then (0x2d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101c0201c030306060101c0201807030201940700358d010134df01015b34b602015b34b4020160010148010144010142010120010101c31029031015060108010101c01b24030201c0201807060501040101221a02010306120703030a0102019302002d31b7020102be010502bb010502b6010502b3010502af010502ab1804024205012d32fa01a907070a0e0220260a0102a20d130b350d0601232001de01051a06040216200c01920d00101040030120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a2030050120200202301020030140010310021e030140041c01910400,351) else (0x400103200404030101c019071906020199070001e0180703023c060101e01807030e050201e0180705040301e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c10030120200202200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a7180601113006014201b607031e1a060111090201c0380601050c10070102b3042806010e03010f09012d34aa081917030205070a060a0c0101c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102dd010402d938040301950500,356))) else (if page<43 then (if page<42 then (0x200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e10019c070020010201fc0311110402040102024002011030020101fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030120200202201e02023c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c0201113006010207083003050302b7010602b2010602ae010602aa010602a7010602a33c02010918019a0700180840030120010308023e030120010308043c030120010308100202020e0202040c30030140010208200201021e02011010020131ef4002020838020220200202201808030140010320020601990400,316) else (0x2023c03012008020202060202040438030120100202020e0202040c02020808300301202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f030204081001a008001e0240030120010302043c0301200103020838030120010302100202040c02020808300301202002023e022003010390010202041c0301400103020818030140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060101c03f09090f019e06001c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020110100201202004019d0400,343)) else (if page<44 then (0x1f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102a3030e102008070301a6090050010108010204400201202002011801011401010e0101400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a808040321200601031203090f040d18080101c0300807030201a4070020023e01a10400,322) else (0x1c03e0105040801ae07006f32d202016f32d002010c044003013e010101f00e010939050110010304083803015001fc03212d050110010304200202081820030101f00e011e0401400102300102041002010e01013c010237199202053919910208360502301002020c0402010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc030918200501339001026f32a3020202d90804020e02260201ac09002d34aa100302080840030110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f807212f080110010308200202021e0202041c020202b8080403100c20070140010208100201020e02010838020232fd01033010020230080803010c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a90400,345))))) else (if page<52 then (if page<48 then (if page<46 then (0x400102080201b7030003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f0306040301f00f05030401ff03020418050201f00f05051720060101f00f0302071c1901b00800441a940202441a9302020e024003013c0101100103020838030110010302200202081820030130010201f00f0504290502551a820204571a814003033e021003010c010140010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe0109182005016f32c30c01ae0400,343) else (if page<47 then (0x1ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff0504081020060101fe0114141901be060004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030618050201fc0309030401ff030608102001bc07002f8503900201020240030130010104010302202003013c01023e02040301040201bb0300018501fc03030301fc0201212001ba06003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b040201f80705030401ff03020c1005025201ff050c010f20070101f80703022b1101b80700060240030101f80304030e3106010801030210300301080103022002021010200301083802023e0208030140010302040401b70400,378) else (0x1e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c70600100102080102042002012001020801020410020110100202100802021c01030c0408030101e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff03010d2b0501021e0202041c02020818020210102001c10400038a010101ff0302040830060101ff03020418050201ff03020c102001c00700,305))) else (if page<50 then (if page<49 then (0x1e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030120010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c010302020201cb04002d34a61003020808020202b307080120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c03010818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c01c80700,311) else (0x1e020403011e01021c040202020201db030034c401da020008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020401d9040001f807030e1001d8060006022003011c010108010302101003011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f10201d4040010021e03011004020202021c030110080202020602020404180301101010030120020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e02200301100103020818030110101001cf0400,306)) else (if page<51 then (0x2020c03012d34aa0203080808030110020603011004020202020401e9040006021003010c01010801020e020803010401010e010208080202060201e703005934c00201080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f03012d34bd02022d34bb020202be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e030104080202020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c0401db0300,315) else (0x2880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040033ff01015b33d602015b01022d2e02022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04000234b802013381010132d3010101c932960201019d31e602011001010801010401010201eb02002c5834e90301018701020234b901ea030008020e030108040c01e90400,308)))) else (if page<56 then (if page<54 then (if page<53 then (0x1dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c602910200,278) else (0x1b7010101b4010101af010101ab02d9020001c7010101c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d3010101d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e202b70200,278)) else (if page<55 then (0x19d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc02d90200,278) else (0x1870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200,277))) else (if page<58 then (if page<57 then (0x5303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b039d0200,235) else (0x3f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014f01014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015703c90200,214)) else (if page<59 then (0x1533eb0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702001530b702002b2ff102006d2fc90200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004303ed0200,238) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d302002b36d102002b36cf02001536bd02002b36a502005901012b36a302002b36a102002b35f902002b35f702002b35f502002b35f302005f35f202005901012b35cb02005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb01012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200,163))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220).symm
def seedValue (i : Nat) : Nat := bankIn (if i<3811 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<3811, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3811,0x6eaf649ac7ce809281e20e807003601920c1058028012208703c8180078038010007803a019,32,0x6e61c8812b82fd068001b44b983861040380c4288de61368239471889c910fe0c002910b7e04e2006468d0ee21d702a7045e0b7d0eda22681c6888d⟩,
⟨118,0x37afa6e13382a00f2072038818008203a0140074032005,2,0x3b04df⟩,
⟨118,0x3a81c00d8054028012208703c81c80d406002080e803c019,35,0x32946098c111dc61f5c03b062700fa0ba41680369003234347710cc305a81f7c40487641d923b141698eca0ed20de05be876d0bc80b586610454059c0b541668767⟩,
⟨3811,0x375610107c830408203c01c00dc060020,7,0x14a042a03ae179a215c6a70ee2⟩,
⟨3812,0xce8092846210006082dc1600a004e024410e01e,14,0x5cd0927155625cc1c30e321bf838205bf0898153822f044d038d⟩,
⟨3813,0xda86c8f3a024a08003e41d00d806082dc1600a004e024410e01e,8,0x194a2e1c6578c70171c3a607720b7e⟩,
⟨3814,0x6c8f4dc10107c83a81820a803901a808203c01d00e006e020,5,0x4df0fae3b8c5e48cc3⟩,
⟨3815,0x14003f81c408203c01c00dc060020,3,0xeb829405d0⟩,
⟨118,0x1d40e006c02a014009104381c80d406002080e803c019,53,0xe21117038b46528aab195e2ea85bc0b901714215077384df0fae32f874c0ee51dc83b98401807611782a701c684540ece0ba42910b7e05a00da476c8d4e1dc4330c16a07df10121d907648ec505a60b38765076906f00b345be876d0bc80b5866102d5⟩,
⟨1244,0x3647ac8d4de9b844822110e874039019007903a81d00e006c03241820b705802a414009104381e40e406a02080e8070037018008003c01d,22,0x47f08a209540f940c38094009a11f4261038d075c13702f20369003235387710cc30b9c1f5c43f088c⟩,
⟨3813,0xce809283520c105b82c014009c048822010e01e,3,0x2a701c1838d⟩,
⟨1244,0xd91eb234dda6d07903a81c00d806082dc1600a9050024410e07903901a808203a01b807803a019,39,0x1e582e50b130a5413701d704e01dca396c7218dea1c2e386470b0e1505fe17383eb887e0c4e01f417485e416fc0de0168036900323b286868d4e1b723b886618ec50fbe202444608ca⟩,
⟨118,0xea070036014009104381c80d406002080e803c019,41,0xb8718e0329474b08f71c300ecc442838d0ba82c7c455080309b8223003b07df0ece0ba42910b7e05a03b6466188090ec83b2476282d3059c3b283b48378059a2df43b685e405ac330816a82d4⟩,
⟨118,0x7503801b00a0048821c0e406002080e803c019,37,0xc417f6238c3c70ad115a623d44788ee5113422f0465088c071a10a43f687bd0f421338255807605a80b386620ee219860b5400d80190ece2df85be876d0bc80b581bc02cd⟩,
⟨723,0xd91038010c060,5,0xec510d43b243ad0768⟩,
⟨724,0x8c00e006e0290100064028007,3,0x42007280d4⟩,
⟨725,0x37afa6eca4099c10c04101d00a403a019,17,0x4bb0926116422b856a00d624e449d893a0012218816a0d0d05a009c429102e9⟩,
⟨1244,0x364811c07002180c002000e805000c004,18,0x3690c6918bc3b243910ec504a60930126824e10d4000c002016b02f00018003876b⟩,
⟨124,0xdebed4364824a07002180c004101d00a403a019,22,0x3ac89d91d923ad87628eb808c601f003584dc05aa0b503b382e90a441db413882d005a6343468d0d34⟩,
⟨725,0x6c901c00a80430180074028,6,0x7648ec50eb2115821f8767⟩,
⟨3816,0x1b2407002180d6060,6,0x76487591d8a1f9c3f78767⟩,
⟨3817,0x7503a01ca0d806b03241820be05c02c81600a9050027c13409604a0244114086,18,0x5f489ef11f624bc43b0980130225cc7218e391c06386070c8e1511e62b4c653890c⟩,
⟨3818,0xda86a6b3440ea07403801b40d806b03501820b705902c01520a004f826812c094048822810c07903000f00700370100074032005,26,0xbd80350e44042036a02a605f40bdc132006d012e1e983cb0ee90c5201f41800b7e04e233086868d1a1dc4330c1698a9c⟩,
⟨3817,0x36a1a6c07503a01c00d806082dc1600a9050024410c07903000f0070037010007803a019,45,0xc341710260450b038a12e639a47108e031c2a23d45768ca51dd218a40b082f20210038c07284dc1dd42df81388d0d1a343b88661893e1d7027884ef89e413c627684ee09e115380e3475f0ec90eb221a866102d3⟩,
⟨3818,0x1f20ea07403941b00c105b82c81600a9050027c13409604a0244114037,8,0x130025cc4978e030a7015045bf0a9c⟩,
⟨3817,0x1a6c07503a01c00d806082dc1600a9050024410c07203000f0070037010007803a019,26,0x7108a1615c02e1c5768ca51dd4200c7748b7e1db21f7c7740cc205a620243aa093e13be27684ee09e110d42a701c68ebe⟩,
⟨3818,0x1b50d9183a41920a9,3,0x32945898b14⟩,
⟨3817,0xd3603a81c00d806082dc1600a9050024410c07203000f0070037010007803a019,23,0x1370071807d05e418a47750804163e3ba4764875910d409c46868d1a1dc4330c3ef8ee819840b4c4048754⟩,
⟨118,0x3a81c00d805002440e406002080e803c019,56,0x2a0042012a82b1126a2a701c68b210ad424e449d893a10b8380c3138ae010d02e1c5768ca506fa2c7c40182ec0eb23b247628ee905aa01f03ef8ee81a1a3b2877107691986330876c82d310120bac3aa00760ece0ba42910b7e16fa1db42f202d604e20b401b482cd⟩,
⟨124,0x34d824a07001d00d404101e00e80640290100064028005,10,0x697808004be02b0049803a08c60ba400d8042⟩,
⟨747,0x69b01d40e006082dc14009c048821c0e806a02080f00740320100078032014,24,0x1968285850a8e2111c62b4456c88f508980e0c465088c08a0115803e089a117800642f20b7e1d862a701c68ebe⟩,
⟨118,0x1d40e006c028012206002080e803c019,28,0xda81c884f189e413c421a81758ec51d921d4440d07e00a1820383f2872f0e161bc003b036905a009c41bc02cd16fa1db42f202d6⟩,
⟨717,0x1a6c13389282520e003c810407803a0148064022005,18,0x38e807c075c0a98155805400b235286858d301a640ba42910b7d00dc1fbc231820f⟩,
⟨106,0x1a6c13389281c0079039010407803a0148064022005,10,0x35012e01100b34174806e00741fbc231820f⟩,
⟨717,0xdeb6ea76f9b4d11086d833c0f9075030416e0b1050027c13a08704081f40d4041,17,0x8a012e628585318b7112542e285a30b2b10a61f642e985cf16fc226054e08bc⟩,
⟨717,0x1ba9dbe6c8758da6c13384601f20ea07403801b00c1058828013e09d04381e008203c01d00a4032011,53,0xa87128819a05050049036a22dc00f0ca40c061ea036e0850059a38087130e08075c3a5074c0d4a171c34c46980d2f0dd22090030807c05460a98155805400b23b5c2f2052216fc00e80498a9c11782df4541006b041e118c037001905d21f783f785de⟩,
⟨747,0x9284220e003901a80700300148080032005,12,0xf3c1e20056012401100200698801b008401b801d0093⟩,
⟨717,0x3643ac6d36099c1e40ea07403801b00c1058828013e09d04381c808203c01d00a4032011,17,0x2cd100401a840607e110103b88035806e1a140bac10784630fde00642f202e9⟩,
⟨748,0x358c20504f823c10e06701f00c005e026,5,0x4c90d3006f444f81f2⟩,
⟨893,0x6d3b643ac612508c44422050fd04001fa0f407903a81ca0be05e02c414009f04e825810e07c01f00c005e026,18,0x4b90b3715122e944260b2e125c2990531897305d81e443d40898115c13407040ea0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨893,0x369db21d63092840a10007e83e41e40ea074036017c0bc05c02dc1620a004f827410e07c01f00c005e026,31,0x287046d89d113a62cdc5448ba51288250c5970966125c2dc450508b7170e32901be8ea01d32380874b8e941d263a605c70ce4113022b845e04d0⟩,
⟨717,0x1b21d6369b04ce0f207503a01c00d806082c414009f04e821c0e404101d00a4032011,40,0x8e21e142a9808610040df44280587096616182c502cd16fc20303f08a9c15041f784040ee200d601b86db02ab056034b803082a300a83428175820f0fde17905be852208c6006417485de⟩,
⟨893,0x1b7cd90ea682e00f907503a41ca08003500c005e011,12,0x9b008d026606290fb21e446090ca90f503b5c3ef07d5⟩,
⟨893,0x1baad90ea6b4d81780b804401e40ea07483040ec07202080f40700300148080022008,21,0x1e309b0040811a06290fb230506598ca406fa20082a985870966162876b87e10fbc20203f787d5⟩,
⟨899,0x1b7cda688241f20ea074839410207803a81a80a8041,5,0x5cf0fb21b6865487a8⟩,
⟨893,0x1a6c07503a41c00c1039018008203a0148064022005,62,0xf184d5020411f811a00480fb2007865986030f4632903ca83830c421ba4401007c075c01a81be87d51dae00e804987e10ed83b243b407de10101d944068ee200d601b86a58db61afe0ab402c82ab05600a986978cfe1a6436a069800610546015068502eb041e1fbc5be85220eda179023182e9⟩,
⟨899,0x1fa0f907403601820be05e02e01600a0,6,0x7190e9815562e385e60ce4⟩,
⟨134,0x6f5b753b7b10285e01e40e806c030417c0bc05c02c014007603901a808203d01800a4032005,12,0x8e21e142a9808610040e0c42805870b0c16281748ee2⟩,
⟨106,0x34d80ea0700360140087039018008203a0148078038019,53,0xe951c5e2e38555882410ae200803e03ae00d40218166837d1a5c018415182a605600aac02a0d0a1b6c352c17587650ed02034771006b041e2a081058a9c06c03ad83f0838d1d70118c3f78ebe05d214885bf0b7d0eda179016b007600dc0064406076c⟩,
⟨124,0xdeb899c18204101e80a4032005,5,0x6b09c60f28174806e⟩,
⟨134,0x34dc09002080e8062029,5,0xeb61d70082c2310224⟩,
⟨106,0xea0700360140087039018008203a0148078038019,27,0x3ad875c020b0fda083c3ef806b010a021803e08091dc41d906618cc20ed03b24762806a0ece0ba43b685e405ac01d80370019⟩,
⟨717,0xda76c842000fd07c83a01b00be05c02dc1640a9050027c134087,13,0x88a11e425cc70d0e0815a63a606520b8e116e339046508bc⟩,
⟨893,0x2000f2074038819c07c03801b80c806002f0100064022005,21,0xc0055a01f408801d20506342c0de84021aaa34ec6db8db30aa6133020a07ba0a6a006c0370036⟩,
⟨3817,0x35e8170074039c1b00c905c02dc15209d04a821c10007103401580a8030,8,0x1708136c36a08f2141028244650894⟩,
⟨310,0xd7a6a6b20026708c03f41d00e706c02f81700b2054828013a09a04382000f2074038819408203e01d00c806002000f0070032008,37,0xb8409b61b504790c6415be20743e68eb51d661660180826f1dd20c586d48d0e026c36d86d988940b9418a415182b005f40bdc03e810802200ba4291006e003223285be879d⟩,
⟨310,0xdeb6def69db21d7a6a684ce10007e83c81d00d805f02f01760b8054828013e09d04382000e8072038810407c03a01900c005e02000f0070032011,29,0xa54174038884298a160a6e20a42a98db71a1604d83ce87b10f220df440102cd05d2148840608ca117800d800c8ee210ac2dc45be8a63⟩,
⟨623,0x1b4ed9083e41d20a9,3,0x329058c8b1d⟩,
⟨310,0x37adb21d7a6a6b4d826707903a81b00c1058828010e07202080f407402800f0070032011,47,0x36e068602f500fa18a458a07b106fa200813787d5026c1f6422004370bbc3b5c174852216fc0064285858a0b1a12801e5058509c6161c22b04b31d823b0c3f083601d702a701c68ebe16fa214040605860fbc202077107ef⟩,
⟨717,0x6f5b753b7cd90ea684ce11807503a01820be05802a414009604381e40d404101e80bc032011,45,0x1f2037a03106d988d80b941ec43c884cf06fa214c3ec8bce17942aac7178e171c2a23d444a062905460ac003e81081dae0ba42910b7e003601b8285858a0b1a0f282c284e30b0e23285be8036003221402c307de⟩,
⟨769,0x3820ea07402f81700b005702a414c0a004f827412c087,13,0xa63125425cc568888a119023d470b8e031c5c38bc7168898⟩,
⟨717,0x37adb21d4d099c1e40ea07403601820b0054828013e09d04381c80d404101e80bc032011,39,0x17283c8853706fa214c3ec8bce17942aac1808db71a160b3440103831dae0ba42910b7e0032142c2c5058d0794161427185870fc223282680a9c11782df4428080c0b0c1f784040ee2⟩,
⟨1432,0x1b4ed9083a41920a9,3,0x32905898b14⟩,
⟨310,0x1bd6d90ebd3535a6c13383c81d40d8060828010e07202080f407402800f0070032011,27,0x36e068602f500fa18a42cc080204de1f5416681360fbc202077102e9003216281e5058708ac12cc1c687e10fde0d8075c0ebe⟩,
⟨717,0xdebed3b64210007c83a01b00be05c02dc1640a004f826810e07101f00c005e026,12,0x1c1025cc74c01f2171c070865784cc19481ec445b88bc⟩,
⟨717,0x6f5f755b2108003c81e00ea074036017c0b805b82c814009f04d021c10007603a01c80d404101f00dc0640300178080032011,18,0x3c885ca06fa200816687d90fbc202076b87e11b720a8c0840d0d05d200d80370019⟩,
⟨3763,0x4001fa0f907503a01b00be05c02dc1640a9050027c134087,13,0x88a11e425cc50a8e1a1c103a4c74c0b8e19c822dc46508bc⟩,
⟨3765,0x6f5f75624a07e82f81780bb059028013e09a04b02000ec06e01f00c005e026,10,0x42a05961740210052a0e0412e607c80e10dcd⟩,
⟨3817,0xdd5ec841fa0f807903c01d40be05d82dc13407803901bc0d402f,11,0x29645c407b110a8133026787de0fac200c5b887f9⟩,
⟨717,0x37afb21d6304001e40f007503a01b00c105d82dc1520a004f827410e07603901a808203d01b80bc032011,50,0x72088891bfe1ec44a308940fb42a1c31486c50f7219a003e82650d9801240da8ee9020603e80f18eb51d66214416685e416fc142c1fc858a0b1a16182c284e30b0e2a7045e0ec91012340015181081a1a0ba41e5003600dc00645b88a63⟩,
⟨3819,0x1baad9083c81d40e905481e00e406a,5,0x26f0fbc200840407e1⟩,
⟨717,0x6f5f643ac6d3603c81d40d806082dc1620a004f827410e076039010407a03a01b80a0032011,47,0x8d03ed062904de2c580818ee903c63ad44288eeb04ca1f541668a6316e2110021b85de0bc8142c1fc858a0b1a12802c3058509c6161c3f7845609663b047618a9c11783b244048d000546042068682e9079400d80370019⟩,
⟨3817,0x37afba9dbe6d3449410107c83a818208003e01d80d406002b00f8074030017809803c011,17,0xd891b760df82b301d20e5c21000e105960b22133c42207d9179a2f245e60dcd⟩,
⟨3820,0x369db210bc02000f207603a01c408203e01b80c806002f0100064022005,4,0xf2217281be82e9⟩,
⟨3821,0x1bd7d63067817c0a004f825810e08003f81d80ce03e01800bc04c011,8,0x12ec1d3c44f85910d3013341100dcd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3817,0x37afbaad90eb182020f207503a01b00c105802a414009f04381c80d406002080f407402f00f0070032011,60,0x17cc011847d85e90046236030087a80f621e44776884417942f2c3ec8eec1c86380c70c8e1511ea2250314807d04ca200877487de10103b5c406050b07f216282c685860b0a138c2c387e111942a7045e0ec91b720ab408802b00546042068682e9079400d8037001916fa14883b685e4⟩,
⟨3820,0xdeb892810007f03e01d80dc06002b00f8074030017809803c011,11,0x36246dd837e0acc1cb842001d20b2c16440e10dcd⟩,
⟨3817,0x1bd7d90eb181e40ea07403601820b0054828013e09d04381c80d406002080f407402f00f0070032011,52,0x1c32032047a88940c52227c46d007d0d301ec43eb07da099613342678eec10a82f385e5038310a23ba4555830116fc006c2c685860b0a138c2c388ca09a02a7045e0ec910120ab408802b00546042068682e9079400d8037001916fa14883b685e4⟩,
⟨3821,0x7e83e41e40ea074830417c0bc05c02c01520a0,6,0x7168aab193c2f3058c8b1d⟩,
⟨3822,0x5c022008003881a00920300178080022008,4,0x3c613600818234⟩,
⟨310,0x6c8b4d80ea0700360140087039018008203d01d0078038019,58,0x58c0ca416381f6477706290b301f784018eed10a23bac13287d51dd20b3415801081b58343468001361d921d943b4076a1dae1db0174852216fc01b828583f90b1416342c303ca09c6161c3f7845600d412cc1b00a9c071a2df43b685e405ac00d81058eb61d703af803b0019⟩,
⟨717,0xda86c8f4d824a07e83a81820bc05b82c414009f04e825810007603900f807403001780b0050026,19,0x29645c407b210a8133026787f91d6a298c5b887d7088010dc3f78ec11d862a707710cc3⟩,
⟨3817,0x6c8c494101075030410007c03b01c80d406002b00f8074030017809803c011,9,0x4cf1dd821503eb8bce17943b884288cc3⟩,
⟨3823,0x6d43647a6c08003a81820b7050027c13a08703b01c808203d01d00a004c014,27,0x20101328b1f0faa0c0455582cd0bc82df828583f90b141634250058509c6161c465045609a012cc54e08bc1dc421446618586⟩,
⟨310,0x34d80ea0700360140087039018008203d01d0078038019,63,0x10dc5928b2e15562e944268e2d1d4039f07108e22142c2ddc66e8cdc19b620243ef8eef1dd20a8c15802ad0210044068688511dc4330c09b0036041622f054e03601d6c23281c68eb81d8212cc22b07ef1d7c3b0c174852216fc2df43b685e400ec01b800c806a0b1a12802c303ca0b0a138c2c382d6⟩,
⟨3823,0x9282000fd07c83c81d00d806082f81780b705882b414009f04e825810e078,22,0x451082c12e42a9c5c28b3713a62a2c5448bc817462cb84570e081d303a647498ea01d282e386720b7e⟩,
⟨3823,0x6d4364624a08003f41e40ea07403601820be05e02dc1620a004f827412c08704001e00ec07201f00c005e026,21,0x4cd10a81ec85d00eb5116e294c5318b7112543bbc74a0e93171c33904020b7e11303b8866184d0⟩,
⟨893,0x36a1b230bc02000f207603a01c408203e01b80c806002f0100064022005,4,0xf2417281be82e9⟩,
⟨3823,0x3647ac8d4de9b81fa0f207503a01b00c105e02dc1620a004f827410e08003b01d00e406a02080f807403701900c005e02c0140080032011,38,0x7450e00188825186198a870ccc1b3002481b5020603e80f187f91d6a298c5b8856a1d8210dc3eb837d1dde17906800db90fbe202401b02b1054601506868ee2198600642ef05dd⟩,
⟨3823,0x3647ac8d3769b41fa0f207503601820bc05b82c414009f04e821c10007603a01c80d404101f00e806e03201800bc0580280120080032011,22,0x6528c141824189c77707d7197c201013287d51dde01b87628eca1a0036b07710cc30fbe202401b0019⟩,
⟨3824,0x1bd710c03040f207603a01c80e206a02080c8048014,5,0x78a0f7417281328db9⟩,
⟨3823,0x1b23d6469bb4da0fd07903a81b00c105e02dc1620a004f827410e08003b01d00e406a02080f807403701900c00580280120080032011,24,0x1d662c7c4020ef014c62dc43eb856a085810b80b404291dde3b105bf004200dc00647710cc30fbe20242ef05dd⟩,
⟨3823,0x6c8f591a6ed3683c81d40d806082f01620a004e821c10007c03a01c80d406002080f807403201800b00500240100078032011,46,0x5c50854142c3bb071304cc1d301ec85c708b719c82c7c402037d0fae2dc4465043608fa10c022a038d1dde17742ef0ec21d882df84288db90fbe202415882ad00b20ac015180541a1a3b88661801916fa14883b685e4⟩,
⟨3825,0x3757ac8d4d892833c0be050027c12c08003e01d80dc06002b00f8074030017809803c011,5,0x85403a63bb00e10ee2⟩,
⟨3826,0x1b23d646a6c4940ea06082f01600a004f827412c08704001f00ec07203501800ac03e01d00c005e0260100078022008,33,0xb36174624b05080a63128825185438666009206d407d01e31de23a806ff0e031c6038b87168aab1dd213405bf0898003221446800ee219862a705be876d⟩,
⟨3827,0xda86c8c1fa0f906c030417c0bc05c02c01520a0,2,0x1c18b1f⟩,
⟨3824,0xda86c8f591a6ed3683a81b00c105e02c014009f04e821c10007c03a01c80d406002080f807403201800b00500240100078032011,40,0x1c60386055582ff179422503eb86271de001f44020ef3119405a02148ef215380ba45bf004200dc3b144288eca1b7200d815882ad00b20ac015180541a1a3b88661801916fa14883b685e4⟩,
⟨767,0x6d43647a9cd3685e023010007e83601820be05e02e01600a9053028010e08003900e0040019,10,0x44a02ff0c4e385c03e8e2f10082aac7798019⟩,
⟨3823,0x6c8f591a6ed36e6881e40ea06c03041780a0048021c10007c03a01c80d406002080f807403201800b00500240100078038019,53,0xe1a15ce232046d0b1c15a21a583d907d70ff22c8426584cd099e3bb02b50854170015145c102ff1dd21340465047d08a80e347780eef05460ac0156805400b2082c1b00eb605d214885bf0b7d0eda179000c8ec510a23b286868db91dc4330c3ef8809⟩,
⟨893,0x36a1b23d6469bb4db9d107503601820bc050027c10e08003e01d00e406a030010407c03a01900c00580280100078032011,43,0x3bc470404cc1d301ec85c708b719c82c7c402037d0fae2dc421b043005fe3ba415182b0055a015002c8ec21d880ba42910b7e00323b144288eca1a1a36e47710cc308fa2a7045e08ca08a82df43b685e4⟩,
⟨3817,0xda86c8c2000fd07c83a81b00be05c02dc1640a9050027c134087,2,0x7598b1f⟩,
⟨3824,0xdebed436460c103c81d80e807102080c8048014,5,0x7920f7417281328db9⟩,
⟨3817,0x1b50d91e9bb3a226707e83a81b00c105e02c414009f04e821c0e8072035010407403201600a0048014,25,0xba014a821507110537104e3bc04020ee90fae298c5b88436086017787610ec40a442df87710cc308a82a7045e0b7d⟩,
⟨767,0x3647ac8d3769b41e40ea06c03041780a0048021c10007c03a01c80d406002080f807403201800b00500240100078038019,34,0x3eb8ef0179420a040202ff1de63ba41af020b06fa232854e045407163ae077787df1d723af01748b7e16fa1db42f2006e0032214476508091a1a36e47710cc3⟩,
⟨893,0x10007f83f41d40be05e02ec1700b7050027c13a087,13,0x9261c4438107520a5714aa295052c0ba014c62dc444c08ae⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨310,0xea0700360140087039018008203d01d0078038019,64,0x1006099477687d51190385c45a8e2f1c5a2ab0218856a06fa2f3842a05960560015010588bc15380d8075b038d1d7010a43f687e60fc6133817f8dcd1a1a214477107640ed2330c6610ed90ed03b2476281360b0e138c2c283ca0b0c12802c6858a07f2142c3b38b7e16fa1db42f202d600ec01b800c806a⟩,
⟨767,0x6eab64210007e83c81d40d805f02e016e0b2054828013e09a04381e00e406a,4,0x1d66200877587e1⟩,
⟨2342,0x6d3b6420fe03c81d80e407102080f80780370180064022005,23,0x1cb82cb02420a4e1ef817d02f70f2201642e50d091b6a371c4298d4a1a9035381d702e900d0203010785ce⟩,
⟨3817,0xdd4899c1fc04101f8064022005,6,0x686885300a814a01558522⟩,
⟨767,0x1baad90899c2000fd07903a81b00be05e02ec1700a9050027c13a08703901c40d404101e00c0032011,19,0x214c29b8d4e124c0eb877485ce05fe0df41748522003220301078b7116fa298c3ef0808⟩,
⟨3823,0x3755b2108003c81d40d805f02e016e0b2054828013e09a04381e00e406a,18,0x44508f212e638687040e98171c2b4c6578ca4116e200877587e1119422f03ef0808⟩,
⟨3825,0x3753b4ed9085041f807903b01c4082038,10,0x3dd07910aa617284100db510a035286a705ce⟩,
⟨3826,0xdd4e9b04ce0fc03c810407e03c01d0064022005,15,0x208013108500128342c686847e00a8141426102ab05d214885be806e⟩,
⟨767,0xdd56c874d826708003c81e00ea06c02f81780bb05c02a414009f04e821c0e404101e00e8032011,23,0x1501580d091de235281d70ef20b9c3bbc17f87d90fbc202076b82e9003220303f7820f045a2dc45be8a63⟩,
⟨3763,0x3757b7ed9084001fa0f0075036017c0bc05d82e016e0a9050027c13a08704081c80d4041,10,0x759826f0fac1f682e805d210a80df45b88a63⟩,
⟨767,0x6c874d826707903a81b00c1058828013e09d04381c808203c01d00a0032011,38,0x7498e2118e028585c5026f10a81f583ed05d30b9e17444288eb3075c0aac02a0d4e1a1a3b8817f8b71161811002ef02e916fc006440487ef1194115854e08bc16fa2a08107822d⟩,
⟨3763,0xdd56c841fa0f207503601820be05e02e01600a905001e00e406a,4,0x706200877587e1⟩,
⟨3823,0xda76c843500c905802a414c087,3,0x23d444a0598⟩,
⟨2259,0x6f5b753b7cd90e9b02000fd075030416e0b0050027c13a08704081e4082028,19,0x234c652037d089a214c3ec85d20b9c3b5c22b07de0fde38b470b8e2f15562a0854e0b7e⟩,
⟨2259,0xdd56c874d810007e83c81d40d806082dc1600a004f827410e072024810407803701800a0040019,23,0xbd03c8852a0a920eb84698db71a98342c686807d05e43acc1748b7e0032203022b0a9c15041f7840407ef⟩,
⟨3828,0x6eab6421f80d404001e40ea06c02e01600a904381e00e406a,6,0x56f8b8e1190200877587e1⟩,
⟨2259,0xdd56c8753426708003c81d40d8060828013e09d04381c808203c01d00a0032011,33,0x3ae0ba235304280d0b1a1a01f47790ef411a618a47778e951c2e38bc55582e90a442df800c880c1194115854e0b7d1504083c11682ff0fbc20203f78ec5⟩,
⟨748,0x369db21d6308141d00be05c02c01520a004f825810e08003f81c407c03a01b80c004c025,16,0xe9e25d8701852705d838543c8847e1190025c04a03ff00323b147648dc7⟩,
⟨748,0x3755b21d63099c2020f207503601820bc05802a414009f04381e00e404101e00e8032011,51,0x1ef82cb07910e601e9c1210260021e0bb015182a605600ab402a00591a12371c42988501a9435206a703ae1dd21f645e68bc91d6620087758ed705d214885bf006800dc20303f08a9c11782df401b0019041e08b43ef08080fde3b147648857⟩,
⟨2342,0xdbe6c844ce10107e83a818207903901a808203c0180064022005,16,0x10a6353829b83ae124c3ba43ec8bce17943b5c17485221018083c3ef0857⟩,
⟨748,0x6eab643ac613383c81d40d8060828013e09d04381c808203c01d00a0032011,54,0x2cb073003c6214c07d047e1796013c04a07d904be3bc412102a605600be817b805400b2208067e8d091b8e21406a58d4a1a9235206a703ae1de42498176085711a61f784040ed705d214885be806800dc20303f78456150400d800c820f045a0bfc7628ec9⟩,
⟨2259,0x1b7ed9083f41e00ea06c030417c0bc05c02c01520a003c01c80e006a,4,0x4de0e0c3ed07d6⟩,
⟨2342,0x1a6c0e083c81e20ea06082dc1600a004f827410e028,16,0x16a625ec44f0301163832782268b7e1194115854e08bc1c5a38c070b8e2f⟩,
⟨2259,0x6eaf643a9a07e83c81d40d806082dc1600a004f827410e08103c01c80820300140080022008,35,0x6d407f094404682a24504062912e42250445044c116a21502e808d3115c20243f78456117834007710e031c5a385c7178dfe1c5c2498555885715042a705bf0ec5⟩,
⟨2259,0x3757b21d4d03c81d40d806082dc1600a004f827410e08103c01c80820300140080022008,23,0x2e2850b88540fac174c2e7885111a61fbc4650456117838847168e951c5e2498555885715042a705bf0ec5⟩,
⟨748,0x1b2207503801b00a004381c80c004101d0078038019,49,0xeef0fb418a42e7007d11a6249870b8e2f1556215c1d702ab00a835386868ee205d80bfc116820f006c2a081058a9c06c03ad8465038d1d7011583f78ebe1d8a202476487650ed01db01748b7e16fa1db42f202d600ec00640350136⟩,
⟨767,0x6c874d826707903a81b00c1058828013e09004381c808203c01d00a0038019,6,0x17f820b06c03ad875c0ebe⟩,
⟨2259,0x36a1b23d646a6c49410007e83e41e20ea06c030417c0bc05b82c414009f04e821c0ec03e,30,0x35406960b20227c3a788400f6421504b98a1314a622dc1be8a6316e224b87040e931d302e3865f0b4616562df844c0dcd1dc4330c45e0ce4⟩,
⟨3763,0x37ae08103880f006002d0100044010005,6,0x36400fe030e012004a0d00⟩,
⟨2259,0x1b50d91eb23537a6e07e83e41d40d806082dc1620a004f827410e08103b01c80d404101f00f00740280130080022008,28,0xd92070808181d3085c3acc7040e98172015a85c5037d10a817403eb88d319c817905bf00191a003b8866184f40bbc17742ee08bc⟩,
⟨2259,0xda86c8f591a9bd3703e41d40d806082dc1620a004f827410e08103b01c80d404101f00f00740280130080022008,26,0x4500973142c298c5b8892e1c4c382074c0c70171432f85a30b2b10a81f5c2e985cf10a2234c5bf0898198617782ee88bc⟩,
⟨2259,0x6d43647ac8d4de9bb34426707503601820b1050027c12008703901a808203c01d00a0038019,41,0xec1086e15a804a037d10a2099042a07d70ba21c742e905ce1008234c1d702a3054c0ac0155805400b2083c01b020b06c03ad8174852216fc2df403700191a1a35387710cc309e817782ee85dc⟩,
⟨3826,0x375626708003a817c0bc05d82e014009f04e821c0e204101e00c0032011,16,0x10a2173c1be83ae10a80aac7738054041e0ba42910b7d003234346a70ee2⟩,
⟨3829,0x36a1b2308003e41b00be05c02dc1640a9050027c134087,14,0x44508f212e638687040e98171c2b4c6578ca5116e2c7c45e08ca⟩,
⟨3830,0x36a1b2312505f82f00be05e02ec1640a004f826812c07f03c81c4082037,13,0x84014a8165870207be14261e483a785ca0a5814dc29405ce⟩,
⟨3831,0x1b50d9185e00f207603a01c4082038,5,0x7ba0f24154c2e505ce⟩,
⟨3829,0x6d4364624a08003a81b00be05e02ec1700b7054828013e09d04381c80e204101e00e006e014,21,0x9704c81e4828305351dee2080428837d10a83bd84020ef514c600646dc8dcd1dc4330c45e0b71⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨767,0x3647b21d6469b84ce0f207503601820b1050027c12008703901a808203c01d00a0038019,53,0xe261d3028585c70ce417142c7c42888040b9e17381d7085405563b9c02a020f04160d7877a8b710ad41f5c5908b0c160a2c0046504541d70234c76282ff0fbe202475c8ebc05d217902910b7e00dc00646868d4e1dc4330c27a05de0bba177045e0b7d⟩,
⟨767,0x6c8c1d40e006c03041620a004f824010e072035018008203c01d00a0038019,27,0x3bc810587d706c03ad85860eb80880115875f0ec51d921d9017f876c0ece2df85be876d0bc8330c3b48cc209e817782ee85dc⟩,
⟨767,0x1d40e006c02c414008703901a80c004101d0078038019,60,0x1c4c3a6050b0b8e19c82e2858f88511008173c2e707df075c21505b8880905560ac4773856a0ec8015010787d716423b241058b0c160a2c004650ec51d6c115075f038b071a0bfc2ee85de09e83af03b382e90a442df85be876d0bc80b5803b001900d404d86610d0d1a9c3b8866182ec⟩,
⟨2259,0x1b50d9184001fa0f907503601820be05e02dc1600a003901a808203c01c00dc040011,16,0x10a83b9c1170b8a0fae2e4065f0ce4070635387710cc31d2a38bc5558b7e⟩,
⟨3829,0x36a1b2308003e41e20d806082f81780b7058028012c037,8,0x18e0150065f0a141d2a38bc5558b7e⟩,
⟨2259,0xda86c8c4ce10007c83a81b00c105f02f01600a003901c40d404101e0064022005,15,0xeb82e7822e10a2234c1558054041e0ba42910b7d1a1a35387710cc3⟩,
⟨2259,0x1b50d91e9b84ce10007c83a81b00c105e02c014009f048021c0e406a02080f0050019,22,0x56f8b8e15822c7c46504541d703ad810588d30fae3bd429100191178385c74a8e2f15562a705bf0b7d⟩,
⟨3829,0x1babd646a6f4dc19e05f02a014009f04b01e40b204101f00f007403801900c005002000a0044010005,13,0x1d301f410a4027809404c8215038e85d2075c34006a70ee2⟩,
⟨3829,0xdd5eb23537a6e0cf02f81500a004f82580f205902080f807803a01c00c805002000a0044010005,4,0x85208ac1140ef5⟩,
⟨3829,0x1babda86c8f591a6ed36899c35019e05f02c014009f04381e408203c01d00a0032011,23,0x23d444a0eea11943bd431382a6055601f402a0059041e00d8174852200dc00647650d0d1dc422f05be8ec5⟩,
⟨3830,0xda86c8c3500c905c02c0152087,3,0x221444a0eea⟩,
⟨3832,0x6d436462670bc04601820790248104032005,11,0x1e482a482f405600f3c085007d05e400ec174806e⟩,
⟨3829,0x1babda86c8f591a6e13386a033c0be05802a014009f048021c0f204101e00e8050019,6,0x75b020b1d703bd422a0456⟩,
⟨3829,0x3647ac8d37099c2000f207503601820b0050027c13a09004381c80d404101e00e8050019,37,0x5ce0fae0eb8116892605560150107820b1d6c3ae075f06271dec3bd477c080411a6385c7018e2f1c5a2aac54102e916fc00647650d0d1a9c36e47710cc315382df43ef8809⟩,
⟨2259,0x1b50d91e9b84ce10007c83a81b00c105802a414009f048021c0e406a02080f0050019,10,0x70d0e9811902e3856d8baa163e234c5bf0b7d⟩,
⟨3829,0x6c8f591a6e13384001e40ea07003601820b0050027c12008703901a808203c01d00a0038019,41,0x3ae0ba408a042a048911662aac7178e171c2a3bd83138ef81008234c1558054041e115075f020b1d700d781b00ef51d723af01748b7e00323b286868d4e1b723b886618a9c11782df43ef8809⟩,
⟨3814,0xd91e9b82020f9075030415009003901a808203c01d00dc050019,7,0x82c75b020f1d703b9822a02e9⟩,
⟨3833,0x375610107c83040e204101e00dc032011,4,0x1dc608b810782e9⟩,
⟨3834,0x1bd7da86c8f539a6d0d403a01700b0054821c0fa071,7,0x1e580538ad30c4e232077b0019⟩,
⟨3835,0x6f5f6a1b23d646a6c33c0be050027c12c08704001fc0fa07102480f806e030,14,0x44f869612ec18b83a784d80a4e19083df0792014e00646d60dcd⟩,
⟨3836,0x1b50d926c8f58e19e0bf03e41c00d805f02dc1600a9053028013e09d04b022010007f03e81d80e2064030015807c037,13,0x72214c81bec5098730170a1d3c2cb08f40a4e1ef83cb0792⟩,
⟨3836,0x6d43649b23d4d86782fc0f9070036017c0b705802a414009f04e822010e08003f81f40ec071032018007c037,12,0x113e25d834b074f0d42149c77e07920ed222f04650ec9⟩,
⟨3837,0xdebed436461b607c82f81700b705302580fa06501e00e0028005,8,0x142c14385c38264194a1e9c04b87a8⟩,
⟨3814,0x1b2307c83c81d40e006c03041600a004f824010e072035018008203c01d00a0038019,52,0x1df80d7829b07921dfa22503138efb1c42380c70a8efa1d8a138075f0eb81d6c082c77c8b1f11943b9829408540fae21445e68bc917983ae475e02e90a442df803700191d9437347710cc3153822f05be87df1012215c77a876919841db42f20767⟩,
⟨3835,0x1a6e13385002300a8048020008203c01d00a0032005,12,0x85208ac11403ae05560150107820b1d6c3ae022a02e9⟩,
⟨3836,0x4ce14008c02000e204101e0064022005,6,0x1d702ab045c015010782e9⟩,
⟨3837,0x6d436461c80cf05f82f017007403601920be050027c12c08804382000fe079038810406e030,7,0x228847f09760d981d3c268852c⟩,
⟨3837,0x1babda86c8f539a6e13384041b00c105802a414009f048021c0f207102080f0074019,41,0x9704c81e4828305351dee20804288bce10a83bf47218e031c32385477b08941dd4189c2700ebe1d703ad81058efc05d214885bf006e1a9c36b06e68a9c11782df442b8ef81b7234347710019⟩,
⟨3838,0x1a6c0a0024010004101f00f0074019,8,0x75c08b4107820b1d6c3ae075f02e9⟩,
⟨3839,0xdebed4364626704001fc0fa07603a01c80d406902b015008203c01d0064022005,24,0xb2c1ee439807920488025c0b28264045608a015303ae00a8083c1748b7d008401a00370d0d1a9c37342940522⟩,
⟨3840,0x1b24d7a87d836c17e09b03f81f00e005f02e016e0a604b02000fe07d03b01a40ce06001f00e006e016,11,0x31a46328722142c1cc0287059605061ee421007c7⟩,
⟨3841,0x6c935ea1a90be03c81d40e006c032411008704001fc0fa07403481940c003c,9,0x7220e6031782c185e90c021e703d407d5⟩,
⟨3814,0xd9183c81d40e006c03041600a004f824010e072035018008203c01d00a0038019,65,0xa6414261c883a787300b2216583dc87921e020d781058eff1c06385417e8ef611283b243138ec51dfc0be817b85510aa614dc294082010a821445e58bca0fae3bf477d8ef810083b9842b8ef50fbe202475c8ebc0ece0ba42910b7e00323b283b48cc21a1a35386dc8dc61b9a3b886618a9c11782df43b685e4⟩,
⟨3814,0x6c8c1d40e006c03041600a004f824010e072035018008203c01d00a0038019,34,0x42b8efe15560aac71680541c422a081058a1606c03ad84650eb808ac3af87628ec90ec82ddc66e0ee611782a705bf0b7d0eda179000c8cc21a1a35387710cc3⟩,
⟨3829,0x34dd9d102080e8062011,3,0x11f41158228⟩,
⟨1484,0x6d4364610007c83a81b00c105e02dc1600a9050025810e08103901a8082037,15,0x23205688e1a12523a605700c70170015145a405cc163e2df844c08ca⟩,
⟨1484,0x1b50d91ea734da26708003a81c00d806082f01600a9050025810e08103901a8082019,18,0x7180e1815583bd842a06270ba43be040205cc0a442df85be80191a1a36e47710cc3⟩,
⟨1484,0xda86c8f539a6d13383a81c00d806082f01600a9050025810e08103901a8082019,2,0x42b85cc⟩,
⟨767,0xea070036014008703901a80c004101d0078038019,40,0xb980eb877a87df10120aac158876400a8083c7648a8204163b141b00eb608a83af81c5838d1dcc0bfc75e076705d21db42f202d600ec006403501361d941da46610d0d1a9c3b8866182ec⟩,
⟨1484,0x6eaf6fdb51d37099c1d40c1058828013e09d04381ac08203c01d00a0032011,15,0x3bc83fd856a08581fa42ef04f41d882df821484ce09562a705be8a82⟩,
⟨3814,0x8743f01a808003e41e40ea06c02f81700b705802a412c087,8,0x11902c6450a8c9e170e285c4650e21⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3835,0x3757b7dd4e04001e40ea06c030417c0bc05b82c01520a004b021c0e406b02080dc040019,21,0x89411e2189c45a807d0a5a200c7730e951c2e38bc7168aab05d22df800c8d0d1b9a3b883f788ca⟩,
⟨106,0x7503801b00a004381c80c004101d0078038019,55,0x2f2c42a07fb0b2c3bf042b8efb0b980ac01558054041e2024541020b0ec822f054e03601d6c3b241c68eb81d8a1e4821487ed0fde1f983f187bd0f42133825582ff1b9a35386868eca1dc41da46618cc21db20bb009b006a0ece14885be876d0bc80b5803b0019⟩,
⟨310,0x49421001e00e804001e00e805002200c,6,0x194017b02f005dc6888d17⟩,
⟨748,0x6df3643a9a07803a81b00cf054829812c08e04381a80a2011,14,0x71f88fe0188166046a08940c5208d03ec87de1dae006c00c86cc⟩,
⟨767,0x6f5c49407202080e806e01e00e8064022005,18,0x689824706501b9c14c017b02f005dc02d805400b23468686806800dc0b401b48047⟩,
⟨1484,0x6eab643a9a12504001e40ea06c030417c0bc05c02c01520a6050027c12c08e04381c80d40380100074032011,19,0x342403e8d160c5205dc77a0eef12e63a5470b8e031c5e38b4555806e008e00643ef0808⟩,
⟨747,0x1b2207503801b00a004381c80d406002080e803c019,58,0xbb817a1a2a35306a48efe10ae173058602ec1010125077104d005fe130824b80b50d3023280ea81f208ac03e807f02eb19ee33f409b022d008e00d810588bc15383ad81c68eb81d7c3b1476487650ed01db0174852216fc2df43b685e405ac01d800d806e00320b401b4806a⟩,
⟨748,0x3757b50d91eb234859d113383041760b105481c408203f0140074032005,37,0xac215a62e80333079610a23ba83a284a6095012b0313817c030e00ec01e0035085a042026102ab00dc3b286868d1a1d8a3af82ee08541dce13d06a70ee206d20b4029102e9⟩,
⟨748,0x1b50d91eb234dd9d113383a81b00c105f02c414c09603901a808203a0140074032005,35,0x389874c0a16171c33905c50b1f10a220102e785ce075c0bb042a0b711dce15a83eb8b2116182c1458005de09e83b10174852216fc2df416803691a9c3b886618454⟩,
⟨1484,0x36a1b23d4e69bb3a226708003a81b00c1058028013e09004381c80d404101d00a003a019,34,0x1a0097302f02278026892f09122aac7178e031c2e385477b062700fa201046982e90bc82df844c006e00320b401b48d0d1a343b886618ebe08a82a7045e0b7d⟩,
⟨718,0x7503801b00a004381c80d406002080e803c019,80,0x68005e0509804f0e9e09902c882a60f723c003c90f0105fa154c2a88e8d1c42380c29b85281040385442a08511dec22505e58bca0c4e1f5c03e8efd10080ecc42b85cc05d81f7c40487641d92232876288bc1538115075f038b1d703ad810582ff1b9a37186dc8d411a3434347650ee20ed20b386618cc205d63af03b382e90a442df85be876d0bc80b5803b006e00320b401b4806a⟩,
⟨106,0x3a81c00d8050021c0e406002080e803c019,20,0x1dc40bfc661820b0ed03ad87648eb81d8a1fb43f782ce00d41d9c291076d0bc80b5803b0019⟩,
⟨718,0xd9103800e6060,9,0x6d418d23178390876a0de01c2c3978819⟩,
⟨747,0x3757b51d36099c1d40c1058828013e09d04381d80d404101d00a0032011,30,0x26788541d6a0df442884b30b0e161877907db14c62dc458604400bbc17905bf0a9c117808b422b02ab054601506868ee200322df42910a82⟩,
⟨748,0xda8e9b038217807e83c81d40c105b82c015c0a004f827410e07603a01a8082028,14,0x41805cb1dda1f543ed8301124c2df854e08bc0fbe232822b0a82⟩,
⟨769,0x6eaf6a3a6c07903a81820b0050027410e07603a01a80c005602080f807a03a014009803c011,24,0x99e3bb042a07db179c2f2855582ec09a0214425985870b0c2df854e038d1d7c2df43b685e4045a36e47710a82⟩,
⟨747,0xdd5ed474d80f2075030414009d048021c0ec07403501800ac04101d00c803c019,37,0x5cf10a21f6c176092609a02aac23f085701283bf8132030105d62a081748b7e00dc2a701c68d4e1b72022415582a300a83434771020b1d6c3ae075f001916fa14883b685e4⟩,
⟨106,0x1d40e006c028010e06002080e803c019,88,0x10a2173c5d007db14a82dc4586044010a82aac2c80e2d06fc380c7020d89092825cc68784d003c607540f9032802cc215c04a00fa01fc05e00bb81361dfc0990023836906c00bac155845600a802246e68d4e1a3434346800ee20f24330c167022d041e00d810588bc15383ad81c68eb81d7c3b14764875110341f802860810101e20383f287c40f4a204c397870b00d401b8021001905d214885bf0b7d0eda179016b0076⟩,
⟨747,0x1bd713380f40700300148080032008,9,0x2a3024004201fc827c0a442df46868d34⟩,
⟨748,0x6f5c12603801b80c005e0290100064010004,8,0x4f20b500900004081605c06868d34⟩,
⟨748,0xdebe9b010c03a01c00dc0600290100064010004,9,0xee024000101f8816f08fc0bb04350d34⟩,
⟨769,0x6f5f6a1b24cbb099c1c008603000e80700300148080032011,17,0x27902400b50077000913b21d647648ec505d80214175813e0a440b4c6868d34⟩,
⟨717,0x36a1b23d3603a81820b7058828013a09603b01c808203d01d00a004c01e,13,0x2cd071a12cc75f05e409e8177025005850b0e21442c30cc3⟩,
⟨717,0x7503801b00c1058828013a086039018008203d01d00a003c017,44,0x71a24d424408610eb23b2476282cd1c103a605c70ce4163e201077802a305600ac43b3852216fc2df43b685e41dc41f7c40487540bbc17743eb8b0c05aa3ba0661027c0a160fe42c504a010a2161866182d3⟩,
⟨893,0x32ec0ea07003601620a004e81c80c004101e80e803c019,35,0x3b24762875908fc27640b800090006001c068010800a80b34250027c1a1a0948180820f041601d827a07df10121d507740ee219863308169806a0eda179016b02e9⟩,
⟨1072,0x3757b50d91e9b84ce0d806082c41520a004802180e407102080f007402800f0064022005,35,0x2e805298b7108600e34433886f1d262e386720b1f10a220102e785ce1d660ac477e0054006c2df85be8d0d0bbc17742ee0b0510a83b9c27a0d4e1dc4083c29102e9⟩,
⟨1484,0x69b01fe0be05e02b81580a004e824010c01e,13,0x96412a627ac4a00dfd1bb4219c4ee09da13be0e344350ebe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨893,0x19a207503801b00b105001c80c004101d0078038019,64,0x206037011d0696154a25dc7018dfd12800e341408b21021015a807280d0126424c449d8936001221884ec87591d923b142e6043010a83b9c1be87d716182c1458002d50602083c10583601d6c1d9c17485220eda179003b07691a0034346a70ee219861f7c40487541dd03308169806a09e817742ee02d6⟩,
⟨124,0xdebe9bb3a2267060824008203d01d00c0052019,16,0x205c009f047d05a80bac03e03ca094009f075b8eb91d780ba42910d0d⟩,
⟨1072,0x34dd9d1078830417c0b1050027c13a096049024010c03a,13,0x98e10ca284c4b98de11c082174531893b0ad42c845958b46⟩,
⟨2259,0xd37674425010007c83d81b009204300e807003701800b0052008,8,0xfaa31c00950e980816218423e8488⟩,
⟨2259,0xdd5ed43647a6ece8899c2000f906c024810c07102080f007403801800a4040008,15,0x1e48238040e024804801f888d317142150773852216fa34d06a70ee2⟩,
⟨1072,0x33a20ea07003601820b1050027c120086039018008203a0148070032011,43,0x218474c093b18e015a829e8b21086032f85958b460fae234c1af0301027c083c75c8ebc05d214885be85de0bba1d647648ec51d7c201017287df10121d507740cc200f813d07710cc305a61db42f20767⟩,
⟨2259,0x34dc092048004000c004,6,0xba800100123adc75c8ebc⟩,
⟨1072,0x19d107503801b00c1058828013e09004301c80c004101d00a4038019,34,0x24403f110c404800f980ee01a803884698430010a01f075b8eb91d781d9c17485220eda179069a0ee219861f7c40487541dd013d03ac8ec91d8a3af866102d3⟩,
⟨717,0x1f60ea07003601760b105002740e406002080f407402800f006402200a,22,0x3910253049c000c0680b9d0210015042882cd0b0c09f017482d6198434347710cc305a601a849d820f⟩,
⟨717,0xce883a81c00d8058828013a09a039018008203a0140078032011,56,0x36a25180c3874507fc1ce42c184ac08fa13081d705cf10a22e8042a0ee7059a083c17485221a9c37187710cc309e81f5c5860ee802ea21886fe885c108029582ee085f12761d647648ec51d7c2dc45be876d0bba15a85908b0516000b5466102d300d41d9c2f202d6⟩,
⟨717,0x7503801b00b105001c80c004101d0078038019,32,0x11a6038803401f3059a298c1af09d910c424ec2b50b21160a2c0016a84300eb23b247628ebe07163ae01be8eb71d723af03b382d600ec3308169806a⟩,
⟨748,0x3757b50d9203e41c00c1058028010c06002080e806002900f0070032011,35,0x15a85908939127624e842e07591c5a3b245558ec515380bb0541038b1d703b8c042835e1d6c0bac180813e041e3ae475e076705d214885bf0b7d0eda17901698ee2⟩,
⟨124,0x1babda86c901c00c10580280120086039018008203a0148078038019,33,0x48807e2218809001f301dc035007108d30eb23b240428ec500f83af875c0eb604160bb040202e5010c3adc75c8ebc0ece0ba4291076d0bc80b4c69a0ee2⟩,
⟨748,0x36a1b2313383a81820b0050027c13a08603c81c80d404101e8064022005,37,0x1b5128003e84ed01f210b825cc49a8dfe10de380c7170e2d15562f283eb8ef005600ac402a003616fc34006868ee2041e2a0813e050b07f2162827188510b0c330c54e0b7d⟩,
⟨769,0x8c00e006e02000c8050022007,3,0x42007280d0⟩,
⟨893,0xd9265d81c006001d00b000c004,9,0xec51d9211f83ac817013b200080048252⟩,
⟨748,0x6d4364626707503601820b0054828013e09d04301c80d404101e8064022005,10,0x4020ef305d82a705bf0b7d150421442c30cc3⟩,
⟨748,0x33440ea0700360140072030010407a03a00f0070032011,36,0xeb2276476488621d8a122075f038d05d80df418084a004f81d9c17485220eda17906868ee205aa01f016687df10121d507740cc300ec0b5866102d300d4083c75b0360⟩,
⟨893,0x34dc14006082f81780b8058028013e096045810407c03c01d00e0040011,14,0x25d8493045608a01d70857155638b4701856a126a24e449d893a⟩,
⟨893,0xd92668828011808803801820b0050027c120086030010407803a00e0064022005,34,0xf9097301f4380c0da8e2d06b42aac42b8efe045a3b14764875913b4277c4ec886206fa0aac1588054006c1d9c1748b7e041e3ad8541036015382df43b685e4⟩,
⟨1072,0x6d43646101075030416e07403901a808203c01c00dc060020,14,0x3eb8bcb1dee2150402052a0a503b8c1d70d4e1b723b886618857⟩,
⟨2754,0x36a1b23d37668b2900ea06082f816e0b005002180e406a02080f007403700e0064022004,23,0x12ec249822b045010c01ad0281050015a81808931127224ec49d0936001221881748b7e1a1a3b88661820f⟩,
⟨3763,0x334410006082f81700b0050027c13409604a024010c01c,18,0x594895310ca25904c709eb142625cc6ff0ddb1bc0380c7170e2d06b42aac5410360⟩,
⟨893,0x19a207503801820b0050027c120086039018008203c01d0070032011,42,0xb7800208fc0c0426102801dfc10c042b8eb3045a3b14764875913b827684ef89d915840df454e076705d214885bf0b7d0eda17906800d0d1a9c3b8866187df10121d507740cc205a6083c1290eb6⟩,
⟨748,0x19a207503801b00a0039018008203a00f0070032011,22,0x590856a127224ec49d086213b21d647648ec51d7c0e341be82ec1d6c1d9c16b007619840b4c03502cd⟩,
⟨893,0x6d43647a6ece883a81b00c105f02e01600a9050024810c072035010407a03a,21,0xef00fae20a05e50aab100838b4779885c10a212202c304a00b1a16281fc850b04f817907710cc3⟩,
⟨1072,0xd37674411603a,5,0xb210ad424e449d893a⟩,
⟨124,0x7503801b00a0039018008203a00f0070032011,57,0xef710401f5c4288bcb179c2150295052810080eb81d9885715562a081af0e2d13b22170431043006fa1d647648ec515383bd475f038b1d700bb01078eb91d781d9c174852216fc2df43b685e41a9c36e477102d500f80b343ef88090ea83ba0661807605ac3308169806a⟩,
⟨717,0x6c901c00900430180074010,18,0x80e200d007cc0ba87591d92218876284301d7c3ae075b020b1d6e3ae475e0767⟩,
⟨118,0x1d40e006c02800e406002080e803c019,20,0x9b80c0417f827100f80ba4291076d0bc80b586868d1a1dc4330c10782cd19840b4c0350076⟩,
⟨106,0xea070036014006002080e803c019,16,0xda81c884f189e413c421a87628ec90ea21cbc38586f000ec3308169806a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨118,0x460182071035018008203e01e00c005c02900f0064022005,39,0x79c05a813009aa040811a07a308e0180c31086de0b9c173c1d70da81a94360067f0d5f19e81ba46998d301a6434b803d006105460a6002a005905d214885be876d0bc8006c1078036⟩,
⟨124,0x1b2207503801820b1039018008203b00f0064022005,36,0xf3c1e4409200881a6201ec68500760fb21f784040ee2012601ac21705791d863b1476487650ed03b5c3b602e9093e13102b9856c0a4c14883b685e400dc083c01b04f4⟩,
⟨748,0x6b2353619e08803fc17c0a004f82580e20300100044018008,7,0x2a944bb069603e408e807d00fe⟩,
⟨893,0x6f5f591a9b12507f033810007e83d01780a004e80f807803b019004401a005,9,0x30910800d005d20946150e199802481b5⟩,
⟨1160,0xea07003601620a004e81c80c004100f0064022005,61,0x2ec071a0ac4216837d1d4038087040e941d302e405c50ce410061d9042888541d9217382e78ee71d8a1f5c761842c085c0eb802a006b1a9c34346800ee20ed2330c6610ed900f817742ef04f41d881d9c1748b7e16fa127c26205730a1415b0293006a0a441db42f2006e041e00d854102d6⟩,
⟨118,0xdd56c842300f207503601820be05e02c0140072035018008203e01e00c005c02900f0064022005,32,0x194832cc6548b8e1d2a38bc4010aab0e3a215c1d70d4a104834c003d00610fb20a8c03b005400b23b5c174852216fc2df43b685e40fc2083c3ef0808⟩,
⟨118,0xdd56c881d40e006c028013a072030010406002900f0064022005,34,0x3cf079102480220698807b1a1401d8049876c05d213102b605260a44083c01b0a8209102a701c68ebe1d8a3b243b40b7d0eda179016b07de10101d942b9806a⟩,
⟨2754,0x37adbaadd4edef4d80f207883a81820b7058028013e09d04381d80e405902b010407c03b01800a0040019,29,0x72a0b0416501220dc11b8e208017b85741a9435246a4080210a621401d70bc917962f2842b8aab124c0ba45bf056c00d000645410a9c⟩,
⟨3820,0x3755b7bda76c8753410007903a81b00c105f02f016e0b0054829814009604381c80b2019,11,0xbc840106291dcc3bbc74a8e171c5e38b45558b7e⟩,
⟨3826,0x37adba912508142020f906081d807c03c01d80c803c01c,13,0x317066e0d002ca03030ae8214c4280bcd1798215c6e38d0e⟩,
⟨2754,0xdeb6eab643a9a13384601e40ea06c03041600a004e821c0e404101d80c806002800f0070032011,51,0x16582b807be10a61e445e702420b943bc417b88021de436d46e38d4a1a900eb842b8eec0fb22b08158029800a8016476b82e90bc815b029305220fc201a000c880c041e2a0854e08bc071a3af83ef08080ae610ac24f843b16fa3b0c76284c4⟩,
⟨3828,0xdd56def69ba6c07903a81b00c105b82c01520a004f827410e08103901a8082028,16,0x1004173877307d91d2a385c4930e2f1c5a2aac42b8b7e15042a7045e0808⟩,
⟨118,0xdd56c881d40e006c028013a087039018008203000f0070032011,34,0x6848ac21a9435381d70ef4085601d876b82e916fa127c262050a0ad81498291076d0bc80b583f0857300d41db0107848800321d94761838d1d7c3b147648768⟩,
⟨2754,0xd916bcc4940e004f827413608003f81f40ec07403000f807803b,12,0xe5416502c10dc81b801c84182030314c80d002850574⟩,
⟨2754,0x1bd6d916bcc4942240e406782020fe07e03c41d40e006c032417c0bc05802a414009f04e821c10007903b01c80c005602a00f807803b,42,0xc5064d0cea090c6b481b50cd037204a48ad118a0300c36606040b2824ac47f08fb0d301d3c44f08a2113e284c4b98ac2104015d042988500af42260034001910181db03b408bc16fa1db444a0b15⟩,
⟨3828,0x1bd7d916bcc4940e004f827413607d03000f807803b,6,0x2b78721061229901a0050a⟩,
⟨3835,0xe404401d00d8064823c1100870100044018008,5,0x6cc11fc03ec45101f2⟩,
⟨3837,0x21d07f03801920be053028013e09d04b0238110087,11,0x30d046a0bf914c803104bb0973003600647018e69⟩,
⟨2754,0xda76c8849411808083f81f80f107503801b00be05e02c01520a6050027c13a08704001e40e406002080ec032011,43,0x25245688c50036a24ac47f0efb113c228877e8d001584390c7018e171c32385458a88941dde18a415802fa05ee0bf803e805400b21db0174857a0ad814982910898041e00d800c8ec90ed022f05be876d⟩,
⟨118,0x6eab6440ea070036014009d04381c80c004100f0070032011,63,0x1a941bf070009ec15442cb05940a6e20802ba0db71b10371c42988501a12342c6838d0d158420085e48bcb17942aac49307d9087608b8117822409d201d83ef08081dae0ba45bf04c40a1415b029305220fc215cc035080c0ed82a0824400190eca3b0c54e038d1d7c3b14764876816fa1db42f202d6⟩,
⟨2754,0x3757b21d4d088443a1a807c03c81e00ea05f02f01700b705802a414c0a004f827410e08103c01c80d404101e00e006e0300140080022008,27,0x25105448a08036a25c807f088a0468113031488b51dde214442a07de0b9e3b9c40187d6115c3b1445e0d001a9c3b887018dfe⟩,
⟨2754,0x6eaf643a9a13383c81d40d806082c014009f04e821c0e406a02080f807803001700b0032011,36,0x1dde18a43ed007d0b9c2b087730e951c2e24987170e2f1c5a2aac42b843b08560eb803582e90a442df8037020f006c006454108091d863b1454e08bc16fa34346a70ee2⟩,
⟨3839,0x6c874d810007903a81b00c105b82c01520a004f827410e07803901c00d4028,12,0x1dcc1f5874a8e17124c38bc7168aab16fc2a0854e08bc⟩,
⟨3840,0x6eac49410107c8304100076030015807c03c01d80c803c01c,17,0xd891a1e0df818b86a5066e0d002cb0594061215d042a0851179a2f306e68ee2⟩,
⟨3839,0x6eaf643a6c12503c81d40d806082c01520a004e821c10007803b01c80e006002b00f807803b01900a003c01c,25,0xd891a1e0df818b86a5066e0d002cb0594061215d042a085117962f283eb0f001dfe2df43b68573071a3af86e68ee2⟩,
⟨3841,0x6dfb643a6c0e083c81d40c906082dc1600a9053028013e09d04381c00d4028,5,0xeef0fb4385c4930e2f⟩,
⟨3828,0x6f5f645af3125072033c0e807003601920be050027c13a08804381f40f206001f00f00760380100050022008,12,0x1df6013c4b982641de82080285001911782df43b68d00⟩,
⟨3842,0x3757b7ed916bcc49410107803a81c00d806483041600a9053028013e09d04381e40e006001f00f00760380100050022008,27,0x2f584d488fe11f6228844f8efd179c214477a0e5b1c86380c70c8e150b303bbc3ed076c0ae608f054e08bc16fa1db47710894⟩,
⟨118,0x36440ea070036014009d04381c80c004100f0070032011,60,0x1de8390c7018e191c2a23d44288b1517943c085558f01112818a417f007d1dfe10ec117022f044813a456102b00530015002c8d0d1dc401d854e038d1d7c3b0c76288091d921d943b4076c05d22df85be849f098815cc285056c0a4c01a8291076d0bc801b8107803615040b582440019⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2754,0x3757b21d4d099c1d40d806082c014009f04e821c0e406a02080f807803001700b0032011,26,0x50b043b16ee33707618ac21d8a0ac402a0d0d00d601b800c8e211c5a2aac42b83ae1a9c3b8810782e915042a705bf0b7d⟩,
⟨3828,0x3647a6c07903a81b00c105b82c014009f04e825810e08103901a8082028,17,0x5ce10081f5c773092608ac38b470b8e951c5e2aac42b8a8215382df83ef8809⟩,
⟨3839,0x37561f807c83601700b704081c408203c01c00dc060020,10,0x5c80ce41714214442a05cf1dce35387710857⟩,
⟨3841,0x1b50d9183e41d40d806082f81780b7058028012c08103901a808203c01c00dc060020,12,0x18e0150065f0a140fae3bfc6618e951c5e2aac42b8b7e⟩,
⟨2754,0x36460ea07003601820b0050027c13a08703901a80c004101f00f006403001700b0032011,56,0x16b832b060886cc0f2c03f804b804f0c4e214413287d700fa1c742e8871b0b9c20107808ef40fbe20243b20ec915843a287180aab10ae0eb8035876c05d214885bf006e041e00d85410eca0ed233086800d4e00b20ac415800541a1a3b88661801915382df43b685e4⟩,
⟨2580,0x1b2308003c81e20ea06c030417c0bc05b82c014009603c01c80d4037,12,0x18e0150065f0a140fbe200c4048ed91d2a38bc5558b7e⟩,
⟨2580,0xd9184001e20ea06c030417c0bc05b82c014009603c01c80d4037,11,0x1f7c4180ca5171e32e06570a141d2a38bc5558b7e⟩,
⟨3828,0x6c8c4940f107503601820be05e02c014009604001e00ec072030015807c03c01d80c803c01c,10,0x3ef883010083c0050a052216fa1db42b98cc3⟩,
⟨3842,0xda86c8c3820ff07e83c81b00c905f02dc14e0a004f827412c087,14,0x5ed89f7151231905040ca512e4234045008ae1c5c38c47018e2d⟩,
⟨3843,0x36a1b2311808b444a2210cf04001fe0fd07903c41d00d806482f81780b7050027c10e025,14,0x4568bdb18fc2e8c5640ba5195832c03cb009707fe22b800c8ea0⟩,
⟨893,0x1bd7da86c8f591a9b12508c045a22511087c036c19e08003fc1fa0f207883a01b00c905f02f01700b7058029814009f04e825810e07901f00f00760380190050022008,18,0x50b0ad919aa2b145d28b610c0832b0011879606fa1e9841202641e0600646ff0ea0⟩,
⟨3843,0x43a0f207883a81d20c9,3,0x32786098c11⟩,
⟨893,0x37afb50d91eb2353624a0e084001fe0fd07903c41d00d806482f81780b805b82c014009f04e825810e07901f00f00760380190050022008,11,0xdf47810e2f1c5c38c47190e031c4238b47450e30⟩,
⟨3842,0xdebed436461fc08003f41e20bc04001fc0f207603a00f807803b01c00c8028005,13,0x576174a16586560cb00f721e583c900970aa609906dc8dcd⟩,
⟨893,0x6eaf6a1b23d646a6c4941c108003f41e40f107403601920be05e02e016e0b0050027c13a09604382000f207601f00f00760380190050022008,19,0x20d463f084017462e9465607960f4c2090781085406fa15e800c8ee21d3238b47500e2e⟩,
⟨3844,0x1c107f83c81d00e506c032417c0a7050027c12c087,12,0x17b623ec4b908d1112622804570e2e1c0638b47208e2f⟩,
⟨1980,0x6dfb64622110e87c02000ff07903c41d80ea072832417c0ba058028013e09604381e40d20670100044018008,18,0x3de0c6117b625c80f900fb12521b305ab0b5c16c222604570d001dc4330c7018f03⟩,
⟨1980,0x1b7ed9187042000ff07903c41d40e506c032417c0ba058028013e09604381e40d20670100044018008,13,0x97b16ac22784948b380f783c1044c0e2e1d1438c07818e2d⟩,
⟨893,0x6c8f59024a08003c81e20ea06c030416e0b0050027c13a09604382000f2076039012007c03c01d80e00640280100050022008,33,0x5960ae821503de07b90f2c1e4804b804f0aa60990410085106fa3c0c3138ec50fbe249840485730af400647650db91b9a3b886618e2d15562a0854e0b7e⟩,
⟨893,0x1b2312504001e20ea07003601820b0050027c13a09604382000f2076039018009003e01e00ec0700280100050022008,20,0x8ac3b144650ec9142c1d905bb8cdc06fa38847168aab16fc1428541076919842a705be876d⟩,
⟨893,0x1d40e006c028013e09d04381c80c004100f0070032011,57,0x788048a1ee419b80970b2c1650184855304c815d0410085410a22f2c5e5037d05ee01f477a07d7045c08902748ac215380ba45be849f098815cc285056c0a4c01a8034006e041e00d854104881b72373402c82b10530148815800541a1a3b88661807600321db42f202d6⟩,
⟨1980,0x36a1b2313383e41d40d806082f01600a003901c40d404101e0064022005,16,0x17043c0442a0efc1dce08b8174852216fa083c6a702b100a834347710cc3⟩,
⟨2754,0x6a01d00b805802b41520a6,2,0x5688ac1⟩,
⟨3828,0x37afb50d91899c08203c0148064022005,3,0x21411202e9⟩,
⟨3841,0x3647a42ce8899c1e40ea06c03041780b005302800f0072035010407802e0160064022005,27,0x38685610e98092231c025e0545169028505e48cbe0fae1ef0401852216fc2df476c82b100a834342150ef40fbe20247710cc3⟩,
⟨3844,0x4ce14008c01e40e204101e0064022005,2,0x77e05ce⟩,
⟨3845,0x6eaf6a1b2308083c418207903b00f807803b01c00c8028005,16,0xf241ee404b85960aa609902ba082010a821445e58bca10ae36e46e68ee2⟩,
⟨3842,0x6f5f6a1b2312507f03f410007f03f41e20bc05682000fe07903b00f807803b01c00c8028005,9,0x83518fc21005d18ba510482cf0781057a⟩,
⟨118,0xea070036014009d04381c80c004100f0070032011,75,0x1e483dc80970b2c154c13205741040214478105d2125221505a40aac15563c143eb8f041c5e3a8074c8e171c2c385477b062700fa3c0421d042a1de81f7c40487641d923b1475f038d06fa0ac002a0dcd1b7235386868eca1dc41da46618cc200ec12205410ec40ece0ba45bf0b7d093e13102b9857a0a1415b0293006a0a441db42f202d6113001b800c820f⟩,
⟨893,0x6c8f4859d113383c81d40d8060828010e07803901a808203c01700b0032011,22,0x74b0e18171c23202f10adb17542c7c780880316fc3b64216842a08743bd03ef88091dc4330c00c8b7d⟩,
⟨118,0x7503801b00a004381c80c004100f0070032011,70,0x2cb07f90ae825e844f08510ba424bc5d38854155622cc7178e171c2a3c1477b07d70c4e3c1003e837d087410a821682b01de801503ef8dcd1a9c34344048eca1dc41d903b48cc319841da07648ec511782a7075f038b1d700d8003b020f1d883af03b382e916fc2df424f84c40ae614282b6052600d414883b685e405ac22600370019⟩,
⟨3842,0x1a4006082c412203b,3,0x15e04e089bf⟩,
⟨3846,0xd90e9b043a1f80d404001e40f007503601820be05b82c012c08703c01c80e006a02080dc064019,19,0x2e383ea882402260224049803a1a68343422b0ee21dcc20203eb07d91dae2df80370019⟩,
⟨3847,0x69003200b7058029c14009d048823810e03b,5,0x9560af023784670893⟩,
⟨3814,0x37adb21d3608743f01a808003c81d40d805f02e016e0b0053025810e07803901c40d405e02080f806e019,22,0x6e38d2e0a4e02202e807b110a62e1c5c50a1709d0115877307de1004202077107e1003220307618e21⟩,
⟨3848,0x37afb21d3607e02000f207503601820b703901c40d404101b80a4032005,6,0x43808408c811e41748d34⟩,
⟨3814,0x1b21d3604001e40f007503601820b7050027c13a09104381e00e404101d80dc064019,32,0x17f62854063044c11ea223022b0f081dcc3c1c783074f12ec37a874a8e171c0638c47178e2d15562df82b985260036006454e08bc150422687810ec3⟩,
⟨3846,0xdebed3b643a6c0fc03e41b00c105b82000fe07d03d010407c03701900a4032005,18,0x2cb07b910521e445c687d50f4e20900898089012600e823c8b7e00dc343469a0dcd⟩,
⟨3846,0x1b21d3603c81e00ea06c030416e0a004f827412208703c01c80e004101d80dc064019,38,0x47a826f111811587830f071bd23a5470b8e061c0a25cc1a003090ae821504288ee2179a2f3040407d60fb21f6876b85e40ae615b0293001910122a7045e089a1e043b0c42b8ee6⟩,
⟨3849,0x6d3b64220403e80f007003201800a4032005,7,0x1e443d3808804bc34b80370093⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3826,0x1bd6dd4ed3b64226708083e418207102080ec06402900f0070032005,21,0x25f1a5e1e9c0400791084a14d87790f0908c8024c17485e40ad81498291006e10a02f304298bcd⟩,
⟨3826,0xdeb6c874d826708083c81d40e0060828012208703c01c80e204101d8078038019,23,0x23d41378385111810ec22b0ef20fbc20084040ee216fa131028507e10ae6006440603601d703af87810ec3⟩,
⟨3850,0x1bd7d90e9b02020f207503040f0072038818008203b01900a4032005,39,0x15d02ca08540e00202031087de1afa1b7c3c88786084a2f34374846d0f3c022004000870106209008984640112024c01d047905d22df42b985260a441db42f2006e10ae343469a0dcd⟩,
⟨3851,0x10107c83c81d40e907202f81700b705902a414c096,5,0xe261946285858e8cc1⟩,
⟨3826,0x36440f007503801b00a004381e00e40600208078038019,51,0x25e80630cb217f632903ef08031e1615e05688ad9089c113047a8385111810ec22b0f0a1de43c18773076c0a442df826205730a14006c00c876506c02a7045e0b7d0eda179044d038d1e04082c75b0eb81d7c01d87618ec51d921da003502d6⟩,
⟨3846,0x1baad9087e036c10007903c41d40d805f02e016e0a604b01e00e406a,10,0x5c70ca9195e32905c38a170fbc200840407e1⟩,
⟨3852,0x1b21d4d04001e40f107503601820b7050027c13a09104381e00e404101d80dc064019,42,0x43f888d0c52026820707910fbc200c5c7079e0faa209008980891a6834347710f061e0e024c01d04791bd43a5471089261c6238bc7168aab05d22df82b9806e00322a7045e0a8211343c087618ec5⟩,
⟨3853,0x1bd7da76c874d80c105b82000fe07d03d010407c03701900a4032005,15,0x16583dc81290f221e9c0898089012600e823c82e900dc343469a0dcd⟩,
⟨3826,0x1b2207503801b00a004381e00e40600208078038019,57,0xb1c11ea3280446044d08ac3c347838de91c2e3818702897306800c242ba07de10a82144771080310042f245e58bca10ae3c30779050a0ad8149829107e10ae61db000c876506c02a7045e0b7d0eda179044d038d1e04082c75b0eb81d7c01d87618ec51d921da003502d6⟩,
⟨3852,0x1bd6d90892844219e08003c81d40be05e028013e09d04b023810e07903901c408203b01b80c8052019,37,0x97210a62a242938ba40f2221403d308201048210012f83031b8e34bc697008708c8024c174856c0a4c22b80370019101820cc750034012e61d3c4bb07de10103b882b985ce⟩,
⟨3852,0x37adb21d36092844221d0f406a02000f207803a817c0bc05c02c014c0a004f827412c09104381e40e404101d80dc064019,20,0x17f63000062044e11ea3bbc44604561e181f643ef08081dc43b5c2b9801b003222684198e03⟩,
⟨3854,0xdebec874d81f808003c81e00ea06c030416e07903901a808203701900a4032005,7,0x1e443d307da05c602247840809⟩,
⟨3852,0x1b21d3604001e40f007503601820b7050027c13a09104381e40e404101d80dc064019,30,0x5fd8a150188113047a888c08ac3c387860f071bd43a5473b8e171c6238b87178e2d155617905bf05730036006454e08bc150422687810ec3⟩,
⟨3854,0x1b4ed9083c81d408003c81c80e206a02080f807803701900a4032005,23,0xa5c38802830a6a10383c883ae0f4c36d86a5025f1a7634c46980d2f1a5c021c232047701260ba40370833⟩,
⟨3855,0x1b7cd90e9b01e40f007503801820b7050027412208704001e40e404101d80dc03c019,33,0x97a018c32c85fd857819482b44227044c11ea0e14446043b08ac3c383ec87de1dae2df826205730a1415b0293001b00322a7045e089a071a3af87810ec3⟩,
⟨3856,0x37afb7ed90899c1e00ea06082000f206a02080a4032005,14,0x3ed04770f22044c04e82e3012600e823c852216fa01b86868d34⟩,
⟨3855,0x6c8753426707903c01d40e006c030414009d048821c0f207202080ec03c019,57,0xc38186a25d8472897a1d0638146f30ca01dfa2c5031482f20e2020a05e70851104015e01320ad107fe1f54227044c11ea0e14446043b08ac3c406dc8ee210103c3c42b8f0c05d217902910b7e098815cc285056c00dc00644048a9c11782df444d038d1d7c3c087618ec5⟩,
⟨3857,0x30416e07903a01c80d404101e00dc0640290120064028008,10,0x3c4047108ec044c6978d0804c2097c1748479⟩,
⟨3858,0xdeb6c844941fc08003d01e40f107502f00f8079039019007c03c01d80e006e0320148090034008,16,0x60a34c04200122174a11d82070cac0f221e5442807de10103b882b9880c⟩,
⟨3858,0xd90e9b02000f207883a81820b7050027c13a09104381e40e404101d80dc064019,37,0x3c5022e020c38c81131a68343478907a6104020907888093007411e475009261c5c0d0055588a506000ba42f20b7e0ae615b0293006e00323ae075f0a9c11782a087810ec3⟩,
⟨3857,0xd9083f01e40ea06082dc0f2072035010407803701900a4032005,13,0x7de0f222020171885110a01e984100f11012600e8037080c⟩,
⟨3826,0xd9103a81c00d8050021c0e40600208078038019,43,0x37984728c9e189c2c7022708f5070a223021d84561e222f287890f0f1de43c0844d020b06c03ad81c68eb81d7c3b0c7628ec90eca1da03b6052216fc2df43b685e405ac13102b9850a0ad801a800c8076⟩,
⟨3858,0x37afb50d91899c0e204101e00a4032005,3,0x119004282e9⟩,
⟨3814,0x1b21d3604001e40f007503601820b7050027c13a08703c01c808203b01b80c8032010,5,0xeb604163ae07730ebe⟩,
⟨3834,0xdd5ed43647a9cd36e90b3a210007c83601820be05e02e014008703880b8058028,10,0x77d0e1710a238bc7798b1f155610a82168ee2⟩,
⟨3859,0xd2103041620a804880b8058028,4,0x97810d44e089bf⟩,
⟨3860,0x10e86401d40ba05b82c014e0a004e824411c087,6,0x4ab092911bc23384498898⟩,
⟨3814,0xd91ec87539a4208003c81e00ea07003601820b7050027c13a08703c01c808203b01b80a0032010,44,0xa4e17403d90854170e2e2850b8f140e9e25d86f50e951c42380c7188e2f1c5a2aac78988aa1134082c75b0eb81df43b9845e0a9c16fc127c262057a0a1414986e68ee21986200c76c87df10121f5c2b98a82⟩,
⟨3814,0x1b23d90ea734859ba08003c81e00ea07003601820b7050027410e07803901040760370140078032010,28,0x1c343a6047a8c70111815141058b1f1df43ad821d042a085a3af81c5838d1dcc2a085bf049f0988330c4018ed90fbe20243eb8573⟩,
⟨3861,0x6d43647a42cdd03e41e40e006c030416e0a004e021c05c02c0140078038010,8,0x115410a8105838b1d700d781b00eb9⟩,
⟨3862,0x11086401d40ba05b82c014e0a004e824411c087,6,0x4ab092a11bc23384498898⟩,
⟨3863,0xbf02000fe07a038819c07c037,3,0x16583df0536⟩,
⟨3814,0x3647b21d4e690b37426707903c01d40e006c030414008703c01c808203b00f0070032010,33,0x2640f4e025c3c90f170ae821504288bcd1798215c7730f151e241f5c1748b7d093e1310285056c0a4c148803700191b9a3b8866188031db21f7c4048573⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 6 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 6 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3864,0x1b50d9183e41e20ea07003601820a004381e00e406002080ec052019,61,0xb56125e2ec85c50aac1704049c41a056f10a413d839a06da048635f86be8ea51d3238c83108e931d301ee42360b8e0dd20a603c90824022004203cf0264078a13a427a0113012600e8042847905d22df85be857a0a1415b029305220eda179044c006800dc00646868d341dc4330c5e48cbe⟩,
⟨3865,0xd9184001e20ea06c03041780b7058028013e08703c01c80d4037,3,0x285045e0a9c⟩,
⟨3814,0xf207503801b00a004381e00e40600208078038019,45,0xc70170e3a586528e1811ee23d4446020b1d6c10e8215038b071a3c645410f1508583c6065f0bc91dcc1f7c40188090ed83b1075e07670a442df85be876d0bc80b5824f84c40ae601a803b0ed91d941da46610ef2⟩,
⟨3861,0x4001f20f607a03601820be05e02e01600a0,4,0x1c643a605558b90⟩,
⟨3866,0xdeb81f40ca03c01c00c8028005,3,0x9903d38097⟩,
⟨3814,0x7503801b00a004381e00e40600208078038019,55,0x3c1c50b0de91c463818702897306800c242ba085410a22f345e60f151e042268541020b11782a701b00eb6071a3ae075f0ec310603b143ef8ec9194a1d905bb8cdc19b632e06570ee616fc2df42b9850a0ad8149803505220eda179016b007619843b886618ef2⟩,
⟨3867,0x69081820b101700b0050010,6,0x78989bc04163ad875c042d⟩,
⟨3868,0x1b50d91ea734859d10d402e016008702400b8058028,4,0x1dec189c2150ebe⟩,
⟨2221,0x3647b21d4e69082000f207803a81c00d806082dc14009f04e821c0f207202401040760370140078032010,46,0x63089f7194a25704b00bd011b022b446f08e5018c3bf444686271e2825cc1c20f0c1134082c75b0eb81e3837a870b8e031c6238b87178e2d15562a085bf057a0a1422b800d80190fbe20242b98f1b0988127c54e08bc⟩,
⟨2221,0x6c8f643a9cd2166902000f207803a81c00d806082dc14009f04381e40e404802080ec06e02800f0070032010,35,0x30d045989761156235046a8e2f1cd2380c0620e171c2a2230313889a1e3810e82150ebe04163ae01af0360115a22f054e0b7e003600643ef88090ae63c6c262049f⟩,
⟨2221,0x6c8f643a9cd2166e84ce10007903c01d40e006c030414008703c81c808203b00f0070032010,49,0x85116721e5841009490b943bdc5688956104e24a42a1053c16902aac7178e211504082c70b8e1506c03ad878e042a07160e3445687d71d720ba42910b7e16fa15e844c0ef81b72343400c8f1b05ca1f7c40485731dc4330c262049f⟩,
⟨2227,0xda86c8f539a4208003c81e20ea06c030416e0a004f827410e04801700b0050010,18,0x43f888d04163ad875c0f031e38189c70b89261c6238bc7168aab15042df878d8a9c⟩,
⟨3852,0x3539a6e07883601600a004e021c09002e01600a0038010,12,0x10fc189c446042a1d7c082c75c035e06c03b1075c8ebc⟩,
⟨2221,0x1b23d90ea734dc26708003c81d40e006c030414008703c81c808203b00f0070032010,32,0x10fe082c70c88941dd4189c75b0f1c08543af81c5838d11663c304568ebc16fc2df477c0db91a1a006478d82e50fbe20242b98ee21986131024f8ec4⟩,
⟨2171,0x36a1b23d3667401d40e006082f816e0b0050027412c091047021c05001e,5,0x88c10f60e1422b0b7e⟩,
⟨2227,0x6d4364622408083a817c0ba05b82c014009f04e824411008703c81c4082037,20,0x192421504bd08ce0a5824ac3a7895612ec23787028de8113036e46e68ee21986215c45e089a⟩,
⟨3852,0x6eaf6a1b23d2102f016e0b0054029c14009d048823811008703c81c408203801b80b8058028,18,0x59c894810a2379c41008de1dee2b5c4ab0535086a1ec865284bc11a023386dc8ee2⟩,
⟨3869,0x1babda86c8f5edac711283601920c704e821c100079038810406e019,21,0x9f515122f6c50406d210a20be8378882010481c4077b87ba0a6a1ec865288d511b00ba46dc8ee2⟩,
⟨2227,0xda86c8f5edac7d2104041d40d806482f81780ba05c02dc1600a004f827412208703c81c408203701700b0050019,14,0x78600c61dec3c7470b88b3111a0ba400d80191986215c45e089a⟩,
⟨2171,0x1b23d90ebdb539a4213384041e40f007503801b00c1058028013e09d048821c0f207202080ec03c019,27,0x21ec75f062711663b24787889a0a442df824f84c40af40b9477c07df101236e46868ee2198600642f185e20fae15cc45e0b7d⟩,
⟨2227,0x1babda86c8c43a10107003241820a6050027c13a096047022010e0790388104070037,14,0x77b88200a6a21443d90bce11b03bf4062001b003236e477105e3⟩,
⟨2171,0xd91ec875eda9cd21099c2020f207803a81c00d8060828013e09d04381e40e404101d8078032010,41,0xbd6135223f847d88a2113e22cc72d8e431c32385444a0eea0c4e3c7021d042a1d7c3ae075b020b10f60ba42910b7e1df036e468680191e360b943ef88091dc4330c262049f0fae15cc45e0b7d⟩,
⟨2171,0x1b23d90ebdb539a42cd2099c2020f207803a81c00d8060828013e08703c81c808203b00f0070032010,33,0x92712e622ac6fb8e031c2a226878e020b1d700d781b0087b117817905bf0b7d0af4226077c0db91a1a006478d82e50fbe20242b98ee21986131024f85e3⟩,
⟨2227,0x36a1b23d646a6c46021d0c803a81920be05c02dc1600a9053028012c091047021c1000790388104070037,26,0x56407f510481adc77b86a70f7414d434b0a150f6432945e806cc11a8236047280c4003600646d60db91dc4330c7750894⟩,
⟨170,0x37ae079038819409a005,3,0x2a83ce87a6⟩,
⟨2171,0xf207803a81c00d8050021c0e40600208078038019,75,0x1b486348c5e0e441cb878b852c10a82f3842882fa0de2208038802e81dee1ee829a8792015419984740dea1d92082c70c88940c4e3b141b00eb61e3810a875f038b071a21ec3eb8eb91d780ba45bf0b7d0a4c14883b58dcd1df036e468680191e360b943ef88090ae63b8866184c4093e3b1042b88ad1dcc3b283b48cc21de401d8035076d0bc80b583b3876c⟩,
⟨2171,0x7903a81c00d8050021c0e40600208078038019,29,0x53710a83c145e5887b115a1f7c404876c0ece0ba42b9850a0ad8149803505220eda179016b006e003201d86618eca0ed233087790ee6⟩,
⟨2221,0x34d80f307503801820b7058028013a09104380b805001e,12,0x115223d4478888c070a10ec22b0b7e1d862a701c68ebe⟩,
⟨118,0x3a81c00d8050021c0e40600208078038019,38,0x23c0113012600e823c88ad1e04082c1b00eb61d703af87618ec51d921d9065c0cae10f63b9869a0d0d1dc4330c6610ef200ec14885be876d0bc80b5826207e00ae601a80370019⟩,
⟨124,0xd9103a81c00c105881c80c004101d8078032005,10,0x1058f0200f83b0c75b0eb81d7c3b147648768⟩,
⟨2171,0x6d3b64211907003040d404101800b805202000c8030010005,10,0x3c880880c0634c400f007b1a1434200370093⟩,
⟨2171,0xd90899c1e40ea07003040e406a02080f005c02900e8064022005,26,0xbd8d1504841ba46978d2e00f40184151829800a8016443d87de10103b88035822405d214885be806800dc0b4001b0047⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 6 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 6 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2221,0xda76c842000f907403601700b705802a414c088,7,0x31c074b0b871c30329047a88f7⟩,
⟨3814,0x3755b21d4d04001e40f007503601700b705802a414c08703c01c80d404101e0074032011,34,0x12286e7011a01640bd805b1a12345467e8cfc19f603f811a0629112822b411707d90fbc3bac401080806003b5c3f0806800dc0b4075c0ebe1d8a00d80238019⟩,
⟨3826,0x6f5f6440e0030010407803700e8064022005,17,0x6d418d2317837382980e4205ec02d805400b2015868d0d0d00dc0b403b50047⟩,
⟨3814,0xdd56c875340f207803a81b00b805b82c01520a604381e00e406a02080f807802e00f0074032011,26,0x5a823a01f4040067e8cf41a9635201d7022e10ae1f647730ed705d2006c1680eb61d703af8762823c006c011c00c8808⟩,
⟨3852,0x10007c83a01b00bd05c02c01520a6,6,0x70d0e9815822e3856d8baa⟩,
⟨3814,0x1b2207503801b00a004381e00e40600208078032011,41,0xf061d2a38847178e2d15563c305e48ee61dd620087710ef20876115843d8b7e098815b029305220fc215cc3b600760eca3b0c54e08bc071a3af87628ec90ed02df43b685e400f8006403502d6⟩,
⟨3855,0x6f5b7521f808003e41b00c105b81c40d404101e00dc05c0290130080032005,12,0x10a62e287738b901a942090698007a01000ba45bf0464⟩,
⟨3855,0xdd56c874d81f808003c81e00ea07003601820b703c01c80d404101e00dc05c0290100064014005,21,0xb90170e20903d880ac081c3c3c78407d90fbc20084040ed70bc82df83f0801b00dc203001d0093⟩,
⟨3848,0xd90e9b02000f207803a81c00d806082dc1600a004e024410e07803901a808203c01b80c805c029010007803200a,21,0xb8e0faa20903eb011301123c2069a0d0d1dc43c3c74c0ee40bc82df80370ebe08f200e80498019⟩,
⟨3849,0x3755b21d3604041e40f007503040f007203001040760320148080032005,30,0x78b87911b8e15d03d38f0904b2214c4280f0a08c82f345e607d90fbc20084040ed705d215b029305220eda17903f0857300dc20300498857⟩,
⟨3848,0x36440f007503801b00a004381e00e406002080a403c019,41,0x5741e1a21504288bcd17981f583ed0f0a1dc43c2442b8f080ed82df426201710ae614282b605260a441db42f2037805a001d8404876500f8006403502d604163b9875b0eb81d7c3b147648768⟩,
⟨3849,0x369db2113387e02000f9078836014e087,7,0x32a46520c7011a015002910b7d⟩,
⟨3850,0x4941b706082e816e0a004f8270122087,11,0x249c4b988ab1c0e37e07128e2211302a7045e089a⟩,
⟨3846,0x1baad90899c3f01b608003c81e20ea06c02f817009604381e00e406a,7,0x3c243ef0f06100420205be87e1⟩,
⟨3846,0x6c875342670db04001e40f107503601820b0050027012208703c01c80d404101900a403c019,39,0x2fa047e0b5c111a2724314846c0f221e543ef0803171c1e783ea88240226022469a0d0d1dc43c1874c0e8c1c883b902f2052216fc01b854e08bc071a3af87628b7d08f200e80498019⟩,
⟨3846,0x1b2207503801b00a004381e00e406002080a403c019,41,0x5741e1a1f78771085410a2200c4010bcb17942f2442b8f061e10142829305220fc215cc3b6076500f80064785020b1dcc3ad875c038d1d7c3b14764876806f001d82bd006a16fa1db42f202d6⟩,
⟨3814,0xd9103a81c00d8050021c0f0072030010403c019,39,0x285465a08e3142c2b4456c88f508983b94446043b08ac3c18785089a04163b985bf04c40af40de003b0ec31d6c3ae054e08bc071a3af87628ec90ed02df43b685e400f8006403502d6⟩,
⟨3846,0x49421d06082e816e0a004f8270122087,9,0x92712e622ac6fb8e0311302a7045e089a⟩,
⟨3848,0x1b2113383c81e00ea06082000f2072035010407c03c01900a4032005,9,0xf0e0fb21f784040ee21e203b5c2910809⟩,
⟨3848,0x6c872ec26707903a81c00c105d02c014009f04381e40e406a02080f807803201700a403a019,17,0x9b41e10215c5558e2d1e0c082c5d3887b1e2217902910b7e00320de054e0b7d⟩,
⟨3849,0xd9103c01d40e003c81c80d406002080f807803700e8064022005,26,0x17d02420dce01640bd805b1a1234546a50d491a900eb82e7022e0fb220207710ef2008e3b5c3b602e900d001b81680765⟩,
⟨3850,0x24a08003041740b705802a414c0a004f8270122087,9,0xadb155623c47168e1511183c185bf0a9c⟩,
⟨3820,0x6eab6f7b4ed90ea682000f207883a81b00c105f02f016e0b0053028012c08703c81c808203c01900a0032011,17,0x25f012e1e983ca844d1a10385c02c8e2f1dd82aac1748b7e00dc006422b0ec5⟩,
⟨3853,0xda76c841f00f106482f81700b705902c015e0a9053025811c087,13,0xc65142c235446c0e8d1c42031070a88e611283bbc00d8019⟩,
⟨3820,0xd9104001d40e006c03041740b0053028013e08703c81c80d406002080f807803201600a003a019,50,0x3c8854e012e36dc12f8d0b1a1001f417906291e1a20802e8889e10a012505d38b761dd81f784040ee21e123bc81058f0a05d214885bf07e100dc0064406076c06f00b403b28eb61d703af854e08bc16fa1db42f2083308ac3b147648768⟩,
⟨3850,0x12503041740b705802a414c0a004f8270122087,8,0x15a223c44718e1511183c1844d0b7e⟩,
⟨3853,0x49421d05f02e814009f04e025811c08a,6,0x53a892712ec25cc7018df7⟩,
⟨3854,0xda76c8748024a08083c41b00c905f02f01600a9053028013e09c04b024010e03b,21,0x94912a42b446280c030af023f844f08a21e1a390c6ed8e171c32385870a88940b303bbc2bd0898⟩,
⟨124,0x6c881d40e006c028010e072030010403c019,59,0x36e0686055100fa0bc83148f0e0a6e20803ef085310a020205e58bca1dc43c24779020b1e14178842b8eec087611587840ee600f822f054e0eb6071a3ae075f0ec31d8a3b243b2876805d22df424f84c40ae615e8285056c0a4c01a8291076d0bc80b5800c880c0ed80de01680076⟩,
⟨3814,0xd91e9084ce0ea06082c40e406a02080f005c02c00f0074032005,30,0x67b80b5048a08e8373829802f603f807d07d700b6015002c8047006c10b078d806b09e80ba4291001b00d001b81680d001a1a34687710cc3⟩,
⟨3820,0xd9183c81e20ea07003601820a004381e00e406002080ec052019,6,0x78c07df100620242b98ed9⟩,
⟨3848,0x1bd702d80f807803b019008003a014,5,0x72c0612095c1920d1a⟩,
⟨3820,0x36460f207503801b00c1050021c0e406002080ec052019,13,0xeec0fae0b94789076d0bc815b000c8ee219861f7c4048573⟩,
⟨1980,0x1b50d91899c1f20ea06c03041600a003901c40d404101e0064022005,9,0x851174e173c3de0efc1a1a35387710cc3⟩,
⟨2218,0x36a1b23d3603e41e40e006c030416e0a004380a003c010,7,0x82c75b08aa071a3ae022b0ebe⟩,
⟨3854,0xdd5ed43647a9cd3769b734610007c83601820b7058028010e07101700b005001e,11,0x3be87860b1f153810e8215038b1d703b1075e0b7e⟩,
⟨3855,0x6eaf6a1b23ce804001f20d806082dc1600a004e024410e07102080ec06e01e,25,0x5741e2e21503d905cf171432d04288b90171c2e9c5d50aab1c5a3a607830a9c1dc80e342f20b7e0af414986e68ee2⟩,
⟨3834,0x3757b50d91ea734dda6d08003e41b00c105b82c014009c04381c408203b01b80a003c010,19,0x31c074b05451c303be84428f0c11182c7c21d042a1e1e082c75b0f0e1d882df824f84c4⟩,
⟨2218,0x1b23d4e69b84ce0f907903a81c00d806082c014009c04381c80e204101d80a003c019,26,0x78b87920ae83c6842a0851179a2f3042b8efa11541ef01748b7d0a1415b0293052200dc00646e68ee219861f7c4048573⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 6 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 6 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3834,0x1a6c12503041740b7058028013808701700a003c010,9,0x20b1d6c3c281c68eb80876115875f0ec3⟩,
⟨3854,0xda86c8f539a6ecd189282000ea06082e816e0b0050027010e04801700b005001e,16,0x125e2aac44f0e2f1e1a385c70a88bc15383c701c58eb81d883af05bf0898⟩,
⟨3855,0x12504001820ba05b82c014009f04e0244110087,8,0x16602aac4718e2d1e0c226854e0b7e⟩,
⟨3856,0x10e86403180ea06082f41600a004e0244110087,7,0x258447208de113624bc5980898⟩,
⟨3857,0xda86c8f539a6e13384001d40c105d02c014009c04c021c0f2071024010407002e01600a003c010,46,0x4260a0f13fa21444f6882010481e5877b85ca15a2209c49585420a782d205558f101c5e37a87500ddb1c42385c70c8e161c2a3c70215038d1e1e22341058eb61e1c3b102910b7e113036e47710cc30c4e3be85be85e4⟩,
⟨3864,0x1b50d91ea734859ba12503c01c00d806482f81740b805b82c014009c048021c09002e01600a003c010,21,0xbd6135223ec47f08a2113e396c7218f0d1c32385444a0eea11783c70215038b1d703ad81058898⟩,
⟨3869,0x1babda86c8f591a9b12504041820b7058028013e091044021c10007903880f807803b01b808003a014,23,0x21505e70f1710a21e481b70333015405f00bc0666036a239046f0de61e0c22682bd001906f034686e68ee2⟩,
⟨2227,0x1b50d91ebdb591a9b118087439019007503601920be05c02dc1600a9053028012208e04381e40e204101e00dc03a019,28,0xda42f6c17d079611f60954055017f117e23001588666036a22cc47208de05d201b800c82d01a1a34687710cc30b9c3b244468eea⟩,
⟨2218,0xd91ebdb591a6e13383c81e00ea07003601820a004381c808203b014007803a019,67,0x1e580550be80ccc252456889c612a024ac47d88fe113622884598e431bd4386870b8e191c2a3ba878e043a08540e3478e888d1e3017882f18f110c4e3b1477d0f040b9c01f440208aa0fae0c0075e02e90bc82df85be857a0a4c148844c006e06f00b407650d0d1a9c3b886618ee6003215b0262049f1d881f7c4048573⟩,
⟨893,0x6c8f48426707903c41d40d806082e81600a004e021c0f0072035010407802e0160078032011,29,0x89e1e1a24b87498e98171c2cc05d50f1915380ac41c6805406fa17902910b7e16fa226000c8d0d1dc4330c5e48cbe10063b643ef8809⟩,
⟨2227,0x1b23d37668c1f20f107503a01b00c105b82c014008703c01c80d403701700b005001e,10,0x7860f19087410a81c58eb81d883af05bf0bc9⟩,
⟨3857,0xd91e7404940f907883a81d00d806082dc1600a004e024410e07803901a806e01e,8,0x171c2ea874c0f191dc80e345bf0bc9⟩,
⟨893,0x6c8f4dc26707903c41d40d806082e81600a004e021c0f0072035010407802e01600a003c019,26,0x6380b871d2c329470c08f711ea223021d042a1e22082c75b08b306fa32f85e488031d8817902910b7e16fa3b643ef8809⟩,
⟨2227,0x69b049410006082f016e0b0050027c13809a04b021c076028,16,0x1114113070b8f0d15a238bc7168578155623105bf057a11302a707618456⟩,
⟨2244,0x6f5c2d807d03d01e40e005d02080f00700320160074028005,7,0x122c2c1836e1e3420802e88dc6⟩,
⟨3864,0x1a9c12504402000f207883a81b00c105e02dc1600a004f827013409604381200760280100044018008,14,0x77d888a1e06390478686271c5e38b44598aab15382df82bd0898⟩,
⟨3864,0x7903a81c00d8050021c0e40600208078032011,69,0x6d218d2317839101121d923b1475f038d1e302e9c42888c41b3a3c14122833305600ac417d02f702f005dc02d805400b2011c01b0b7d00d03b286800d1a1e1001b829305220a141f7c404880100fa0df445507690ed633087760ee61d880de02b6057a0ae6131024f806a0eda179016b076700320b4003b0d0d1dc4330c03e02e9⟩,
⟨3854,0x36a1b23d4e69b849410007883a81b00c105d02dc1600a004e021c09002e01600a003c010,10,0x1c684541e1e21f8446820b1d6c3c383138efa⟩,
⟨893,0x3c81d40e006c028010e072030010403c019,42,0x29b88541e0a2f2c7870f1800fa0df44550eec0fbe20241748b7d0af41428293052200dc0de0168076b1d941da46610d0d1dc4330c773007c00ec00642b605730988127c035076d0bc80b587620767⟩,
⟨2218,0x6bd023811806b035008203700e8064022005,6,0x36a06e70530016c02a0059⟩,
⟨3820,0xdbfec8f3a024a07883a81d00d806082dc1600a004e024410e07803901a806e01e,2,0x7888830⟩,
⟨118,0x1d40e006c028010e072030010403c019,60,0xe323bb03eb87d508c80440044811300d6024c01d047904163be84550eb61d703af876287df1d9232943910764197032b86370c8118c40df47840ee61a6834686868ee21986330803e02d006f001d8762076705d22df424f84c40ae615e8285056c0a4c01a8291076d0bc80b580370019⟩,
⟨124,0x8801c40920410100044018008,3,0x3f811a022e⟩,
⟨893,0xda8e9b02b011007903a81820b0050027c13a08703c01a80c005902b01500820280100044018008,14,0x5558bc9124c1f6c03e062110602df83ef8a9c16fa1db42f20a82⟩,
⟨893,0x6d474d81780b4056028011808803c81d40c1058028013e09d04381d80e806a03301900c005602a010407802800c8044018008,19,0x2aac42b89260aa61f6c2210f0400fa0df402c820f05d22df800c8a9c16fa1db42f20a82⟩,
⟨893,0xda8e9b02f014008c04401e40ea07003041600a4050021c0ec07403501980c806002d01580a804101e00a003c01c00d8064018008,21,0x44c070a2230105837d1afc365c6880d1106c00c5c5bf0b7d0eda0d002f20456071a3ad875c0ebe⟩,
⟨2342,0xdd5e9b04ce0f9060828013e09c04d021c0e204101d80a0032011,19,0x2e9c42888b30b9e3be477e05e40a4415b000c8d0d1a9c3b882170ec3093e131045e0b7d⟩,
⟨2342,0x3757b51d36099c1f20ea06c030414009f04e026810e04101d80a0032011,17,0xf0c11662c785e487db124c17905bf057308ac10ec2170ec3093e131045e0b7d⟩,
⟨118,0xea0700360140087030010403c019,74,0x77d8e431e1a386470a88c811282c543ed86291e0801f441809261df40b401bc037d11782a701c6842e08ac3af876183400078013c04983ff1d8a0c241320db91a9c34346800ec91dc41f7c3a88cc30f2420681670810101e20383e207a510261cbc38586f000ec01b800c889805d22df85be849f098815e8285056c0a4c14883b685e405ac1f802b9806a⟩,
⟨893,0xea07003601620a0039018008201e00e0064022005,22,0x75c0360085a12207620767093e131077a07df10121d502b98ee219860b4c03b056c00d41db42f202d6⟩,
⟨1160,0x1b23d21099c1e40ea06c03041780b005001e00e406a02080f005c02c00f0064022005,19,0x3c041c6853f153828502910b7d056201506868ee219862f243eb87bc0fbe20244018ed9⟩,
⟨1160,0x1b23d21099c1e40ea06c03041600a003c01c80d404101e00b805801e00e0064022005,28,0x15d212f056084910854386875c0e9806c02e385980a8215b62ea82440cbe17921f5c3de080316fc2df476c8ef40fbe20247710cc3⟩,
⟨1980,0xce804001820bc05b82c0140096048021803c01c,12,0x13b42170759893510de380c7168aab15380e3475c0b7e⟩,
⟨2342,0x2000c105e02dc1600a004f8258124086,7,0x24d442e0e031c5a2aac54e0b7e⟩,
⟨3814,0xd9204001c00c105e02dc1600a004b024010c06001700b003c01c,17,0x491097824e449d086213b23ad81c589260eb23b247628ebe0f783b1075e0767⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 6 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 6 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨893,0x7503801b00a0039018008201e00e0064022005,52,0x13b221883ac893a1d9212f076284911d7c3ae01af036016602a087730f050fae3c10244037d1d883ae475e076705d22df424f84c40a1415b029305221984353803707df10121d502b9806a04780ac415800541a1a3b8866182d300ec1db42f202d6⟩,
⟨1160,0x6c901c009303001680ac054,5,0x6d40e44278c4f209e2⟩,
⟨893,0x3a81c00d805001c80c004100f0064022005,34,0x3690c6918bc1c8836b8ec91d8a21a824406e71e10016c1be829800a80164107850a0ad8149803505220eda179016b076b1984343468d0ee219860b4c03b006e⟩,
⟨3820,0x37afb50d91e9084ce0c105880f007002e0160064020005,3,0x21478d84f4⟩,
⟨3841,0x1b50d91e9b334410007c83601820be05c02c014009f048821805001c,17,0x91506ba0d7047c0b1f13b8276822b086a10de38b470b8e951c5e2aac5410360⟩,
⟨3841,0x36a1b24cd104001f20e006c030416e0b0050027c12208603000dc05001c,19,0x28401ad0f15126214f442e09260eb23b247628f0110de38b45558b7e05a62a705410360⟩,
⟨3854,0x6eaf6a1b2308083e418207101f00f007603801b80c8028005,11,0x3c5c3c905741e3421504288bcd1798215c6e68ee2⟩,
⟨3841,0x36a1b24ce804001f20e006c030416e0b005002180c00370140078038010,5,0x20b1e023ad81c68eb8⟩,
⟨3857,0x10007c83a01b00c105e02dc1600a004f824810c037,8,0x1d2a31c0717853d155624985bf0a9c⟩,
⟨3864,0x1a42ce884001f20e806c030417a0b705802a405c02c,6,0x25e0ae909223c305980b7e⟩,
⟨3858,0x3757b50d9203e41c00d8060828010c071030010407601e00e0064020005,36,0x92212f049c893a10c4276475b038b1e223c603ac8ec9163e3b142150ebe1e023c387890ebc16fa1428293052200dc3bb077102d30ad8131024f876d0bc80ba47620767⟩,
⟨3865,0x19d007503801b00a003c01c80c004100f0070032005,42,0x158810814280f14541008500742a701b00f01071a3ae02910b7d1a1a01b87760ee20ad8131024f876d0bc80ba4762076717921f5c789037d0fbe20246618cc20ae601a840187541db20b4c03b02d6⟩,
⟨3869,0xd21674411603b,6,0x24884bc127224e824f84c4⟩,
⟨3858,0x7503801b00a003c01c80c004100f0070032005,44,0x1e222a081c5835e1d6c27644310f1d0eb23b247628ebe1e3232f85e487d71e24200c75c8ebc0a442df476c8cc21dd80df43ef88090ea815cc7710cc305a601d82b604c4093e01a83b685e405ac0ba47620767⟩,
⟨3865,0x6f5f6a1b23d6307041700b005002741220790388120050005,16,0xf2c02a8569866811e63ba8474090c08ac18a47628ec91c2e38bc6f50e31⟩,
⟨3865,0x1bd7da86c903820e005c02c014009d04882180f20710300120050005,16,0x121c237849f89321262189c42e086a0eb23c646f50e311c5a0b4c7650769⟩,
⟨3870,0x7402f01700b005682a414009d04d0250122088,6,0x70c0e0011e625005688956⟩,
⟨3871,0xda86c8f5340be05e02e016e0b0050027c13a0910430120076028,18,0x7038e1912e623d44c00ae90af03c784860eea13b827684ef845610d43b0c3148ec5⟩,
⟨3871,0xda86c933a00e006082dc1600a0043018009003b0140078038010,30,0x5768868194a21a421a84bc127224e8431062713b221a83ac8ec91e3e2a081058a9c06c03ad81c68eb81d881d9c5bf049f09880b4c7650769⟩,
⟨3858,0x3a81c00d805001c80c004100f0070032005,52,0x15da329447a8869121838540f9885c0eb23b2477508620c4e3b142150f1d1d7c3c7c77c02e51e243adc75c8ebc16fc2df47650769198434346dc80681dd80df43ef88090ea815cc7710cc305a601d82b604c4093e01a83b685e405ac0ba47620767⟩,
⟨3872,0x6f5f6a1b2306081e00e406002d01040780320148080032005,24,0xc4211b06be079204841e78374829804c804400840113012600e823c82e90a442df43b685e41a1a34d0034006e⟩,
⟨3873,0x36a1b23d3607e02000f906c02f01700b7058021806e028,9,0xb87194a31c029c0b1f13c2276822b086a⟩,
⟨3873,0x36a1b2408003e41c00d806082f016e0b0050027c10c06001b80b8058028,20,0x97810d449c893a163e217078887591d923b147908e951c5e38b45558ec40ece2df81698a9c⟩,
⟨3854,0x6d4364610107c83a818207201f00f007603801b80c8028005,5,0x7d71e1c2f242b98cc3⟩,
⟨3874,0xda86c8f4d810007c83601820bd05b82c0058028,6,0x5748f0c163e125022b0b7e⟩,
⟨3875,0xdd5ed436499d008003e41c00d806082dc1600a0043018007803801b80c805c02c0140078028005,30,0x49a8e030a7215047860b1f086a12f049d086213b21d647648ec51e441e5878d085116602e9c7908a9c1d6c0e3475c0ec40ece2df81698ee2⟩,
⟨3875,0x3a81c00d805001e00e40600208078032005,48,0x1d6c0e2c4ec8f210eb23c607648b1f10c43b142150f1d1d7c3c8c7870f2010063af05be8ed919843bb01be87df10121d502b984c4093e0ba476207671e103b8866182d300ec0b40789006e0a4c14883b685e405ac15b0285006a⟩,
⟨3876,0x36a1b24d3609283820e005f02e01600a004f82701220860300120076028,20,0x11e62b44775090c0af018a44c00ec91e1a1d644ee045610d424f8761857a05a638b470b8e2f⟩,
⟨3876,0x36a1b2412504602000e006082f01600a004f827012208603001200760380140080032014,20,0x2c22378084093212620ac442e09260eb23b247628f241bd438c47168aab16fc2a705be876d⟩,
⟨3877,0x1bd7da86c8c4ce07903a01c408203c0190080032005,9,0x108056000f077b826405d234346dc806e⟩,
⟨3878,0x37afb50d926c8c4ce0e004982000f2071030016808203c0190080032005,11,0x1c4017d07ba0a6a12203c906f10f4c3c942910db9⟩,
⟨3845,0x6eaf6a1b2308083c418207901f00f007603801b80c8028005,4,0x10a814dc5e58f05⟩,
⟨3845,0x32ec10107503801820b0050024410c07903901800b404101d8080032005,44,0x97810d449c893a10d22188313879613b221a83d30f261e4a1f5c78288571d881d9c1748b7e16fa127c262050a0ad814982910eca0ed2330803702e51df036e46868ee219861f7c40487540ae60b4c3b685e4⟩,
⟨3845,0x33a00ea070030414009c04301e40e406002d010407602000f0064020005,47,0x34e812381fc05f40bdc792806d075c20802e88851174e3c90782820b1d6c0e3475c030016fa1428293052219843538034006e1dd815b0262049f05d23b103b382e51df036e46868ee219861f7c40487540ae60b4c3b685e4⟩,
⟨893,0x1d40e006c02800e40600208078032005,56,0x15da21a0652886903e61d6476488620c4e3b142150f1d1d7c3c1477c02e51e463c2016803781e243bb01be87df10123b1075b8eb91d781d9c1748b7e16fa127c26205730a1415b0293006a0a441db42f202d60ea83b283b48cc21a1a36e47710cc305a601d8034006e⟩,
⟨3820,0x1b2407002180e6060,8,0x1d8a21a876484880ea21cbc38586f0⟩,
⟨3845,0x25011801c00dc0600290100064010007,4,0x4f2048016a00ee⟩,
⟨3858,0x25011802080dc06002900c8044014004,8,0x210092412400021e0a04f810782e9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 6 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 6 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3875,0xda86c8c26c12801f00e006e03201800a4032007,9,0x7920f760fcc141812a0240039407700d4⟩,
⟨3876,0xda86c8f2f00ea06082e816208602080f806e0320148064014004,16,0x125627044df885e000800040038f231e240ba46868d341a823b8866184f4⟩,
⟨3876,0x7c83a81c00d806082e81620a004301a80c004101f00f006402e0160064014004,49,0x35b04e20a04498830110de21847010759000a3a4c74c0ec91d6c3bfc76283ae1d701f5c761820f085a10b02170f1b1e48177027a0ec41d6e3ae475e076705d214885bf0b7d0eda17906868d4e1dc4330c3ef88091dd833081698754⟩,
⟨3858,0x12808c010406e02900c8044014004,2,0x1120f12⟩,
⟨3877,0x36a1b2309b04a02300c102080f806e0320148064028007,4,0x78a3c8c16a02e9⟩,
⟨593,0x6c901c0086030002800c004,12,0x4a231a462f0ec90e443b14129824e10d40008002076b⟩,
⟨3878,0x1b50d9183e41d40d806082c0140078039018008203b01900a4032007,69,0x9f11598150859e0383179033905d388510b0620d42b808550dea1cd06d682431d403a646be0d7d1d283a4c74c062118e011ac3d4079c197c2f24381879202441f5c08d0129105209cc140828004f211901e284e905063c9479180ee01a811e41748b7e16fa15cc2bd056c0a4c343469a0d411b8c3b8866180e201ca14883b685e4⟩,
⟨3833,0xd9184041f20ea06081c80d404101e00dc032011,4,0xfae3be45e48cc3⟩,
⟨3879,0x6d4364810007c83801b00c105e02dc1600a004802180c003b01b80a003c01c,14,0x4ec88621d6c3c744ee038b071a3b987908ec41d781d9c24f84c4⟩,
⟨3833,0x1d40e006c02800f00600208078032011,45,0xf18163e10a875c036015043c9c77c82710602083c11e0ec40ece0ba45be8d0d1dc4330c7930f240a4c14883b685e40ad815e8262049f10063b64128837d02e21f7c40487540ae63bb066102d300ec142803502d6⟩,
⟨3864,0x6d4364813607c83801b00c105b82c014008603000f807603801b80a003c01c00c8040012007,25,0xca515da1504570085c0eb23b2458f8ec5105210a878e8ebe05063c7c06b00d51d881d9c5bf049f0988142816980e5⟩,
⟨3840,0x19d012503e41d40e006c03041600a004302000c005901f00f007602800f0070032010,30,0x2c187a20f4e1e482ba05361e00215042887d705dc2f345e60bc91e3e3c042910b7d0eda14286e30ee219861f7c4048eec19840b4c3aa0573⟩,
⟨3879,0x36a1b24ce883e41c00d805c02dc16008603000ec06e028,18,0x5700aed170e32942a0885c0eb23b2458f8ec508543c7475f0ec40ece127c26202d3⟩,
⟨3840,0x24a07c83a81c00d806082c014008603000f807803b01c00a003c01c00c8050020007,22,0x780085702143c0478c0d0d1a823b8866180e51e4e1f7c4048eec0ea815cc66102d316fc2df4291076d⟩,
⟨3864,0xda86c902000f907b03801b00c105b82c014009f048822010c06001b80b8058028,16,0x11bc24c8498885c0eb237ac7648e931d303b145c80f2217543c845bf02d3⟩,
⟨3864,0xf907503801b00c105b82c014009f04882180c003e01e00ec0700370140058012007,32,0xb061e883d387920ae814d842a08510fae2f345e60bc910ae3c60414828301ac058424f84c40a1435046e30ee219861f7c4048eec19840b4c3aa0573⟩,
⟨3840,0x1d40e006c02800f00600208078032014,43,0xb400840f001a1a3b886618f1804163ad875c0ef9071a3c9c5bf0f260fbe2024792050a0af415cc262049f10061d5076c80e504a20df47760cc205a605c403b05260ad801a85be85220eda179016b02e9⟩,
⟨3833,0xea0700360140078030010403c019,50,0x3d107920b063c5c2ba085410a21f5c5e68bcc1792215c780827105003c007938ef91e4c3c904018b7e16fa127c262057a0a1415b029305220eda179016b0ed91b8c37347710cc30fbe20243aa057304a20df47760cc205a601d80b8806a⟩,
⟨3840,0x6c8f4840ea06082c40f2072035010407c03c01700b0050019,11,0x17381d707d7041e10b078d84f405d235387710cc3⟩,
⟨3814,0xd9267402000e006082dc1600a004a024010c06001700b003c01c,16,0x6b624c46ff086f10b838b871689dc15563b985bf0a9c071a2a081b00eb8⟩,
⟨3841,0x1b50d9184041d40c103c81d00e404101d80e006e0320100058022007,25,0x7920f3803c82c18553050615d029b885410a22f2c5e507d7045c0eb842b85730ad814986a08d4e1b7237187710cc3⟩,
⟨3814,0xea070030414008603c818008203b00f0064022007,51,0x2aac54e0a82071638b41af0eb610b827643ac8ec910c43b1478e8ebe1dcc3c04138828105000c04107823c1d723af01748b7e16fa142868680e51e000b947710cc30fbe20243aa0eec19840b4c29305220eda17902b605730988127c7620767⟩,
⟨3841,0x36a1b2409b03801820b7058028010c07903000f807603801b80a003c01c00c8040012007,30,0x43401f30eb22bb476487b210c4189c762853508543c7475f02831e3e035806a8ec41d6e3ae475e0767093e131028502d31d941da407100e5⟩,
⟨3864,0x6d4364813608c03801820b7058028010c07903000f807603801b80a003c01c00c8050020007,34,0x5768ca511ea24304348e1503e621703ac8ec91dd421883138ec508543c7475f0f1f05e404287808ec41d6e3ae475e076716fc127c26202d31d941da407100e5⟩,
⟨3864,0x1bd7da86c901c00c1058028010c079030010407601e00c8050020007,29,0x6d218d2317839102fd1d923b14435048805f40bdc12a8f0805a03c601748b7d0a1415b0293076b1a1a3504072852205ca0b4c3b685e4⟩,
⟨3871,0xda86c901c00c105b82c0140086030012007602800f0070024010,29,0xaed194a23d448608691c2a07cc42e07591d923ba843106271d8a10a878e8ebe1e3e3b1075b8eb91d781d9c5bf049f09880b4c7650769⟩,
⟨106,0x7503801b00a0030010403c019,46,0x3c9054e0a920f3c08d02f21e3e3c0413882801e303b9878002e51df2039407102510fbe0df44048eec1b7235046868ee219863308169875400ec14982b6057302e2131024f806a16fa14883b685e405ac3b103b382e9⟩,
⟨118,0x6d3b64226710884600dc05102480e004c02000c8030010005,11,0x25c3c88020080818282f9063005600440084006e⟩,
⟨726,0x49411901e00e804001e00e805002200c,8,0x65005ec0bc01771a2a34386840d07⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 6 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 6 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨118,0xd9103a81c00c1050821c0e406002080e803c019,56,0x188385446a08941dde18a403b02d61194115803001e003c602d434c01d503e403f807d07de19ee33f46988808026c3b8802382ff06d208b401b0360041622f053f89b21d6c0e3475c07ef1d7c3b1476487650ed01db017483e0003601b800c85d60a442df43b685e4⟩,
⟨893,0x19d0060828403c01c,4,0x14fe0d801c68eb8⟩,
⟨3814,0x36a1b2308003f41f20ea06c02f81700b705802a412c087,11,0x22dc50a8ad9119038687498e98171c2c7c67208ca⟩,
⟨3833,0x37afb50d91eb235361f008003f41e20e806482c00ce03e01800bc04c011,7,0x2d706028cac0d2c1e58110079a⟩,
⟨3833,0x36a1b23d6469bb3a226708003a81b00c105f02e016008703901a808203d01d0080032011,55,0x40c0f906cc0188222446c07b21df23a247218e171c32385444a0ef60faa1f5c31385531de03be04020ee610a211f42c38586094016281fc801b1d9434006dc803605620aac15802a60546015068685221d8a3af8465045400d63bd40370ee2198600641748b7d⟩,
⟨3814,0x1b50d9184001f20ea06c02f81700b705802a412c08701e00e0064014,14,0x70d0e9811902e385698caf0f2c3c684288ee6163e00647710cc3⟩,
⟨3833,0x1b7ed91eb234dd9d113384001d40d806082f81700b004381c80d404101d0080032011,46,0x5ae0cac0d983a243cb00fe1c2e025c0278eea1dec099042887d70c4e1c742e88f041df0201077303ae1df21f7c7650d001a9c36e401b005905620aac15300541a1a14885be8ebe08a801ac77a806e1dc4330c00c82e9⟩,
⟨3833,0xdbf6c8f591a6ece8899c2000ea06c030417c0b8058021c0e404101d0080032011,2,0x3f68ef9⟩,
⟨3833,0x7503801b00c104381c80c004101d0078032011,24,0x1df220243b20ec91d8a3af81be82ff0ece0f8000c85da0bb2175c2eb05220eda17903b48cc21dc4330c03b006a⟩,
⟨3840,0x3375977060828403c01c,5,0xa7f07160d7875b0eb9⟩,
⟨3841,0x33740c10508078038010,6,0x1b0038b136026c81058f00⟩,
⟨3864,0x19d0060828403c010,5,0x20b13643ad81c68eb8⟩,
⟨133,0xdebed43647a6ece8899c08203c01d00a4032005,3,0x118804282e9⟩,
⟨3871,0x36a1b2308003e41d40d805f02e016e0b0054825810e03c01c00dc040019,14,0x47b8161194a042045b82a60a1c3b9803700191a1a3b886618b1f⟩,
⟨3871,0x1b50d9184001f20ea06c02f81700b705802a410e03c01c00dc040019,8,0x1d2c386063808850a7a224078f8b1f⟩,
⟨3873,0x24a08e01c80ac05401e00e804001e00e805002400c,6,0x6898328048e0d000bd8178⟩,
⟨3874,0xdd5ed43647ac8d4d88841920a903c80f007003200e805001a005,15,0x2b106190bd815a621443cb08200f4c20903330264009c013c7710eea⟩,
⟨3876,0x1bd703c81540780380190080032005,7,0xf0088026405ee1bc40370d0d⟩,
⟨3878,0x8c01e40ae03801b8080032014,3,0x95414c02fa⟩,
⟨3874,0x1babda86c8f591a9b12508841920a903c81c80ac03c01d00e006402000f0074032005,7,0x3c847920f2200d001b868d0ee2⟩,
⟨133,0x1b50d91eb234dd9d113384001d40d806082f81700b004381c808203a010007803a019,32,0x1e4200d417b810804aa0a987910f261c2c3bd83138ef810083c7c22a008505d201a003700190bc814885be8eca1a1a34686dc8ee219860da47628ebe⟩,
⟨118,0x3a81c00d8060821c0e406002080e803c019,24,0xfbe1fb404288090ec83b247628ebe1e303c0477c8769198401d83b685d60bae17642ed05e41d781d9c1f0006a⟩,
⟨133,0x3400e00600284130090,6,0x19d099d133c0c505300bc3⟩,
⟨2462,0x1b50d9187e02000fd07c83601700a9,3,0x2e386720b1f⟩,
⟨3832,0x19fece8899c3f01a807503801b00c004381c80c00410180080032017,40,0x16023bd83eb86270b9c01f43a9099e10a2124458785860940215c22a03af076401ac1558b7d05d201b800c8eca0ed234346a70ee219861f7c404876419841d985e18ec91d8a3af83f68767⟩,
⟨3833,0x266125845c22007803001640ac03a01800bc04001e00e0044010005,16,0xd3219780e90049020603f811a862106721bb018a8d7c1a1e34046810314⟩,
⟨3874,0x22506e8270130095,2,0x50789fe⟩,
⟨3880,0x13303a81c00c005882840f006002080f407401e00e0064022005,58,0x205808008a82c444f70f2214cc2e8c42b83b209ee13082a300b91df233903a903e0003629806800d341a9c00d877a82ad00a801646868ee21c12382c7500e0a010a08f0180050b0b1a11f4428858619861d987648ec51d7c2cb856b049109403b042b503461d781d9c1a38bc3⟩,
⟨120,0x1bd7da86c8f4dd9d106002400f204101800a404802000f0064010005,4,0x21c01e0174806e⟩,
⟨3881,0x6a01d00b70548290110087,3,0x23c858788ca⟩,
⟨3880,0x13303a81c00c0058828410e072030010407a03a00f0070032011,55,0xa9c1d9051e1dee173879487d71dd42250580845400f0189c03e8f2815ac0ba41f00ebd1d941da46a70db90fbe20243b20cc20fda00d802a0d0d1dc4330c3b30ec91d8a3af800c8ef51c2e382c042823c06000fe42c5049109403b042b503461d781d9c1a38bc3⟩,
⟨3882,0x4a006e03001780a4032005,2,0x2058080⟩,
⟨3833,0xda809981d40e006c03000f006002080f407401e00e0064022005,40,0x133c2c4422a0f2a10ae0ec826100b91df21d481f0001b1a0034d06a700361dea0ab402a00591a1a3b8874a8e0b010a08f0035030008fa12803b388510b0c330c3b30ec91d8a3af81a38bc3⟩,
⟨120,0xea070036010e072030010407a03a00f0070032011,60,0xa6a1ec820084c21196109828f08f5161e3ba844a0ef608a8189c03c007d1df23ca023e84a007f2142c1748ebd1d941da46a087df10121d9066107ed006c3be074a8e171c16021411e03001dea01506868ee219861d987648ec51d7c0064760856a068c3af03b38347178601d81f0006a⟩,
⟨87,0xdebed43647a6ece883000fc04101f80f007402900f0064022005,14,0x2b847d04c81054016008001260ba40370d0d1a68353801b0ef5⟩,
⟨3832,0xda86c8c3f010007f83e41b00a9,7,0x329465c8caf18e02e3858f8b11⟩,
⟨3833,0x8b01e20ea05d02c415208a,3,0x24b45830b01⟩,
⟨87,0x7503801b0087039018008203a00f0070032011,59,0x130828f043c161e23d477b0ef91dd422503eb86270b9c01f43a90ef808a8015c42a059910ae0ebc1d800781d2a385c7068e0b010a3bd411e030005d20f80035089800323af42b503461d783b283b48d0d1a9c3b8866187df10121d9066107661d923b1475f07ed068e2f0c03b0767⟩,
⟨120,0x36a1b23d37674428012808c03000f006002080f40740290100078032005,18,0x57046b07641e4820a808802400490231014e05d2006c037031417860fe423e84a0⟩,
⟨120,0xea070036010e078039018008203d01d0078038019,54,0x1d904e0098a1f5c42a0cd819d0274844285d41374223058f8b1108a801e03a903e000d422b800c83181a1a34d06a70ee20fbe20243b20cc20fda082c02b83190628298023e849109403b042b503461d781d9c428858619861d987648ec51d7c0d1c5e18076⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 6 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 6 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨174,0x1bd7d37674418007902080e805e0290120080032014,10,0x20a83b2021c0480231014e05d22f0c69a0d4e⟩,
⟨3880,0x6c8c1fa0ea07403601920ad054824410e08103c81c80d4041,10,0x7448b5c110c2cf04e487d70b9c215c44689ba⟩,
⟨3883,0xda86c8f5edac711086d82300ff07e83a01920be05c02dc15a0a6052021c0f203801b0080032008,17,0xbdb0da42b1059c8b86194a2de028d85150a300bdc15682b1022004200370019⟩,
⟨3884,0x1b50d9186d82f00ff05f02e016e08704001e40e803801b006402e009,5,0x7b20a9c14540a482b1⟩,
⟨3885,0x1f008003f41e20e806482c015a091,3,0x2d7059e09c9⟩,
⟨3886,0x1b50d91872036c1780b803a01b00c905f02e016e0a6044021c10007903a01c40dc05902080e006c030,8,0x11fc1b3046004d80a361c684148ef7⟩,
⟨3883,0xda86c8f5edac7d2067f41fa0ea06c03241800ad054824410e07903a01c80d404101800bc040019,40,0x16b82cf04e48cda0fae3cb812a8f2c1e563a247218e211c2e386470b0e151e522c3c465051e10a8131826104c50b440ec8174806e003234346a70dac1b723b88661888d13742b447940eea⟩,
⟨3884,0xf707201fc0ef07403601a00c905702a4110087,4,0x11a82d0847f0889⟩,
⟨120,0x7503801b0087039018008203d01d0078038019,74,0x29b84010a3c3ca470d0e441e58215066d0b5b16b83a247418886167827243eb84bf082613807958eea15a226e822a00ae111a189c03e807809a02144248847d0b0c12802c503f90a160ba41f0006a00dc006475e8ec10ad40d183b58eca0ed234346a08ee219861f7c404876419841d987648ec51d7c1fb41a3820b00ae0c6418a0ebc0ece29805e18076⟩,
⟨174,0x37afb50d91e9bb3a20c002080f00740290100078032005,22,0x6a184fe0a1c0de813204150b320a8401603af07600420090046201260538174806e1786343469a0d4e⟩,
⟨3883,0xdd5ed436479fece883e41b00c0054824410e04101e00e005e020,8,0x1374175024883ac092e3538771088c⟩,
⟨3883,0x6c8f4dd9d107c83c81d40da06c03001740a1048821c0e404101e00e8070028,60,0xcd219f42910ac415a632bc4b0895e076830d865288e0173021505a88cce16a6314466c0cd912f41f5c6f50ddb1d32168827009d21c2e386470b0e15076a0ec047a85d4113626ec256843c097611f47958b1f16220f804570a6017863af4760856a1a9c3b8866187df10121fb44460454⟩,
⟨3886,0x6c8f3fd9d107503a01b00c906002a412208703c81c80d404101e00e005e020,9,0x8510ba23ca024883ac092e35387710cc3⟩,
⟨3887,0x6d43647a6ece888903901900c603a81d00d806483001600af0560298142091047022010007202080f0074038,21,0xbd812c2257865288fc11c02d4c4e4897a0fae168827003b507600f805300bc30fda35387710cc3⟩,
⟨87,0x3a81c00d804381c80c004101d0078038019,66,0x5ae8b56139221503eb85d20b9c215c7978e891c8637a86ed8e171c32385847a889b137612b421e04bb08fa3cb8775062700fa1d48795888c08a802b803c020b00ae1f7c68688091d943b883b20769198633083b30ec91d823b142b507ed1d7c3af418c0319068c0d1c75e076705d20f800350019062829805e18076⟩,
⟨120,0x5c022010404801d00a0044010005,4,0x1a2e008002d8047⟩,
⟨3887,0x14102b00c005e02900f006402e005,7,0x3ca805c8d301a0235286a4001b⟩,
⟨3888,0x6f5b753af2d4d668828011807c83a81b00c004f821c08203c0180080032008,7,0x1664429811c10ae0ebc1d802e9⟩,
⟨3887,0x6f5b643af2d4d67401e40ea06c030010e0780390104074029010007803a019,31,0x13423f001e1e5e352479805fe0db00ab4088010800561f7840108081dc40ba4037080c06d23ae01c687e10fde11e40a70bc308c63b140498019⟩,
⟨119,0x3643af2d4d67401e40ea06c030010e0780390104074029010007803a019,23,0x215008e08031010166442b87de075e0ec003b8d4e1a1a3cbc231814e05d200645e183691d700e343f78ec5⟩,
⟨284,0xd6306402b011c08c02c015a09104702200f006002400f007002000e8064010005,14,0x33409c6009c23800be025a0dce18841568110021001b83148ec9⟩,
⟨3887,0x35e5ac60d483c81d40e806c032411008702e815808801d,11,0x2f6033408fb0bd20dac46a8c5a0db01bf47218e19⟩,
⟨3889,0x1b4ed90e8f82fc0f907b82000fe05701f00bc032017,8,0xf6213345c385910a420ab814c0829⟩,
⟨284,0xdeb6ea76f9b21d796b1b47d97608c03e41e40ea07403681b00c0054823810e08003c0180090041017808003a019,57,0x88913921ec43ec84cd099e164438002551e6213144298ce610522e3463186e40dca3cbc0be003f006a047074b0e431bd4386070c88c8137c228c1058d7e1a2a371c02a8d4a1a9235201d60ed705d222b8037001906d2225031487de0fde3b147648b1115a2124c24b8ec0⟩,
⟨3888,0x37adba9d796a6b34411807c83a81b00c004f821c08203a0100074032011,7,0x3cc01168055006c00641b48ec5⟩,
⟨284,0x37adb21d796b1b47d9a208c03c81d40da06c030017c09f04b023810e078039018008203a014008003a019,46,0x6670c35158833985ed88f415a632bc4eb0ca411a8235446c097801883a0470c0e161c2a23d425f043d0238215c4df08a304163cc03ef0eeb1004202077108ae0036203075b07e10fde2250314807e003211587628ec9⟩,
⟨3888,0x6eab643a6cd1f05001e40ea06d03601920c004e024411c08703c01c808203c01d00e0050020,33,0xbd81948258447e088911c0390c6f50ddb1392386470b07d911ea126c256843d08fc0eb01d8085711461f78775880210103b5c45707e10fde22504df0456⟩,
⟨3889,0x4001f20f207503601920b0054829010e044,10,0x5c70e9618c638602f488f311ee2c585888894⟩,
⟨3890,0x3757b4ed90e8f845a1b606e03601aa0c905f02a412c087040810407e02f,13,0xbdb13ee32905bc0a0a0a2a146058788ca0a4221502610599⟩,
⟨3890,0x3757b7cd90ebcb58da3e0d485001e40ea06c03241800be054825812208e043817408804101c00bc04001d,32,0x12d023805ae09c90fb2139c1d78f320dc81b947448dea1c423cbc70b8e191c2a3b5c44a09be0926125c760085707580da43a285980fbc1fbc7628ec9⟩,
⟨3890,0x6eaf643af2d6368f828011c07903a81b00c906002f8152096048823810e078039010407002f0100074028009,36,0x1d122d704430b3813921f6427383af0984329029088cb1e523bbc79905980fbc200c798817c007e00d476b80190fde3b147648894137c215c1d6036915a2124c24b8ec0⟩,
⟨3890,0x3757b21d796b1b47c14008e04601e40ea06c03241800be054825812208e04381e00e4041017808003a019,34,0x6f408e0110c16604e307de0cd0200c0270f3102f809682ff06e70db00ab408801081e642b4442b84930758125c174806e00320da43f78ec51d923b0044a09be⟩,
⟨3891,0x1f20f207503681b00c905f02c015e0a9053025811c087,27,0x333861a8ac419cc2f6c47a0ad311ee32bc4eb0c9e11a8235446c00c412f03a0470c0e161c2a23d458b0b11115c006c00c8894⟩,
⟨3892,0x3757b21d1f07d836c14007c03a81b00d6064830017c0a9053027c12c091047021c10007803901a808203c01c00b805a020,18,0x632851b161e2d4c290897a0768221842a09c9162a12e83eb049b076022504df04be⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 6 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 6 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨284,0x1b21d796b1b47d9a208c03c81d40da06c030017c09f04b023810e078039018008203a014008003a019,55,0x139c3eb018713921fd447e0ac417b631845698c9e11b0166079a09d611aa390c0620e8d1c42386070c8e161c2a3bbc3ef08031e66025002684be087a11f87990f30137c082c02b0d4e1a34047044a062900fc0ba4457001b00320de01b48eb60fde11587628ec9⟩,
⟨3890,0xd3665d82320c0048010407402000f0074032005,14,0x56822d008e00d810582e900360da467a0d0719fa34286a60d0b⟩,
⟨119,0x1b21d796b1b3a00f207503601800be04b023810e078039018008203a010007803a019,63,0x2fa83870b5116a61b6006209781c7217fc70a87d9004005f047a849b0128013425f043d08fc0eb01d8003b10ae18a44518f30111826f879907de1dd620084040d4c1a2a3b886858d0a1a10343408e045600ee3b5c17488ae003601b800c837806d20e346418eb61d7015a45d08bc30fc21fbc7628ec9⟩,
⟨284,0x1b4ed90ebcb58da3e0d485e02300f207503601920be054825811008704001e40ba04401c008003a019,25,0x9f717b628283ca85180f4c209058788ca0aa2148437202af1e4c1b947108f2f1c32385412a806e00320bf82cc0745⟩,
⟨3888,0x369db21d796b1b47c17808c03c81d40d806482f81600a9052025811008704001e40ba04401c008003a019,14,0x2a586d80a6a3c983d8852111963ca4777811c00dc006417f0598⟩,
⟨3888,0x3753b7cd90ebcb58da3e0a084601e40ea06c032417c0ad054825812208804381e4088041010007403200c,28,0x1d12221879689c910a01f642e885ce10ae3cc00be0db51a2a35286a48d4e1dae0ba4037001906d226f82cc07de0fde3b147648ad1⟩,
⟨3888,0x6ea76f9b21d796b1b47c11807903a81b00c906002f8152096048823811008703c811008202f010007403200c,24,0x12d02d704700e891bd022184e487d90b9c215c1d60f300926125c76b82e906d23b004df05980fbc1fbc7628ec9⟩,
⟨3888,0x6ea76f9b21d796b1b47c11807903a81b40d8064830017c096048823811008703c8110082028010007403200c,44,0x19aa309063289c60a362c3c47e05210a442f6c7930c3613ac1bf465208d411aa236072180c412f03a347108e181c32385447a84be087a3cc02cc07de05d222b800d806e00322f0c3f78833137c11587628ec9⟩,
⟨284,0x6dfb643af2d6368f82f011807903a81d00d806482f81600a9053027c12c08e044021c1000790380174088038017008003a019,23,0x319428d8b0f0974148446c07da1e4c1c380620e8d1c4204707978e1511ea006c03700190fde3b147648833⟩,
⟨284,0x36fdb21d796b1b47c1780a004601e40ea06c03241800be058027c12c08e044021c10007902e811008203a014008003a019,15,0x1f6858a85980238126c21e847e07580ec017483690fde11587628ec9⟩,
⟨3892,0xe807383241600a904b0238110087,7,0x386406408f511b0232c00d8019⟩,
⟨3893,0x6dfb64210007e83c81d40e807203241600ad054825812208e044021c0e006a,6,0x7968e870fb432786520f34⟩,
⟨3894,0xdbf6c841d40e906482a40e006a,3,0x1f6858a8598⟩,
⟨3893,0xdbf6c875e5ac608e04001fa0f207503701920b005682a412c091047022010e07c03800f0040014,6,0x79a825b1e6c1fbc7628ec9⟩,
⟨284,0xd90ebcb58da3ecd104601e40ea06d03601800be04f825811c08703c81c808203a014008003a019,61,0xa0a0a3027d85878bdb0a421b906580f260dca38846520f2f1c3038543ed08f5097423242680b221e6a3cd079b085110a817442e905ce10ae04703a280691b72353868d0ee210103cc04df003f006a05841058629022e016403f030005d201b800c880c06d23ad840487ef05fc11587628ec9⟩,
⟨3887,0x6f5b753b7cda6ebcb47c1780a003a81d00e506483001600a9044021c100079035019c0b004101e00e0050020,16,0x15882f6c70b0cac0dc8214047a87d90de22080412043d0a9a15381d60ad3⟩,
⟨3887,0x1bd6dd4edf3643af2d1f05e02800ea06c03241800a904b024411c08703c81a80b004101e00e0050020,19,0x3a245ae08861958272442807d90ba2173842b8f2f0f62329079a05981dae26f844607de⟩,
⟨3888,0xda76c874d82090bc050018008003c81800b004902080e807002000e8050010005,20,0x14019703788820003c05f02a70094009a1e4423f054907580da4193831414c02f0c6c18d15⟩,
⟨41,0x369db21d1f085042216c09b04001fa0f107403201600a9044021c0f8079038016009204101c00bc028008,19,0x13080958521084c3ca447a813519602ce456887910f2a124c014849700323b006af0db7⟩,
⟨299,0x1b4ed90e8f84282110b604d82000ff07e83c41d00c805f02c015208e044021c0f8079038016009204101c00a0028008,7,0x25e070a8b5611ea12f821e8029⟩,
⟨299,0xda76c8747c21410885b026c10007f83f41e20c805f02c015208e044021c0f8079038016009204101c00a0028008,4,0x19482c7058c012b⟩,
⟨284,0x1b21d796b1b47d9a207903a81b40d806002f813e096047021c0f20720300104074028010007803a019,40,0x256214042987d90ba217482e708571e6000ec3148f2f0fbc202044609be1b6e35306cd8d3b1dc43cc86858d0a1a10341c686811c08ac3b5c174806e003220301b48eb60fde3b1476482fe⟩,
⟨119,0xd9167401d40e006c021c0e406002080e803c019,39,0x20203ef0ee2005634340880463029c11e408e02fe00ee15a43f78ec51d921c843b287660ed80ba41f0006e00320da4193805706283ae06418ba1144a29a44c4838d00d429805e18076⟩,
⟨284,0x1b50d91e8f81f20f207503681b00c906002f81600a904b023810e04101e00e0050020,9,0xf33097c10f41d605d41a9c3b886618894⟩,
⟨3887,0x6eaf6a1b23d1f03e41c00d806002c41520a104c0104078038,14,0x77c0e9510a8382c2cc8857010a0ebc1d809be09e80f806a70ee2⟩,
⟨3888,0x6c8f4d80f907903a81b40d806002c015208804381c808203c01d00e006e020,20,0xfae336424d885408fc27481da03ac076022142ea08ae1a9c3b886618b11163e1f7c40487ef⟩,
⟨3890,0xd91ea6b47d9a207903a81c00da06c030017c0a9050825811c08703c01c808203a014007803a019,42,0x56822d008e082c4460f300172340867a824305da0420048808d007618a408e0f2f0fbe200c404830005d20f8000d806800dc00641b48327062829805e18eb61db234006868d4e1dc4330c3f78ec5⟩,
⟨3893,0x1a3e07c83d81e80e806c02a4122087,11,0x2c884648ad111ea23cc70d0e98171a2c444df088c⟩,
⟨3895,0x35e99a208c03cc0920410100074032005,5,0x2ed0dac02440468300⟩,
⟨3890,0xd91ebd35359a207503801b40d806002f81740a9050825811c08703c01c808203a014007803a019,26,0x70700851d303cd45c68b160c523cdc58888300fbe329466e0cdb197032b879905690fde3b1418003e0003234347710cc3⟩,
⟨284,0x6c8f4d9a3e07c83c81d40da06c030017c0b0054825811c08804381c808203c01d00e0050020,32,0x17d42e145a88bfc0fae146c4bc00c4093638e471084be087a11f870a852107580ec04428f300ba8006c00c8d4e1dc4330c5888b1f02381f7c3f78809⟩,
⟨3896,0xd7a6b1f2ec11c08c02a4112087020808003a019,8,0xb6082c089088c02c20ba40370019⟩,
⟨3887,0xd91e9b01f20f207503801b40d806002f81740a9050826012c08e044021c0e404101e00e8070028,8,0x1e5e04703ef85690fde0f806618809⟩,
⟨3897,0x6eaf591a9b0e404041f20f107403941b00c904882200ba01d,7,0x19985ec036e11f821444e48cd8⟩,
⟨3898,0x6c8f5e9ac8d4de9b41f20f207503801b40d806002c01520a104b023811008703c01c80d404101d007803a019,58,0x37706dc04c808f80b3085209362f003eb8f39076821506730b8d195e1ea06528f340c4e05f04ce803b007800d474b0ead1c86383401389d21c30385c70c83b507580ec044285d406000ba41f008ae008401a0037001906f00da47650d1a1a9c3b886618ec916222c7c3ef8809⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 6 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 6 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨3898,0x6c8f5e9ac8d4de9b72ec0f907903a81c00da06c03001740a9050825811c08703c01c80d404101d007803a019,28,0x125626e84dd820b1d2a00d858b802710ae0ebc1d804f41e741f7c174889800d000641b48d4e10123ce07648d1a1a1a3b8866183e0⟩,
⟨3899,0x1bd7da96c8f5e9ac8d4d83e41e40da06c03241800b0054825812208e044021c0d8066032012808203a010007803a019,28,0x13ac2f6c46a88fc11fc063801f8035004e390c1da8e181c32215c46908f70f1c3cd058b02e9115c01a000c83691a9c35b87648b11⟩,
⟨3900,0x1af4d63e6882300490208080032005,3,0xbcc0488300⟩,
⟨3901,0x35e9ac708e046008202000e8064022005,5,0x11200b600d8174806e⟩,
⟨3887,0x33a00ea070036015208703c01c80c004101d00a003c019,54,0x24984bb137426ec79d820b1e7a189c79e06560fc41ef43d084ce09563ce87978f380ea41d907648f3206000ba41f0001906d23ad875c0a2514d226241c6806a0ad42e843b38722064e015c18a0a6019062f0c03b0cc41d941da46610d0d1a343b886618077⟩,
⟨3890,0x6c8f4d9a3e07503a01ca0d806483001600a904e024411c08704001c808203c01d00e0050020,23,0x2f604b088fc11c0390c6f50ddb1392386470b07d711ea126c256843d08fc0eb01d80d4e1dc4330c3f78894⟩,
⟨3890,0xd91e9b347c0ea07403941b00c906002c015209f04e024411c08703c81c808203c01d00e0050020,13,0xb2209a03ca025d085110a81f5c2e885d20b9c3cc866187ef⟩,
⟨3896,0xd3665d82801180880300120079039010407402000f0074032005,18,0x67c8247015a0be817b822d008e016401b020b05d2006c0340369064e0c505300bc3⟩,
⟨3890,0x6d43647a6cd1f03a81b00c906002a413e09c04b024411c08703c81c808203c01d00e0050020,6,0x6528f341e643ba844a09be⟩,
⟨3898,0x6d43647af4d63e9b347c0ea07403201800be05802a412c08e044021c100079039016008203c01d00e0050020,27,0x1b883788c5a0a9c2fa83d90b5117f825e00620e391c2a1f5c47a849b097c10f423f03ac0760006c00c8d4e1b723b8866187ef⟩,
⟨3899,0x67f02000fd07883b01d00e506e02e81600a104882280f802f,11,0x2d7074509581d44123c4260b320926134024b8cb0⟩,
⟨3899,0xdd5eb23537a3e08003fc1e20e807282f81740a9050824411c08703e017405001d,11,0x239c25f043d1e760ddc44c0ec0137c22303a28851⟩,
⟨3898,0xda86c8f5e9ac8d4de9b01d40e806f03201800be05d02a4142096048823810e07903901740b004101d00e005001d,27,0x2ff45d700c41d4a385447a8cb61196329479d88540fae17442e905ce10ae3ce81f0001b00320da466187ef137c15a44460ec9⟩,
⟨3890,0x36fdb23d7a6b234d997607503601800ba054828413e08703c81c808203a014007803a019,38,0x6528b1c16301f5c2e702aa0faa3ce812a806905fa3b243148f321e701f7c2b487ef060001b81bc0369144a29a44c48a6a14c02f0c6800d4e1b7201f41f000191a1a3b8866182e9⟩,
⟨3898,0x3647af4d646a6c1d40e807283601920a9048822010007903901a80ce05d02c00e003a017,17,0x8fc1c862f6c589037713921b883eb86f110481ee82a702aa1b723b886618ec9⟩,
⟨3898,0x6dfb647af4d646a6c1d40d806482c0152096048823810e07903901a80ba05802080e003a017,16,0x1d122d70443037713921f5c2e708571e741ec86528f341dd41f7c6618894⟩,
⟨3899,0x3520f207403941b40d80680324110087,9,0x9d617b6235447e08fe1c86386070c88ae⟩,
⟨3902,0x1b23d7a6b23537a4007903a81d00da06c03401920ba05802a412c091047021c0f206c0330190094038017008003a019,26,0x4706d712b23c9849584b111923ca447a8f3b11c02b4c6f4078e110c3cd044c006e003233106868d6e1dc4330c7648894⟩,
⟨3902,0x1b23d7a6b23537a4007903a81b40d806482e81600a904b024411c08703c81c8088041010007403200c,25,0x78e16282c4c79f018e0cac1f883de87a1099c3ce86620d6e101201a4180025505fa3b24174806e003234347710cc3⟩,
⟨1964,0xdbf6c8c1e0070,2,0x3d607c3⟩,
⟨1987,0x6c8f5e9ac8d2066881e40ea06d03601800ba054828413e08703c81c808203a014007803a019,37,0x7ac0b9c0ec04de84f41e7c00fc0d1011700d2082c17e8f3d1d92189c7628f3210120c00037031406d23ad8512898914c02f0c7650d1a1a9c01f41f000191a1a3b8866182e9⟩,
⟨3890,0x6c8f4d9a3e07b03a81d00c906002c81600a904f825810e080039010407803a01c00a0040017,21,0x521076822d842a0e21097438543eb88f509360aac21e847e076a0eb01d80d4e1dc4330c3f78894⟩,
⟨3902,0x1b2307983a81d00de06c032417c0b0054824410e08103c81c80d4041,11,0x3a9c4430bb0139221503eb85d20b9c215c6618894⟩,
⟨3903,0x1af407981e40b2019,3,0x1b5817d02f7⟩,
⟨3890,0x1b23d3668f81e60ea07403781b00c906002f815209f04b024410e079039010407803a01c00a0040017,6,0x7990f3e19b82ddc3f789be⟩,
⟨1987,0x19d007503801b00a904381c80c004101d00a003c019,51,0x11f824d83ac076017383eb8b151e64095479f8f380ad21fbc3148ec51d921d903e1807d1e5e0ba41f0006e00320da475b0eb8144a29a4535038d00d415a85d087670ed21c88661032700ae0c505300c83178601d86800d0d1a9c3b886618077⟩,
⟨3887,0xdd5eb2353626612584041f20f107403941b40d806482e81600af04882200ba01d,16,0x186c2d443348b5b17300db87448e9910a2390471f8cd81e7233644e48377⟩,
⟨3887,0x1babd646a6c4cc24b07c83c41d00e506d03601920ba05802bc15809104702200ba01d,14,0x5ec096111f823807208ddf1bd63a247460b5c1e5e0ddc1bc09c9⟩,
⟨3890,0x36a1b23d6469b81f20ea07403681b00c906002f81740b0054025812208e04382000e406a02e8104074038014008003a017,28,0x12f803205a988cf11b0329479784ad0fae0aac25d842909be0ed41d603b0003600645e183690ad435387710cc308aa3b1422b088d⟩,
⟨3896,0x1babd646a6c2000f207883a01ca0da06c03401920b0044021c0ba01d,11,0x27585ed88d511f823f87208e8a1d122d701bb88ae⟩,
⟨3896,0x6eaf6a1b23d646a6c2000f207883a01b40d806482c012c091047021c0ba01d,14,0x5ae8af81d1203247208e4411fc23606528f381392006c00c888d⟩,
⟨3897,0x348010007f83f41f20e506e036015007c02080fc05e028,13,0xe9517203a845c50b7f1098147821a84c2092e3b0422a8ce4⟩,
⟨3897,0x6c8f591a6ed2004001fe0f907503a01ca0dc06c032415009104401f00e4071035010407e03c01d00a004800c,21,0xadb17462b107500e4011f82f6033304a609541fd40c384291e723b88762845609be33904288cc3⟩,
⟨3890,0x3647af4d6469bb3440f907903a81d00de06d03601800be05d02c0150096047021c0f0072035016008203a014008003a019,54,0x468051e01920a6074c06fb18e020b065c88d8194a3ce41d7885409be17402e787ac1e70215c799003c03441d1412a811700d20c00174801b00dc0c505e183690ad4353822a888d0c4e3cf0765020b1e7a3b2476284561a3434347710cc300323ad83ef8809⟩,
⟨3887,0x3647af4d6469b81f20f207503a01b40d806483001740b0054025812208e04382000e406a02c8104074038014008003a014,46,0x648e4411b023f06528bd708763cbc333051e0a440db81da085110a8336066c86e21e701b9c0be09c9009a12b43eb84bb0852137c1d603b0003600645e183690ad434686a70ee2198611547648ec508ac22343ef8809⟩,
⟨3902,0x1b50d91ebd3591a9b08003e41e40f107503a01b40d806482c012c091047021c0b203c01c008003a019,19,0x1bec46a82ad11fe04204700035036a05f079c09c900dc00646868d1a1dc4330c764888d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 6 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 6 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3887,0x3647af4d6469bb3440f907903a81d00de06d03601800be05d02c0150096047021c0f00720350104074028010007803a019,50,0x5d70af81d4a03247498e9818e032e446c0ca51e721d140be003c006a009c1d7885409be17402e787ac1e7c215c7978f3205d2006c034006e06d215a86a7088d0c4e3cf0765020b1e7a3b2476284561a3434347710cc300323ad83ef8809⟩,
⟨3887,0x1b23d7a6b234dd9a207c83c81d40de06d03601800be05d02c0150096047021c0f00720350104074028010007803a019,16,0x194a30506090f2f0fbe20243138f3c1d923b146868ee2198600647650456⟩,
⟨3890,0xd2002a00d6028,3,0x10ac26704ab⟩,
⟨3904,0x34800f105882a0122028,7,0x125c25d8435138427007608455⟩,
⟨3897,0x6d43647ac8d3769002000ff07c83a81d00dc06c03401920a8048821c0f8072038810407e03c01d00a004800c,10,0x74b8e4318e023f865c88d8194a3ce44468f32⟩,
⟨3897,0x36a1b23d6469bb48010007f83e41d40dc06c03401920a8048821c0f8072038810407e03c01d00a004800c,4,0x194a30506090f39⟩,
⟨3887,0x19d007503801b008703c01c80c004101d00a003c019,64,0x1e72173c3d60f400e8a05f001e003510a8009c2cc8857075e0ec04db04f41e5e1d48174806800dc0da45128a69131229a81c68d4e0c4e3cf0765076904163cf468d0d0d1dc4330c391032706282980641805700320f800350eb61d701f7c799056a17422f0c03b076710121d907648ec508ac1f0c6610077⟩,
⟨3897,0x6eaf6a1b23d7a6b235360f107403981b00d0064822010007902e816007001d,17,0xa09158827d072008fc17b61b8837888240a9c0ddc3d90ca51b723b887648745⟩,
⟨3896,0xdd5ed43647af4d646a6f4819fd07903c41d00da06c03241800be058025812208e04381e40ba05802080e004001d,17,0x97c01902d4c46788d81e7212ec1d608571e70006c00c83691a9c3b8844689c9⟩,
⟨3896,0x6eaf6a1b23d7a6b23537a40cfe83c81e20da06c03241800be058025812208e04381e40ba05802080e004001d,4,0x194a304c6088f38⟩,
⟨3897,0x69b82800c005401e40e204101e00e8070020,3,0xec026f85ce⟩,
⟨1987,0xce803a81c00d804381c80c004101d00a003c019,53,0xf381e801f5c79c806905fa3cbc3ef8f320416189c4048f3d1e781d907648ec508aa11583e1830005d20f80037001906d23ad875c0a2514d226241c6806a0ad42e843b38722064e015c18a0a6019062f0c03b0eca0ed233086868d1a1a9c3b886618077⟩,
⟨3887,0xdebed436460c002080f00740300148080032005,21,0x4ff0a1c34ac13200bf082a0a8401603af0110020000d8d341a9c024c084014e17860ba40370d0d⟩,
⟨3896,0x1b23d7a6b234dc0f907903a81b40d80648300160096048823810e0720350104074029010007803a019,26,0x1da802710ae3b2479f0cbe1d8a1f5c23184df1e5e1f7c03403691a9c11e4088014e178601b800c8d0d1dc4330c1748809⟩,
⟨3896,0xd91ebd3591a6e07903a81b40d80648300160096048823810e0780390104074029010007803a019,33,0x8e011fe27180da88d5011c05f037d86d702243b2476287ef0cac1f8879c080306d23b6468d0d6e055a0420088014e178601b800c8d0d1dc4330c174888d⟩,
⟨3897,0x3649af40a004a02380f307003000c005902b01040740290100074032005,15,0x105423f03af01000134231817c1d8a1b9c76486d60ec80ba40370369⟩,
⟨3902,0x1bd7d37668818009804801c80ac04101d00e005202000f0074010005,18,0x67c8247015a010c02380860416006c0340369064e0c505300bc31d6c34006a70093⟩,
⟨3887,0xdbf6c8f4d80ea060010407803a0148080032005,6,0x79787df08c61fbc7710cc3⟩,
⟨119,0x67401d40e006c021c0e406002080e803c019,49,0xf3805fa13d01d78627004e3cf07648ec51e5e3cf84048f39055a0420088014e0f86353869a0d1a1a1a3b2877107220ed2330c661007713122894641838d1d700c003b382e907c001a8034006e00320da41938057062829805e18076⟩,
⟨1987,0x1b23d3767443400f907903a81c00da06c030014209c04c021c0e404101e00e8070028,5,0xa9f1e5628d84ce8bc3⟩,
⟨2461,0x6d43647af4d4e69b435011807402e01600a904380e0040019,10,0x17981100c4e058477b088500dc00647648ec5⟩,
⟨1987,0xd91ebd3539a6ece883e41e40ea07003601800a104e021c0e404101e00e8050019,26,0x27a03b0133a215c58b8e951c2e382c3e18b1f16220c0017483e01a1a35387710cc30fbe20243f6845419083b247628ebe⟩,
⟨3883,0x1b7ed91ebd3591a9b07503801b00c906002c01520a104c024410e07903901a80ba05802080e003a017,13,0xe0b146c22184c489831e7429805e1837811283ba83ef82b1⟩,
⟨3883,0x6dfb647af4d6469bb3a20ea07003601920c005802a414209804381e40e405d02c010407403800f007402e010,39,0x252c4a90be817b023ec6528b211192234456d0b921e6815a847a888513122a7c6ed8e411c2e0e2c7068e0a1c163ad8042820b1e563af05300bc306f03b1475f08941dd41f7c3f682b1⟩,
⟨1987,0x6bd01d40e006c021c0e406002080e803c019,54,0x54f838b0ad43ad8590820b16022c184de87d70b9c0ec027a0f2b04aa01a431382fd00fa1d483e18f3d06003af0174806e06f03b283b48d0d1a34353822a00ae0fbe20243b20cc20fda0da402b8ee219861d987648ec51d7c2f0c03b001907c001a803b8767⟩,
⟨3883,0x1bd7da86c8f5399fece8e5d83500f905802a410e014,12,0x4160094313888c02c2232077b088500323af85888b1f⟩,
⟨3887,0x6eaf6a1b23d4e67fb3a39760fc06a01f20d806002a410e04101e00e0040014,10,0x42a0ef80b32215c1d783b009e83cac6a70ee2⟩,
⟨3886,0xda86c8f4819d1116072035018c07503601920c005802a413808703c81c80d404101e00e0050020,19,0x252c4a90be817b03cb85908ca511f610f046488cb11a22b685c908f5110a3b0444a0eea⟩,
⟨87,0x1d40e006c021c0e406002080e803c019,60,0xb9c1eb01d80ef909e83cb8313807d0ea43cbc6ed8e951c82385c7068e0a1c1628d8760833e0ad41c881c083820f86115005707df1a9c34344048eca1dc41d903b48cc319841d987648ec50fda3af803b832706d20de002b8a6006282f0c03b03001d781d9c17483e000d422600370019⟩,
⟨118,0x1b52d9184001f20d805802a412c08e044021c0cc064,14,0x6380bfd1d2c031070c0e1511ea2c74465878e11ee006c00c8b11⟩,
⟨119,0x1a6c0a0044018004101e00e807002f0100044018008,4,0x3c40ebc07d022d⟩,
⟨118,0x1b23d4d03a81b00c0054828410e07403501980c804101d00c803c019,51,0x3a244430f2d13922c5442887db0c5217442e7007d106001d84dd088c041601dc42b83ac08fc124c01e004f01283b00132056906d226245128ba1068e29805e182e907c001b800c87e00fbe1e486800d0d1a9c3b88661838d1d6c3ae075f0ec5⟩,
⟨118,0x1b23d6303a81b00a104381e80ec07403501980c806002d015808203a01900a003c019,67,0x1f6c03e0c430c521a4c44a08970898395070b8e061c0a25d455288540b200df86c48d0f03c61a60194016601280ffc0ea81f20d9805e00bb8136056209901558b7d01f403f8116804700a800d81b4876d1e300df42eb05d70bb2179003b045605d20f80021006e00321e486800d0d1a3437347710cc3071a3af87628ec9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 6 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 6 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨87,0xea070036010e06002080e803c019,32,0x68e325c1b482eb04c8118c049803a00ec3af87628ec91dc41d446618cc2059c1430408080f101c1f943e207a50e5e1c2c02b82e907c001a80370019⟩,
⟨118,0x28207202b015007802000e805002400c,5,0x17b1a2a09086a48d48⟩,
⟨1987,0xd7a036c0ac054,3,0x1b506348c5e⟩,
⟨3886,0x1f908003e41d40e806c02f81700b705802a412c087,8,0x116e285456c8ac11c343a4c74c08ca⟩,
⟨3887,0xdd56c842000f2075036017c0b805b82c015209604381e00e406a,11,0x32905c38caf18e02e387970eeb10041f843ef0808⟩,
⟨3896,0xd9109282300ea070036017c0b8058027c13808703c818008203b0100074032011,72,0x15882f6c6580cac13a2329045a89751e6821404298efb0ade15c067e8303124e345c68a0e431bee380c0bd83241c32385870a87211dde166044a07c30c520bf817b8f2600fa01641748898115c01b82bd050a006c011c45e076a1018232822b087b178613103b60ec51d921da05be87de10103b8877907651e12149816700190ad815cc291076d⟩,
⟨3897,0x1af210283580f207602f011806e019,4,0x51a0a6037e82fe⟩,
⟨3897,0x6f5b69db2210284401c00d806482f81600a9053027c13409604381e80f206002d010407c037010006402200c,29,0x5940ba4214c55487211e7214d43a788d50c3a1ec44ba80c41e683bec7218e031c32385477785981128006c01b001910180b383b60dc7⟩,
⟨3898,0x358c11004f823c10e0490100044018008,5,0x2320d3003ec44f81f2⟩,
⟨3901,0x86026c12603c81780ae04901f00e006e03201700a0032006,7,0x2f43060283052414c814c02f2⟩,
⟨3901,0xdeb6ea75e42180bf04d824c0df04f81e80f204902080f806e03201700a0032006,9,0x5940a6e17484298aa70dfa3cf43a782e9⟩,
⟨3902,0x11483c41ce0be05802bc14c08e,2,0x5a9897b⟩,
⟨3905,0x369db21d36067c1e20c105f02e016e0b0047021c076028,12,0x158415e058e0f3e1948113470b8e061c0a3b0c4650456⟩,
⟨2171,0x6c8849410007503801b00be05c02c013e09c043818008203b0100074032011,58,0x2ca05370ba4214c55487211e7a1d3c4ba8f411e7418a479c833302f605e00bb8cfd1a2a34ec6e38d281a1834286840d071e703c2479787de1194202022b0ec51dc421ec4060ec91de40b383b287680ed8006c03704c40ae614282b60bc3006c011c00c85260a4422f05be876d⟩,
⟨3826,0x6d4364611008003f41e20dc06c03241780b805802a412c0870100044018008,13,0xba3196032b06528f341df6390c7500e191c2c3bd87750894⟩,
⟨3849,0x6c9358e0e003001680ac054,6,0x3690c6918bc1c8836b876b⟩,
⟨3826,0x1b2308003c41d40dc06c03241780b805b82c015209604381f00e406a0100044018008,14,0x4270ea0101238583ef88f51de42c5444a08ca1a003b884288cc3⟩,
⟨3896,0x1bd7d36099c1500410100064022005,6,0x35822f08ac0ba40370ec3⟩,
⟨2244,0xd91ea684ce16c08003a81b00bc05c02c012c08703d01e40e406a02080f006402c0100074032011,21,0xef211881f5c3148f0400fa0ba40370b7d006c011c6868d4e0e8a016c68d0f381d8a3b886618019⟩,
⟨3814,0x6c8c2000f2075036017c0b805b82c015209604381e00e406a01e00e0064014,5,0xee60fbe200c4048ed9⟩,
⟨2244,0x36479a213384001d40e006c02f81780b8058025810e07a03901a80c005a02080f006402c0100074032011,29,0x7221e6e32047730621118835f06ce8242048a0ba4034006e16fa3ce07628ec91e120ab402a06e700b2343402d8d1a19843b886618019⟩,
⟨3826,0x69003520f207883941c00df06d03601920c705f02c01520a6052023810e03b,17,0xb38158815e06308bd011cc274c79d8c34115c225058a8e161cd2385446a88d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 6 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 6 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<61 then (if page<30 then (if page<15 then (if page<7 then (if page<3 then (if page<1 then 0x7600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80140027004c009403c0024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c1e24002c00500090010001c00304dc11a600140020251000600080008000 else (if page<2 then 0xe801cc039007100e001bc0370f1a1e1c01b4036006b00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b23ba477e0f041de83ce002c005600aa22a817f805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040007e00f801e803c else 0x16802cc05900b1016002bc05680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c01363c6404d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04200831e540208040808000fe01f879e007d1e483c8003d807a00f202b879b8075)) else (if page<5 then (if page<4 then 0x1de03b807680ec1e4603ac07500e901d0039c07300e501c83c9407182d401c40c0407080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e3c1406700cd0198032c06500c90190031c06300c50188030c06100c1018002fc05f00bd017802ec05d00b9017002dc05b00b5 else 0x250049c09301250248048c09101210240047c08f011d05d6046c08d0119023000a40958117022c045408a011302240444088010f021c0434086010b021404240840107020c3bb8082810402060408080810001fe3bec03e02ec01fc01dc07e80fc01f603e807c80f801ee03d807a80f401e603c807880f0) else (if page<6 then 0x2d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143028405040a0013f027c04f409e013b027404e409c0137026a04d00998132026204c0097812e025a04b00950129 else 0x34c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f02fc05f40be017b02f405e40bc00761e4205dc09b02d602ec05d40ba017302e405c40b8016f02dc05b40b6016b))) else (if page<11 then (if page<9 then (if page<8 then 0x3cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7 else 0x43e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c10f62310105820a041208201038206040a08101018202059a080410001ff03fc07f478d81fc03f63c6077d0f0103f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e7) else (if page<10 then 0x4ba097012d825a04b2096078402571e4c095812a825404a60948128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b477a822c045608a81148228044e08981128224044608881108220 else 0x5360a6814c8298052e0a5814a829405260a481488290051e0a38146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a827404e609c813882701e5609b8136826c04d609a8134826804ce09987730ef004ca0990131826204c2098012f825e)) else (if page<13 then (if page<12 then 0x5ba267478f82dc05b60b6816c82d805ae01a802b82d205a20b4016782cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c else 0x63e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c0818002fe05fa3cfc17e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb477f02ea05d20ba017382e605ca0b9017182e205c20b8016f82de) else (if page<14 then 0x6b60d68759835906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3037d1e000d141a203430f780d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320 else 0x7340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e1477203841dca17301c1038107000dfc1bf037c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c)))) else (if page<22 then (if page<18 then (if page<16 then 0x7aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d98f3007640ec41d803af075c0eb47718eff1dce0eb01d583aa02380ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b else (if page<17 then 0x828104c20904110820103c207040d0818102c20504090810101c20304050808100c20104011d6a10001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d6 else 0x89c1134226044b08943cc82248448088e111822284440886110822088b31e82110021f82d51e4e10f821e843c087610e821c8438086e10d821a8434086610c8218842f085c10b4216042b08543c4c78e04290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b0415)) else (if page<20 then (if page<19 then 0x91a1230245848a0912121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231008608c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a211407a0044f else 0x99a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e) else (if page<21 then 0xa1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426d84da09b2136026b84d609aa135026984d209a2134026784ce else 0xa923bc477b85480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85381e2214dc50a05360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a078b85270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f))) else (if page<26 then (if page<24 then (if page<23 then 0xb08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc7810f1d1de43c1c2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b50569086015a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e0a9a15302a5854a else 0xb8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b32165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c30585) else (if page<25 then 0xc08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f50f310bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a3ca02e585ca0b9217202e385c6 else 0xc88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c3030605)) else (if page<28 then (if page<27 then 0xd081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c3230645 else 0xd881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c3430685) else (if page<29 then 0xe021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60f861b5436a06d30da41b4436806cf0d9c1b3478484880d981b2c36506c90d901b1c36306c5 else 0xe821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c103818702))))) else (if page<45 then (if page<37 then (if page<33 then (if page<31 then 0xefa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa0b4c3aa07530ea40b383a88eec0ea03ba03a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a18742 else (if page<32 then 0xf7e1ef83de87bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e else 0xff81fec3fd07ac0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f707758f2f0fb61f683ec87d81e6c1f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f083e087c0)) else (if page<35 then (if page<34 then 0x107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd else 0x1dfa21e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8493086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d) else (if page<36 then 0x116222c045788ae1e6a22b045588a91e0c3c2845408a7114c229445208a311442284450089f113c227444e089b11343ccc78b0f141132226044b8896112a2250449889211222240447888e111a2230445888a1e7622244440887110c22147960f291108220c4410881110021fc43f087d10f83c407878f34 else 0x11e023bc47708ed11d823ac47508e911d03c7847388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235077b08d211a2234046788ce119a233046588ca11923bbc46408c7118c231446188c21182230045f88be117a22f045d88ba117222e045b88b61e5c22d445a08b2))) else (if page<41 then (if page<39 then (if page<38 then 0x125c24b4496092b125424a477c8928124e24947868924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f4115a23cc47908f1 else 0x12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933126424c4498092f) else (if page<40 then 0x135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f010a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e079f097712ec25d44ba097312e425c44b8096f else 0x13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df8f2d137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af)) else (if page<43 then (if page<42 then 0x145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0f0b142a284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010f22140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee else 0x14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d) else (if page<44 then 0x1dda3bcc5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d else 0x15ce2b985728ae415c62b885708ae01e182b0856f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac78a8383)))) else (if page<53 then (if page<49 then (if page<47 then (if page<46 then 0x16442c845900b1f04de2c7858e8b1c16362c6858c8b18162e3be07750598162c2c5458a0b1316242c44588099e161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae8 else 0x16c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b23) else (if page<48 then 0x17442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b63 else 0x17c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba3)) else (if page<51 then (if page<50 then 0x1842308060f8c1e183a307060d8c1a1832306060b8c16182a3c0c60a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be3 else 0x18c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c22) else (if page<52 then 0x1942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c62 else 0x19c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca2))) else (if page<57 then (if page<55 then (if page<54 then 0x1a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce2 else 0x1ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d22) else (if page<56 then 0x1b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad235a06b38d661aca35906b18d62 else 0x1bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da2)) else (if page<59 then (if page<58 then 0x1c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de2 else 0x1cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e22) else (if page<60 then 0x1d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e62 else 0x3b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a0eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea2)))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 63, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<3903) : wantedMask i=outRhs i := by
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
    · by_cases hh53 : i<3392
      · by_cases hh49 : i<3136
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
        · by_cases hh51 : i<3264
          · by_cases hh50 : i<3200
            · have h := outPg3136 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := outPg3200 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
          · by_cases hh52 : i<3328
            · have h := outPg3264 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := outPg3328 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
      · by_cases hh57 : i<3648
        · by_cases hh55 : i<3520
          · by_cases hh54 : i<3456
            · have h := outPg3392 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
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
        · by_cases hh59 : i<3776
          · by_cases hh58 : i<3712
            · have h := outPg3648 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · have h := outPg3712 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
          · by_cases hh60 : i<3840
            · have h := outPg3776 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · have h := outPg3840 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<3811, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank5220) j)) : ∀ i<3903, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
