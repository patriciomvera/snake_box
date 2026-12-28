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
    let pair : Nat × Nat := if page<61 then (if page<30 then (if page<15 then (if page<7 then (if page<3 then (if page<1 then (0x300103101002020c0102380103180103080802020404020132d2018060070c054807021b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f20210c0201af143c031e0502318a0180402018180602713402082608020208070c0b031409081804031507022d33fb01b33d08071007032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e0335db7c03240428190c080201e32d358803020218020104070a0c021b02a201994020010f040b090301872d02a52d32a8045c35080418031d07090309070201af260a0c1a05043793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508040308010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a5010503a038040321050131cc201805057a0414080103c5010503b9010503b038040311050101c020100f040201c0201c030905011001d70a0e10080706080101c020100807050601338c04852010080604070132c2010204c501020185010215010234883c5a264003090e080233dc0201800a040232ec01030189010334c45a2656040378010408010331e801800604040201c02018070302040700,475) else (if page<2 then (0x318a01801f2216220911080101b11ac6020201b31ac502024001023001020801020410020136da1829040605032d34a2080f294f3402010301051e0d0204b531eb1f241c1c0401170c0a0233845020470917091f080332f004af08070907060336bf3c0417210304050f09010e01012f30871b028301804e121001460a0201e00b0c080339060233d43003040c1430070202ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050260019007080c0431010f0f0a02318a7b085d01180603318a0180600117010e070232d05c643e0d050201c01b24030337241b0a0e0c0c070201c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070301872d31bc04a6051310070302eb308503bf672107060301c0211806040301e535b1020533b1028024030433d804420201930a1a0704338d03d831070319010408090201d72803050c050133e5040801c804023801022001032d33b1040c04080601290f0a3f1b200e021801023001031010020208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080234af01f807033d045108080204b5328a431d14040f05070901060101061ad20202061ad102023c01022f31dd019f41100f03650803202002021c04050300,509) else (0x1c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c02010080703060130b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701865b32f6106c0c0b61090136de080c18040236de180c084805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c44060110100202180103080802021c01030c0103040440030131b87710390f083c070132a420018040010f0f050c330a0132f003a641071424060301b7091f0818050232f003e7071818110f24080101872c32e301e1280810030c0b0d0811182023100101c11e110f0321060101b11ab6020201b31ab50202400102200102319801c03008285a0907020801020420020133e504087418251f0701318a0180400f08211b0701318a0180410e08220602318a0180370a1f18011a08012d32cf018060170b2d0702318a0180410e082418070102e81f02430612030315090101e0130c032d05022c5d30fc02eb5f211f0612090302eb33ab0a43330a0509080301c137020433f93006087801073208090402eb30f401f80721170a0f670a0a0536a05f20010707060301f1070106040301c126140304713e032316010410080201f80702045729040f05030d070202d001072d02a5318a01cf08210603019f301118040336de2419040612060301872d34e24906120619050a090b04391f4d0a2913050908030a430a290a0702050306070b0204b532ae380505120106080201872d01b5019d32917f0502110902050c0202d2318a2501aa0821060436a01f3c07190517030414050b00,596))) else (if page<5 then (if page<4 then (0x3e01030e0103060220030101807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e010306021003012d33ed0e1057018003070509100b0301c02018030401e0010e0907050d07010c010101e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e010238010318010308080202060202011001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100806010181070101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090101bb25020401c0201807040201c0201e030301c038020401e018060111050101c020100f09060600,343) else (0x2f050309101709070435ad7e12070920060535ad7e19090719060f08030e724f2906010509080301c001060f03020430080705080201c0300f030401c038020501f0080703021c0601318a7b083d2018060202eb33b5373f0a050632db01913f030707070504180a0132f004aa0508070907070202b301c02018010611070101c0201807030e060101c11e1907140d060131b80180370c1d2406022d01e330aa0301a53636030c0920180721010b0309180f0809091b18022d01e330aa0301a5363601020c290a0e071b06010b0309180f080910141a02318a01804020180c0602318a0180600117010b070201b71808091f05031e625f1906010519080310570a0f40270a0e050b0a032d33af01bb03062f33b142027725060501c020180304018a6219040113060536d6084108070506052f12063803020407080301b70a370106050301d90719040205060201c0201f030401c038020501e0180703020c060101e0011806053306026001970809073106056001900f091f19010f0f090a0101e019040205050707010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670804019f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf12100e05050201c0201f030401c030020501e0100f03020406010a764019120f050a050202080c0010100202180802021e01030e0103060240030120010230100202380103080820070400,582)) else (if page<6 then (0x1f00c03030201f00e0141040103af010503aa010503a7010503a20105039f0105039b0105300c022220300c02220a0a00018001011010020218010308084003012001035919fa02045b19f91e030308023e030120010310043c030138082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180802025c5a33940f12300e14050a021a0e04080710110140010308020e03014004020202020c0301083802022020020204a2010320180202300103101002023001031008080301400103200103211ab20204231ab11e020605014001032004020202020409040061480c0305071d1807420f0f410d0101e0100807033e060101e01002050180610f080705060201e0100f030401e018020501f0080703023c060101af1435030302a301c0012f0807060202339f38018a2e0b0421080101c0300807031e060101b1102f0f051c080700,352) else (0x818020110300202201002023c0410030140010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402018060100c030906022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070136eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c708111c0311060101c0201c03030e0601358f5b045c41050401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc03030608050101cf1c02181c03060402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f03020c070002a531b70187030101800101600101400101300101240101220101100101080101040101020b0200,382)))) else (if page<11 then (if page<9 then (if page<8 then (0x1001030208020204043803014001021001020220020108180201103002022020020208180202201002023e0210030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e020230010310100202300103100103020e02030101c020100e010f06002d30b51b01fd0180540c1001130a02018060100e01053c07012d30b71b01fd542c5d0310180a02018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060101c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e0109050201c03e020501e01e01050408060101c00f140d030c030e080001800101700103101002027c01031c01030c044003010180010320023e030120010310010304083803014001021001020420020102a432a3180d0400,352) else (0x1030020230b801c03f0355050320200202200103101010030130b61801a83f0a070106090f0a010180403f030f10060240010320020e030103db2f8502af5b045c4407020180403f090b1006022f8502bb019f1031070c070240010320040c03012f8602ac7d043c123607024001032008020232ac0180403f05021a0708020206020204010331d802ca160a081a0608110315271f061b0f0403812ebb02e7160a081a0204081a0f0d08080a0619050a060c030408111a0031e601022d31b9018003012f8501bb01af141d101878080138019711071805073801a807090f19100f0901770b015001901f090f1913020a0a27500c0101e0100f03023c060101e0100f05040301e01f020501f00f03020438060134c4500a26262a0601318a1c03110c03090416025c0b0201c0300f03021c0601019e2f85038a107712060201c0300f0306050201c0300f0504033381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131f9200183030301c0201f03020c060102a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f0302040806012f31b7027e021006000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032008380f0400,500)) else (if page<10 then (0x36960a3e050c270a0e050902338d02ea5f0d330911031009012c33aa1c031809131903041815400d0333aa6f1c0438191c07020c3303020406020c040c0a01318a018708022f21180b080136fc1d020109120309080101c0201c0303060601019f221f011707050701318a0180370a1f180a070201c02018070302140700368f010135e1010132e30101018001016001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b01050397010503930105180402422018040242090101910705020a07072226090103da010403d6040321040132d618061940021d12080001800101101040030120010310023e03012001031004020202023c03011b03d1290303200103100802020206020204043803012020020233986702033010020234ab0104019d339007092005014001031002020201f70809010631011e080140010310041c0301028a60601f26120602348d010340010310080202020602020404020233f801ee020107040318080136f018110e010915110800,390) else (0x20010302040403012d31aa02d423180601500803201e02023808020238010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a13607210119072108014001883601051c1e060418600b05018040380601051c070101c0013707040301804038030501a907030e2a0601110802018040380704040180403e0305018078020601c0380601050c10070101c0201e0105041607000180010160010108010204400201103002012801012401011e010110010130ff03e016370905013801023c0408030140010304020603013c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c010603990106039501060390180403113006015b1206050711030924090134a30e08121a06010707130f0f06082e04061e120101872d34e24803020330080436964803020c270f070336e3010603a5010603a00106039c0106039901060395010603903804060e10140700,388))) else (if page<13 then (if page<12 then (0x20180803012d2f582f31c5019030300807224f180d022d34a3070f121a06010707224b0401170710012d2f018632ef3f3a0d5a0802060e0a203a26410702081801c00303400103200206030132ef070e0a203a264208020a0838401f2306020a0851271f071c07022eef03bb4f20030506014001032004020202020419040030a201a21001c0012e01910701328a01027131e102022d31df018003012ed702f4407f0401308a01c0192c7b050133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020030631b0180202021c18030c0a6f0b0101e0180703023c060101e01807030e050201e0180705040301e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b479060401328801047331db047c040201c0201f030204060131d90c0804030c1f7d0804329f01067331dc037a0201031808000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c03010180010340010308100202040c100301200103081802023e02080301400404170400,471) else (0x1c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f10050201f95a31cb040d610e040c09024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a05000180010134f901032d34ce020334817a2003021808400301338701f80a023c5f060320010308023e0301338701f80d3b5f050320010308043c030101f807050c1f050201f807030f1e05022d34ee02032001030801035b34ef02045b34ed01100402020e0202040c30030132ac01b0103f030202210801400102082002012d32cf01f80711012f1f0801021e02013298710b0401205717080101872d31bc03a6483818070210010236960a3e12260a0e070232c40195220a2d02010707100a0133ac019f020232ef40020208380202202008190400,398)) else (if page<14 then (0x308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0104892ed802ca0d1225021a02050f0e600d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b7018024040102d3319c1b0180061e060102d331b60401830403039d0106039801060394010603900106038d010603883c03030e10060102d331b7186806120c07012f8504ad02022eef0390019d0302328f01044331b6200183040231f920087b040231d9401003033299080873040231d03f050507100a060a680a0202d32eac03e0030330ff02f0704d021c060003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002011030020101f731b7061e015b250701400102402002020401020220020108180201403c020220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c02021b0400,401) else (0x34e8437e0a080d060334ad018001850e0a23060201fe0102071b1d1f070102041c0301400103020818030140010302100202080810030120200202021e02030134eb3f040401b8050418080235ab601e22072006020f011f0b0032b2010245328702021732850180030130b201c01d0a17060478080130b201bd062421087007010283111e0f010905096a090130b201bd0624170613070230b201c32426040330a701bf0a1f0a0e09030c09032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b0132ed41020e020c030d0a680a012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe01050408101e07000180010101e32d33aa04080188060233af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e0202080830030140010204200201021e020101c01f2003060813070110100201202004030104ac010201c03f146804024001032002021d0400328601027131dd02022d31db0180030131a21827030608070306090731a218270306080705040105040203751c1000,480))))) else (if page<22 then (if page<18 then (if page<16 then (0x4043803010180010320100202020e0202040c02020808300301404002022f8503ea020320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c02020808102104005f30700504030180601f0302043807010180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e0708020180601f0c080429070135901d019b030204080f21090131b2018d020826061d031b09010180403f030204180701018040013e0505060201b5019d31d0080f29410e31070a0401b732f30708100218100721011531050202011712010180403f030e050201c31c20030605030180403f05040401807f020601c03f0302040503028a6060450308060235aa08380180040633b301ff2120013610070701c10e30050401071008010180403f0504090f0701019d31910180403f05040c0c0901028b01c03f030f0609070101b72e32c50708100218020e07130806011531050202100816011801b70a0620030608070306200c002ed70390019c030101800101328108087204011e0240030133ad01fe0d355f050320010302043c0301200103020838030120010302100202040c020208083003013e02201f0400,475) else (if page<17 then (0x300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1010603a20106039e0106039b010603970106038f08060121200601018040380601050c07012c32e102cd3f02010912010504160a08300e010912012f048530a03835542f080703260b000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136da0c09030436e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c0300807030224070001800101308401e00718050c2d4008010180010320023e0301018001032001032f8501cd01ff140a04060202023c03010180010320080202020638210400,391) else (0x31c401c32d080a1e60070131c401b70c240a30060231c401f001070c1c060330d002c42107171106033288380401050203190c015f0b013398010330ff0390133d43050102d3329010043d050302d33290102021093f070101f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f0c032d01b531cd01ae300306010722074c130d0133ab070977040233c6160c4c040234c4382226261206012c02d331d819082001072a2625040f0d0132cf301001830402339701046f32aa02043389010571329a102059050233840e110f0a1004010a03074d0c060e014531fa0204328d01052f31e030100185050232d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f040201f932911868060e060232ff0105713290020532d1301001830403339801047132a97a030333811009176305032d01875a7130a901f008293f1a0a0333c6010501f932a96e0c040301c0300f0302042807000180010103f05002013c1a9802023c1a97020210010208010202400201202002014040020278010338081003010180010340010308040c0301041ad00202041acf02024001021008270300,470))) else (if page<20 then (if page<19 then (0x1f00c0321040201f00f020401fc030918200501019d32910180140401019d32900401830e0501712fb203957c040a06013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e0301001830502318001c03f0505170f5112090234b20103019d33970203028f3381020301f932910180060c0502028f3285018008022c0600018001012f34bd026b100502080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080110010308200202021e0202041c20030140010208100201020e020101803d122907050907010838020233fd01033010020234ab0104019d3390020433de4f0709040230080803015b31bc020d5b0230e001ef083018380671130520110e025001a807123005035001af1206200a070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a902022f3293020201b430a302f5022c0180060132ff1020030232cf400917690501018101d0140d200f2160280900,429) else (0x100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c010140010302080803013e0102301002020e022f03003390010201c932d302024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe010918200501019d3291018012040134ab040f030101cb32be02081c610c0701338a010401cb32c902044532c70878040201c03e010504082e0700018001010c044003013e01015b2d33b11908381f05033d0a01100103040838030110010304200202081820030101891ac60202018b1ac50202400102300102041002010e01012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c040201022d0200028f31d001bf03012fb30390018f030133ab040f0182040132d0010201df32bf02022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c0309382c0600,371)) else (if page<21 then (0x18001014201014001010a010101a501024001020408020106010140400202780103380802020404020103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d0201090601452d99067a063206000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301404002023398370203103010030101800103400103018701e332bb0e161a020e0801018001034004020202020c0301019d32e0020433c637300709050101800103400808310400397a0f0f0f202101070f090b0201f00f03020438060101f00f03021c050201f00f020501f106080306050301f00f05030401ff0302041820060101f00f0622190501048931e1045c20030607020180403f0302040807012d33ab0801f0010608210f0a07300c00018001010e024003013c2f0200,351) else (0x1f807140d0f1106015b2d33e0450183030507032d33ab01ff03020330070201ff03150c1409060101a001fa020601030208040408041408380f0003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c70030140010308010302200202041c0202101060030111030d1c0401050207155d0b010711101705050710010d0c4f0c01060240030134a30f07121703020507100a1e0608330f01080103021030030101ff03020c10210601080103022002021010020201ff050c070a050201ff050c100120060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090234ad01807e1514160a0701400103083802023e0208030101fe0105090a29060201fe010e0a0920070701020404030140010208010278060237040004b101013388010201c932cb02024332c902024332c70180030101c0380601050c70070101c0380601051c060201c038060111050301c03807030501c03e020601f80601050c050301c80f2c060107070310600a0101c0380601052b060201b718290601210f51080101f806011130050101f8060121040201f807020401fe0111102005010a3503020505121908030a350307170b0e470a360a00,466)))) else (if page<26 then (if page<24 then (if page<23 then (0x4002023d040001fc0303060830060101fc03030618050201fc0309030401ff0306081020060134af018001910f07193c070001df33b002012f850102432eac049003012eef02f001a003010180010132cf301076040133920271030132ff10086e040132ff10205604017132c6500301319701b7010c050105020f02090e07030216100331b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060103f0010204010302202003013c01023e0204030104023b03000187338902022d338702022d338501800301019d32c651030101807c020141050101807c03030301807e020401fc020121040201807f0608132006013383010401f931e62b0180040233ac01040189338102042f32ff067a063a0600018001013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020001f80703020c3006015b32d101f807050c070722090101f80703021c050201f80705030401ff03020c10050201f807050d040332fa01f807080a0f20070101f807050c111f060101f807031e031d060101f80714041811380700,431) else (0x35af7c060618050201ff09090f1b050101ff0503091017060134ad01800184010b100716080135af018912140c05010b030c040b08181012090430043401971110040404030809180f09013f0403411400048a01010187338302022d33810180030101c03f03020408700701030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a071060080133cb080202030306082b031e0759090131d301993f090a0e060301ff03060b0d0f51070132ec490e1011050231d20201be02201f070a4809013f03020c07050d1008020a0c29050203051905030703470d0101ff0302040830060101f93291552b040101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010102043c03010404380301040c02020808300301041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f152d070101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810050234ad018001880b0d20060101fe01020f130c113e080001800101308601c736144e050104023e0301380101020e3003011010200301404002023c040201018002023d0400,501)) else (if page<25 then (0x180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d090201b70802040c040b4101430a012d32cf0180600b0c05060802018060100c030306070101d7091001080605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c02020818020210106003010e01cf2101050405050401460b015b2d34aa212807210106400a0102023c0301020602020404380301020e0202040c0202080830030134af01807c0c092a060134a61302100f1c04180a06080708290e0101ff0302030927060101ff03050c240501021e0202041c020208180202101020410400,356) else (0x80820030110010308021e030110010308041c030101f708060a040201f807030f0618060110100202180802022eea1c01b27c73222c0210090120010308020e030101e2349e361c0d05013585060199030320010308040c03010818020232b601f00f0504012607031b03d119030310100202100103080808030120010310020603012001031004020202020449040033d201025b33a702022f33a501800301050304030e1f030e40090101f0080703021c06012a01b607090f05061e01090f26190d0107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d5001261009090133fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e01030e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e010504460800,362))) else (if page<28 then (if page<27 then (0x10027e030120010310010304087803012001031001030440020208384003012e522e03010c042003011001030408180301600103101002021c0410030120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa01022d33d102022d33cf0180030101e0100c03030678070101e0100c03033e060201e0100c0309050301e0100f030501e01c020601f00c0303063840070101e0100f09393f0601181b03d12e040101f00c030918050101e01c0303060806012d33ba100183040233fa01042f33cd027e024c060001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c010302020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012f34bd02730820490700,339) else (0x404180301602002021001031b03d109101005010180010320020e0301018001032004020202020c030101800103200802020206020204040851040001f00f0302041806010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f801022d33cf02022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c0401804d0400,330)) else (if page<29 then (0x18080202060257030035c8010134ad019d0201349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f80601111056060035cd0186020101800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02023499018502022f33ce180801830502349e01042f33f302042f33f1027e040201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d33060402540700018001012d30b71b02d12e5b06022d30b71b02fd540920070110021e03011004020202021c030110080202020618510400,383) else (0x4100202020e0202080810030160200202041c0403011c03eb0202018001032002025d040001fc03030e10050135af7c150f5c05002d34ee02012f8503f00201348101980201018001012f33f1027904012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b03002d349d02022d349b02022d34990180030101807c02012105012f35831e62110d06012f35831e621205022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c10030160200202081808030101800103200206030101800103200402020202045904002d2ec50180030101f807030e1005012f2ec1047c045806000180010106022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011801021e020803010401011e0102338701f80a023c570802570900,356)))))) else (if page<45 then (if page<37 then (if page<33 then (if page<31 then (0x2060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030102021c0301020602020404180301020e0202040c02020808106104001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f0302040870070101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b0708091840090101e01f03060833023b080134c201035d33e74d33040101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce120703021303260711280e0134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040101ff0302040810060134c45a1b0b6005000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe010504081006010201fd050705020529023e025e0c000180010104021e0301040802020206185d0400,413) else (if page<32 then (0x801020e020803010401010e01020808020206026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134d701022d34bf02022d34bd02022d34bb02022d34b9018003015b34b904027e0501018934a90180030234ab060c026c12060103ac31d90e720e05025b31ff02a5152c0e01061b1e0a0334a90806720602060466090001800101080102041002010e0101048931c5080854080c07010801020c040803010601016f19e802077119e7086806020e07020c01020808020204010201b45b30ca02a6090c03411f0e0f01040d010201015b32b301f0153b37100301650a005935c102011734c102022d34bf02022d34bd02022d34bb01800301339e427d0604012d35bd02022d35bb02022d35b9020201b234bb04018004022f34bd02042f34bb027e04022f01b731c401af410107072101210b0231d9018012030203a6010403a20104039f0104039b01040397010403930104080402720804026408000386010202ea0180020120027e03012004020202027c0301200878610400,389) else (0x34e301022d34e102022d34df02025b34b301807004000180010102040c03010404080301020e026f04000180010104020e0301040802020206080301040c0403011002026d04003481010133d30101019d32e60201028f32d002010180010133d010205e040132ff10083e040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b7020134e901022d34e702022d34e502022d34e3018003017134ad08780402018934af080140310603018934a10e08121a06010707130f0f06080f0134e101042f34df02042f34dd02045b34af067a04025d34b701202039060234b30678030334a90806720602066a08000180010108020e03010804020202020c030108080803011002060301100402020202046904006f2ee50202592ee30180680400018635be0201018735bc02012d5a35ba030101b733d4018c030101800101018934a9018011040106021003010c01015b34b102035b33d90180030234a90806720809670700,370))) else (if page<35 then (if page<34 then (0x18119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a0600018001010202047904001735990202358701022d3585020233d101800201338701f80d124821060107030e0a060111301e090134ff0d12291807030e10090134ff0d12291807050d0f780a000180010132e102c9040184040232c401b101f50f09130f070332c401b11e01c017181011010e0a020206027704000180010134fe023e030234fe10304c04010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035d901012d35b2020134ff01015b34d6020101e301025b01022d01020234d402010180010103dd2ed803914604015d34b420030108010104010102730200018735b10201018735af020101e134d7020101e134d50201358d01022d358b02022d358902024334db0180030101e334b42103012d34ab01800302358501042f3583067a067206000180010102020c0301020602020404020235b07a060208710600,399) else (0x29f1e170b1806010207080a0301cf110f0a040c04010a03060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c1108070905041e190703060e010b0801029e41100e010504060a090101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001810200308101800180030001807f020035ad01022d35ab01807e040001807d020035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060101fc03090f092f060233af01fc0d02350f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e0801029c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240407b0400,461)) else (if page<36 then (0x1c020020507050a2111180705080202a937040c0c0703020d09010c010132c503020c102f1807020f05041f1907090f080201c31a0a17040409012b060107070405010e0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f300806020f300302041801050409031a1e010501030507022d01e332be070718022f17010a0b0138010220200202180102300103101002020801023e01031e01030e02080301070810020f0b0e01060310080c020191010b018d01a63003070907030c03070b01028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd1008071905042d32fb01c030080706032601ca0f071008071b05210a0201c0310e051c05022202af11010f3f11070230a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060419010809100f03070d0803041907090f0803018d0401a229040d1004080402ca3f0703071001030b090a02011e19071308060101870900,472) else (0x1a201b20e310e030d070301c038020407061b201807060301d72404030e050101c020180705050201c0201f030401e0180703020c060101e01807060b050101c3041910030c06022c040803040903030603090b010e0c2703070e280b0e01060318080201c020020501c31d100f040302ec040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f03020401880700018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003012d32fb01df030501c31c1108072206012001023010020238010308080202221ab60203221ab502033e01030e010306022003012d32f901df1907031f070101c0300807051d060101b001c3320304010c12200a1818070101c007191e010513070101f0010707050b060201c00f12170705025c01c2271a0601170106120a0130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a0907020609060b1e0106030f01870a00,436)))) else (if page<41 then (if page<39 then (if page<38 then (0x2c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb0730030402ba290709081f060101b001c0201e0111060102b3290709200706012d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c0201008070501400103200103100206030140010320040202020204018904000198070812040501e0100807040301e70c0804033e060101e010080705050201e0100f030401e018020501f0080703023c06015001a807111028060307140d20080721070101a708120807031f1f080101c038020403110d2804042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c01880700,370) else (0x20010310023e0301200103100103040802020206380301400102100102042002010818020110300202201002023c0410030101c020100f040140010320010304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020100f0302018c070033e1010160010140010130010124010122010101bd03271814050101bb05201f12050110010101e01e01090b050101c0201f0909050108010104010102018b020002bb0729070927060102b329040f24018a0600,326)) else (if page<40 then (0x40010320080202020602020404020202ed030309010303080191090001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c040711030301030601900a001e01030e0240030120010310010302043c0301200838030140010210010202200201081802011030020220200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e0109050201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440018d0400,377) else (0x2ad010602a83804060e10060101c0201c030306060101c0201807030201940700358d010134df01015b34b602015b34b4020160010148010144010142010120010101c31029031015060108010101c01b24030201c0201807060501040101221a02010306120703030a0102019302002d31b7020102be010502bb010502b6010502b3010502af010502ab1804024205012d32fa01a907070a0e0220260a0102a20d130b350d0601232001de01051a06040216200c01920d00101040030120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a2030050120200202301020030140010310021e03014001031004020201f0030c091f19031c0801338d010340010310080202020602020404180301103002022f85038a020320200202200103101010030101c30c300306180f070140010320020e030140010320040c030132af080801910400,345))) else (if page<43 then (if page<42 then (0x40c10030120200202200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a7180601113006014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090101c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b13804060e1001940700,343) else (0x20200202201c02023e01031e0204030120200202201e02023c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c0201113006010207083003050302b7010602b2010602ae010602aa010602a7010602a33c02010918019a0700180840030120010308023e030120010308043c030120010308100202020e0202040c30030140010208200201021e02011010020131ef400202083802022020020220180803014001032002060301400103200404030101c019071906020199070001e0180703023c060101e01807030e050201e0180705040301e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308101001970400,315)) else (if page<44 then (0x40708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200103020838030120010302100202040c02020808300301202002023e022003010390010202041c0301400103020818030140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060101c03f09090f019e06001c0440030120010304023e0301200103040838030120010304100202020e0202080830030140010204200201101002012020040301200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e10019c070020010201fc0311110402040102024002011030020101fe01180c1d230601400102040102022002010818020101b90719071906019b0700,356) else (0x2ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102a3030e102005040711101b050807070201c0300803040301a6070050010108010204400201202002011801011401010e0101400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060101c0300807030201a4070020023e030102023c03012008020202060202040438030120100202020e0202040c02020808300301202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c040704111017030204081001a00a00,337))))) else (if page<53 then (if page<49 then (if page<47 then (if page<46 then (0x339001026f32a3020202d90804020e02260201ac09002d34aa02032d34a8100302080840030110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f80106212f07012d34ba02032d34b8020310010308200202021e0202041c020202b8080403100c200701400102081002012d32ab01f8030421200f0801020e02010838020232fd01033010020230080803010c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e020238010308080202380103080602030101c03008060101a70600,349) else (0x2060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f0306040301f00f05030401ff03020418050201f00f05051720060101f00f0302071c1901b00800441a940202441a9302020e024003013c0101100103020838030110010302200202081820030130010201f00f0504290502551a820204571a814003033e021003010c010140010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe0109182005016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e010101f00e010939050110010304083803015001fc03212d050110010304200202081820030101f00e011e0401400102300102041002010e01013c010237199202053919910208360502301002020c0402010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc0309182001ac0600,363)) else (if page<48 then (0x1ff030608102001bc07002f8503900201020240030130010104010302202003013c01023e02040301040201bb0300018501fc03030301fc0201212001ba06003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b040201f80705030401ff03020c1005025201ff050c010f20070101f80703022b1101b80700060240030101f80304030e3106010801030210300301080103022002021010200301083802023e020803014001030204040301400102080201b7030003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e03014004020202020c01b10400,337) else (0x100802021c01030c0408030101e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff03010d2b0501021e0202041c02020818020210102001c10400038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff0504081020060101fe0114141901be060004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030618050201fc030908102001bc0700,358))) else (if page<51 then (if page<50 then (0x1e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c010302020201cb04002d34a61003020808020202b30708030302ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c03010818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c70600100102080102042002012001020801020410020110100801c50400,292) else (0x101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f10201d4040010021e03011004020202021c030110080202020602020404180301101010030120020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030120010310020201cd0400181b02d12e040101f00c030918050102a4030a070c1401cc0700,313)) else (if page<52 then (0x2b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e030104080202020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030034c401da020008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020401d9040001f807030e1001d8060006022003011c010108010302101003011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e01d50200,326) else (0x5b33d602015b01022d2e02022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04000234b802013381010132d3010101c932960201019d31e602011001010801010401010201eb02002c5834e90301018701020234b901ea030008020e03010804020202020c03012d34aa0203080808030110020603011004020202020401e9040006021003010c01010801020e020803010401010e010208080202060201e703005934c00201080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f03012d34bd02022d34bb020202be010402ba08040201e40500,298)))) else (if page<57 then (if page<55 then (if page<54 then (0x35b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040033ff01f30200,290) else (0x358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d3010101d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a10200,276)) else (if page<56 then (0x1990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c7010101c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200,278) else (0x1910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d02ef0200,278))) else (if page<59 then (if page<58 then (0x6603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195038f0200,264) else (0x5401014f01014c01014701014303d902005f01015c01015801015301014f01014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016903b70200,214)) else (if page<60 then (0x2701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005703d90200,216) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d302002b36d102002b36cf02001536bd02002b36a502005901012b36a302002b36a102002b35f902002b35f702002b35f502002b35f302005f35f202005901012b35cb02005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb01012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd02001533eb0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b03fd0200,277))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936).symm
def seedValue (i : Nat) : Nat := bankIn (if i<3903 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<3903, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨160,0x1babda8ea684ce0ea070036017c0b8058027c13408703c81cc08203b010006402200c,48,0xb9c183044b8afc0b5e1e3467e09c6019e23000890ea11cc239dc73980a016dc237840d866400c0022000f84f60b5400e82ab8553121435786b58dac1c563c7c48c005e1e422f6842b0429050c214479f053b0b4601e400e830b⟩,
⟨160,0x19d007503801b0087030010403c019,73,0x7d017c834346670beb12062de840d81110cc8189043980a0014210a441082860fa8214440187e710ac08a802f0f211e4a1c241a982d10e4a06440c7006500b0018c13c8d781ad6357879f0d211a4008ac4850557009600e85ed055315a408581b406100c22184c30a06120f5e30802dc03b21e280c2c20502f600f20074268853b0b4620882d502f5⟩,
⟨554,0x37afb24d6383800f206002d00f00700370190080032005,5,0x70904ee021c03c8d6b⟩,
⟨555,0xce883a81c00d8060828410e06002080ec03a019,35,0xbf42430846010c08a813c855717b4154c3d786100c22184c30a061e0f520c2c2050079003a14ec2d18f351e7c3484410884c0f4c1e4469007aa1e4a3c8478d05aa⟩,
⟨555,0x67441d40e006c028410e06002080ec03a019,5,0x34515660cd0610022b⟩,
⟨1455,0x3591a9b0e404401e20e806c032411e0880438080022008,7,0x1a84630004d129c0448477801d⟩,
⟨95,0xea0700360182087030010403c019,80,0x139425e86568b95163432fc616877111a6248c5338d03019e23002d78ea11cee39d07398b6e11bc20583b904550cc4018011500880512119824302d517b4154c02f805800741ebc10a06100c22184c30a061e1e403c603d4830b0814238800f8079003a134427b05b50a76168c3d68f260f5635786b58dac1e7c3484410884c0f4c1e4469007aa1e4a3c8478d05aa0456028017a82f6⟩,
⟨555,0x1b23d7a6a734859d1cbb03c41d40d805802a410e08103c81c80d404101700b0040019,28,0x17742ecc77384ee119e130c50d860604522db846f0894112e018c331060b0c180c7c044030b003a3c947908f1a1ad63cf8690889a⟩,
⟨95,0x7503801b0087030010403c019,50,0x17f0a2416f82da83c9822b102c146029283d8090c0d4404a889a0b5216d82db833407a2308002f88211b5835ac4260f261e7c1e983c887ab1a4234803d50f251e423c6805005a30b5413d826882f5003a23f07900f180f520c2c20502f6⟩,
⟨149,0x37afb2407002180f206002d00f00700370190080032005,9,0xf211e4a22b81150708010e09dc6b58079⟩,
⟨160,0x1b24070030414208603000ec03c01c,12,0xf3628ac79288a51e4216c078d036706d03c8078c07a9⟩,
⟨134,0x6f5f6a1b2407903801b00c105082180c004101d8078032005,34,0x7908f25115c1c24384072505a2019402c0063042c11ac4230086012a09e403c830b08143cd43cb07901ad635e029d85a30c2218405ed05570aa61ebc30f00a0⟩,
⟨134,0x37afb50d9203c81c00d8060828410c06002080ec03c019,38,0x38483181e4a15904238f21054e11ac78d00e2042c047407880ee01e803c813c8008052a0218050055717b4154c3d786100c221878185840a0f2c1e406b58d781b24367c29d85a3⟩,
⟨134,0x1bd7da86c901e40e006c028410c06002080ec03c019,10,0x51588a51462261c2db8ab31840021878c07a9⟩,
⟨160,0x6f5f3a00c105081c808203a01b8078032005,4,0xb208581b4061e⟩,
⟨160,0xdebec901c00c105082180c004101d0078032005,20,0x43e280c02c83b006ce3c48515879b1e4a2294790859f1e34028078c07a90f20154c3d7861e⟩,
⟨8,0x36499d008e04601c00c105082180c003801b8078032004,6,0x770008052a08581b4040a⟩,
⟨8,0x6f5f6480e0060828410c06002080e803c019,27,0x87c50180ee052a0ec000203671e240628515879b1e4a2294790859f1e34002005005530f5e187878c07a9061610286b58d78⟩,
⟨160,0x34800ea070030015209104301e40c00410100078032005,47,0x2d044a2854f09da14941ef03d207b218304ae0b71112e198817b808810ec0c2c79307ab1ad636b079f0d21104221303c807950f1c34803cb08ae1ce622cc1c6833906683c603d48f191e283c485158a31114a261c5598c20⟩,
⟨44,0x7503801b00600208078032005,64,0x1a062d085948945128405d801604ed0a4a0f7c1e903d911342df05b98b6a0f2602802360082061610286d6026b1ce63bc41d289ef1cce22cc1908f251e4222b81c6833906683c6478a05a115e40ec07890a2b146222944c38ab31e30308000407a9010c208442607900f1c3cf86908d200f2c1e5402f82f6⟩,
⟨130,0xdd5ed43649af407c83a01c00d806002c010c06002080f00740370100064028007,28,0x1a88225c5f503de166a22684a10b7316d405d8236011d01e003d018587961ad636b079f0e731de222cc7928f21115c28c45598c20⟩,
⟨160,0x36a1b23d7a6b1f4819fd0fc06a02800f907403601920c005b82c015209102080f0070020,7,0x13b45a083d2128a22684ae0b73⟩,
⟨242,0x3757af4d63e9bb3a21f807c83a01b00c002080f00740290100064028007,16,0x199a225c66707390ba6226807a83d807b2047424a80e0061635ac6d60f3e⟩,
⟨44,0x3a81c00d8030010403c019,65,0x54f0140020829283d911342dcc23600f218e619883c98314063e03c4005802c0b422bc878c838d052a0ec078a0f2513de0ce41d28f121e423bc47398e67114628ac45708a5116628c44c38ab3066830800040086104236b06b5884c1e4c3cf83c8078e0f56348469007960f2a017c20502f606423c603d4830b⟩,
⟨95,0x23203e017008003e01d00d0058028005,12,0x17e012c0fc0191054c07406b98d521af235986b2801f⟩,
⟨130,0xcd1026007c03b01c00dc04001f00e8058028005,15,0x2fc0fc02a603a035486bc8d72032200e4033812b00be0cfc00f84f6⟩,
⟨134,0x23208003c819c0b003e01c00dc064016,8,0x8961d3815385671b32359470a8d69⟩,
⟨160,0x10a01e40ca03c01c00c8028005,3,0xa1005107e8⟩,
⟨242,0x11902d80f807803b019008003e016,6,0x15305270696359c6bc8d65⟩,
⟨555,0x8140f207202d0164032012,3,0x98c18d8318⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 6 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 6 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨649,0x6f5b6f9b21d6304642000ea06082dc16008703c81c80b404101f00f006e03201700b003e019,46,0x64c0bbe17721b4c77383c11cea0ad85ba047e1a14098c44988190e5e182c3040566010c08ac22c04390894112c15385670fa61f5c0500f33061601c803c801d109e3c7c15c882010623c847928d6a1b32359470a8d69⟩,
⟨757,0xdd56c842000f207503a01b00be05c02dc1600a904381e00e406a,8,0x11b4250c40e09181040212c4228823⟩,
⟨758,0xda76c874d811907002a008203b0100064022005,18,0x3f007d30276024c042809e04a012201858f1f106213d861005b81e3400e86c78d68⟩,
⟨759,0xdeb6c8758c0f207503801b00b7050821c0e404101d80dc03e019,36,0x5ea207417b028901e401601148a010c20184c30a0f1209a213d829d85a317b630802dc038401040ae41de0079003a0be018583211e283c68410084b1e7c20c47908f25⟩,
⟨649,0xdeb6df3643ac608c83a816e08703c81c808203b01b80c803e019,35,0x11a840c80930512182028d089a010c1f4c11580a01b1e03c86b48d681aca3ccc18582f800e401e400e8f1f09a213d81de05a3184016e078d02b9104020c47908f25⟩,
⟨766,0x7f02d80f807803b019008003e016,6,0x6be8327054c169c1e4034b⟩,
⟨649,0xdeb6c881d40e0050021c0f206002080ec03e019,66,0x19182800b4c218c4498c2b1606225817f0e8d1cea0d2c48b075f08ce1160332071306400c6010c8040007c022003f827500ce04ac1448f200f521eb042787ae1e3e134427b053b0b462f6c5ed0ad50708020815c85530f5e0ef003c801d05f00c2c1908f14184016e078d082010963cf83c907a710623c8479287aa⟩,
⟨1109,0x1baad90e9002000f207503601820b705802a410e07803901a8076037,13,0xe781dec2cd866705b30af22e9417a881d12302f6c4228823⟩,
⟨1126,0x14003f81c408203c01c00dc052020,2,0x1e98497⟩,
⟨1131,0x22d07883a01b00c90580280122087,2,0x46308d7⟩,
⟨1462,0x20503f81600ae04901f00dc05c02000f8058020006,8,0xc8602fc15881d20aca0f186bc8d52⟩,
⟨165,0x4a00ce04901c00dc052005,2,0x21c80a5⟩,
⟨1462,0x6f5b6f9b21d4d081428012808003e41d40e807003601820bc05c02c014008703a81c80b404101f00f006e02e014807c032010,32,0xb6c0c3c131872d0fa60294332046b1032119844b0b031d203bd477b0beb1e660c2c17c001f00e4007442782b9104020c41148f121e283c687908867⟩,
⟨133,0xdeb6c8753411908003c81d40e006c02dc1600a004381e00e404101d80dc03e019,48,0x1a221fc840c8439092e04e409d88140b6c021404f003e05ec122022a8f331e3e13d85ed8ad50708020803c801d06160c8478a0c200b703c68410084b108a3cf841188311e42359407902b90b4614ec1de02f81b1e35a06d50d69⟩,
⟨1462,0x37adba9dbe6c8423210107c83a818206a01f00f007603801b80c8028005,18,0x14087e901441f4c2ac85ab112c224c40c8c2a1852309844d0f33104035987128d65⟩,
⟨133,0x37adb21d4d04641e40ea070036016e0a004381e00e404101d80dc03e019,27,0xbd811485b20b6202142db030b05f001e400e884f1e3e3c4878a03bc0a76168c61005b81e34208042588451e7c208c4188f21⟩,
⟨685,0x1b4ed9083e41d00d8064830416e0b0054829814009d048822010e08003f81e80e206c033812008804101f00f0070037019009002c014,33,0x7070de417e42258a5b055a29042bb8e071b360a0459489441a1a38a07138e260fae15642b407fe0fb82f6c56a8e921ce83a8477a0e76126e392073b8945⟩,
⟨133,0x37adb2207503801b00870300104076019,80,0x1982188c5f487ea0fe41f4c15686b60d4624dc2d58ef41c90225844988191cec39dc6150c29113423144a28455103a19902338458043208a4021803f008000f80bb006702560214422828905ee20804258f3e1e663c803d487a7109e1e4878f882310621eb878904d109ec14ec2d18bdb17b430801c200820572154c3d785b8077801e400e82f800580c2c1908f141e343c8479287aa⟩,
⟨649,0x1bd702d80f807803b019008003e016,5,0x76c054c0ca41a58d7f⟩,
⟨685,0xd9104601c007903001680a804100f806402c005,15,0x1d7c389832000fe0c843d60f141e343c8479287aa04ea0c2c03c82f8⟩,
⟨758,0xda76c8748010007a03c81d40d8064830416e0b004e824411008702200ec06e028,30,0x622894b0c4623bc52d8999125811ec4d38b2709da16cc2bb0ba516043a347508e481cea39dc73a091616e02f6c56a845809a2119c27b0a01⟩,
⟨758,0x3643a4008003d01e40ea06c03241820b7058027412208804381e00e406a02200ec06e028,13,0xe781dec25145f58b6f108c208017b0bdb08b0134423384f6⟩,
⟨759,0xdd4ed3b643af412507e03901c40c805f82e013608083e41e80d806482dc1600a904e824411008703881640a804d024011008203e01c00dc064016,29,0x8870d6c1560379073e0e0e1c442fc844c0896296c153856c0aee2f8843607f21a042fa85f48c2a18522f6c56a889a16e024dc5008c20⟩,
⟨1109,0x1900b804d823c0b0050024411008003881b00ce05902b80f8070037019008003e016,10,0x38389330de4082c226044b03a40a9c39f0741⟩,
⟨1462,0x7803901800b405902b0150090012,3,0x3768131865c⟩,
⟨759,0x1bd7dbe6c875e9ac612504041e80f2075036016e0b0054829813a091044021c0fc07803901640ae054024011008203e01e00e006e032010007c02c014,37,0x4550fa61ad803c08941856225c42282f70d4624dc77a0ea11c903a4873b0e771ce8245840c88201e660074427882310623c846bf8d9f1c1438ac46286641e4a2804610089a⟩,
⟨133,0x1b2207503801b00870300104076019,68,0x1854225c423084b05ee173c1a982a60e7c1d042db089a05ec0ab4144866408ce116010c8229008600fc01f01760e4e219c13a80670256020c7158d7f1ad602141c2008205722f682a987af184016e02d1853b077813d826883210f5c3c803d4830b05f000b00390079003a1eb03d387921e3e20c47890f141e343c8479287aa⟩,
⟨758,0x34d811903e01e40c804101f00f007402e0100064022005,21,0x6330d3018200cd810f00500c3402602480074097403c88311bf235986ad8d681b5435a404f84b1⟩,
⟨759,0x37adb4ed90e9b023210006082e01600a104381e40e404101f00f00740370190080032016,49,0x19b106e1468600074e1dfc1e0c1158e74032a0650028847f07082358500822905ec224c43188670502027c2588488089610fc21c8451054e159c3e987d701400c2c0390079003a213c7890f141e3436646b28d731acc38546b48612⟩,
⟨758,0x1a6c08c81e408203e01e00e805c0240100064022005,15,0x18f4011019b00980bd825880791acc00e8127060b061a09746d50d69⟩,
⟨758,0x1a6c12504640f204101e00e806e02400f8064022005,20,0x6780d801ab81d003a6012c0f3810d05ec00e81e602f81e340ae41dd0d791ad835946ad8d68⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 6 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 6 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1109,0x1b4ed9087c039010007883a01b00c905802a4122087,7,0x31146810bb91298234850d88d6⟩,
⟨1127,0x6df3643a9a0bc04001d40d805802a414c09104381e40ec07402c0104070037,20,0xfa619f033f066408aa3b9c7508e751cee251440c88140c1015982c38f33104020c479088d6⟩,
⟨1382,0x11902d80f807802000f807402c014,8,0xed00a9813c03401af235946b98d66⟩,
⟨759,0x1bd6dbe6c8753411908003a81b00c105b82c014208703c81c808203c01d00dc03e019,37,0x46712301220046051a0b0e08ac2b30384140208a417b0537088c108429f02f706160be00390079003a3c4878a0f1a05720ee841008311e4235946c78d681c2a35a430f0bdb⟩,
⟨758,0xd36092823207902080f007403700f8064022005,11,0x4340be0053013e0bd801d0046106235a46ad8d68⟩,
⟨1529,0x6f5b753b4ed90e9b0232100075030416e0b0050024410e07901f00f007403801b80c802c014,32,0x12f42f745d28b021808224c74688631cea39cc140847d013e137c59488d60962122021f8439054e159c3e987d70140238800e8d661ad236646b28bdb⟩,
⟨1541,0xda76c842f007903b01d00e2041,4,0xfa61fec3020605⟩,
⟨1542,0x6df3643a9a0bc04001d40d805b82c01520a0048821c0f207603a010406e019,13,0x6640626231423388d612300c2c40c8605104020c47908f33⟩,
⟨759,0xdeb6df3643a9a08c84001d40d806082dc16008703c81c808203c01d00dc03e019,28,0x118125824406060a6e111829f05f905ee0c2c03c884f05720ee841008311b1e35a070a8d6904520bd830f001d1e243c5078d0f21⟩,
⟨1529,0x1b7cd90ea682320ea06c02c014009104382000f204101f00f007403701900c4032016,25,0x819099a23142588664087e0c5415385670fa60280799830b00f2007441008311b32359470a8d6911ac122024b0f21⟩,
⟨759,0x6f5b6f9b21d4d04641d40d806082dc16008703c81c808203c01d00dc03e019,36,0xcc8231040c8678102818142c385890a6e14f82fc88d6091012581eb861411340bdc11482f61e660c2c17c001d1e243c5078d02b9077420804188f211b5438546b4861e⟩,
⟨1529,0x33a024a10280f807402000f807002c00e,8,0x6780d5c1b001d003a60f306bc8d6c⟩,
⟨2076,0x369db21d4d05e01d20a904001e40e8019,4,0xcc80c585b80814⟩,
⟨759,0x37adb7cd90eb182320ea06c030416e0b004381e40e404101d00dc03e019,56,0x1d202cfc5810c2b10382f7c6500928112c1fc82b5056710d8280415386d3045207e40fa81e70bf22460244008f11260e102e104e50a2817041c685c80b8a14f017b830b05f000744278f121e283c6815c83ba104020c47908f251b3235946c78d681c2a35a430f0bdb⟩,
⟨758,0x6df369ba6c08c83a81820b103c810407803a01b807c032005,17,0x819142a182011483d705ec0c2c17c08311e243c5078d03ba1b5435a430f0525⟩,
⟨758,0x1bd6dbe6c8758c119075036018208703c81c80c004101d00dc03e019,27,0x8a424101e7011e17e4272838d05ec149417b8bda0f5e187879982f8003a3c7c7890f141e343c8479282b9077435946c78d68⟩,
⟨759,0xd3604001fa0f107283701780b80580298110028,6,0x77f0c001ce83428687047f⟩,
⟨3187,0xdbe6c8753421408003a81b00b705802a412208703c81940b004101e00e006e014,7,0x14dc23380a00fd0007470a8918⟩,
⟨3187,0x6df3643a9a10a04001fa0f1075036016e0b004e826c12208703c816008203c01c00dc050014,25,0xc3008d63a4856e0ada15722c6873b8e7405ee34285ba0d0e08fe2ca43eb8c7312302d9c410083111ac12207908ad6⟩,
⟨3903,0x1b4ed90846416c07901f00f00700370190058028005,7,0x1f4c2b380a0055c35a46cc8d65⟩,
⟨3904,0x1b7cd90ea68232100075036016c0b0054824410e07903b01d00b004101f00e006e016,7,0x114423382ac1b32359470a8d69⟩,
⟨3187,0x6f5b753b7cd90ebcb534119075036018009d04381e40b004101f00f007403801b808002c014,43,0x39e059f8945125234505bc09190e761fc82b2056710d83d0029f0f3f18e62358449889610321220114860b0c18182044d0496049c14941ef83d81e6600747890f141e3420804188f211b5435a45598c20⟩,
⟨3903,0xdbe6d375e5ac608c83f41d40c005e02c015a07c03c81d00c005802080e806e02f00f8064022005,41,0xcc218001c88780028c15b4266c59383780d462e64244004d00ac073840c808f021a182044d024e007408e403c8831077437846b30d8f1ab635a06d50d690ee80e101c40c201e283c687908f25⟩,
⟨1127,0x1b7cd90ea6823210007e83a81b00bc05b82c015a0a9048823010e07903a01c80b405802080e006e024,28,0xfbe105440c80b1173220dc13187d3133215902b38e7408ce11f448c0b67164e23582560f3300e4007441008311e42359470a8d69⟩,
⟨3904,0x1a6c094010407403701780a4032005,3,0x23021b0496⟩,
⟨3905,0x37adba9dbe6c875e411907e83a81800bc05b02c015a0a9046021c0f206a02080f807003701900bc040016,27,0x2cf04cd0d1416f02e6440c860812520f6c39d88960fe410f822885640ad4159c43602a8055c3ccc4100d991aca36a86b48b27⟩,
⟨1127,0x37adb7cd90ebcb58c119075036016008703c81c80c004101d00dc03e019,57,0x8191a5a13c84cc83db1ce8226823e8b6708ce3d0446b09a704523cfc79988311e2436a86b4853c084617142e408930b822c9c2440f4009ca363c6b404c509a431cc11587741aca01c81c203881e280ee815c884f00f2007417c030b1e3816805ff0c2005ec3c687908f25⟩,
⟨758,0xdeb6c882320ea070036010e079030010406e019,50,0x304081907b62d64292846709103d0026284e509a431cc78e05a00ebe08ac1c20bfe19c21dd01c40c2005ec3ccc18582f800e401e400e884f0f5c20c478a0f1a1e423c943d5008505720ee8016084b1e7c1e483d38d651b1e35a06d50d69⟩,
⟨757,0x6eab64210007903a81b00c105b82c015208703c01c80d4037,16,0x1cf02cd877b097a199c2ce05ee8579174a0bd448c081d11c42fc04228823⟩,
⟨1127,0xda76c874d824a094038008203a0148080032005,14,0x3e987e00170024c09d808c092c027801f030b003e011803c8831⟩,
⟨3187,0xdd56c8828012807503801b00c1058021c0f006002080f006e019,31,0x12c426684f210320f5c613089a05ea12202338bda0f5e1878799830b05f0007404283ba0058208042588450f4e208c4188f211e4a1ea83d70792⟩,
⟨3187,0x6eab64414009403a81c00d8058021c0f006002080f006e019,33,0x8f0091008a42d0089a092c09385ff0ce107be0f606100c7306160be047e0f121e283c6804283ba0058208042588450f4e208c4188f211e4a1ea83d70792⟩,
⟨3903,0xdd56c841fa0f207503601820b0054821c0f00720350180082037,7,0x2f6817a87af185218784228823⟩,
⟨3187,0xdeb6c882320ea0700360160087030010406e019,53,0x43e054e0f6c436089a17d42fac77a0e76122a2c9c5bf85a017fc308079f881d16d412206a10f400a04224c27285c10a7831cc18582f8003a213c78d008505720ee80160d991aca363c6b40daa1ad2211417b07a71e7c208c4188f211e4a1ea83d70792⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 6 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 6 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨3905,0x37adba9125050023c10007c83a01b00be05e02ec16e07102080f0070037018008003e016,18,0x3c682a6181c0d807818aab1de23bd86670bfd17ce224c44b060907a60f5c1dd0bce⟩,
⟨1127,0x6f5b4d82050a004a01e40ea07003601820b103c01c80c004101d00dc032005,39,0x79c2fc84e5071a3d0440c8229103a2d90237048209102f6823387af0c2c185c30c061e1e660c2c17c084f1e3e3c4878a0f1a05720ee80160820109635e44228f3e104620c43d70525⟩,
⟨758,0x6f5b64411907503801b0087030010406e019,61,0xada0d4630000268efe021a3bc801d0beb045220745b50b8b141612206a10b7f1e80140844985a00708226827285c10b902ff81c403db07b03080233852518e6211417b0daa1ab6363c6b48d681aca0c2c17c001d0f4e213c3c9082310621eb87890f141e343c8479287aa010a0ee80160f3e⟩,
⟨1127,0x1a6c0388104074031,3,0x12c426684f2⟩,
⟨3187,0xdbe6c874d824a08003a81b00c905b82c0152091044021c0f207202b015008203e01e00e807002000f805802800c,38,0x4bd09a717ba2e944960b020416280456a85f9070806406d303d708ce182040c84551e662388039001d1e283c685b48c201ce639207508e771d1a3b9c73a894512302dc04100831⟩,
⟨3187,0xdbe6c8758c0ea06c032416e0b0054824411008703c81c80b605602a011008203e01e00e807002000f805802800c,41,0x4d8034a12c434401f50da6286438389330d46082c49b85f90708371c0c80da71b4c0f5c2338819118a185044d0c731e6601c800e8f1418401dd078d0e481cee251448c0b70104020c47908f25⟩,
⟨3905,0x6f5b6440ea070036010e079030010406e019,62,0x70886051b32206415388c5087e159c50087d30708057c272838d09a4171429e0c7317b412083d78c200ee80ab418c007f1e661eb878f8085077420804258f3e0f241e9c4188275057205d801c80430452019c7890488007c199001f812b05ec0c8403c82f800583c5078d0f210616007479287aa⟩,
⟨3906,0x10481f40e203c01800b404800c,2,0x26f019b⟩,
⟨3907,0x5f810007f03701640ae03e,3,0x173039f0741⟩,
⟨3903,0x37adb21d6303c81d40d806082c0152091044021c0f0072030016409004101f00e8070037012008002800c,53,0x6a3126e1ad81c205bc032a1c9c392865c1e8614042588f421bb8387c6b98e251b50369c6d30e4807a6119c73b8896103225146150c260c28226848c02f50b822f6844987af1e7e1878799884f1e283c685b806641040212c4228f3e104620c47908f25⟩,
⟨3908,0xdeb6ea758c11e08083e41e20e806c03241600a904e824411008701f008003e016,17,0x3c40da6074c474820b125c391846789a6112c286c4628d3707983c687908f25⟩,
⟨3909,0x1b4ed90eb1b47c20907903681b00c9058024411008703880f007403001700a004800c,14,0x50c08d30d461f5c26c04da128a066c23484b116e012207908f25⟩,
⟨3910,0x6d3b6421f807e83e41da0e806c02e016e0ad,5,0xbe41a042fa85cb0d42⟩,
⟨3911,0x6d3b64210107c83c81e00ed07503801b00c906002dc1600ad054822010e044,16,0xc4633044a20bea1a8830747a309181e1639d477a0e76122a2c9c5b80b6a⟩,
⟨3912,0x1bd6dd487e02fc17a08083f41f20ed074036017007102d00f807402f,11,0x1744280886c0b3822585f50d2f1a8c350844a889a⟩,
⟨3908,0xdeb6ea76f9b21d6303e41e40ea07003601920c00580244110087022010407c03c01d00e0050024010007c02c00c,50,0x3118cc11a1a2fa86a20c1d1e903bd078589991cec39d473a0915134e2c9c56a04c509923d1423388191e8838606bc8e251b4e36981ef8f3316e02da83ba038407103c5078e089a11e016805ff0820106233846100f1a09103c8479288fc⟩,
⟨3903,0x6f5b58c0f207503801b00b0048822010e07803901800b2048022010407403801b80a004802000f805802800c,52,0x1b320ab86d30f4707b62664233886c1ce8206447d89151a6c35084d38b27112613142e084d20b9014f07a2089a11e03c702d0038417fc33841c40c201e7e3ccc47e084f1e283c681dd0b700cc820804258b6a108a3cf841188310f5c12207908f25⟩,
⟨758,0x37adb2207503801b0087030010406e019,36,0x17fc16806100a0f09043cfc7a084880452010c01f8040007200f80bb027500ce04ac17b032106160be003c801d0f4e1e4878f8f121e283c687908f250f54021415c802c⟩,
⟨1542,0x6df3645b21d6305e02000ea06c02c012208703c81c80c005b02b015008203a01b807c032009,33,0x6060ace28043e9838402be0e3426905c518e6208018582f800f220c478a02b9077405d801c8043091000f8332003f003a30805ed07af0ee83c687908f25⟩,
⟨3903,0x3757a6c0e0050023c10007002f01700b705802800f205b02080f807803a01c008003e016,15,0x7e827801d207ae16801e4060c17ba2e9444b8b02160630803ba0f1a⟩,
⟨3905,0x34d81c107903a81920b80580298110028,8,0x19f82db423f89451cea3a347458488⟩,
⟨3903,0xdd5e9b038014008f04702000e005c02dc16009103c816c08203e01e00e807002000f805802800c,9,0xf3f14022b541c201941e2830803ba0f1a⟩,
⟨1542,0xd9104001d40e006c02c010e079030010406e019,63,0x11042e602a7079015a844b8b0314020e102e104e5071a172029e0f3f109618183d70792010a0ee86bc0d7f1b3e36b070b8e2b007208a40338f1200fe3d0448c0bda0f5e2da46100774055a0c6013a82b90910199001f803e02ec04ac6b582f6064201e400e82f800583c5078d030b1e423c943d507a7⟩,
⟨3187,0x6df3645b21d6305e01e00ea06c02c012208703c81c80c005b02b015008203a01b807c032009,30,0x3e9856702be181426905c5103231cc4100f3306160be003c883105720ee80bb00390086122001f0664007e00745ed07af0ee83c687908f25⟩,
⟨3909,0xdd589282fc11e08083f40f205b01f008003e016,9,0x359054c173c1e40897185621ac610089a⟩,
⟨3911,0x4780f605b01f008003e016,3,0xa983b60359⟩,
⟨685,0x6c881d40e006c02c010e079030010406e019,53,0x2a60ed00d582de85c11e8e218c44a0f45109631cc4628614113418186100774055a0c6003f87ae0f4e1e4804283ba1afe385c7120e2b04ea0ae40bb022900ce3c48244003e0cc800fc0958d6b05ec0c8403c82f800583c5078d0f210616007479287aa⟩,
⟨1542,0x37afb4ed9087f02000fd06e02f00e203c01800b404800c,6,0x68707d71800136841b81a0⟩,
⟨3187,0xe403a01b00cf0648244110087,3,0x25384910a19⟩,
⟨1542,0x37afbabda76c874d81fc0e004001820b805802440f007203881800b204f024010407803a01c00dc04802000f805002400c,29,0x1f503aa12c42db06060e4a1e0c0ca8194070828045810c0417be225044b860907a60f5c78a0f1a077435e06bf8dac17b41ebc30f0467⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 6 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 6 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1542,0x37afbabdbe6b1838010007503801b00c105802a412208804381e00e406002c812008203a01c00dc04802000f805802800c,42,0x44b83c41606074c50081f5070813941c685c80c0c1b4c639881908aa3b9c7508efe1cea39dc73a091616e0208079987ae079801c800e88311e283c6879083ba1afe19907928b6912302f683d7861e⟩,
⟨757,0x1bd7d6304001e40ea07003601820b0048822010e07803901800b2048022010407403801b80a004802000f805802800c,22,0x77a0beb1cec2cd44a2862416de21183030f4112300bd45ed07af16d218783d7083109103c843320f25⟩,
⟨1109,0xda76c842000f106c03241600a904e8244110087,13,0xe78122c3a884768455125c3b9c72308cf134c286c4628b70⟩,
⟨1542,0xd6306a423c0fd07903a81d00d805e02c015a0a4048823011008703c01c80c005a02c812008803e01b80bc04001f,16,0x3aa16d80fa87310da6188c6398b961d42266473b8e7400e400743320f25⟩,
⟨1542,0x1b7cd90eb1828013608f04001e40ea06c03001600a9048822010e07803901800b2048022010407403801b808003e016,41,0x2a808a223304a28606134e2c9c262889409ca13482e4053c0c120f601ed84671032115442288f016e0208079988fc104620c41dd06640ee833841c203881e283c702d00bfe18403c687908f25⟩,
⟨757,0xdebeb182000f207503801b00b0048822010e07803901800b2048022010407403801b80a004802000f805802800c,20,0x11a239e07788ef617d62cd43120b6f16d4211830302f50f5c35fc6cf8dac09103c843320f25⟩,
⟨1542,0x1bd7dbe6c8758c10107503601920c105802a4122088043818008203a01c00dc04001f,41,0x7d3087e1f7828581db0a1413f00fa86a60da61a8c639893707083a8472404e5071a39dc1eb891608ce246040c8bda118a1ebc30a061e1e663c5078d03ba1b58382844d0b70104020c47908f25⟩,
⟨1542,0x37afb7cd9104041d40e006c03241600a9048822010e06002c810407403801b808003e016,43,0x29b8491890d1cec1cec48a878d0e8221b05b38b2703a60a9c1540b7f03f410f828105a00ebe139429e0bfe19c21dd01ef83db184018185b808200f5c0f3078d08311e423c943d503ba1afe367c6d6089a⟩,
⟨3912,0x1babd6305f829814008f04041f20d806082c0152091044021c0f0072030016409004402080f8074038010007c02c00c,41,0x5b61e861c9410186880350069426707070d4612c4499893203f4082c0e903c40da631cc7508e481cee25141eb89180b822f6844b88940f5e30a861486140c3c01c800e8f2111342dbc3320f25⟩,
⟨685,0x36440ea0700360160087030010406e019,58,0x43608fb054e350821f08940b4013942e0853c17fc0f7c1ed8c201e902dbc423084b0c0c226817a82ad0f4e1e4804283ba1afe367c6d60dcc1c5609d415c817600720100021822900ce3c48244003e0cc800fc0958d6b05ec0c8403c82f800583c5078d0f210616007479287aa⟩,
⟨685,0x1b2207503801b0087030010406e019,27,0x2ff82d00c20141e12081568488045200f8033812b1ad60bd8190830b05f000b003c801d1e3e3c4878a0f1a1e423c943d50085⟩,
⟨757,0xd36099849611903c818008203e01d00e004001f00b0044010005,30,0x64a06d70d32196412b004d03a6045c08681e70b361394305860c0c100f601ed83cc0c3c1dd078d024e1af238606b28d5b1bae35a06d50d69⟩,
⟨758,0x69b022004101f80e804001f00d8044010005,6,0x2604b102140ee00f9024e⟩,
⟨757,0x35e5a6c133092c232079039018008203a00f8064022005,34,0x1bc029004c60ae830582f5064001c803c83880ee83c686b28d6a1bc235981ed85c500ac013408684e507b00bd819a0daa1ad2187817c024e061600e86ad8d68⟩,
⟨1542,0x6bcb58c26608c83c81c00b004801c80c004101d007c032005,56,0x132a29704f7899d1cd839807810c0017262b686a10893108a170417a86a3009a073808684c509ca13482e4089a07b00f6c17b0daa1ab63cf86b48d681ad60c8418582f8109e208c41887ae066818781c203881e3816805ff0cf5007409381148f121e283c687908f25⟩,
⟨3912,0x3755b2108003c81d40d806482dc1600a904381e00e406a,9,0x94311bc207448c082010962f704228823⟩,
⟨3913,0x6001d008203e01e00e80700360180090040014,5,0x533050236a06d383d8⟩,
⟨3914,0x88041017809003e0140088030010005,3,0x3568011810d⟩,
⟨3915,0x1bd6d90eb1b3f810007b03c81d40d8064830016e0b004e821c0f0074039011008203e01d00e006c02000f8050022008,30,0x6000b9315b41a8c0268f4a1dfc3bc85f68d421126131427285c109a417207a4809e09103d2000e884f049c2f704228f3e104620c47908f25⟩,
⟨3915,0x6f5b643ac6cfe03c81d40d806b83241800b7058027410e07803a01c80bc056022010407c03a01c00d804001f00a004401c008,36,0x89a15080ec05cc0a02225840c8d461a6c224c2e084b11e920130029810a1ab6382c7128da91b4c0f6c44d0f4b17c421144258f3e1e6600744278823106209387908f25⟩,
⟨3912,0x3643a6c08003c81d40d806683241780b705802b415208c04381f00f0072,11,0x266473a0b9308fa22505938f4811bc2d9c2560831⟩,
⟨3916,0x3755b7bda684001e40ea07403601ae0d006682dc1600ad03c01c80e006a,9,0xef31dce33385dc8b9217c42064422884b⟩,
⟨3917,0x1b7cd9084001d80ea07403801b40d806b83401920c605b82c014c09e04b01c00d4066,14,0x5740c9f16722ce85358ec71dce3b945f08bb90fe420644100f33⟩,
⟨1542,0x36440ea07003601600900438180082019,91,0x3bf87790c0017cc35085f108461e9a2e4c56d08941e981c0440a0451012604ec03584881e90131435185c10b902268026004d00a6073838383d807b6042808b8dac1b2435787a587270c72248c39d85b60cc80c8016002ba05aa0464090008a00c60160303024e007408a4799830b07980be00390079003a1e9c3c9082310621eb878903340c3c0e101c4002c1e281d7c67087741e3815482d00bfe19ea154c78d00851e423c943d502ad⟩,
⟨3912,0xdeb6ea769db21d36085029010007883201800b8058029811007902c012408203e01e00e00640280100050010005,12,0x2963438685089308fe182c3e987d707be02806d50488⟩,
⟨302,0x6f5b753b7cd90ea6b47c21410885b026c10007503601800b8058029813a09104381e40b004101f00e80640310140080032008,23,0x4b840e08930a2613942e085c51e90199022a881908ce3ccc1858079003a36f070a8820106223582440f21⟩,
⟨302,0x1bd6dd4edf3643a9ad1f085042216c09b04001d40d806002dc16009d048821c0f205802080f80740320140080032008,26,0x73a899a08fa2e6459389a7098a224c40c84d20b90182c30403d807b604b846b091816ce1220799830b10623c8478e0daa⟩,
⟨3912,0x6d3b643a6c09401e408203a0148064010005,4,0xfa6024c0a20496⟩,
⟨302,0x6f5b753b7cd90ea6b47c21410885b026c0ea06c030016e0b004e824410e07902c010407c03a0190080032008,33,0x9991ce82e6459389a7128a224c262881c1032170426905c80b8a119c1ef83db1134235848c012e09103d20799830b003a3c706c78daa1c2a20804188f21⟩,
⟨2076,0x1a6c0a003000f207102080f8074020,3,0xf6c2338608⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 6 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 6 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨302,0xdeb6ea76f9b21d4d68f84282110b604d81e40ea06d03601800b7058027412208703c816008203e01d00c8040019,23,0x340846988d21436206440e0ea11cee24585b809180cc8122001f803e02ec04b8799801d1b5420804188f21⟩,
⟨302,0xdeb6ea76f9b21d796a6b47c214108882440a0f207503681b00c005b82c013a09104381e408203a019007c036019,42,0x304074e1032195449a88d605621d1c2440716011c1cbc3e987d7123823a014080a0013e225827804e509620f001dc02bf069a177009703201e660c2c17c0079003a36646fc8d8f1c2a20804188f21⟩,
⟨2357,0x6f5b753b7cda6e9b028010107c83a818004101f00e8070020,9,0xd36112620642e0846707be0f6c44d0831⟩,
⟨3912,0x6df369ba9a08003f41f20f607503601600ad04881a40ca029,11,0x3ba077a0a10199c199040c849e094620504188f21⟩,
⟨3912,0x6f5b643a9ad1f081428012807c83c81d40da06c030016e0b0048821c0e404101f00e8040019,28,0x27600f87a40893098a2f902e084d20fe41f1c1ec0093092c027824408f0126a3ccc18588fc003a213c78e082010963cf84188f21⟩,
⟨3915,0x3755b21d1f03d81e80f2075036015209104381e00e406a,4,0x11f620744228823⟩,
⟨302,0x1b21d796a6b47c11907903a81b40d806002c013a09104381c808203a01b007c036019,40,0x194024c046049609103d2c4338be70502027c44b04e509620f001dc0f48108a04b842582601b54363c6c30f3e1ad235a06b30d651ad60c2c17c001f00e401e400e884f104620c47908552⟩,
⟨3912,0x369db21d1f03c81d40da06c03501920c605802a414c09d04b024410e044,20,0x13342b506228b7f1296268447408d316523a8406786231cea39dc739891616e0007c00e88d7⟩,
⟨3916,0x6c875e5a6c12584601e40ea06c032416e0b0048821c0f207202080e803e019,42,0x46986231436251440d0817103836b079f084b10403d20491873112301cec38b048805740afc16a8043007c09d4099032006160be003c801d109820c419a061e19c20e101c40f140b402ff878d08d7⟩,
⟨3918,0x6d3b643af2d1f092c2300f207503681b00c905802a414c09d048821c0f00720300168090038010007c032008,13,0xf48124618e4398873b0b6c0ae816a8132023a01c803c801d⟩,
⟨3912,0x6d3b643af2d1f03c81d40da06c03241600a90530274122087022007c032017,7,0x3d2049187310e761c5815d02d5⟩,
⟨3908,0x37adba9dbe6c8758d9fc07c83c81d40e807003601920c005b82c013a091043811008203e01d00e0050024010007c02c00c,22,0x7a3099a164e269c44984c50b8213482e40f4411ae2f7073a8ef41cec245848c0488104020c47908f25⟩,
⟨3908,0x3753b7cd90eb1b3f810107c83c81d40e807003601920c005b82c013a091043811008203e01d00e0050024010007c02c00c,31,0xf1044381d31a6c34dc0fa881909ca170423383df07b636b06bf8f441e660f3078d089a0da631cc7508e77122c2460244082010623c8479288d7⟩,
⟨2278,0x6eab6440ea07003601600870300104050019,68,0x17c834087a58c38188628944a5890d121c239847404f0077017707a20f480086010001c8f4e1d4239dc739891611e0207448c0488061623f04278f1c11ae21147a6066401140be000e812e07080e2078a061e066818182a905a017fc1d7c67087741e3433d42a982ad010a00b041187ae1040212c3c907a710623c8479287aa⟩,
⟨3908,0x24b10e87f037c1b608003f41ec0f406f83181800bc05d02e016e0ae056829813c096048822010e036,12,0x172632086010c9418262b8c474854c019e007c00e8553⟩,
⟨3915,0x1b4ed90892c2000fd07c83a81b00d706303001780ba05b82c015c0ad04f027412c091044021c0f8036,20,0x111e2ae468108e4123c23b47a20efe14d63a287420e491de43bc477b0bed15662f705f10d42⟩,
⟨3915,0x37adba9dbe6c874d824b07c83a81b00d706302f01600ad04f027412c091044021c0f807802f015808203e01d00e006c02f014808001c008,26,0x2a105cc0a0204607058e25112c20646d30d461a6c24d444d0f4b11263ccc30f05520b402ff878d08201062027800e8502⟩,
⟨2278,0x3755b2207503801b00b00438180082019,81,0x94e14363a8040c8ef40946333844d07d310280f6c049813b1b5836487a584c509ca170426905c81e922f8849187270e7616d816002ba05aa04640900132023a125804f003e11cc2080422884b1e660c2c1e6007200f2213c41188311e38235c7a6066401140be000e812e07080e2078a061e066818182a905a017fc1d7c67087741e3433d42a982ad010a3c8479287aa0f241e9c01607ae⟩,
⟨1109,0x6df3643a6c0a003a81b00c906002c015209d048821c08203e01e00e8070020,10,0x22a88191134119c1ef83d81e66235c4100831⟩,
⟨1109,0x6eaf6f9b21d3667f03520f207503601920c005802a413a09104381e00e406002d016409e048022010407c03a01c008003e016,29,0x7310c4616d85cb073e1332074c59389a703ea225026284e50b8213482e40455079801c800e8f1a11ae35fc6d60f3e16e020804188e74⟩,
⟨1109,0x1babdbe6c875e5ac612584601e40ea06c02dc1600a9048821c0e406002080e803e019,58,0x35184d81430068046984671a0420645d88934139423a044b84f009ca12c41e003b80bb81154369827518e63d207508043008000e473b8e731e9c24585b809181e660c2c03c861e0ee833841c203881e3816805ff08d71e98199004502f81e283c6800e8f3e104020c47908f25⟩,
⟨1109,0x36f9b2207503801b00b00438180082019,70,0x7a68b991436206444a04c50e76249825185c109a4226815d02d50fe41f4c40a045107b00f6c090011d012604ec0460496013c00f8244045510403ccc18583cc00f220c478e05520cc8022809706060b402ff81c203880c3c0cd004287920f4e1eb83af8ce10ee833d42a982ad05f000b078a0f1a1e42007479287aa1b2436b079f08e6⟩,
⟨3912,0x6bc849611807c83c81d40d806482dc1600a9044021c0f00720300168090038010007c032008,16,0x1288188c5f106390e621cec2db02ba026404740390079003a25145b78918⟩,
⟨3910,0x3757b4ed90e8f84481f807c83c81d00da06c030016e0b0054827412208702080f8070020,17,0x99a1e8c2c9c4d38894098a170426905c807be226847808fc1e3836b079f0bdc⟩,
⟨3915,0xfc04001f20f207503601920b805802a410e044,4,0x166a2fac3120b6f⟩,
⟨3910,0x3757b7ed90e9b347c2240fc04041f20f207503a01b40d806002dc1600a904e824410e04101f00e8070020,12,0x1a6c225040d05c108ce0f7c1ed8f46106236b079f089a⟩,
⟨3912,0x3757b21d7969b049611807c83c81d40d806482dc1600a9048821c0e406002080e803e019,48,0x1a0420684a20bb108ce34dc5f389ca11d00f6444b84f009ca0f001dc05dc1e8c22687a580431e903bd073b0e751ce625145b7891806162130418861e0ee833841c203880b402ff804502f81e283c6800e88d71e9836b079f0bdc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 6 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 6 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨302,0x1b2207503801b00b00438180082019,78,0x7a20efe1d143a107790ef11dec33386a1086f17c4248c2810894098a1cec27285c109a4172044d02ba05aa205022883d807b6048008e813b0118125804f003e09103d205ee084608aa36b06c90f3e11cc3d3046b8664011404b830307ae06160f3017c0079003a1e9c3c903340c3c0e101c4002c1e281d7c67087741e3815482d00bfe19ea154c78d00851e423c943d502ad⟩,
⟨757,0x6c875e5ac6133092c2320f2075036016e0b1039018008203a00f8064022005,54,0x244013b103a20505f58ef31dfe300056d06a3009a35085c5810d1126131427285c109a417202118bdc126a0f6042282f605ea00e8799830b05f0213c4118831066818781c203881e283c702d00bfe1e343c8479285251b1e356c6b40daa1ad2212c79f0d6b⟩,
⟨757,0x1b21d796b1849611907903a81b00b1039018008203a01b007c032005,38,0x50904c51032132425180ca0f8e024c09d808c013c00f82440a0f04520bd44258d8f1b0c3cf86b40d651ad63ccc185801f10623c4878a05531e3815482d00bfe1e343c847928525⟩,
⟨1109,0xd3603000e804101f00f007403801b00c004001f00a0044010005,8,0x21a12c46ad8053013e36a47a483d8⟩,
⟨1542,0x369db2107903a81b00d4066832418c0b7054829010e044,8,0x129630d475086231cee233046f0b70⟩,
⟨2278,0x369db2108003e41ec0ec074036019a0c906303001740b705882b815009e04b024010e036,20,0x15c634502a60d0211ba30d4651094e185831804fa0ee81d4039f87450e841de83bd86670bdc⟩,
⟨2357,0xdd4edf369a24b08083e41d407c03901a808203e01800bc0520240100064010005,14,0x3e384a31032024c09d8d361b1c224c6d40da61b580f4044d030b⟩,
⟨2278,0x1b4ed9084001f20f6076036019a0c906303001740b705882b815009e04b024010e036,4,0x1a0431c463788e6⟩,
⟨2278,0x36f9b2112583e41d80ea06c035c19a0c905d02dc1620a804f025812008703e01c80d404101f00d805e0290120080032008,11,0x239849a8be21e660074427861e0a4a248c2810820⟩,
⟨2357,0x21d07b03c41d00e707003681b00d7063029813c096,6,0x5740c9f1a282ce85358ec7⟩,
⟨1542,0x1b7cd90e9b01e40ec07503801b00d706a03341920bc05b82c414809e04e825812008c04381f00f0072022010407c0360178090040019,46,0x5318995180027bc77e8e671cb624d45f0889a0fe41fac40a045107b60248049813b00d62b686d60d9211283cf842288e60910181841003210616208c418861e19c22ff867a85530a4a00e81148f121e283c6800e8923⟩,
⟨1542,0x1b2207503801b00900438180082019,78,0x77f0ef218002fb444d03db15b435086d60be217b8225079f0846109618183518b8b165801340e704c51e9413942e084d20b90108c22a87270c721cc439d85b606400ae816a812000c6016001d022906160f3003900791e240cd030f038407103c702a905a017fc1494332008a05ea04b804287920f4e1eb83af8ce10ee833d42a982ad05f000b078a0f1a1e42007479287aa⟩,
⟨2278,0x6df36420f007501d00d404401f00e006002f01600a40380140080038010005,14,0x35a01af082400886a70d8d0276128c3e9811810322080799809e⟩,
⟨133,0xd9103a81c00d80438180082019,87,0x3d1077f0e8a1d083bc87788ef610de2fa844d081408a20f6c09d808c1a8436b06c90be217b8225079f0846109623985090502098a13942e084d20b903d2449187270c721cec2db032005740b5408c81200264047404f003e0910235c507825d0c0c199004502f50a4a04b82a90f1c0b401d7c5ff0ce10ee80e2030f033419ea154c15680851e2820c478d0f211e4a1e483d387aa0f5c0c2c1e602f8005801c803c801d⟩,
⟨302,0xd3602c4122028,11,0x16805ff05b3184028305058a0f09043c7c78d0488⟩,
⟨685,0x9283f81fa0e004001fa0f407603801820ba05c02c014009d,7,0x21e04418ade18042c0c6000ad5⟩,
⟨554,0x6c8f4d824a07903a81c00d8060821c0f206001f00f007603801b808003e019,86,0x2e603c4112e30ac156883703501a9836986a318e624dc7508e481dfc3bdc73b8e741ce63d042260b6c08fe08601bd066407ac0a9c44a07d40fb0364c6f00f250eb61d6843187e8045608a80390d201b3e36b06e60e2b02ec00e401f8043025c2da448c0bda0f5e122001f012b09a213d82da828910ce1c9c13a8a010708020815c80790452019c1908d6b1e2420844260851010614ec79f0d211e283c6800e8831⟩,
⟨554,0x3647a6c12503c81d40e006c030410e06001f00f007603801b808003e019,32,0x1de839d85f588ce00ee2df0423822a104221304188176025c08a40338f1216d2122001f012b064201e46b5885110ce020c29d8f3e1a423c5078d001d⟩,
⟨554,0x69b01d40e006c030410e06002080ec06e019,54,0x73c0ef6128a2fa85b788730cc8208418f0f251a061d803d30d3a1a2c343066f822a10ce020c14485a30a76348041883ba04ea0ae40bb003f025c08a40338f1216d224605ed07af0c3c122001f012b064201e417c002c1e283c686b58f3e1a420214185801d⟩,
⟨685,0x1b50d9187c039010007883601920b00548244110087,7,0x3114681894c11a42ee450d8b71⟩,
⟨757,0x34d814003c81c408203e01e00e8070020,3,0xf5c2338608⟩,
⟨685,0xda86c8c1e20d806483041600a9048822010e041,9,0x614055a23147508e771dce39d44908b69⟩,
⟨685,0x6dfb6a1b23d3605e02e014006c03241820b0054824411008703c816408203e01d00e006e020,14,0x3f9850d0eb0159c436057d0b8a0bd4233860810780ab44908b69⟩,
⟨1542,0x6d43647a6c0d403c41700b0053022010e028,5,0xd0316f011fc4670488⟩,
⟨2278,0xda86c8f4d80ea070030416e091044021c0f207202d810407803a01c00dc05002000f805802800c,25,0x3c80b9e15a844b8c2811343cfc7468e750c0c205817a8d781b5838ac418812e16d224602440f471afe3cf869083ba⟩,
⟨2154,0x37562670d484001c00c105e02c01520a004382000f407902d80f806e01f,16,0x790173c43508970aec15c05818b021d1a39fc73a8e731c563cf85b48bda⟩,
⟨685,0x1b23d3603c81d40e006c030412208804381e40e406002c81580a8048022010407403801b80a004802000f805802800c,58,0x77f0e8c18042c0c5fe88970b4020dc2b50b7f082e16243ec0b27166a205023f847d119c21a87a28a010a0422501c205c209ca17041c685c80b8a23987a387091e4a19901568821109834806bf8dac1c14385c7158f3e1a4220c478a0f1a077404b85b4891817b41ebc30f0488⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 6 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 6 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨638,0x6eaf649a6c07903a81c00c105301cc0c004101b807c032005,47,0x2c0c61588970ba228047a0844111280e1033204e50b820e342e4027e1e4a020c15387910a7a214c42908511b3e38ac15c83ba02ec010001f812e0452019c789061e16d2122001f012b064201e417c0f141e3435ac79f030b⟩,
⟨685,0xd3603c81d40e006c030410e079030010406e019,35,0xab418c027704ea0ae40bb0039008000fc021822900ce3c48115027e12302f683d7861e091000f8095832100f20be078a0f1a1ad63cf81858d211a40021400e802c⟩,
⟨765,0x1b50d91e9b03f00f907503601820b705802a410e080039010407c03c01d00dc040019,14,0x2bc8cce05fa309840b046707ae0c2c6d60f3e1a4220c45b48b7c⟩,
⟨638,0x69b01e40ea0700360182087030010406e019,44,0x16d030a444a05c105fa3bd073b08ce0c1c2df042382ad1042213013f0d2010620ee80bb012e0452019c7890b6912302f683d7861e091000f8095832100f20be00160f141e3435ac79f0d21010a0c2c00e822a⟩,
⟨685,0x3647a6c07503601920c105802a412208804381e40e405b02080f807803a01c008002800c,13,0xa01118a0e1040b019405ea35e06d60f3e1a4220c478a0f1a⟩,
⟨554,0x69b01d40e006c030410e079030010406e019,78,0x5110f031d8e3a307458b02112e2f742b505a00b122dfc40a0b27128a11f44350f451402140844a03840b8413942e0838d0b9017141568f470ec00c781e608fc1afe385c71583ba04ea0ae40bb0039025c08a40338f1216d224605ed07af0c3c122001f022a1980215866f8ccc1a76199079287a604fc348001f812b064201e417c002c1e283c686b58f3e1a420214185801d⟩,
⟨554,0x34d80ea0700360182087030010406e019,45,0xe781dec25145f50b6f10e608a833208211e4a340c3d30d3a1a723458686027e12302f683d78b690c3c34804188176007e1220097022900ce3c4801f012b064201e417c002c1e283c686b58f3e1a420214185801d⟩,
⟨638,0x6c8f6420f207503601920b0054827412208804381c80e006a,15,0x3a8473b894e128a23bc476892e1c8c269846788c51436205c40b084c⟩,
⟨685,0x69b01e40ea070036010e079030010406e019,66,0x5cc8999164e39d04d30894098a25144628b6e0b8213482e409181036020c157075e0a7a2148428827e0cc83c9418f881c0f5c367c6d60831077409d415c8176007e1220097022900ce3c4801f012b064201e417c0d6b1e7c3484185801d07080e200160f140ec01dd06708d20010a3c702d00bfe0b7030801150f1a⟩,
⟨765,0x6c8f4d80f207503601800b0054827412208804381e00e404101f00e006e020,33,0xb9913322c9c4d38816112813142338e740b8213482e403db119c0f703070b6a16f82084423084c1e6a36b079f0d211062338478e05a017fc16e06100f1a⟩,
⟨685,0x34d80f207503801b0087030010406e019,59,0x226831203db164e10f826288730cc8139426908211e4a020c153875e0f2214f4429085105fa0ab46900d9f1b5820c415c83ba02ec00fc0218488025c08a40338f12007c04ac190807905f035ac79f0d21010a0c2c00e877419c20e101c4002c1e283c702d00bfe0b7030801150f1a⟩,
⟨554,0x1a6c07503801b0087030010406e019,45,0x8fb16de21cc33208211e4a340c18f07a61a7434e468b0d0c055a16803b00bfe19c21dd02dc0c2004541220114803f007c09d4033812b05720c8418582f8005801e400e8d201ad63cf8690808510623c4878a0f1a⟩,
⟨685,0x1bab0db035c1800b805b829812c07902a810407c03c01b0080032005,10,0x5f1854a112e14fc306008707be0c2c6d60f3e⟩,
⟨685,0x69b01e40ea07003601600a9048821c0f2072030010407c019,61,0x99917322c9c4d38894098a170426905c8055a1ce438482ba05aa09d418f8e7f1e4a39d073986640c0c09f840b081c0f5c01e46d6061e07080e2078a07600ee833846900f1c01100be0016001d1ad63cf86908085061612b05b389180aa416805ff05b819ea154c78d022a11ac20844260831⟩,
⟨638,0x34d80f207503801b00b0054824410e0790390180082019,49,0x3d908ce1d6c13f02860cc809807928267063e0c6002004e500fe09d409003b8057e0ab419087ae00e401e46d60831066818782dc038407103c503b0077419c233d42a9822a1e34348004402f8005800746b58f3e1a42021418588d6⟩,
⟨685,0x3c81e20ea06d03601920b00548298122087,10,0x4690ea119f839dc73988d3128a286c5b708d6⟩,
⟨765,0x34d814006001e40e204101d00e004001f,6,0x27283b807b220702338608⟩,
⟨638,0x1a6c07903a81c00d805802a412208703c8180082019,32,0x55a199040d8f250ebc1e4413f0d2010621dd06708088003a35ac17e861e1b583cf8690808505f000b018589180aa416805ff05b819ea154c78d022a⟩,
⟨638,0xd3603c81d40e006c02c015208703c8180082019,57,0xe75133411f45c988de164e1a8c3320894098a01340e70f250b8213482e4010a063e0f6008c812000c6093801d022904fc2d9c25600791abc36b07890f14066818783b0077419c2348078e05520b402ff82dc0cf50aa63c68115008805f000b000e8d6b1e7c3484042830b⟩,
⟨988,0x6f5f4d80c003c810407402900f806c032005,11,0xf6c0918120092c027801f030b05f001e46b58dac⟩,
⟨638,0x34d80f207503801b008703c8180082019,41,0x75e103620585ac84c509a40f60090003a0452283c292827e09100f7017e830b05f000b003c801d1ad636b079f0d21010a20c47890f14066818783ba0ce11e3816805ff05b819ea154c1150f1a⟩,
⟨1542,0x3647b21d3668f81e40ea06d03601800b705802a413a09104381e00e404101f00e8070020,17,0xef41e8c39d873a8a24128a2df04108846109823f079a8d2110622d9c48c08d6⟩,
⟨2278,0xda8e9b043a1f80a003e41e40ea06c030016e0b0054822008203e01e00e8070020,12,0x17c8333867e0b7a128e206c44d046707be0f604188b67⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 6 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 6 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1542,0x6c8f4d9a3e07903a81c00da06c030016e0b0054827412208703c01800b404101f00e8070020,35,0x23ec5f20b7919f82e586a10999164e269c44a04c50b8213482e408e61de839d873a0e730f9c21cc410875e10061f9c30307ae1a4436b079f0d2110623c705b388d6⟩,
⟨975,0x6c8f4d9a3e07f83c81d40da06c030017c0b705802a412208e04381e00e404101e00e8070020,18,0x5128cc1121a2ce047d83cf17ce2df04108846109823f079a883109582d9c48c08d6⟩,
⟨975,0xd3603c81d40e006c02c01520910438180082019,39,0xa1829e8851079e23a0020089709e0139409003c007701770303030b05f001e400e8d6b1e7c348404283340c3c1dd06708384071000b078a05520b402ff82dc0cf50aa63c68115027e⟩,
⟨1542,0x6c8c2000f207503681b00b805802b41520a604901e00e406a,7,0x2cd85120b7c104221184260f35⟩,
⟨975,0x69b01e40ea07003601600a90438180082019,57,0x62410e619904108f2504ac1d783c888530c0c2c9c26280561134134808b810a07b60f6008c8120049c00e811483cf06160be001608fc00f200746900d5e1ad636b079f0d21010a20c47890f14066818783ba0ce11e3809f85b389180aa416805ff05b819ea154c78d022a⟩,
⟨1542,0x375626612583f41020710288130082011,7,0x22083520699112e1b50305025b⟩,
⟨975,0x34d80f207503801b00a90438180082019,47,0x1d7840d88160c0c2d6444a04c5009a1704269010a022e0f6c1ec0119024000e81148a0f0a4a0f3c18582f8005801e400e8d5e1ad636b079f0d21010a20c47890f14066818783ba0ce11e3816805ff05b819ea154c1150f1a⟩,
⟨1998,0x364610007e83c81d40d805e02dc1600ad05302580f007203501a40cc0360148050010005,25,0xb2f133a15280e70b991d08009c40b0ef617c818f02518beb0fe61f506a10bdc104221184260f351e7c348404f0814⟩,
⟨2278,0x4cc24b10e83fc1fa0f607903b41d40e8056829810e07a,8,0x167424a06500c9419f821e85cb0b93⟩,
⟨2278,0x1b2308003f41e40ea07003681b00bc05b82c015a0a604e825810e07803701a80d206603001780b403e01b00a4028008,31,0x26c4600099d11cc2cbc2a50efe1d083bc87788ef617cc35085ee0be710e6225c41085cb0ebc214c42907ce003a38ac79f0d21156633d42a98814⟩,
⟨3910,0x6c8c2000fd07903a81c00da06c02dc14c09e04b021c0f007203501a40cc06002d01640ac029,23,0x24a449a8a250e6216d840b0ef117c812782518beb0fe61f506a10bdc1042211842608fc00e4007479a8814⟩,
⟨638,0x1a6c07903a81c00d80438180082019,89,0xa6f124e3250512887a15b82b686098c001804153077f0e841dea3bc87788ef617cc35085ee0be710e6225c41085cb0ebc214c4290f46171623982208894098a226827285c109a417201ed83d805800ae816a881408a20480099011d012604ec0460496013c00f824403cf04fc0c2c1e602f811f801e400e8d6b1b2436b07158f3e1a42021441883340c3c1dd06708384071000b078a0f1c0aa416805ff05b819ea154c78d022a⟩,
⟨975,0x1b23d7a6a6b4d80f3075030016e0b0054821c0f204101d00d803e019,27,0x39fc739854a128a2db816a88de102c09d433202fd063c022018582f800f200746b58dac1e7c348441888561a742f505b38918⟩,
⟨2278,0x3647a6cd1f03e41ec0f407503601520870390104074031,10,0x5bd08fb102c08a4233824e10623c4878a0f1a⟩,
⟨2278,0x3647a6cd1f03e41e60ea06c03001700a904e826c10e04101f00e8070020,23,0x224452c8efe147e3bc85938bec098a22682e084d20b900f6c1ec08e61b583cf86908f1c10ac34e469d0bd4⟩,
⟨975,0xd91ebd3535a6cd1f03cc1d40c0054821c0f204101d00d803e019,13,0x229141e018c1e7831e003a35ac79f0d211e243c5078d0552⟩,
⟨975,0x6c8f5e9a9ad3668f81e60ea06c030015209d04d821c08203a01b007c036019,37,0xb6f1670199050602291cfe00fc27800580a9c04801dc02bf0bb8239843983cf12302d9c18582f800f200746b58f3e1a423c4878a0f1a0aa434e85ea08211a0634586860831⟩,
⟨554,0xd3603a81c00d80438180082019,57,0xef11cfe2fb02a50bdc11340b54439845107b6048008e83dc0118125801f0488079e20847928d030f4c2f5069d0d161a1809f82a905a00ec00e105ff0ce10ee80e202dc061e15660cd067a855304543c504188f1a06160be00160079003a34806b58d921b583cf86908085⟩,
⟨638,0xdeb83800f405b02080f807601f,4,0x6520d2c2d1853b⟩,
⟨975,0x3647ac8d4de9b81e40ea06c03241820b0054829812208804381e40e406a02d811008203e01e00e807002000f807002c00c,35,0x1c1c0d186a1126624dc50083841e28082c1aa83560a22074815303d707841820368881618e60ab46bf8dac1b983cf869087721c903a8473b88ce16e220844260b69⟩,
⟨988,0x6eac43a0f106482f81600af054829811c08804001e80bc03e,7,0x173444b883b126827287158f3e⟩,
⟨988,0x6eaf4dd9d113386a41e20ea07003241820bc05802a411008703c816c082031010007c036016,38,0x2e7856a112e2ff45538bce12f80f70309886a1e8a22503bb84ce09be12c00fd020b03a40d581ab836011c43890715861e12302f6813f0f471afe0ee82a98f3e1ce639d073a851a⟩,
⟨988,0x3647ac8d4de9bb3a22670d483a81d00e006483041780b0054822010e07903901a80b6041018808003e016,22,0x5dd0c281942318844b86d1079007e015301d007b82058288827e1e8e35fc1dd05531e7c34847738e75⟩,
⟨2575,0x6b23537a6ecfe88743e010007e83c41d40e806482e81600ae04500e803e00f,8,0x18c41b445dc81f5173213b44bd05a1⟩,
⟨3912,0x6b23537a6ecfe892844221d0f804782000ff07e83c41d40e806482f81780b205802a414c08a044016c07c03a010007c036016,8,0x17fa2a9c5078934041607481ab8360⟩,
⟨3912,0x3591a9bd3767f449422110e87c023c10007f83f41e20ea074032417c0bc05902c01520a604502200b603e01d008003e016,8,0x1774328463106d103f00a980e80f48⟩,
⟨975,0x6c8f591a9bd37099c1e40ea07003601920c105802a411008703c81c80d405b02c811008203c01c009004001f00b005002000c,46,0x7a4053f17be0a1844a0897102c1d6c305860c0c1022681eb83dc1e322b5478a03821e2408a41e781941e2a3c604710d781b58187848c0bda04fc3d1c6bf83ba0aa63cf86908e731ce83b9c73a88ce16e220844260b69⟩,
⟨988,0x19a20608284038010,4,0x140208a41c20f12⟩,
⟨1293,0x1bd7da86c8c3520d8064830415208804382000f2074038816408203701900c0048014,7,0x14343f987580ace21b01440e0a⟩,
⟨2575,0xdd5eb23537a6ecfe892844221d0f804001fa0f107503a01920be05e02dc1600a9053022811008002f016c07c03a017808003e016,12,0x1e90225c5e705cd141e07f00e90e2b1e8e35fc79f0502⟩,
⟨2575,0x6eaf591a9bd3767f449422110e87c02000fd07883a81d00c905f02f016e0b00548298114088040016c07c03a017808003e016,8,0x1774328463108970da20f201e10a0f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 6 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 6 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨975,0x3647ac8d4de9b84ce0f207503801b00c906082c015208804381e40e406a02d816408804101c009004001f00b005002000c,41,0xa0f102c14342580f191e280f70309886a1e8a225028a05c20b820e3426905c80b8a14f01e78ee71cea39d073988ce16e220844710e2b109818785b4891817b409f87a38d7f0774154c79f0d21⟩,
⟨2154,0x7903a81d00da06c03401920b00548298110087,7,0x234867e0ea111a639dc7398945⟩,
⟨975,0x1b23d646a6f4dc26707903a81c00d806483041600a9044021c0f207202d816408804101c009004001f00b005002000c,20,0xfe02db45b6086a034e08a47890f14105e1a4441207fd079e373079f0d21109824605ed0772⟩,
⟨975,0x1d40e006c030415208703c8180082019,88,0xf1a0a9860703601e062aac77e8f02180420dc5fe8417166a225c3ea08cc0eb015a82b3886c179c2dc444a050d0510168441085c10b8a14f05bf082f07ae3c503040f12107808a45ae8b6416b0185830b8618141a14941e7827e1e8e1c2418c02770f5235fc6d6084c0f221e987928f2117b40ee802c027502ec00e402000430cc400fc08e82b90aa61ebc30f030b00f235ac79f0d2105f000b000e8f260f563480042822a⟩,
⟨119,0x6d4364610107c83a81c00c103900f807803b01c00dc028005,2,0x3b853b⟩,
⟨989,0x36a1b23d646a6f4dc1c808083e41d40e807003601920c105b822010e0720388104070037010007c028010,25,0x780fa814dc2ac05cc07881b903688c7304523c4878a03dd00ee00747158f3e0774226844b8c2a0b8222506148d21⟩,
⟨989,0x3647a9b07503801b00c906082c015208804381e00c00590240110082038010007c028010,46,0x3b405b60e4e17342ae87760c0e20a0412882107ba225c41e0c2a1852309844d0f4b1de83a8473b0e77128a1ea4039001d0f5638907158f3e1a4221305b483ba0aa624605ed07af0c3c2dbc42307910f4c3c946900f35⟩,
⟨1293,0x34840c105880ec050010,3,0x86427b04d1⟩,
⟨1543,0x6eaf6a1b2308003e41b00c905c02dc15208804382000e204101f00e0060020,27,0x1f78285850a10761c1c59d08d2124c2f9068187d8165223307500e781de83bc477b0b68112817041eb8dac1c143cf848c0b6f⟩,
⟨975,0xea07003601820a90438180082019,85,0xc9e15ca2b1c4868c01181c303c5530a691dfc3c0c7638e841a842ff45f38ef21de23bd844a089707a8182430505c20c0e2f382d0850d10422df84178f141e2420f01148b5d16c82d6030b06170c30283429283dd108c0f3c3310043007e05d813a811d00b024601dd02b917b4154c3d78b690c3c3c803d4830b07980be00160079003a3cd479307ab1ad63cf8690884c0f221e987928f210454348004284ac⟩,
⟨989,0x1b24d6384601c00790300168070037010007c032014,5,0x3180e1209d413b82b9⟩,
⟨1543,0xd926b1c1c007903001680b2019,3,0x1c2418c031b⟩,
⟨2575,0xd9186a41e40ea07403701b00d406482c011008703c81d00e406a02c0110082038,30,0x4bd0bfd111e2ecc6720d0e176c342844a0897102c182c3060608113416103ea07ea1dce3bf83118e751ce839cc4710e171e7c3484410884c⟩,
⟨2575,0xd9189984960f207503701b00d406482c015208703c81d00e406a02c0110082038,33,0x882190421e864a0c62119e3bfc6000b621a14225044b88160c161830304089a0b081fcc681891917e82fbc4a28921141e2dc44108e171e7c348442608de⟩,
⟨3912,0x34800a9053821c06c02e,3,0x138c48b8918⟩,
⟨484,0x1d40e006c02c015208703c8180082019,70,0x6800b6d16d8034c4350f4811d2069c11485a11e2424885ff0ce11e2807904178691105020944120500141e1e0c148872f0e621c2416001ef05740b54021803904ea018c09906070aa60f7446f066201101ea418582f8003e01e400e8f260f5635ac6e60dd31e7c34843c887a61e4a3c841150d20010a0d301a70ab3066830801e7802c⟩,
⟨2575,0x6dfb6a1b23d3703e41e40ea06c03241800b0054822010e04402080f807403801b8080038016,36,0x14b615b05140d0307082f885f2057719c23c50157051110d820f05f50d361a843d2c44a0ef40b82172029e0e7607be0f6c467060e11f8367c6d60f3e1a4230805b50b6f⟩,
⟨2575,0x1b7ed91eb234dda6d07c83c81d40d806002c015208702080dc03e019,42,0x46989200fe0246443501a704523c486708f14105e1a4441207fd1042283c5b78662008600fc01c8176023a01601dd02b906160be003c801d1e4c35ac6e60f3e1a423c841c4034c15660cd06100b6a⟩,
⟨3916,0xdd5edfb647ac8d4de9b83f01c808083e41d00d80648300170088043820008203e01c008003e010,27,0x17301e206e40da231cc1148f121e281444436089710782fa86a30d361a8422502e083df07b636b07158f3e06982acc19a0c20⟩,
⟨3917,0x1b7ed91eb23537a6e0d483e41e40ea07403601920c005802a410e080020807c032009,21,0x623198234345f50d44112e0f007a60f4b008600e818582f8003a34845b508de1d4239dc77a0e76⟩,
⟨1550,0x6d43647ac8d4de9b81e40ea06c03241800b0054821c0f0072030010403e019,42,0x127883c1e9834d87a588940c7217042db03df07b60ae80900132023a3d3477a0ea11cec39dc307092111bc1a0418582f800e401e400e8d6b1b583cf8690884c069c2acc19a0c2016d42df04230f35⟩,
⟨3915,0xd926b1c4961180700180092038010007c032005,10,0x384830e057404c808e803f00f20d385598334⟩,
⟨3917,0x6b235379760a6034419206c0250064012005,5,0x229034e010c01d0039⟩,
⟨484,0xea07003601600a90438180082019,68,0xc421a8461a894b0c46248c31c87310e7216d815d0127026404747a68ea11cee1c1c4a2886a1e9016843b00f1217fc338478a082f0d22209028008210c1c2dbc507884603c81ea403900791e6a373042607910f4c0d301a70ab3066823783310f4b18400f3c7928f211ad63cf8690801d05f000b01858f260f563480042822a⟩,
⟨1550,0x6c93647ac70a004601c00c005882a40f2060020807c032005,29,0xb7e1e280cf4789022916b22d78507083c0c100f6c15f827500c6181c3d4830b05f001e442607910f4c0e201a6034e15660cd06100525⟩,
⟨1571,0xce8092c4620ea05882a4114010,7,0x25fc5060a0b04523c485ff0f14⟩,
⟨2575,0xd646a6c4621fc0ee072023c10007e83d01d40e807003601920bc05882a413609104381e00e406002c812007c037017808003e01b,21,0x731159a32382db0c01180407540fa835f15880d6c368897f18e6282c4710072003a0d3846f0502⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 6 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 6 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2575,0x36a1b23d4d83a81c00d806483001620a904381e00c00590240104070037010007c02c010,53,0x2a808a223304a08b2716fc0cf41148a0f0a0412c03118ea01dfc3b0873c0ef41de43bd86a10b68112822682e084d20b9014f01ed83d807741ea447107ab1afe367c6d60f3e1a420e201a60ab30668308046f052516d42dbc42307910f4c3c946900f35⟩,
⟨3916,0x6c8f5379d007c83a81c00d806483001620a904381a80c004101c008003e010,41,0x17709a40ee01ec8f4c113428305058b7304523bd875107601e24188c5ff0ce11e281ea44710046003a1eac6d60f3e1a420d301a70ab30668308046f052516d42dbc410884c0f221e987928d20⟩,
⟨3917,0x36a1b23d37674449610007c83a81d00d805882a411008702080f4074036,25,0x54e17c82b0c681897f16522cb059788cc1cf03a1077b0b681230140844a04ba0960170426908e21a422acc5b50f19⟩,
⟨3918,0xd91eb23537a42cfe88743901a807503a01b00c905f02e01620a9048821c0e406d03500d805c02d,10,0x533890e11982460469094e09c2137050608de⟩,
⟨3918,0x1b50d91eb23537a6ece884001f20ea06c03241800b1054821c0e406a02080e006c024010007c02000c,37,0xb2f0a8e23305f3854f067a08a47a70ea01cf03a1077a0ef11dec2dc80d0089709600f001dc05dc07b03d347900dac1e7c34841c4034c15660cd061008de0a4a2da85b78f19⟩,
⟨3919,0x34dd9d10a0030010004101c00c004001f,9,0x4b009a40ee01ec83db06982acc19a0c20⟩,
⟨2575,0x1d40e006c02a410e06a0300104032009,40,0x4ea283c15c8f4e11343d3c7a6003a008000e43d480790cc43d2c61002f806163c983d58525108c18380f203cf1b5835ac79f0d21003a00b079a882110981e443d30f251e4208a86900085⟩,
⟨2575,0xea07003601520870350180082019,66,0x4a7070712463a8008b8a251de83bc47a60ce116d03d3444a0731113417042db03db07b00ae415d0119024004c808e8a0f10421ea447e007200f23578426034c069c2acc19a08de0a4a2da85b788460c1c07906d607910f4c3cd43310f4b18400f3c7928f211ad63cf8690801d05f000b01858f260f563480042822a⟩,
⟨3916,0x34800b1054824405c02c,4,0x9da13145060a0b⟩,
⟨484,0x7503801b00a90438180082019,72,0x12f23a8441e094e0c0c225049181b60e0e170439c810a022e0f6c1ec02ba0aa60464090005800ce00e81148f4c0b421d807890bfe19c23c50417850009ba283c5b788460c1c14940f208de0cc43d2c1a7034c15660cd061003cf06421ea418582f80058238803c801d1e6a3c983d58d5e1ad636b079f0d2110981e443d30f251e4208a86900085⟩,
⟨975,0xdd5edfb647a6ecd104001d00e006c03241820b805802a011008703d01e40b604101f00e806e031010005002000c,23,0x17442b5083b112e2ee85818ee91d1e231856a8a1b07b80e1041e01940a20146828a0d781c563cf81148f12⟩,
⟨1550,0xdd5eb2353610007403801b00c906082f01700b0050024411008704001e80bc03e017808003e016,13,0xe9016063a8844b8c730b9a1b440fe01f503a435fc7158f3e⟩,
⟨1550,0x3757ac8d4de9b82000e807003601920c105c02c015008804382000b604101f00e0060028010007c02c010,24,0x1d203a885818c73112e1b441e403c20c1c0f7022a038d09a417201eb8dac04523c4878a048604fc3d1c6bf8f3e⟩,
⟨975,0x1babdbf6c8f591a9bd3704001d00e006c03241820b705802a011008703c816c08203801b80a004001f00b005002000c,27,0x2c087478c0417be23181ee0894112e20f00ca060b0c1818202e1060e079e35e05ed82291e243c50243027e1e8e35fc1dd0f3e⟩,
⟨1550,0x4780ba05b01f008003e016,3,0xa983b40356⟩,
⟨2575,0x1b50d9183c41d20c9,3,0x340c6380c6e⟩,
⟨2359,0x6eaf6a1b23d646a6f34410007003241820b805802200f2071034010407a0370120050020005,20,0x1c9024dc74786a1160602d844b87d40ad4159c1ee0384050e0e342e405c50a783cf81148f12⟩,
⟨975,0x3757b7eda86c8f591a9bd3704001c00d8064830416e0b0054022010e07902d8104070037014009004001f00b005002000c,18,0x1eb8608126e144041e0a0f10280f3c00e8dac17b63c50243027e1e8e35fc1dd0f3e⟩,
⟨2359,0x375624a08081e40b604101f008003e016,10,0x43185ff11283d1444d0e2b1e8e18386bf8f3e⟩,
⟨975,0x1d40e006c030416008703c8180082019,44,0x8a8140026e8821079e24dc13f0f4707ba1ea46bf884c0f221e987928f2103c82f681dd005802ec00f801c80400cc400fc08e82b90aa61ebc30f030b00f235ac79f0d2105f000b000e8f260f563480042822a⟩,
⟨3917,0x23108003a81820ba05b82c014009d0488238114088,9,0x97f174a269c581092c1d2039245ed8ad5⟩,
⟨3918,0x3647ac7cd104001f20ea07003601920c10580260114088030016408203b01c009004001f00b0050020005,37,0xd0318e231bc5f58ef61e9a082c0e9073e0e121c9c43383dc07080a2414308210104168c29d85b50b5435fc79f0d2110981e443d30d200774154c5ed8bda0f5e18781148f12⟩,
⟨3920,0x66882000f907883a01b00c906082dc16008804380dc038010,12,0xaf22c086670e8f1dea231856a83dc07082f6c1148f12⟩,
⟨3921,0x1b50d9187e02000f907403601700b7,5,0xd0317c834346670beb⟩,
⟨923,0x6eaf6a1b23d646a6f34410007c83c41d00d8064830416e0b0044021c078037010005002000c,17,0xd03124c0e6c0ca894e17723d4050d8d781e7c08a47890ea01dd03bd07a88bdb⟩,
⟨3920,0x3757b50d926c8f53610007c83a01c00d806483041600a8044021c0c005a02c810407803a01c00a004802000f805002000c,53,0x45803ea06802d081d5106e2ff43848c0018021c943c1819507b82c006a10c0417be225044b860907a60f5c288083c073635e06bf8dac1e7c21303c887a61e4a0ee82a98efe1de41b446398ea01de83d445ed8bda0f5e18781148f121e2812183d487ab⟩,
⟨3922,0x6eaf4dc1c008003801820b805802a009e04101f00f4074028010007c02c010,14,0x1e2089703a42c0c0fa83dc08a80e3426905c81afe3cf878a0486⟩,
⟨923,0x1babda86c93647a9b08003e41d00e006c03241820b0054022010e06002c8104074038014009004001f00b005002000c,38,0x5818ad5112e0f701c203d30a20065041e0f5007363d483688c731d403a4077a0ef61ea21eac6bc0dac1e7c21303c887a61e4a0ee82a98bdb17b41ebc30f02291e243c5024307a9⟩,
⟨3920,0x1a6e05401ac074028,3,0x115028004dd⟩,
⟨923,0xdd5ed43649b23d4d84001f20e006c03241820b0054022010e06002c8104074038014009004001f00b005002000c,4,0x1a0631c4637839b⟩,
⟨923,0x3647a9b08003e41d40e006c03241820b005402601100870300164082038014009004001f00b005002000c,15,0xe6c4108f501e9c238800e8d2110981e443d30f251a403c5024307a9⟩,
⟨119,0xea07003601820b00438180082019,49,0x82100ee16a828803d50b82225041e0c29184c0e6c42303cf0cc400fc0200039007c05d813a811d00b00ee815c85530f5e187819087a906160be00160079003a3cd479307ab1ad63cf8690884c0f221e987928f210454348004281e4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 6 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 6 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨923,0x3f20f107403601920b004e8244110087,11,0x24b847789a6129c11ac50d8ef51c923bd87500ef4⟩,
⟨975,0xdd5edfb6a1b23d7a6b23537a6e08003e41d00d8064830016e0b0054024411008703c0104070037014008003e016,37,0x86f1246243439c878d03aa07485f381f5112e115030504d207b60f60288083c07361b446398ea01de83d445ee0d7f1b583cf8792834c15660cd01c20f14090c0e2061003ba⟩,
⟨3918,0x36a1b23d7a6b1c3f010007c83a01b00b8,7,0x33286580d03198234346670beb⟩,
⟨3922,0xdbf6d43647a6e0fc850026c0e806c03241800b605802a013a091044021c0f007203001680b204802080f807403801b80a0040016,27,0x30f0619894e12961cc449307ea0b6c1fcc3ea0741087e115015702a809a414f01ec051010783a80749039b1de83bc8039001d⟩,
⟨3923,0x6d43647af4d6387201d00d80680324110087,7,0x30e06580d03124624984a6094e⟩,
⟨975,0x6eaf6fdb50d91ebd3591a9bd3704001f20e806c03241800b0054024411008703c01c80c00590240104070037014008003e016,37,0x9a6125c24cc7248ea21ea623a050d84ed107810f828803d80a780ab0157086c199c3d481e78d9f1b583cf8792834e090e0e1078a03880b422ff8243034c15660cd061003ba⟩,
⟨3922,0x1b50d9183e41d20c9,3,0x340c6388c6f⟩,
⟨3924,0x37560fb06001ec0e204101f00e0060020,9,0x882112e225030505c107b60f606d60f3e⟩,
⟨975,0x4001d40e006c02c010e060020806402c010,73,0x4dc0340134822a03b81ea8320843d0a18192814407a98c7310783a801cd8ef41ea22f702a78553079e3d4811485a10ec00e10789082117fc338478a08461ea0121c2430607008000e401f017604ea04743d480791e6a21303c887a603c80e201a6034e15660cd03310f4b184001dc7928f211ad63cf8690801d05f000b01858f260f563480042822a⟩,
⟨3925,0x34dc14006002a00f207102080f8074020,3,0xf6c2880608⟩,
⟨3926,0x6eac4581f008003c41d40e806482e816009104502040f2041,9,0x97e14202ecc44a08970c1618305dd0a1b⟩,
⟨3926,0xdbf6d43647af4d63e9b82000ea07403801b40d806b83241800ba05b82c015009e04b024411008703c81600aa04101f00e8070020,22,0x49a891e0fe621b02c205871eac3b9c7508e9f1d3a3d4c50d883c1eaa1cbc4710dac1c2e3cf86908923⟩,
⟨3926,0x36a1b23d7a6b1f4dc26608003c81d40e807003681b00d706483001740b705802a013c09d04b024411008703901600aa04101f00e8070020,20,0x1ea8320843d0a18192814407a98c7310783a801cd8ef4199c2f884230f561e6a34844260c20⟩,
⟨3926,0x8003a81c00d8058022010e0600208064020009,59,0x3d543c9883c1ea4283c7ab054f0e7208a42d0876007083c484108bfe19c23c507a80487090c057801f07a9079836b042607910f4c07901c4034c0cc43d2c6b58f3e1a42007417c030b1e4c1eac16a82bf0e120ae81a70ab30668308003b8f251e4208a869000850aa60ae41e7802c⟩,
⟨3927,0xdd5ed43649b23d6384001f20e807003601920c005802a011008703001680ac04101f00e80700360140080038010,32,0x1ea8320843d0a18192814407a98c7310783a801cd8ef4199c2f882a78739045216843b003841e242ff86708f14090e12183d4884c0f221e986100553⟩,
⟨3928,0x1b50d9184a00e20410148064010005,7,0x1f5025180930276125c185809e⟩,
⟨3929,0xda86c93647ac7cd1092c25010007c83c41d00e006c0324160091044021c0c0041014807c032017,31,0x2e545dc84c5011c3b9c2a787f31a063a7c5ee0cca1ea61ce47a70cce0ec00e6c1ae05a107080f343d4801d07100d301a70ab306680ae815c8a1b⟩,
⟨1998,0x33a210007503801b00b004381a80c0041014806402e008,52,0xb422df81af87ce1e8c140844a0435017811442e084d20b90024c09d808c07b012543d483cc003e011803c8d921b581e443d3034c05aa0afc15d02b90c0e04c86b58f3e1a420be0185834e15660cd0610007700583c94790822a1a40021404f001d⟩,
⟨3929,0xda86c93647ac7cd1092c25010007c83c41d00e006c0324160088043818008202900f806402e010,3,0x8a47ac8f12⟩,
⟨3927,0x1b5008003a81d00e006c02c01100870300104032010,45,0x7ce105e3c507ac883c1eb03d5c3d48d92109807901c4034c0cc43d2c00e8f260f560afc15d02b9079e211830381321eac35ac79f0d2105f00c2c1a70ab30668308003b802c0f221e987928f210454348079a8085⟩,
⟨2159,0xdd5eb2353610007c83a01b00d7063030012c07803881980bc056025012008203e01b00b805202000c8038010005,23,0x1b440ee8c9a019a21bc6db8ccd1b14225c38080ca0c1404ec04603db092e0c2c00f8d921b58374c79f009e⟩,
⟨3927,0x8003a81d00e006c02c01100870300104032010,63,0x1728666886c199c0e6c41e086f12461ce4114876007083c486708f141ea020bc34887fd0a0020847ab87a91c5621300f20388069819887a5801d1e4c1eac16a82bf05740ae40f782c0079e211830381321eac35ac79f0d2105f00c2c1a70ab30668308003b802c0f221e987928f210454348079a8085⟩,
⟨3926,0x4001d40e006c02c01100870300104032010,36,0xffa1fc04108c7118de3d487ab88460c0e04c87ab0f3510981e443d3034e15660cd03310f4b184001dc7928f211ad63cf8690801d05f000b01858f260f563480042822a⟩,
⟨975,0x2000ea07003601600870300104032010,30,0x3e70486105e3c50789022911ae05d87ab03cf0f5207903310f4b184001dc7928f211ad63cf8690801d05f000b01858f260f563480042822a⟩,
⟨3926,0x69b82801280880300150078035812008203e01d00e006c0200088038010005,16,0x1be436183300701019404ec1ed811600d6091004f0f500ffa1f8c280001f⟩,
⟨3927,0xdd5edfb6a1b23d646a6f4dc10007c83a01b00c005802a008203e01d00e006c028010004401c008,28,0x17723ba0648883c1de81a8430308941ea206d838385c117b8042808b83db07b0153c12805a117fc121c2430d5e1b583cf86100553⟩,
⟨975,0x10007503801b00b00438180082019,73,0xefe1dcc30005dc8d4215b4324444a03840d4217042e40f14036c1c1c41e03d8004e1f3808b0f58048802787ab8f5210423d5842306390b6c181c15c82ba02320480031805800740f3c3d4807200f23cd46af0d921b5821303c887a603c80e201a6034e15660cd03310f4b184001dc7928f211ad63cf8690801d05f000b01858f260f563480042822a⟩,
⟨1998,0x1babdbf6c8f4dc10107c830015004101f00e8070020,10,0x69b08941078170428803df07b636b079f089a⟩,
⟨3927,0x1babdbf6c8f4dc10107c830015004101c00a004001f,17,0x51010780f6469b84d2112e11501e003b80f9c36b079f034c15660cd0610089a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 6 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 6 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3929,0x3a81d00e006c02c010e0600208064020009,71,0x3a7449a891e129c1fcc4360a1b0b08248c2c0883c0b8a1ce43848f5507be0ae815f82d504ea153c30383dd0f263d5c11485a10ec03c484108bfe19c23c507a80487090c00f80bb07a9079801e46d60e1710981e443d301e406980d3855983340cc43d2c61000771e4a3c846b58f3e1a42007417c002c06163c983d58d20010a08a844d03cf⟩,
⟨1998,0x3757b24d91eb1c2020e006002a00c004100f8064028008,19,0x21183e70607024004c83d4830b05f03cd46b58f3e10981e443d3034c069c2acc19a0c20⟩,
⟨119,0x7503801b00b00438180082019,39,0x20501670f59007409d430387600f2633847ab8486007c1f3844d03cf069c2acc19a0c2000ee1ea418582f8005801e400e8d6b1c2e3cf8690884c0f221e987928f210454348004281e4⟩,
⟨975,0x3757b50d926c8f5379a208003801920c105f02ec1700a004381e40e206002080c003e019,59,0x23a8534892d1d0839247810ce415b428604d408370d422ff448f0417016c225c3f987d40eb015a82b3886c070817fc144038d0b8a14f01eb860e1e8e18201ee87ab1afe36b079283ba04ea05d80200043023a0c2c03c82f804523c4802c02b90aa635ac79f001d179c2f683d7861e⟩,
⟨3927,0x6eac1f60bb038810407c03c01c00dc060020,8,0x17fa225044b860907a60f5c6d60f3e⟩,
⟨3929,0xdd5e9081f60c105d82c40e204f02080e006e028010007c02c010,14,0x1e2089703a42ff40fa8894043217042690f571afe3cf829283ba⟩,
⟨975,0x10007503801b00c10438180082019,68,0x3f00a980e8036015563d643688c731d403bd077b0f511ea421181e78bce1078168450a8482104208a43310f501e2400fc0bb050d1e28047402c048607740ae403a0bda0aa61ebc30a86160c2e184030f0f200f520c2c17c002c00f2007479a8f260f5635ac6bf8f3e1a4221303c887a61e4a3c841150d20010a07902928077⟩,
⟨3925,0x3649ac70a004601c00c005401e40e2060020807c032014,12,0x57e09d47aa86070f520c2c17c034c069c2acc19a0c20⟩,
⟨3929,0x6d43647af4d6384001fa0f907603601920bc05b82c414809d04d824410e037,23,0x3502b90923121a290c65809d714b22b707a98c001d403bf877a0ef21dec3d445ee001f003a235c7a90d42⟩,
⟨3929,0x1b50d926c8f5e9ac709b04001fa0f907603801b00c905e02c414809d04d824410e06002d016407c03801b80c805e016,25,0xc3c15b4252c6000ea01dfc3a483988ef41de424983f50709199c1fcc3ea074110d810fc15702a81eb2235c7a90d42⟩,
⟨3930,0x1babda86c8f4819fd08003e41d80d8064830013a09104381c408203e01c00d8060020,26,0x43d0c9415b43d506398c0018043a8077f0ef41de43d445ee054f0aa6308046b8f520b900f606a108940c120f6c6d60f3e⟩,
⟨3929,0xdd5ed43649b23d6384001c00d806483001620a8048821c0c004101f00a003e019,48,0x4ea3d6415c8f5a17162cb02308454112813482e4053c0c120f601ed830b05f0367c292848707083c501c4076019c20d3878e88461eaa20f024085a117fc12183d4834c15660cd0610084c1b5835ac79f0079003a1e443d30f35⟩,
⟨1244,0x2000ea070036010e06002080a0032010,65,0xf531d40137077a01a009a43d445ee0040007211502a7812007700ee87ac8f52108c3d5441e08d7090208a42d087601e2420845ff0ce11e283d4024384860f5201e479a8dac10981e443d301e40a4a01dc1a6034e15660cd03310f4b18400f3c7928f211ad63cf8690801d05f000b01858f260f563480042822a⟩,
⟨2159,0x2000ea070036010e0710300104052019,55,0x21bc49187390ec0338441786910a0020847ac07a9109819887a58f260f56024c0900119102804ec6c9009e0a4a01dc16a82ba05720b0008e8079108c181c099003e003a35ac79f0d2105f00c2c1a70ab3066830801e7802c0f221e987928f210454348079a8085⟩,
⟨3925,0x1b50d91e9b849610007c83c41d00d8064831816209104400e806c02c,9,0xef41ea22f7075004ba129c131450b0a12⟩,
⟨3929,0x6c8f2ee10007e83c81d40e006c027813609604381e00e406a03481980c005a02c815807402c014809c03801b,10,0x7a3043506b83c501c10f121e2a3c603d48451⟩,
⟨3925,0x36a1b2312584001fa0f207883a81c00d806482c413c09604381e00e406903301800b405902b00e806c02c014809c038010,14,0x7aa88d704523d6449307e30fe61f503d48334156620504230f35⟩,
⟨1244,0x10007503801b00870300104032010,60,0x1be4361833000ca0fc614004108f55107821bc44a05c109a40f6030382b905740b540900132023a024c09d808c013c00f826e03cc003e01e46c90dac10981e443d3052500ee0e201a6034e15660cd03310f4b18400f3c7928f211ad63cf8690801d05f000b01858f260f563480042822a⟩,
⟨2159,0x36a1b23d37092c2000fd07c83b01d00d806682f015003a01b00b005001c,12,0x1dfc30007790ada1ea22f701c204ba1e28121c2430d42⟩,
⟨3925,0x4001e20ec074039c1b00d006482b814c09e04b0240110087,12,0x193e32884e88ee701a8390c74f8ea2129c007c00e8926⟩,
⟨3929,0x3649ac7ce8092c2000fd07c83c41d00e7070036019a0c605e029813c09603001680ac01c,12,0x126a3bf46650c000e722b683b0038419c23c506a10c91⟩,
⟨975,0x8003a81c00d80438180082019,81,0xefe1de42b245f58f4617b810d47ac89260fe61144049813b00d621bc648883c0c0c35087a906a1112820840db05c109a417202118f56108c154c085011707b00f6c30382b905740b5408c812000c6016001d04dc0cc40d381a60f4b07102acc19a0c20079e1ea418583cc05f000b003c801d1e6a3c983d58d5e1ad636486d60f3e1a4221303c887a61e4a3c841150d20010a07902928077⟩,
⟨119,0x3a81c00d80438180082019,28,0x8a813481dc03bc007c0f641ed87ce0c3022681e7852500ee07907928f21045436b079f0d211a40021403c801d0f520c2c17c002c⟩,
⟨133,0x34d810007903a81d00c905b826813009404400f807603801b80a004001f00b0050020005,20,0x1e822c085a08ba50b6624d856a83dc0708020878f8bdb18402acc244012e04523c4878a0f1a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 6 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 6 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨166,0x1babda86c934d810007002180f2071030012008203e01d00e00500240100050020005,28,0x1606225c053056a07b80e10144038d0b90171429e02f50f2c36b079f055317b62f683d78c20156628c4457012e04523c4878a0f1a⟩,
⟨484,0xda86c8f4d81c107903a81920b805b82c0110028,9,0xb291a0625085a28e751e823a345b88488⟩,
⟨166,0x1babdbf6d43649a6c0e004001d00e004301e40c004101d007c032005,57,0x5a017ba2dfc50289360a040f701c205ff0b8413941c685c80b8a3cfc41e00a60c1c3d1c384031804ee1e586bc0d7f1b5828b01dd0bdb17b4308013a82b902ec00e4020003f091004b811480671e2400f809585530f5e2acc51888ae064201e417c0f141e3435ac79f030b⟩,
⟨133,0x1a9a08003a81c00d80300104032005,53,0x945168a39e06818ef6128e3d4442300a603c802145b8812e0cc81220114803f007c05d85ed806702560ee815c8bda0aa61ebc6100ab31e2428b05188f14115c3c68790832106160be00160f351ad63cf8690882110981e403ca878e1a401e5803b8079⟩,
⟨149,0xdebed43649ac708003c81c00d806082180c004101d807c032005,53,0x46109dc26284c58945114839e02288ef6054e3d447a90741108c1c2404a872705120a1828685a30a7613d82688f200f523cd43cb07901b3e0ee85ed8bda00b009d40bb003e0080198801f811d0572154c3d7861e061601e46b582f81e4c1eac457079b⟩,
⟨166,0x6d436460c905c02dc1600a90500248122086,4,0x11562d1468188ac⟩,
⟨554,0x1a6e060828413809204300e8038010,8,0x114a167c5158f1407040f7078a8f18⟩,
⟨149,0x6f5f6a1b24d6384001e40e006c030410c060020807c032005,45,0x945168a39e06818ef6128e3d4442303dd03280e341150a01014c28345b8846c043e0254331003f007200f80bb011d00b02f6c15c8bda0aa61ebc30f07a906160be079a87960f203c983d58d6b1af001e4457079b⟩,
⟨554,0x1ac707c03a81c00c0043018003e019,25,0x2fc05f61e4c410884c0f201e543c7076006b80e0851588a5130e1e6c1c40f151e301ea41a70ab3066830806900796⟩,
⟨133,0x8003a81c00d80300104032005,55,0xae408e854f007c2f702360f4e16e63d4811507601e320d7078a0382067a3c485158ef1114a19881a7034c1166261c7a5838815660cd06100095115c1e6c792808500f23c5478c07a906160be00160f260f5635ac79f0d21104221303c807950f1c34803cb0077⟩,
⟨149,0x47823003e01d80e004001f00e806402c007,5,0xdb023a074014a833f⟩,
⟨554,0xd926b1c2300e00300168092038010006402c007,6,0x384830f052e04c408e80e1⟩,
⟨763,0x19a209404601820a102080dc05202000c802800e004,5,0x29507b803c0007830b⟩,
⟨764,0xc803401920b0054824411c08c,2,0x4ae092e⟩,
⟨975,0x6eac49410107c81e80e805c,5,0x5ff185222682fc0c20⟩,
⟨989,0x87412400b,4,0x113e00740c48046⟩,
⟨1244,0x9283f81fa08003f81fa0f907603041780ba,6,0x43c0cdc110630006128d42⟩,
⟨1998,0x5f010007d03601940b8041,3,0x16f03f485c1⟩,
⟨2159,0x7e81fc0fc07d82e80fe07d,2,0x43e8879⟩,
⟨2565,0x8743e010007883a01ce0d006682e816008a,6,0x4bd0bb017242ee85dc8d13⟩,
⟨3109,0xa0030010007d02080e0060020,2,0x1ec85c1⟩,
⟨3903,0x19ba125836c130018,9,0x38807600b6c1778f1506bc0d705598334⟩,
⟨3910,0x3645ac707c83841b40d9,6,0x3b30771196032e86628f31⟩,
⟨3915,0x1b22d6383681ac0d4,4,0xecc1dc46580f31⟩,
⟨3926,0x337424b070828412203b,5,0x365068a0d3019a0ab3⟩,
⟨1212,0xd376744180040,3,0x132427304bc⟩,
⟨1254,0x87438010007783a81820b80580280114040,4,0x13002eb02f705f1⟩,
⟨3929,0x3591a9b0e603c41b80d006502b412204c,4,0xd3e26a85c906a1⟩,
⟨3930,0x6401a00b00500244118087,3,0x23504c8092f⟩,
⟨1355,0x6d81ec0be05b829812c036,3,0x2f402a5854c⟩,
⟨1356,0xdbe6c841e0070,8,0x1032344c3f187f20fa6200841e8f33⟩,
⟨2031,0xdd56c841f0078,2,0x3f78805⟩,
⟨2050,0x66016e0a004c8250110087,3,0x24e44840a9a⟩,
⟨2053,0x1c407203741980c5,2,0x6210c3c⟩,
⟨3931,0x3f01ec0b404101e80e805c00a,6,0x70e817d0b3613482e08828⟩,
⟨3932,0x1b4ed9084a009203801b80a404c005,6,0x24f07d302720294020809e⟩,
⟨3933,0x6683200da06802c015a0a004d8244110087,6,0x55a09a711ce3d684998b8c⟩,
⟨3934,0x36fa1fc08003e81e40ec04e81f00f0072,6,0x6010ad61a842250423084b⟩,
⟨3935,0x37520fe07e02040c2041,3,0x221c3010603⟩,
⟨3936,0x3c010007883841b00d70678274136060,3,0x1e7464c8c97⟩,
⟨3937,0x33a00f107403841b00c9063026412c088,6,0x72a0ea2127c253854c0c65⟩,
⟨3938,0x19907403901b00d4066032418c088,6,0x4a58c3c1d403a487290e50⟩,
⟨3939,0x10e83fc1b60be05e02ec16409a,2,0x5fd8aa6⟩,
⟨3940,0x6d3b6420f3,3,0x340868b0d0c⟩,
⟨3941,0x1b21cd104a41f00610148080032005,10,0x18e80330fde35a479f0d901b240c8401f0306⟩,
⟨3942,0x99c04e017,3,0xb1c5ed0553⟩,
⟨3943,0x3c01c80e006a03481980c8048,3,0x37c833007c7⟩,
⟨3944,0x8c01980ac03f01c009c03601900b8050010006,7,0x36246b100ca018811001628120⟩,
⟨3945,0x49620508c01c80c203800f8064028008,9,0x31704c604941a7012105f22acc1358334⟩,
⟨3946,0x34dd9d101d00c4052011,3,0x12c01218242⟩,
⟨3947,0x43204c02200b004801c00a0040010005,3,0x6bc0130d51⟩,
⟨2704,0x89033410007503681820ba058026c132040,3,0x17b05480a9b⟩,
⟨3948,0x69bb3a39a3125827805c02c,6,0x1a603b009603c6019a0ab3⟩,
⟨3949,0xfc03e41d00e506b83241700b7,4,0x17d42f886350d0d⟩,
⟨3950,0x8741e20ea05d02c415208a,3,0x25e85af0b59⟩,
⟨3951,0x34859bb10e82a00f206c032813405c024,21,0xb0082e0074252089f0908262c78d84ee1e3c3c5c79f0f2414723c9c7928f221e4c3c8c78c07e8⟩,
⟨3951,0xcdd8874150079036019409a02d,26,0x20b84a40160121000e8f1b113e13bc4c60ba70b443dbc79f0f241e5a28e47938f251e443c987918f1809a213243f4041f⟩,
⟨3952,0x33760fd07883b81a20bb05402040f206c032813405c024,41,0xc0f17f02ff443608970b0a17dc3da07550c023c203d488a418ca007433180b00c58105c252049d09083c6c27704ef13182e9c78b8e171e7c3c907968a391e4e3c947910f261e463c6044d07e8⟩,
⟨3953,0x66ec1e20ed07203441600a804081e40ca02d,63,0x21e85ed088217b6303c2fa8ba810d8301044b85850b2c17e03da07550c023c2064a07a911483188632801d0cc602c0316041709481274242098b1e3613b878f05a21ee02e0476c8e8b1ede1a886440cad106e3c7478b8e171e7c3c907968a391e4e3c947910f261e463c6044d04d10992137c3f4041f⟩,
⟨3954,0x19bb07883bc1ce0d105402040f202d,37,0x41709ae18b03510663190e319425207ab09081ed078d889709de34505d80f3e1e4813243f4041f0fa820184108d13105c3cb44260d3f1e4e215c7928f221e563c987918f18⟩,
⟨3952,0x66ec1e20d106482ec15008103c819409a02d,24,0xf6622503d48f7018ca3dc879204c9083e135c3f80bfc0fb83cac4260d3f1e4e215c7928f221e4c3c8c78c07ea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 6 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 6 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3952,0x66ec1e20ec05702a0102079034019409a02d,49,0x176129404ec62c852519442edc7b80a0f1b243a747728f6f0c7e198c31604171e7c3c903f4041f09ae12742420f1b09de208441707f017f816882770f1709923cb426887dc1e56213069f8f2710ae3c947910f261e463c603f5089a⟩,
⟨3952,0x33760ec05702a0102079034019409a02d,34,0x71000b081617e02450608028420f07b80f2b1b24213069f88570fb802c020b8f3e1e481fa020f84d7093a121078d84ef09923cb47938f251e443c987918f18⟩,
⟨3954,0x1a6f07802000f206502a00b4052004,28,0x409bc071070d081616082450142093a364870b8f3e1e4806103ee07e8083e1f7c41e0f2b109834fc79388571e4a3c887930f23⟩,
⟨3955,0x6b2b40202d,6,0x5d385a209de3c7826884c9⟩,
⟨3956,0xd3787201e20e807383601920c402d8134012007,22,0xee86dd0d101ea43690c650e0e31284a6094b01c8036c0bb0dd31e7c3c907968f271e4a3c887930f23⟩,
⟨3957,0x19bb0e4033015e08003c819405a029,62,0x43d0c9406b2312819a0b3e0bf011402288489027205107ba0bb0141e228c3f8082113162ec87958d92147220b84260d3f10ae1fa83ee063f0cc618b000e886c0b121d747b9000204de1c342c106390b0c127470b80b0082e129079f0f240fd0107c26b86a21e5a3c9c7928f221e4c3c8c78c0184⟩,
⟨3957,0xcdd872019808003c819405a029,69,0x54e17b62f382720ab309c417dc2fc00fe08a2122409c81441ee83a0050788a00fe020844c60bfc0b4413b87ba80021ee409bc38686390eba21b02c105860b123c5c7958d921c2e28e4417084c1a7e215c26884c9030812743f507dc0c7e198c316001d0160105c2520f3e1e481fa020f84d70d443cb47938f251e443c987918f18⟩,
⟨3958,0xf804001e20e7068033c1920b0,3,0x2ee864f8c70⟩,
⟨3959,0xcdd83ac102079032813405a029,5,0xf701a462ec825604a4⟩,
⟨3960,0x33762240e004001d40b0057010006c02d,21,0x5f517b62b0c56105f709c425f02770f171e5a3c9c7928f221e4c3c8c78c04c909be261c55985f8⟩,
⟨3961,0x19bb0f807001e20ea07402040f206501680a4010004,38,0x7b88bba177c2ec07bc08a101fc261c0058ab30bf0122429281390288364879f0f241472107c44d04ac093a129000e87f00fb83cac4260d3f1e4e215c7928f221e4c3c8c78c07ea⟩,
⟨3962,0xda866ec3e00e706482bc10207903280c405a029,21,0xf7117742ef85d80a0f107812282928f2b109834fc79388571e4a3c887930f231e301fa844d04ac⟩,
⟨3963,0x6f5c0e8038016809000c004,8,0x50c134813602690bf000080058184⟩,
⟨3964,0xcdd87c03800ea06482040f206501680a4010004,21,0xa0f1ef205087958d921e7c3c903ee049d104220b8796884c1a7e3c9c42b8f251e443c987918f18⟩,
⟨3952,0x66ec102079032813405a029,51,0x31644a50bba1ee2283c7b8083c1ef41228292840b01c405d87be0f7b0cc602c0316063f1dca3a7474587f01042105c7b78f77094812742560f2b1b243cf8792082e1e5a213069f8f2710ae3c947910f261e463c603f507dc0fd0107c26b889a⟩,
⟨1377,0x66ec3900f1074039c1920c405702a414e08803c81d00d0054026811805c00e,28,0x3ba1a2036e870d0da41ea42b0875d18c4319438384e2129625285a28b4e1e2e374c70b8f3e1e483cb47938f251e443c987918f18⟩,
⟨1377,0x19bb10e03c41d40ae05481e40ca04d02280b4012007,60,0x70608300de81b403400d6c2690ab3066817dc6100a0e16c814944a28561003c26302d104ee1e2e3cf87920a3909a2132478d8f730fd0107c26b801f01de05d806d80e40c7e18d431e07f00fb81fa85b88821105c213069f88571e56198c3160f2d1e4e3c947910f261e463c607398e9d⟩,
⟨1377,0xcdd88701e20ea05481e40ca04d02280b4012007,25,0x94516bc2d082b081760fe01f703f50b71104220b84260d3f10ae3cac331862c1e5a3c9c7928f221e4c3c8c78c0e73⟩,
⟨3953,0x19bb0d403a81d00e705782a411008603c81c40d8068026811405a024,27,0x71028401a00c1013482cb09780a4a25144508b4213162e9c78e8f171c143cf87920f2d14723c9c7928f221e4c3c8c78c04d1⟩,
⟨452,0x6f5c0f207103601a009a04502080c005a024,6,0xe20508034018202690e0a⟩,
⟨3959,0x19eaca4827012409002680b402400d,4,0x70608300de81b4⟩,
⟨3962,0xd37e90f2921c005882a40f207103601a009a045016809002400e,35,0x2c1044d040a0a10062c12c820c07060e280d00f7706b628345b48ab3066817dc2fc01c40a4a35787050f3e1e4828e478d8f730b443cb47938f251e443c9879184d1⟩,
⟨1377,0x66ec4380ea05481e40ca04d02280b4012007,58,0x3d807a90b0c1558631875d09c4252c4a50b45169c25147bd001e131816882770f711078158474e8e8b1ce63c5c70b8f3e1e48134426487e8083e135c077801d003e05d806d863f0c781fc03ee07ea16e22084417084c1a7e215c79586630c583cb47938f251e443c987918f18⟩,
⟨3953,0x66ec11602d,14,0x2d104ee1318262c78b8f2d1e4e3c947910f261e463c6026884c9⟩,
⟨3964,0x66ec1d602d,14,0x2d104ee17f82ec878b8f2d1e4e3c947910f261e463c6026884c9⟩,
⟨3965,0x11608903500f107503a01ce0ba05602a4114088,4,0x128a2d084bc897c⟩,
⟨3966,0x26607883441920bb,8,0x158832085598c9419ea31806310c65⟩,
⟨3967,0x7c03d81c80d403c41d00e707203241760b005602a411004d,12,0x17021af86968bb812942ee87bf0bda16a02d145a70945⟩,
⟨1377,0xcdd82a40f206502680b4012007,62,0x7bb81a006b6134855983340bee30805070b640a4a3dfc2770ba71efa198c41e067c0fbe205020b856102ec3c5c79f0f240992137c78d8f731e5a1fa020f87f01ef81f70795884c1a7e215c3f504d701de2284451801e1d443b7877508a41ce6227c7b88a391e4e3c947910f261e463c6000e801f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 6 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 6 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3968,0xd37e90f2920f105d82c415206c02680b4048012,22,0x7bb81a006b6134855983340bee30805070b641e7c3c9051c8f1b1ee63cb47938f251e443c987918525⟩,
⟨3962,0xd37e90f2921c005d82c4152079032813405a007,42,0x7303b104180e081c1838a03403ddc1ad8a0d15e42acc19a05f70bf007107bd04170fbe20f07c005251e7c3c90795884c1a7e215c78d8f731e5a1fa020f84d701de28ac51c8f271e4a3c887930f23⟩,
⟨3969,0xd37e90c3800be05e02c015207903881b00d004d02280c005a024,19,0x1aa83d48508161c22682f685f516d217dc0e20e0a1e7c3c907968f271e4a3c887930f23⟩,
⟨3970,0x19eacbc892c13c09c,4,0x7100ec41c18f13⟩,
⟨3971,0xcf565244961c80d403a01ce0c906202ec1600a904d8248024010,16,0x1928320850c0a1917b425285a28b4e128a25701060f8206b62bc819a0ac4⟩,
⟨3969,0x34dfa43ca487203801a8074039c1920bb05802a413607903881b00d004d02280b4048012,17,0x5f81f0609242668f8115862b0851c8f1b1ee63cb47938f251e443c98791863f⟩,
⟨3969,0x1b50d37e90f2921c80e006a01ce0bb05802a40f2071032813405a012,22,0xe204cd0bf02acc7c08b710cc618b020b87df1e7c3c907958f2d1e4e3c947910f261e461fa020f84d7⟩,
⟨3971,0x69bc3380bc04e826811807900f8064010007,21,0xad313221eac152831d023a04c417c00f31e4e3c947910f261e4635ac79f0f24184016302fc0ab3⟩,
⟨3972,0xdd584041e20c103a01b00b803c,6,0x44a05bc184e22687120f3e⟩,
⟨453,0x34df9490f807b03901c00d406701e20e705d82c015209a03c819409a0450168034010007,40,0x16042bc47c20ad207623e0c1770f1304183ddc4ae09631efe198c0e2862c1e4828e426f8f1b1ee63cb47938f251e443c9879187ea0fd0135c0778b7809a417e05b48bf718402acc0e701b4⟩,
⟨453,0x1a6fca487c03d81c80e006a03380f107382ec1600a904d01e40ca04d0168034010007,45,0x7831f08265c5810af115a40ec47c182ee1e2608307bb895c12c63dfc331867c082e07140da01ce1e7c3c9051c84df1e363dcc7968f271e4a3c887930f230fd41fa020f84d701de2de026905f816d22fdc6100ab3⟩,
⟨3971,0xd3784041e20c103a01b009a03c,7,0x1ac444a07a91f08309c6108f24⟩,
⟨3972,0x66ec4940bf05d82000f206c032813405c00c,35,0x6a031e06f60d5e16242c3870d0af815a83a507af19ea225c2710bda17f02f7478b8dcc1c2e3cf87920f2d1e4e3c947910f261e463c603f40ba718401b0c2c605f8⟩,
⟨3973,0xd37e7ab2920e106082840b803c010004802000c,17,0x195052a0bb81c1820c15a62a585040d781e7c3c9051c8f271e4a3c887930f23⟩,
⟨3974,0x34df94911407c03d81c80d403c41ce0be05d82c01520a104d01e40ca05c02680b402400c,50,0x2c3831d0ad40bb844b820c17fa25704b18aa91efe2f383318bda0aa6160067a87a91f0a22502de0e171c4828e426f8f1b1ee63cb47938f251e443c9879187ea0fd02de02c60bf70a340fbc610024803403cf879204d7083e13482fc0ab3⟩,
⟨3975,0xd3789281c008003c81d00ba04d,19,0x161c2b2073f0e1a154c35686af19ea1ea47938f251e443c987918e171e7c3c902c605f8⟩,
⟨453,0x19bb05d82a4134079032813405a007,77,0x11d01e60a541d8838305dc3c4c1060aeb15a62a585040f871f0c2c087c20f8304900fbc28d01a0038a2fdc5b4858c09a430802fc0ab31ad63cf87920f1b1ee61fa020f84d711443b787750e5b0ac220f07c08f7a09dc2e9c78b84c91d1639cc44f8ea2114828e400e801e1ee2007c07787f00fb81fa84108f7c105c3cb4795884c1a7e3c9c42b8f251e443c987918f18⟩,
⟨294,0x1a6fca486681c20c1050826c0d805d026810407002d0120068024008,30,0x14a812607060bb81060248198e32f00d003311eee2bac5698a96141035ac79f0f241e6428e478d8f731e5a3c9c7928f221e4c3c8c20504d2⟩,
⟨294,0x34df94912506681820a104d81e40ca05d02680b4024008,10,0x3008f870f5204982c603600bf01fa020f84d7⟩,
⟨3971,0xd3784041e20c103a01b009a02d,5,0x4d411283e0c6138f24⟩,
⟨3974,0x5f00fa07903601940b8041,2,0x30587ce⟩,
⟨3976,0xd37e5241820a104081e40d804d02080b4048012,19,0x3ddc5698a0803401eac28d06011e7c3c9051c8f1b1ee63cb47938f251e443c9879184d2⟩,
⟨3973,0xd37e5241c20c105081b00b804d02080b4048012,19,0x9207c281a01eee2b4c5040f3e1e4828e478d8f731e5a3c9c7928f221e4c3c8c269040a⟩,
⟨294,0x69bf2921fc0f807b03901a80cd03c41ce0c105d82c01520a104d81e40ca04d02080b4024008,52,0x4180e0c124019703403ddc55c8c01166a257058c0f7f168a198c5ed058019ea1ea47c28f8811283e18093040a1af0385c7120f3e1e4828e426f8f1b1ee63cb47938f251e443c9879187ea083e2de05610ac416d23e0c26b87e809a416301b0061e⟩,
⟨294,0x34df9490fe07c03d81c80e006a03340f107383041760b0054826c0f206502680b4024008,9,0xb02024c17d47c18b690fd0135c5610ac3⟩,
⟨3973,0x69bf2f194904e02400d804d02080b4048012,16,0x49006801060f771e7c3c9051c8f1b1ee63cb47938f251e443c9879184d2⟩,
⟨3976,0x3e01ec0e406a01e20e707203241760b005602a412204d,3,0x25707bf8b78⟩,
⟨3977,0x6f5c0f206c0328134092024,4,0x82e18b033e07e8⟩,
⟨453,0x33760f105d82a40f2065026810405a007,55,0x3e147c1035b15e40cd061001261f103de827701c5174e3c5c26484df1e363dcc3f80f7c0fb83cac4260d3f10ae1fa83318f8909ae107c79f0f241e5a03bc00f0ea21dbc3ba878108a41ce63a2c44f8e5711423dc451c8f271e4a3c887930f231e30007400f8561⟩,
⟨3973,0x1a6fca4827013009003c81b009a0410168090024008,26,0x386831b0330065009282f2052a0e0c1770f851eee35ac6bc0f3e1e4828e478d8f731e5a3c9c7928f221e4c3c8c269058c⟩,
⟨3978,0xdd582fc15e09f03c8104078020,9,0x60c112e0f7c5770aed0bb836b079f058c⟩,
⟨3979,0x92c13e09d,3,0xd685598334⟩,
⟨3980,0x69bc3800f105802bc15209f04e81e40e806c026810405a020,10,0x5810ad215aa3e0c5b48c201f163e2879204d2⟩,
⟨3980,0x69bf34a1f00e003c41dc0e806482c015e0a904e81e40e806c034813408202d0100064010007,28,0x780225c1ef8cf818422ee863287ab063a1d6409880f307623e306b58dac1e7c3c9078d8f731e5a3c9c7928f221e4c3c8c269058c⟩,
⟨3980,0x34df9790f807001e20ee07403241600af054827413007903a01b00d204d02080b4010007,20,0x1f062ee86100c651f161eac1d8830005f03e301770f131e363dcc7968f271e4a3c887930f23⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 6 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 6 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3973,0x19bb05481e40d2065026810405a007,56,0x34006d0124020c1f183e144ae096317603df44bc897c038a134826f87e80fe01f703f50b710cc63e2426b841f1e7c3c904108f7c105c3cb407788a11146007877508a41ce63a2c44f8f711472007400f856110781f7c795884c1a7e3c9c42b8f251e443c987918f18⟩,
⟨3980,0x33760f1054827410c079032813408002d,92,0xe4a1c341f4058706b21d3036f856a0f68155843d0a280da4325044b855017b41ea4524096d12e23180631070717502e9455c8ac00814297059a8bba0bea17b058c0ad51f062da45d80b420b2c3df44bc897c0b440d701ad8f1d1e2e37c470b84d109be1fa03f807dc0fd42dc43318f8909ae107c79f0f241e5620847be082e1e5a213069f88571146228877508a41ce63a2c44f8e5711423dc451c8f271e4a3c887930f231e300cd055985f8⟩,
⟨3981,0x66ec1e20e706482e815209c04c024010c074036013408002d,44,0x15d427b82fa85ee18ca2cc45dd0b181f062da45d80b420b2c25e44be0f1d1e2e134426f8b711e5620847be082e1e5a213069f88571142228c77508a41cce39cc745889f1ee228e47938f251e443c987918f18⟩,
⟨3982,0x19bb05d82a40f2069032813405a007,44,0x24c17dc7bd04ee174e3c5c79684c90fe03df03ee07ea01de00787510ede1dd43c084520e731d16227c72b88a11ee228e400e801f0ac220f03ef8f2b109834fc79388571e4a3c887930f231e302acc2fc0f85⟩,
⟨3973,0xcdd82a40f2069032813405a007,43,0x3e344b1895c1efa3e387c60f8510781f7c26f87e80fe01f703f50b710cc63e2426b841f1e7c3c9079588211ef820b8796884c1a7e215c45088a31ce6227c7b88a391e4e3c947910f261e463c6000e801f⟩,
⟨3959,0x1a6fca487002000c105e02e01600af04e02400e204d02000b4024008,23,0x43c12c824904183e08576840a0bea17b86af0f3e1e4817e07bb8f1b1ee63cb451c8f271e4a3c887930f23⟩,
⟨3982,0x1a42cdd830417e0af04001e40e8068,12,0xb1215a82ab08970aa02ea05d28f171c2e3cf87920f18⟩,
⟨3959,0x33760ba05482700f2065026810005a007,71,0x20ec37909cb0d54276c3d489ee161c17b47c7089a1eee20f07c68b3112b8258c58c094512f02da45a1059612f8168878e8f171c14134426f87e80fe01f703f50b710cc63e2426b841f1e7c3c9079588211ef820b8796884c1a7e215c07788a1114000787338e731d16227c7b88a391e4e3c947910f261e463c6000e801f0ac23e1455985f8⟩,
⟨294,0x19bb05d82a40f2065026810005a007,45,0x83c024c3e042fb8f7a09dc2e9c78b84c9104220b879687f01ef81f70795884c1a7e215c3f500ef003c3a8876f0eea1e0422907398e8b113e395c4508f7114723c9c7928f221e4c3c8c78c001d003e158455985f8⟩,
⟨3962,0x34859bbca487001820b805802bc13a09804802000f207403881b00d004d02000b4024008,32,0x2640c7418603b105dc3c4c10602490a101aa83d48ad3081417b47c70d6b1c143cf87920a391e363dcc7968f271e4a3c887930f231e302b547c585f8⟩,
⟨294,0xcdd82a40f2065026810005a007,61,0xad30f5617b83d8089a1ef425704b1883c128a3e3056a897816d22d087bb859612f816880930f1d1e2e134426f87e80fe01f703f50b710cc63e2426b841f1e7c3c9079588211ef820b8796884c1a7e215c07788a1003c39cc745889f1ee228e47938f251e443c987918f18003a007c2b08f85⟩,
⟨452,0x37ae07903881b00d004d022810405a024,2,0x26681c4⟩,
⟨1377,0x34de23007883b81d00e7068832414c08903c81d00d0041,11,0x16244360601167e1ea44b80c651c2e3cf8792058c⟩,
⟨1377,0xd3788c04582240d403c41d40e806482e81580a904501e40d8068032815009a041,34,0x35807ce0e1a22502c10d2d11342ee05dd05611efa25e45d80b4212f8385c7120f3e1e481fa03f807dc1e56213069f8f2710ae3c947910f261e461fa8775058c⟩,
⟨294,0x66ec152079032813405a007,40,0x38a158441e01c4024c18d420b8f851ce6228c450889f1148007400f8a3909be3dc43f40b710cc63e2426b841f1e7c3c9079588211ef820b8796884c1a7e3c9c42b8f251e443c987918f18⟩,
⟨452,0x1a6fcf508903500f1074039c1c80c905d82c01580a9045021809a0440120040018005,22,0x3c802705dc258c0bb020c1efe3e2075108a511483cf87920a391e4e3c947910f261e4601c876d8ee7⟩,
⟨452,0xd37e7a84481a807883a01ce0e406482ec1600ac054822809a0440120040018005,4,0x128a237848c81c4⟩,
⟨453,0x92c17609d,3,0xd6c5598334⟩,
⟨685,0x1a6f116871034019007883a81d00e406d032418c0c005802a414c09e04e024410e04d,20,0x15123d6854f0c690d7028a461e0c4112940ab450d8d3f14723c9c7928f221e4c3c8c75088de⟩,
⟨1377,0xd37e7a849622d0e206803200f107503a01920bb05802a413809404381940a804d0208070030010,36,0x13e0319447f88d2153a1c843b3834e07622a641c102da04520ab41af8af20c3c2acc19a0e531d42246449307f00fb83cac4260d3f1e4e215c7928f221e4c3c8c3f508de⟩,
⟨3959,0xd3789283e0100078839c1c00c905802000f2074036013408800c,17,0x6d21eec1a9438381a81f0e1ea46e60f3e1e483cb47938f251e443c9879186c3⟩,
⟨1377,0x66ec4480bb05482700f2065026810405a015,70,0x16d0229152c28207bb8b021f0814687c1898016d230802b084c9174e39187348e8d1dce39dc44f8e7314723a4873a01c4049014940d004d2107802d802a80b016e2208441706631f12135c3f80f7c0fb83cac4260d3f10ae1fa87b88f1b1ee63cb47938f251e443c9879184df054a01e403d007c1ef61630093041f0fd03cf87920f18⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 6 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 6 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨3962,0x337622405d82a413a079032813408202d,56,0x15a62c087bb8f840a343e0c4c00b69184007142648ba71d1a3b9c73981c4049014940d004d2107802d802a80b01ef6163009307e816e2208441706631f12135c79f0f240fe03df03ee0f2b109834fc42b841f0fd43dc478d8f731e5a3c9c7928f221e4c3c8c78c04df⟩,
⟨3959,0x1a6f12507c03901c407883a01ce0e406482a410e07903a01b009a04402080c405a00c,13,0xc3c188225284690c651eee14687c186c31840149449308de⟩,
⟨3967,0x34de22d07883a01ce0e106d0324152087,16,0x145231a4620894a11a4319469f8a391e4e3c947910f261e463a8449308de⟩,
⟨3969,0xd3788b443a18e07883a01ce0da06803241600ae054827812008704001e40e8038,26,0x4e88c9f11802ce8543086c1452161c620875d1294234870b8f3e1e4834fc51c8f271e4a3c887930f231d42246449308de⟩,
⟨452,0x19bb11202ec152079032813408202d,83,0x1cfc2c3870d0a6e0d585ed055303503df863007071f0202d430087a91efe0ab41af8af20c3c2acc19a0f77050c15847bd092612323a84749089f1cee39d073981c41dce39a47200e461b98385c51c84df1e363dcc7b887f00fb81fa85b886631f1220847be082e1e5a02c041e00b61e56213069f8f2710ae3c947910f261e46149412401a000aa3dec2c601260fd03cf87920f1809ae107c2690ba7⟩,
⟨685,0x11283a01ce0c905802a412408a,5,0x94511bc24644508e75⟩,
⟨1377,0x1a6f078834419207903b01d00d804d022010403600c,21,0x73f0b0e1c3430086ad06ac1ea40d40c6018ca1c1c7938f251e443c987918dcc1c2e3cf8792058c⟩,
⟨1377,0xd3787c01e20ee074039c1c80c9054829810e07903a01b009a04402080c405a00c,23,0x161c44d075d177423482b083341eee21b07508e92167439dc73a0e73128a23784930e171e7c3c902c60525⟩,
⟨452,0x66ec152079032813408202d,61,0x2ee041801e44ae096300903df473988a51146227c2b08bb0168425f00e20ee7055a0920292883c0340105c05b0055016001c87bd858c09a428e426f8f1b1ee63dc43f407f00fb81fa85b886631f12135c20f8f3e1e483cac4108f7c105c3cb44260d3f1e4e215c7928f221e4c3c8c78c0126⟩,
⟨1377,0x37af9eacbb86a01d00c905802a414c09c0348194018005,6,0x16d096300f401e44a28048⟩,
⟨1377,0xcdde5dc4481f00d403c41920b005482700e8065026810005a005,42,0x7c18bba0bee3df84be04ee17b42d405a10b450ac23c5c26484df1e363dcc7b887f00fb81fa85b88f2b10423df04170f2d109834fc79388571e4a3c887930f2300aa105c0580f3e1e483c6020f84d7⟩,
⟨1377,0x66ec15208603c819409a02d,45,0x4ee1f002d784bc8561145639cc7750f8c114a228c450889f11483c5c51c84c91ee23df03f406631f12135c20f8f2d04d60cd041e00b6001617e00e201261e7c3c90795884c1a7e3c9c42b8f251e443c987918f18⟩,
⟨3959,0x33760f105882a408002e,12,0xbee13b85b20b5e1e2e3cb47938f251e443c987918f18⟩,
⟨3962,0x337622407882b8152074036013408002d,24,0xbea3e0c5b48ac3158417dc4be04ee1e2e3cb47938f251e443c987918f1809be3dc47be0ab30bf03ddc2648e8d⟩,
⟨294,0x33760a903c819409a02d,80,0x17b02ea05d2874c0bea1c3460206ad06ac2e043d481a818c031943838bbe17743e0c5b48b3f0b2c2ec05d38f7a1dd639e07398ee71db63a344a282ad1eee237849309190ac220f005b00550160002c19a05f8038804985b88f1d1e2e373051c887609a2132426f8f71104220b83f407f01ef81f70795884c1a7e215c3f506631f12135c20f8f3e1e483cb47938f251e443c987918f18⟩,
⟨294,0x19bb03c819409a02d,63,0x2ee02928c9118b2051044a0c2c1ee81ddc6300a0f06b20cd07b90f7b0e1a1d7431b86c30c6a02c031f85820b0c3dd420b8ee51d3a3dc0252049d1ede121009306631f12135c6c90e171c483cf87920f1b1ee620844170f2d0fd0107c3f80f7c0fb83cac4260d3f1e4e215c7928f221e4c3c8c78c07ea⟩,
⟨452,0x69bc3e00f107703a01a00b003c81d00d806802280e005a01b,21,0x5bc06ac13503868639112816082c30d2d11342ee05dd0f271e4a3c887930f231c2e389079f0f24⟩,
⟨1377,0x66ec1e20e8064831818807903280b4052004,31,0x16187bc875d02ec30b04a50e171e7c3c907be07e8093a129063006a2024c3cb47510eea11483a2c44f801d14723c9c7928f221e4c3c8c78c0f71⟩,
⟨1377,0x66ec1e20e806482c00f206c03280b4052004,51,0x1da82df0f8609a81c3431c85f8112816082c303341a5a22680e20bb8177431642b08eea1148007470b8e2414723dc43f80f7c0fb83cac4260d3f10ae1fa824e8c600d4404987968f271e4a3c887930f230c7e105c79f0f241e301fa020f84a4⟩,
⟨3951,0x99c066027,3,0x11185ed0553⟩,
⟨3952,0x19806c033016809c024006,5,0xd8904be032826884c9⟩,
⟨3956,0x1f1074039c1b00d0064831012408a,6,0x61609261d3e22907738eea⟩,
⟨1377,0x33760f10740324160079036019405a029,56,0x10ea225044b8c911a282edc0e20f740eba22682c28589088a3dc019a02860bf0132824481440068010c03d8072003e158431f84171b24385c79f0f2414723dc43f4041f0fe03df03ee0f2b109834fc42b87ea093a129063006a2024c3cb47938f251e443c987918f18⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 6 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 6 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1377,0x19bb07883a01920b003c819405a029,53,0x94e124c3a7c4520ee71dd42ee43ae889a0b0a16242228f70050c00f40390f7b01c405d8205813b09a6133841b856118c0364870b8f3e1e4828e47b887e8083e1fc07be07dc1e56213069f88570fd41a880930f2d1e4e3c947910f261e463c6024e84a4⟩,
⟨3956,0x6f5c0f206502480b4052005,9,0x4ce0288105c02080ae1b241fa020f84a4⟩,
⟨452,0xcdd83c41d00b003c819405a029,59,0x325064f869903880d6464383340e1a18e43d585530bf0105c2c1057f0b0003f824484ce1ef204e40a20e8b1dd4038c44f88a41ef600747ba06630ac2364870b8f3e1e4828e47b887e8083e1fc07be07dc1e56213069f88570fd41a880930f2d1e4e3c947910f261e463c6024e84a4⟩,
⟨1377,0xd3787c01e20e7068033416008003c81b00ca05402480f005201b,22,0x5db8cf7192222502de03560e1a1eac2c105801e4e3c947910f261e46385c7120f3e1e481fa024e84a4⟩,
⟨3957,0x66ec4481c00db04001ec0b0053010006c02d,24,0x17a615382fa84e417b615402cb05a2174e3de078e8f171e5a3c9c7928f221e4c3c8c78c04d109923df055985f8⟩,
⟨452,0x66ec1e20b003c819405a029,58,0x2b08cac11343dd419a062f0bf0105c07f04ca0912133809c81441d003a2c77500e31140228444f88a41ef600747ba0663169e344850781c41b243cf87920a391ee2208441707e8083e1fc07be07dc1e56213069f88570fd41a880930f2d1e4e3c947910f261e463c6024e84a4⟩,
⟨1377,0x46010007883b01d00e706c0340192088,5,0xc59194425387750ea2⟩,
⟨452,0x33760f103c819405a029,75,0x25f05d20ac4194433907738efe1d3e3a784a70926114815845598c8d0f5e1eac3aa875d113416142c484451ee03dbc143089409a6136c41b8c60141e105c3318043007a01040390f7b01c405d8205813b0a4a0710252049d1b24385c79f0f241472137c7b88821105c1fa020f87f01ef81f70795884c1a7e215c3f506a2024c3cb47938f251e443c987918f18⟩,
⟨3956,0x33761f007883b01ce0d005482040f202e,10,0x44b860c1a283ddc6510bb71e483c605bc089a⟩,
⟨3961,0x33761f1078839c1920a904382040f202d,25,0xf7f06be1eac55983340c0230807b70f7716c80ab47748ee71dca28e47938f251e443c987918f1809923dc47be0b78⟩,
⟨3961,0xcdd83c419208704081e40ca02d,36,0x1a282ee844b8f7710ea182c44a0c911ee83de46300f2409921a880930b780908071078d8f731e5a1fc07be07dc1e56213069f8f2710ae3c947910f261e463c603f5089a⟩,
⟨3956,0x33761f007883b01ce0cd05482040f202e,13,0xd14177c225c7bb87b40c021ea46438f741e483c605bc089a⟩,
⟨3962,0x375621d07883a01ce0c605302040f20740340184092038,9,0xb3a1a2821b044b85850f6819dc70b8f3e⟩,
⟨3967,0x19bb0fe070033410007e83ec1d80e105802a408003a,18,0x2f70ac018082da42cb0ac415922acc2fc0f1d1e2e3cb47938f251e443c987918f18⟩,
⟨3962,0xcdd83c416008704081e40ca02d,69,0x9ca183025e859d0bfd1a28225c3060f7f19c832343d58f7a053e009c47088d402ec251426884df1ee22de044d09190386225026d8ee51cb439e07480eea1dfc3b987ba0837082e02b800e8f3e1e481fa020f867c0cc63de424201c41e363dcc35101261e5a1fc07be07dc1e56213069f8f2710ae3c947910f261e463c603f504c9⟩,
⟨3961,0x66ec1e208704081e40ca02d,52,0x19c8323456207ab156618046100f6e1eee2d907bd0efe1dcc3b947ba089409b620dc20b80ae0cf8198c7bc801d1e7c3c902648f710fd0107c3f80f7c0fb83cac4260d3f10ae1fa835101260908071078d8f731e5a3c9c7928f221e4c3c8c78c089a⟩,
⟨3956,0x33760f104081e40ca02d,40,0x1a282ee844b8f7710ea182c44a0c8819223dd077508a41ef222687920a3909923dc4351012616f012100e20f1b1ee63cb43f80f7c0fb83cac4260d3f1e4e215c7928f221e4c3c8c78c07ea⟩,
⟨3961,0x3376100078839c1a00b0054821808002d,30,0x2fa8b6915862fdc2fb897c09dc2ec05dd0e8b1dd4228444f88a41e2e3cb451c8f271e4a3c887930f231e30132426f8f711ef82de055985f8⟩,
⟨3962,0x337610007883bc1da0b003c819408002d,62,0x331867c055a1624746856a0aac17d42a98b6915862fdc352087d0bee168864a089709dc327c68a0bb01e2e385c51c84d109923dc45bc048403883c6c7b987f01ef81f70795884c1a7e215c3f50ab30bf016f83f40e241e7c135044a0c910d4404987968f271e4a3c887930f231e483c607ba0837⟩,
⟨3961,0x19bb08003c41da0b003c819408002d,40,0x82e02b833e0663055a3b9c5dd0f7a003a3de464408371e7c3c9051c8f710fd0107c351012616f012100e20f1b1ee63cb43f80f7c0fb83cac4260d3f1e4e215c7928f221e4c3c8c78c07ea⟩,
⟨3962,0x19bb0f884001e20b003c819408002d,59,0x33907bf8c8d0f56160014f80271128070c26d841702ec02b833e09450cc6246400e8efe055a22907480e781cb43b987738eea1c2e3cf87920a3909a23dc43f4041f0d4404985bc048403883c6c7b98f2d0fe03df03ee0f2b109834fc79388571e4a3c887930f231e301fa87ba0f79⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 6 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 6 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3961,0xcdd84001e20b003c819408002d,49,0x6a40aa62b102ab05a20b0013b864a07a90cc62ec06420c8718c02ef85dc8f7a1ef23c5c70b8f3e1e48134426486a2024c2de024201c41e363dcc79687f01ef81f70795884c1a7e3c9c42b8f251e443c987918f180fd43dd055985f8⟩,
⟨3962,0xf803c41d80e8073833c19a0b0,3,0x2ee06420c9f⟩,
⟨3967,0xd3784041e208003c8194092037,17,0x89719f015a83d585890b0015587938f251e443c987918e171e7c3c903f4067c⟩,
⟨3968,0xcdd89f84cc101078813008003a,21,0x87d1128225c6138c280b2c2b1034c86a41e3a3c5c7920f2d1e4e3c947910f261e463c6055985f8⟩,
⟨3967,0x19bb0f803c41d80b003c819408002d,64,0xe1a1cfc39585bc09a81f783d4889406b0161c2c48c21184e15a82fb889709dc34505d8083b177031803318f7f0aac154c7c00c941ef43c5c70b8e241c563cf879204d109921fa0351012616f012100e20f1b1ee63cb43f80f7c0fb83cac4260d3f1e4e215c7928f221e4c3c8c78c07ea1ee80cd02fc0f79⟩,
⟨3969,0xd3787c42020f107382c015208a04001e40ca02d,34,0x2c007a9053e33dc01388940386136c0bb04170cf8251405706631232007415688a41cf03b9c7750e171e7c3c907968a391e4e3c947910f261e461fa020f8b78⟩,
⟨3971,0xcdd830008002d,15,0x13b85d385f70b2c3c7478b8f2d1e4e3c947910f261e463c6026884c9⟩,
⟨3972,0x6f5c19e08003f81d80bc05a02c015c0a204f02000d805a01c,14,0x6d08d6d073a0cd415f82b70b98193436d0e2b09a2132419a05f8⟩,
⟨3973,0x16808003f01b00b404201c,9,0xda11ada0e7419a834909a2132419a05f8⟩,
⟨3961,0x66ec1e20b003c819408002d,91,0x297049c894212c60b587398e4f1456227c00f001d003e03046b08d6e066a0af816a82b70ca217307c2840a07ce3e1064a06d41f00154c3318556061819f02c3874e0e861d2c39f870d07301cac3d48897184230a05b48f8306ac16f026a08941a5a20dc7bf8f811ef22acc19a05f81be2385c7120e2b1e7c3c9051c84d11ee21fa00930b780908071078d8f731e5a1fc07be07dc1e56213069f8f2710ae3c947910f261e463c603f50f74⟩,
⟨3967,0x337616f08083d81dc0e807383801b80d006002c015208003f01ec0e006603081780b405802a013009004101c00d805a01c,75,0x39e059f8921124c229c4d4069b0d081bc061a0b6704421c843f60b420aa009203b38ab412f816881f383d9183422145650ac4076c0f302ce817e066a38646ec0dc41ae237fc7010e031e2e3cac6d60df11e7c13440c204df10423df0417084c1a7e215c35104d21c80395c7528eab055a198c7968f7114723c9c7928f221e4c3c8c44b8f241e300cd05598c20⟩,
⟨3968,0xda86c8c1ec0ee074039c1920b805802a414c087,4,0x1cf02cfc4908926⟩,
⟨3965,0x19bb07f83d81e20c905f02e81600a904f019406c02d,43,0x229c4ae0c4a1efa39cc59f88a3113e22907c00b670fd82d082a8097c0b443c5c26884df104220b879688441c800ab45bc0f71147234503f80f7c0fb83cac4260d3f1e4e215c7928f221e4c3c8c78c07ea⟩,
⟨3969,0x66ec4960ff07b03b81d00e706482f81760b0054813006c02d,35,0x229059f8f800dd2325036a0b4516ce302835204e215882e9c78b8f2b099220847be082e1e5a213069f88571e0a0ab47b88a391e4e3c947910f261e463c602a98ab3⟩,
⟨3972,0x33760f607883241600a903f01940b404c01f80d805a01c,39,0x36846b6839e066a0f307be8f810bb813442648334184030a05dd0d141dce0ab45bc07f01ef81f70795884c1a7e215c3f50f71147231803510f2d1e4e3c947910f261e46225c7920f18⟩,
⟨19,0xcdd83c416007d03c81940c202d,100,0xda427780ee07ec017a3df44be001f18342b10009859d050c05f870e05331b8635546b80d6e1ade0cd41fd823d06000ed81ef8f8409d43dfc5598334184033e06140bba1a28225c32a07440ac81d2c4360ee70b0e0ab4630073f0cc61c342c003980e5636b06e98e17147220b826884c90308137c7b8841f0d4404984220b780908071078d8f731e5a1fc07be07dc1e56213069f8f2710ae3c947910f261e461fa82c607830ed416f82de04db1c483cf87920f1809a43de43f40f74⟩,
⟨2013,0x19bb07f83d81e20b003e81e40ca02d,46,0x20b87dd015c198c48c801d055a22907738eea177433e068a0f3e1e4828e44170f710fd0107c5bc048403883c6c7b987f01ef81f70795884c1a7e215c3f504db190e1eac00986a2024c3cb47938f251e443c987918f18⟩,
⟨546,0xcdd83c416007d03c81dc0ca02d,93,0x4e216842d1459f88a4003a007c06681dc03e20cd4111017e049035b86ec8dc51b70327c625050407be198c29985320a7e325036a061e066815fc14306a40f5e1c941ca02a30aa61c3441c878b0bb415a83a5887d112e1f744360f171b58374c70b8a3909a213240c20f71083e04984220b780908071078d8f731e5a1fc07be07dc1e56213069f8f2710ae3c947910f261e461fa82c6076a0b7c16f026d8e241e7c3c9078c04d21ef21fa07ba0013⟩,
⟨2013,0x33760e7054829c0fe07602080e005c016,17,0x2ac0ab413885a10b4508a23c5c6cf8f3e1e483cb47938f251e443c987918f18⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 6 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 6 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2028,0x1a6f07d03d81dc0e807383241800b0054829811408003f81300820380168060024004,32,0xab414102a982480d48083064a02ee189425704b18b3f128a39cc44f88a4003c00746d60f3e1e4828e478d8f731e5a3c9c7928f221e4c3c8c2690c20⟩,
⟨3545,0x37ae0c004001fc0ec06603001740b4054026012008804101c00dc05a028012006002c005,23,0xa7801382a7017403206a50d861bc437801ba824803820d0c28203de0ab4367c6d604c909a40cd0610001f⟩,
⟨3965,0x11883a01920b0054829812408a,4,0x11bc25144520e78⟩,
⟨2028,0x1a6f07d03d81dc0e807383001600a9053022810007f03b01980c005d02d0150098048022010407002d0140090030016,21,0x6a41928154c6250dd9167e1fb079f0f2404dc1c347be86631e5a28e47938f251e443c987918c20⟩,
⟨2028,0xd3783e81e20ee07383601600a9053022810007f03b01980c005d02d0150098048022010407002d0140090030016,40,0xf3e27b41ae0ac806bc28a84ae0963186825386160c5a0fd82acc19a0c2018422ee869f8783190e1eac351074c0e1a39a47678ee7055a3a887be86631e5a2de051c8f271e4a3c887930f23⟩,
⟨2013,0x19bb078839c1b00b004001fc0fa07b03b01980c005e02e8150098048022010407002d0140090030016,27,0x1a903d785530ab432502e60c9f10761fb03ee887d1c563cf879204c91ee2121078d8f731e5a3c9c7928f221e4c3c8c78c076a⟩,
⟨19,0x66ec1e20b003e81e40ca02d,60,0x177433e068a08970fba3b9c15682d10e7c0c6c331870d0cf818f0392875d0b12161c1110c870f56004c3b505be0b78136c70b8e241e7c3c9051c8f710fd0107c351012616f012100e20f1b1ee63cb43f80f7c0fb83cac4260d3f1e4e215c7928f221e4c3c8c78c07ea1ee813482c60f79⟩,
⟨546,0x1a6f07e83c41ce0cd05802a411408003c81d80ca041,40,0x6b21e1438683340dbe1cfc2be0c200f52225c6138cf71a2820ec3690bb917703de877382ad18c0198c33e05890b0e385c7158f3e1e483cb451c8f271e4a3c887930f230fd02de02c60c91⟩,
⟨2013,0x34de26607e83c41d40e706482c01580a904501e40ee04c,24,0x11001a904be069910d62ec064a0bb917703de877382ad18c03c9051c8b7819221a887968f271e4a3c887930f23⟩,
⟨2013,0x69bc1fa0f107502c01580a904502000fe07903b8194098038,48,0x167824a064f89191928229034c8ee71dd40d645db833419ee321c38687af0f5619c82bf85800cc61f742a9856a0e96385c79f0f241e6a28e443b0b780fe01f70795884c1a7e215c3f50c910d443cb47938f251e443c98791886c⟩,
⟨19,0x33760f105801e40ca02d,47,0x23844a28b3c1232229073c0ee71dd42ef869c0d14112e1f74436022219222250009858c1ef23c9051c84df1ee21a880930b780908071078d8f731e5a1fc07be07dc1e56213069f8f2710ae3c947910f261e463c603f50f74⟩,
⟨546,0xd3783c41a20cd04001e40ca038,14,0x2c007a90cc6321c6300e171e7c3c907968f271e4a3c887930f23⟩,
⟨2013,0x19a404e024812008a016808403600d,6,0x26001e045228ac1c101b9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 6 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 6 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<63 then (if page<31 then (if page<15 then (if page<7 then (if page<3 then (if page<1 then 0x7400e401c0037006c00d401a0033006400c47ac0030005e00b8016802b05ec00a822a80291ed600a00138026004a00900118022004200807a5001f003c007400e001b00343dc800c8018002e005800a801400240044008000f001c003417d800c001600287bd8009000e00180028004000600080008000 else (if page<2 then 0xf201e0050007600ea01d0039808200be01c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c0114022004300840104020003f007c00f401e003b else 0x1743da005c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e02947ae00a401460288050809f013c027404e009b0134026404c0097012c021404a0093012402440480f40011e0238046808c011602280448088010e3d9404200830102020003f807e00fa01f003d807a)) else (if page<5 then (if page<4 then 0x1f003dc07b00f501e803cc115009501e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c201823dc006000bf017c02f405e00bb else 0x27004dc09b0135026804cc0990131026004bc096812c025604a80948128024e0494092012302443da40908120023e047808e811c0b5e046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101020003fc07f00fd01f803ec07d00f9) else (if page<6 then 0x2f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141028004fc09f013d027804ec09d0139 else 0x36a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a203423d080d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b03140f740c48188030e06180c28184030606080c0818002fe05f87ad817d02f805ec0bd0179))) else (if page<11 then (if page<9 then (if page<8 then 0x3ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f181e203c207800ef81de03ba07700ed81da03b207600eb81d603aa07500e981d20bf207440e801cf039c07340e601cb039407240e401c7038c070c0e101c1038006fc0df01bd03781f740dd81ba037206e00db81b6 else 0x46c08d411a0233046408c4118022f045c08b411602290450188c1138226044a089011182210440087c10f021d0a1a087010d821a0432086010b8216042a0f7010a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f7) else (if page<10 then 0x4e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c416d8130826004be0978115825d04b8096c12d025904b0095c12b025504a8094c129060604a20940127824e049a0930125824a049209201238246048a09107b5024304840904120023f047c08f411e023b047408e411c0237 else 0x5560aa815482a8054e3d1c7a2860e126e0a2407902fe054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a201438286050a0a10141828205020a0013f827d04f83d2413d827a04f209e013b82760acc09d413a0273)) else (if page<13 then (if page<12 then 0x5d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b241640f66058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab804302ac else 0x6580cac195032906500c9c193032506480c8c191032106400c7c18f031d0c0e0c7018d831a06320c6018b8316062a0c50189831206220c40187830e00ee0c34186030b06140c241840307060c0c14182030306040c0418002ff05f40be417c002c00100bd017982f205e20bc017782ee05da3cfc17602eb) else (if page<14 then 0x6d63e141b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d else 0x7580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c)))) else (if page<23 then (if page<19 then (if page<17 then (if page<16 then 0x7c80f8c1f103e11f140f8040e03df11cc0bd41ef03db184a3d501ed03d907b00f5c1eb03d507a80f4c7ab83d207a211981e803ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef013f03bb07740ee41dc03b7076c0ed41da02fd1e9e0ecc1d903b107600ebc1d703ad else 0x84610882108420083e107820e841c0836106820c8f890830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e5) else (if page<18 then 0x8c61188230846008be117822e845c08b6116822c845808ae115822a045308a41144228044f089c1134226044b0894112422404471ede11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424 else 0x940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c0e2048a091212202438486090a1210241812e090412040f2048008fe3d0417b847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da3d40236046a08d211a02328464)) else (if page<21 then (if page<20 then 0x9b4136426c012609ae3e0c26b04d509a8134c26904d11f023de07ba84d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bb097412e425c04b7096c12d425a04b31ed83d3025904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a1 else 0xa2a1450289851208ce1444288050f0a1c1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a02738f7709ca139027184e209c23d202700f731ef8137c7b884de09ba004c7ba04db) else (if page<22 then 0xaaa15502a985520aa215402a7854e0a9a152c2a505490a90151c2a30f440a8a15102a185420a82150029f853e0a7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a029385260a4a149029185220a42148028f851e0a3a147028d851a0a32146028b8516 else 0xb2c16542ca05930b2416442c8058f0b1c16342c6058b0b14162411105880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15942b205630ac415802af855e0aba15702ad855a0ab215602ab8556))) else (if page<27 then (if page<25 then (if page<24 then 0xbac17542ea05d30ba417442e805cf0b9c17342e605cb0b943d0c2e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d42da05b30b6416c47ab05b00b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc0597 else 0xc28184c30906110c20183c306860c0c16182830486080c0a18107af86030c04180430005ff0bfc1f387c305fd0bf817ec2fd05f80bee17d825e05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e9152017a02f384e60bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d7) else (if page<26 then 0xcaa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031106210c40187c30f061d0c38186c30d06190c30185c30b0615 else 0xd281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc03d9c32f865e0cba197032d865a0cb2196032b8656)) else (if page<29 then (if page<28 then 0xda61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a01eb21a7c34f069d0d381a6c34d06990d301a5c34b0695 else 0xe261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d4) else (if page<30 then 0xea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a8714 else 0xf241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc03cf0eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa8754))))) else (if page<47 then (if page<39 then (if page<35 then (if page<33 then (if page<32 then 0xfa41f443e807cf0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a3d803ce079b0f341e643cc07970f2c1e543ca0793 else 0x102c205440a081310242044408080f101c2034406080b1f1c20284048808100e20184020803100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f707ed0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee07db0fb41f643ec07d70fac1f543ea07d3) else (if page<34 then 0x10aa2150429885210a22140427884e109a2130425884a109221204238846108a3d78422084310842104420083f107c20f441e054c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c105620a84148828104e20984128824104620884108820103e207840e881b1034206440c0817 else 0x112c22544378894112622484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f621e843c887810ee21d843a887410e621c83f7887110e021b8436886c10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a10b2216042b8856)) else (if page<37 then (if page<36 then 0x119e2338466886a1198232c4010c731194232446408c7118c231446208c3073623084608f5d1eaa230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b005308ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897 else 0x121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d846b11f423e447c08f711ec23d447a08f311e423c447808ef11dc23b447608eb11d423a447408e711ca23907ad08e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a0f5311a6234846888d0) else (if page<38 then 0x1298252c4a509491290251c4a309451288250c4a1094112803d8449f893e127a24f049d893a127224e049b0934126624c84988930125e24b8496892c1e9a24ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b0f80122a2450489891212222440487890e else 0x130c26144c2098313042604502898012fe25f84be897c12f625e84bc8f6e12f025dc1568f7d12ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a80561129e25384a68f62))) else (if page<43 then (if page<41 then (if page<40 then 0x138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c9899213220bf04c8098f131c26344c6098b131426244c40987 else 0x140c28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6) else (if page<42 then 0x148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141c28345060a0b141428245040a07 else 0x150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a67126a29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48)) else (if page<45 then (if page<44 then 0x158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7154c3d8c5528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a8f151c2a345460a8b15142a245440a87 else 0x16062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad815ae2b5856a81c515a82b4c7c58ad215a22b405678ace159a2b305658f8215942b245640ac7) else (if page<46 then 0x16862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b04 else 0x17062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b44)))) else (if page<55 then (if page<51 then (if page<49 then (if page<48 then 0x17822f005df8bbe177a2ef05dd8bba17722ee05db8f7a176c3dd85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b84 else 0x17f82fec5fd0f7e17f22fe05fb8bf617ea13705fa0bf317e42fc45f80bef17dc2fb45f60f4e17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b63d447b68bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc2) else (if page<50 then 0x100a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c261848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd else 0x18f631e863c8c7818ee31d87a90c75141e31d06390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d)) else (if page<53 then (if page<52 then 0x197432e465c0cb7196c32d465a0cb3196432c46580f4b195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c else 0x19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678f46199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb) else (if page<54 then 0x1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa else 0x1af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411ec8350069f8d3e1a7a34f069d8d3a))) else (if page<59 then (if page<57 then (if page<56 then 0x1b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d79 else 0x1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db9) else (if page<58 then 0x1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa else 0x1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a)) else (if page<61 then (if page<60 then 0x1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a else 0x1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba) else (if page<62 then 0x1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa else 0xf3e1e7a3cf079d8f3a)))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 5, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<3973) : wantedMask i=outRhs i := by
  by_cases hh31 : i<1984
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
    · by_cases hh23 : i<1472
      · by_cases hh19 : i<1216
        · by_cases hh17 : i<1088
          · by_cases hh16 : i<1024
            · have h := outPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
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
        · by_cases hh21 : i<1344
          · by_cases hh20 : i<1280
            · have h := outPg1216 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := outPg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
          · by_cases hh22 : i<1408
            · have h := outPg1344 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := outPg1408 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
      · by_cases hh27 : i<1728
        · by_cases hh25 : i<1600
          · by_cases hh24 : i<1536
            · have h := outPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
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
        · by_cases hh29 : i<1856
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
            · have h := outPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
  · by_cases hh47 : i<3008
    · by_cases hh39 : i<2496
      · by_cases hh35 : i<2240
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
      · by_cases hh43 : i<2752
        · by_cases hh41 : i<2624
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
            · have h := outPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
        · by_cases hh45 : i<2880
          · by_cases hh44 : i<2816
            · have h := outPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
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
    · by_cases hh55 : i<3520
      · by_cases hh51 : i<3264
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
        · by_cases hh53 : i<3392
          · by_cases hh52 : i<3328
            · have h := outPg3264 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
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
      · by_cases hh59 : i<3776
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
            · have h := outPg3712 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
        · by_cases hh61 : i<3904
          · by_cases hh60 : i<3840
            · have h := outPg3776 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<3903, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank5936) j)) : ∀ i<3973, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
