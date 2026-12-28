import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<70 then (if page<35 then (if page<17 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then (0x2d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e0335db7c032404281907032f339177330214300f0a1f1f11010e150f03019d0c340c030d03090c090201a708020e02080737080301a005020a0e020a0512250a0b0201af220705020a0201100c0a031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c35080433ac4c3303020202020610010b0c0418031d07090309070203cd0818080808040808020425040c030306070201af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508060301c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a5010503a038040321050131cc201805057a0414080103c5010503b038040311050135ee40163949050201952b3906040301952b3b04180d060101c020100f040201c0201c0309050136b84402210705011001d70a0e10080706080101c020100807050231e847300f01050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050215010233dc0201800a040232ec01030189010334c45a2656040378010408010331e801800604040201c02018070302040700,528) else (0x32c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf672107060301c0211806040301e535b1020533b1028024030433d804420201930a1a0704338d03d831070319010408090271018007071206060201d7280305040201a708020707020f37010c0a0101c020100304019f2127090f0309070133e5040801c8040238010220010333b1040c04080601290f0a3f1b200d021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f0703260a0905031506040c080703120305070801060101061ad20202061ad102023c01022ed903b3086704032f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807022d33d901e003071b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f20210c0201af143c031e050232860408340417210703318a018040201818060230dd59304f050408030d02160b02713402082608020208070c0b0314090818040315070204872f8503d61d033c06032d33fb01b7301805042d33fb01b33d0807101103050a00,511)) else (if page<3 then (0x5729040f05030d070202d001072d02a5318a01cf08210603019f301118040301e302a42f8502d8019220090117090336de2419040612060302ff30f9310197380906030a430a290a0702050306070b0204b532ae380505120106080204872f8503ea0c38050336f60c1424040302d2318a2501aa0821060401e535910917040720401f07020b0c0901170304140d012f9002f8041f14240f1a130901318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0236da180206039b142904061e06026e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f01f0019b152b02030513040c0d0236da21040335050401bb14111c040432a55940241b05041803090a0233845020470917091f080332f004af08070907060336bf3c041721030405080230b50395330203040120030902328a5a03030117010207090301db100e01020304020f09010e01012f30871b028301804e121001460a0201e00b0c080339060201e001100a0438060233d43003040c1406032d01f92fd601b0301c0606780b300b0231b83720206901260702319248200807063218191f0a0201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050236e605300f0913060260019007080c0431010f0f0a02318a7b085d01180603318a01806001170504349e085c180402042010010e0b0232d05c643e0d050201c01b24030337241b0a0e0c0603348601893a031a1c030c080201c01728080c050600,612) else (0x18933a31812025a180408490a0136de080c184805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080132a420018040010f0f050c330a0136da0c09032409062d080101f730cf01801031372b070132f003a641071424060301b7091f030414040b0d0818060232f003e7071818110f070201c11e11010e0502338d03ca0f09010e29072409012d33f901df11010e060301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022001020801020420020133e5040874182506020c03840802050602151e131f0b01318a0180400f0821060231850185241802021c0401171b0b01318a0180410e08220602318a0180370a1f18011a080133d161163804022d32cf018060170b2d0702318a0180410e082418070102e81f0243061203031509013001cf12120c30060201e0130c032d0502160a08781f28060232d45806620f0f21070202eb33ab0a43330a0509080301c137020433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e032316010410080201f807030d14050600,558))) else (if page<6 then (if page<5 then (0x1e0010e0907050d07010c010101e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e0102308a01e0180d0182050338010318010308080202060202012f33fb42027c3008072109021001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090101bb25020401c0201807040201c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c02010080703060101b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd14532450050800,418) else (0x2d33af01bb25040501c020180304018a6219040113060536d6084108070506052f12063803020407080301b70a3803044601ed01a6112919060401b70a370106050301d90719040205060201c0201f030401c038020501e0180703020c060101e0011806053306022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090a0101e019040205050707010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670804019f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e05060201c0201f030401c030020501e0100f0302040601318a0180053b2001171608020a764019120f050a050202080c0010100202180802021e01030e0103060240030136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e01030e0103060220030102b201c0030c111f060201807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c0201807050d070700,504)) else (if page<7 then (0x180810030140010308020e030132f94a18182018091807030d0b014004020202020c0301083802022020020204a2010320180202300103101002023001031008080301400103200103211ab20204231ab11e020605014001032004020202020403014a201f03026a100f0109050061480c0305071d1807420f0f410d0101e0100807033e060101e01002050180610f0807050301e010090605050201e0100f030401e018020501f0080703023c060102ba2f31c3113f782807013d582b38040301af1435030335ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e060101b1102f03042f050309101709070435ad7e12070920060f08030e724f2906010509080301c02711030401c001060f03020430080705080201c0300f030401c038020501f0080703021c0601318a7b083d2018060202eb33b5373f0a050632db01913f030707070504180a0132f004aa0508070907070202b301c02018010611070101c0201807030e060101c11e1907140d060131b80180370c1d240602318a01804020180c06022ed802b201803828190603318a0180600117010b070201b718082804031e625f1906010519080310570a0f40270a0e050b0a0334a9780a021c172107050c080b00,478) else (0x2ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090132f903220d18031e101d02110403091807030604130101c020100f03020c070034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010122010133c601801d030110010108010101c020100f060501040101020b020001f00c03030201f00e01410401048732b805220907090f112e0a0103211904030c24070103af010503aa010503a7010503a20105039f0105039b0105300c022220300c022209013e5722091f1207071f090104b5328a052209100f11180902318a4f36020831210703318a0180053b0f110117160901318a0180053b0f2a15070136c42b380709070f0701318a0180053b0f11180c0a0a0a00018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380810090400,410)))) else (if page<12 then (if page<10 then (if page<9 then (0x180010320023e030120083803014001021001020420020102a432a302020818020110300202201002023c0410030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f1806022d32cf6b1040350117080233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060b01020907022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c030306380701038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c708111c0311060101c0201c03030e0601048931e1045c410c06025b651b10140503358f5b045c41050401c11a21030401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc03030608050101cf1c02181c050501eb0218041404030902060c0b00,402) else (0x101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201002023e0210030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e020230010310100202300103100103020e020f0400018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060101c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c060230b801c020100906030e080001800101700103101002027c01031c01030c04400d0400,347)) else (if page<11 then (0x30b801c03f0355050320200202200103101010030130b61801a83f0a070106090f0a010180403f0a071106020180403f030f10060240010320020e030103db2f8502af5b045c4407020180403f090b1006022f8502bb019f1031070c070240010320040c03012f8602ac7d043c123607022f8504aa02034001032008020232ac0180403f05021a07080202060202040408030103db319047051309211311223a071807110f0031e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d0138019711071805073801a807090f19100f0901770b015001901f090f1913020a0a27500c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060132f90b07092f03061810300a0201e01f020501f00f03020438060134c4500a26262a0601318a1c03110c03090416025c0b0201c0300f03021c060133811076130402019e2f85038a107712060201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea40090180050202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040201a1318020170971060210090001800101602002027010400f0400,543) else (0x4801014401014201012001010801010401010213020003a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010308040c041133070101910705020a070722260901039803041f0406039807051a02041c0125090103da010403d6040321040132d618061940021d0701038c07180140050203931801103007120700018001011b02d10189200402101040030120010310023e03012001031004020202023c03011b03d12903032001031008020202060202040438030132c51b02ce7c1020050b30090132f4380a1e2018071110270a012e338006127705022020020233986702033010020232914f37030334ab0104019d3390070920050101ff060a201105024330b70180403f0a071f08014001031002020201f70809010631011e080140010310041c0301028a60601f26120602348d0103400103100103019d339709080402020602020404020233f801ee020107040318080136f018110e010915070132ef400202103010110400,385))) else (if page<14 then (if page<13 then (0x30a202b225321803090c191e221802050316100001800101600101080102044002012801012401011e010110010103e016370904013801023c0408030140010304020603013c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e31309030809300701018830b0018037090f080924090136e437020432fc7d03340414060201872d34e24803020330080436964803020c270f070336e3010603a5010603a00106039c0106039901060395010603903804060e050236960a3e050c270a0e080302eb308503f30c27110705100901019c3092744c20100f09012b200b0333aa6f1c0438191c070202eb32fb07011c1d0c04070602110804020e0820011b140232ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a01318a018708022f21180b0801038c0441060e07060236fc1d020109120309080136e33903140907060101c01b21030401c0201c0303060601019f221f0117070602402817050401170106050a01318a0180370a1f180a070201be1d021c010207070201c02018070302140700368f010135e1010132e301010180010160130200,472) else (0x7331dc037a0201031808000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c001020180010340010308100202040c100301200103081802023e0208030140010320010302040403012d31aa02d423180601500803201e02023808020238010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350405012108014001883601051c1e060418600b05018040380305019907120f1a0601051c090102eb33f60e01260a090513090101804038030501a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070103ed453287431d020a04020c0a0b0101a320020532e101cc601d0401841e070501c1021d030432e102c901881e1a031e0703018a01b532eb030e7806171a09180b0336fc010801be0108241d020109120109080101c0201e010504060132f90330473b061f070232d425030f130d1803095c09180703160f00,421)) else (if page<15 then (0xa0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012d32cf01f80711012f1f0801021e02013298710b0401205717080101872d31bc03a6483818070210010236960a3e12260a0e070232c40195220a2d02010707100a012ff001e01f03020c01af070233ac019f0202309a01c03e1213720602060a410d0270060232ef400202083802022020020220180803012c33fd0240200609200117070b0101804035090105130702081801c003034001032002020232d42512201107032e170701111018010610010a08781f23050201b334c41f201b261f071c09022eef03bb4f20030506014001032004020202020419040030a201a21001c0012e01910701328a01027131e102022d31df02022eef02f04303022eef0390230302732eac03ad0204018006012ed702f4407f0401308a01c0192c7b05012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020030631b0180202021c18030c0a6f0b0101e0180703023c060101e01807030e050201e0180705040301e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b479060401328801047331db047c040201c0201f030204060131d90c0804030c1f7d0804329f037a020103180700,546) else (if page<16 then (0x201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a05000180010134f901032d34ce020334817a2003023481019202032f34b43203031808020235b20509100180050334c6126e0303358f320703035d33e76719060140070101e12f01f732bd1a0809103f0901338701f80a023c5f060320010308023e030101ff030e130402338701f80d3b5f050320010308043c03010233cf019e01053b060101f807030f1e05022d34ee02032f34b43a03032001030801035b34ef02045b34ed01100402020e0202040c30190400,379) else (0x308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0104892ed802ca0d1225021a02050f0e600d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d9401003033299080873040231d03f050507100a060a680a022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc0309182105024020020204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202601e021b0400,427)))))) else (if page<26 then (if page<21 then (if page<19 then (if page<18 then (0x208020201fe01060822110718080140010302100202080810030120200202021e020301019d31910180403f090810080235ab601e22072006020f011f0b0032b2010245328702021732850180030130b201c01d0a17060478080130b201bd0624210870070130a202d7131f1803090c08030283111e0f010905096a090130b201bd0624170613070230b201c32426040330a701bf0a1f0a0e09030c09032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b0132ed41020e020c030d0a680a012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe010504081006012eef03b3372020031e07000180010133af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e0202080830030140010204200201021e0201018633ac28083820011a080101c01f200306081307011010020120200403012d0a1811250228112f09030b0104ac010201c03f146804024001032002021d0400328601027131dd02022d31db0180030131a21827030608070306090731a2182703060807050401050402030e0231ae271514040d02751c0900,499) else (0x1b01eb0180600f10063b08015f3070030403db2ee901b1183e6753060d131f050c030180601f030204380701018732f304180a08027c08020180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0903050710020180601f0307080607020180601f0c080429070135901d019b030204080f21090135ec10102638051c070131b2018d020826061d031b090132ac018047083505030180403f030204060201b72e32c506091218080f0c02144603040f0332ac01c7083003020202180901018040013e04040180411e20050506025801f82f850285720e0a06012f17090c0302bf338b21101109050917350401170d010180403f030e0502018040033c09050335b03b450a30050501c31c200306050333ad01fe0d1221215e07050180403f05040401807f020601c03f0302040503028a6060450308060235aa08380180040633b301ff2120013610070701c10e3005040535b0404a300302040107100a010180403f0504090f0701019d31910180403f05040c0c090101c10e300504010e0702028b01c03f030f060907011801b70a0620030608070306200c002ed70390019c030101800101328108087204011e0240030133ad01fe0d355f050320010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e0220030134e8437e0a080d060334ad018001850e0a23060201fe0102071b1d1f07010204020235f7661f1a03031c07014008181f0400,582)) else (if page<20 then (0x35af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d0703040394090c03180425070134e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c03008070302240700018001010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c02020808300301404002022f8503ea020332880c2f0303328018081708090126080320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810210400,349) else (0x4531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f04023291186814040232ff0105713290020532d1301001830403339801047132a97a0303338110091763050333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f08060121200601018040380601050c07012c32e102cd3f02010912010504160a08300e010912012f048530a03835542f070401c0032d0807032607000180010150250200,373))) else (if page<23 then (if page<22 then (0x1f80102043011010e080101803d122907050907010838020233fd01033010020234ab0104019d3390020433de4f0709040230080803015b31bc020d5b0230e001ef083018380671130520110e025001a807123005035001af1206200a070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a902022f3293020201b430a302f5022c05023383311203027132a3020433b40c02040180050133bb010332cf40020332ff10206904012d01b731ab01cf0821110107280a02018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f001070c1c060330d002c4210717050433942001070c04071108033288380401050203190c015f0b0133c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703023c06015a33a026182f1029070101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f0c032d01b531cd01ae300306010722074c130d0133ab070977040231e6436e030233c6160c4c040233c63d31030234c43822262612060132cf30100183040230a102e307182d0b03600802339701046f32aa205906280600,506) else (0x10010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c040201022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e05013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001012f34bd026b1005022f34bd02730403080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080110010308200202021e0202041c20030140010208100201020e290300,396)) else (if page<24 then (0x180010340080831040032e102d10e02681041070101f00f03020438060101f00f03021c050201f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff0504071808110701048931e1045c20030607020180403f03020408070132e15201ff21200136103a09022d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac0180110301300102318801c34a224605033e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c0601338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e02010c044003013e010132c21402021001030408382d0400,429) else (if page<25 then (0x2e213e0801b603070215190604020201090107080805090151180171329b4b35040101f806011130050101f8060121040201f807020401fe011110200501010d180613050401070a1004520d02070f0227030204010707220b030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a501024001020408020106010140400202780103380802020404020103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d0201090601452d99067a06320600018001012f2e01b5338b090f091778090110023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030101ea01807f0603081f0701404002023398370203103010030101800103400103018701e332bb0e161a020e0801018001034004020202020c030101e32d31bb647c1f0938200f110f080e0a0f0133fb0104019d32e0020433c637300709310600,405) else (0x6020180030140010308047c030102a311030d2001070772090140010308100202040c70030140010308010302200202041c0202101060030111030d1c0401050207155d0b010711101705050710010d0c4f0c0101b72d33e8105605035b2d32ed01cd3101241a0803060240030134a30f07121703020507100a1e0608330f0108010302103003012d01b431f70187086919062a09013484018e0140161a050a12090201f80711010f210601080103022002021010020201ff050c070a20060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090234ad01807e1514050335ad01930a0a1605023485018006731e0c14070201ff0809110e080a0701400103083802023e0208030101fe0105090a29060201fe010e0a092007070104040201400102080102780602030101805f100c030137070004b101013388010232cb01024332c902024332c701800301019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070101c0380601051c060201c0380711040301c03e020601f80601050c050301c80f2c060107070310600a01318801f80612135d060101b12a070e03100e52080101c0380601052b060201b718290601210f51360900,478))))) else (if page<30 then (if page<28 then (if page<27 then (0x2024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe010207182003070104023b0300338901022d338702022d338501800301019d329002080b1161070101807c020141050132c62031030101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b08016c02053a08000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020001f80703020c30060132fe20044d07142d070101800e57200207020e08025b32d101f807050c070722090101f80703021c050233d7018e01021e361f0208120a0201f80705030401ff03020c040301ff060b030333ab018e6a070703050210090201f807050d040332fa01f807080a050301d201ff050c010f060201ff030e030d20060101f807050c111f060101f807030e13050201f807031e031d060101f807140418050201f807140d0f1106015b2d33e0450183030507032d33ab01ff03020330070201fb04111017050201ff0503091116060201ff1404180809060101a001fa020601030208040408041408380f0003af010238080180370400,478) else (0x19c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d009010707030618090232ec490e1011050231d20201be02201f070a08023f03020408040c040b0306480c013f03020c07050d1008020a0c29050203051905030703470d0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010102043c030103f001020404380301040c02020808300301041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f152d070101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810050234ad018001880b0d20060101fe0111150219060101fe01020f130c113e080001800101308601c736144e050104023e0301380101020e3003011010200301404002023c040201018001034002023d040001fc0303060830060101fc03030618050201fc0309030401ff0306081020060134af018001910f07193c070033b001012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e02403b0400,467)) else (if page<29 then (0x40c0202080870030140200202021e0202041c02020818020210106003010e01cf2101050405050401460b012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070135af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101002022f2d33b3490573180720090135af7c0d17040201ff09090f04020389030b0602040a070201fc0311030401ff040d07091b06012f2d32fc0185730711070301f807050c040301ff0503091017060134ad01800184010b100716080101ff03150c14050135af018912140c05012f33ab01920264070a0707180a0201f708061b070806010b030c040b081810123f0403410d00048a0101338301022d33810202019d329102022f2ff4038b018004012eac038b057b040101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e070802018a019a161019070a1502590a010199162905020218070331d301993f090a0e0f51400900,488) else (0x8010202200201200102080102021002016020020270010310100202100802027e01030e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a012d32cf0180600b0c05060802018060100c030306070101d709100108050301d70a0f08010605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e70410400,306))) else (if page<32 then (if page<31 then (0x210020160200403010180700c03040160200202700103101002020c020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012f34bd02730403080820030110010308021e030110010308041c030101f708060a040201f807030f061806012f33cf65211905021010020231d101fb0735095706032f34b4320303180802022eea1c01b27c73222c0208025b34d00204358f1a1f0110050130861b02b357090107071805340f0c0120010308020e030101e2349e361c0d05013585060199030320010308040c03010818020232b601f00f0504012607031b03d1190303101002021001030808080301200103100206030120010310040202020204030130891b5101f94050200503490a0033d2010233a701022f33a501800301050304030e1f030e400901018901b532f91b2807032e30090101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011020470300,428) else (0x1c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e04010c042003011001030408180301600103101002021c0410030120010304020e03012001030408080301600103041c020210100202700103100103040c040301200103100202020180600304180a0701024d0a00181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c0802120f0c032d0304084509012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204104b0300,398)) else (if page<33 then (0x33f83e2f0302602002021001031b03d109101005010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101001804d0400,342) else (if page<34 then (0x2d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b050135b20e573204040e572108040203070103560b0035cd0186020101800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02023499018502022f33ce180801830502349e01042f33f302042f33f1027e040201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418510400,401) else (0x1801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101807c020121050135bd0103358f201903012f35831e62110d06012f35831e621205022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b41a0303081808030101800103200206030101800103200402020202045904002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c04050135ec1c3c030435ec2335023705022e2360030335ec5802290e025807000180010106022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011801021e020803010401011e0102338701f80a023c57060318080202060257030035c80101349c01022d33f30180560400,369))))))) else (if page<52 then (if page<43 then (if page<39 then (if page<37 then (if page<36 then (0x1e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f06030835060201e01f03060833060301e00f1009010832023b090134c201035d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326070c0305050731061128070134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040101ff0302040810060134c45a1b0b0401018b349e0f0829490602060a600b000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe010504081006010201fd050705020529023e025e0c000180010104021e030104080202020618030104100202020e0202080810030160200202041c0403011c03eb0202018001032002025d040032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201348101980201018001012f33f1027904012eef039060030130a302da40084e05012f33ce20403e05017c0402020202205b0400,467) else (0x1734c102022d34bf02022d34bd02022d34bb018003012d34b640310a0e0601029230bc02c7053b16230c080103860d01020b0501339e427d0604012d35bd02022d35bb02022d35b9020233840185020201b234bb04018004022f34bd02042f34bb027e04022f34b0084043050231d90180120302028f348502032f34b90140310e060303a6010403a20104039f0104039b010403970104039301042f34b9780304080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012a01b607090f05061f090f260b0102021c0301020602020404180301020e0202040c02020808100301028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f030204087007015b33ed01030d69060101e01f0302043840600800,377)) else (if page<38 then (0x34b108012057050334a9080672040434b1080171040402b301041c361b0602066a0a000180010108020e03010804020202020c030101b533800204020216050f020a020c07060209160913012d35aa02032f34bd026b040308080803011002060301100402020202046904006f2ee50202592ee30180680400018635be0201018735bc020101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e010208080202060202015a2f01f72ee901ef01842b25111a080901670e005935bb02012d01b634e103015e01f632eb030101e333d4018d030134d701022d34bf02022d34bd02022d34bb02022d34b9018003015b34b207012063060134ab060c026c12060134ab0e6f060f05015b2d32ab01ff101117094704070b0103ac31d90e720e050234b971040b040234a90806720602060466090001800101080102041002010e0101048931c5080854080c07010801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010201015b32b301f0153b37100301650a005935c1640300,418) else (0x2d358b02022d358902024334db0180030102983f0402142404081e0901358501042f3583067a04022d34ba40310402338101fc0608064f210406720a000180010102020c0301020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1018003015b34b90140397006000180010102040c03010404080301020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040104025128040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b7020134e901022d34e702022d34e502022d34e30180030134aa070801403f060102d231d90e720e05017134ad0878040234ab0e72030334b10107018934af080140310608080134e101042f34df02042f34dd02045b34af067a04025d34b701202039060234b3067802066a0600,384))) else (if page<41 then (if page<40 then (0x35ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a06000180010133f501c03e1213120807010202047904001735990202358701022d358502022d34ab0202018934a9020233d101800201338701f80d124821060134ff0d12291807030e10090134ff0d12291807050d0f780a000180010132c401b11e01c017181011010e0a020206027704000180010134fe023e030234fe10304c04012f3583067508050104020603015b2d31f702c331251a0702040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301025b01022d01020234d402010180010103dd2ed803914604015d34b420030108010104010102730200018735b10201018735af020101e134d7020101e134d50201358d0180720300,397) else (0xa01b60a20030d050a080302e120070907080907020f0504010f08071b08080806080d0212200601060b0603011e1907130504029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df0108029e41100e01050406080202bb2019080706030a080101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001810200308101800180030001807f020035ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060101fc03090f092f060233af01fc0d02350f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e0801029c0312131c041f0704338f029c0d262d07030e0c7c0a00,487)) else (if page<42 then (0x38010220200202180102300103101002020801023e01031e01030e020803010191010b018d01a63003070907030c03070b0101c0201003041c140c0309040f0703028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05210a0208020e0208071907031e0a0201c0310e051c05022202af11010f3f06035b32af01b7072317060402c9310e030502ed010707090711070201e11707050c050201e010090638050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060433ab04060e040519010809100f03070d080304190709070401cb26120604090915180805050a0a260f0302040105020a060f0c0310050b15090105020a06010e0c03028809100f191306041103110408070306030c0a03018d0401a229040d1004080402ca3f0703071001030b0903308d02d70a2010050a090101870a00,460) else (0x2aa110601210f30070101cf10190601052b070102af05090121172807012d32fb01df030501c31c11080722060120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e010306022003012d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060101b001c3320304010c12200a1818070101c007191e010513070101f0010707050b060209130903110c18070301c00f12170705025c01c2271a06011701060902041724030112060130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a0907020609060b1e0106030f090101c020020507050a2111180705080202a937040c0c0703020d09010c01010401ec040401030338080232c503020c102f06032fd81b4f01fc01020903090c200c07180e0202ac03300f0915060202bc09100f191006036001900f091820030d08030f05041f1907090f080201c31a0a17040409012b060107070405010e0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f300806020f300302041801050409031a1e010501030507022d01e332be070718022f17010a01870c00,522)))) else (if page<47 then (if page<45 then (if page<44 then (0x4001032001031002060301400103200402020202040189040002b00f0504010f08074109010198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c060102a501075001a807111028060307140d20080721070101a708120807031f1f080101c038020403110d2804042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c060131df0907090f032d070301a201b20e310e030d070301c038020407061b201807060301d72404030e050101c020180705050201c0201f030401e0180703020c060101b102020c0c0336070201b718111f040301e01807060b050101e71803022b0806022c0408030409030306030a0231dc0a320809030b0602090a010e280b0e01060318080201c0010601020b01091820070501c31d100f040332ec07061b170504010710030c0c0302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f05140717080201880b00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e0103060240030101e0100807053d01870700,481) else (0x24010122010101bd03271814050101bb05201f12050110010101e01e01090b050101c0201f0909050108010101c020100f06050104010102018b020002bb072907092706012d01f00f09011703130a260a0102b329040f24050102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070101b001c0201e0111060102bd011e1904040289180705140717070202c91f19070314060202c93008070512060201e9201807050208070102b3290709200706012d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080701890600,375)) else (if page<46 then (0x1e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c007190718050301c020100f0302018c070033e10101019d32c6020160010140010130018b0200,352) else (0x1c02019060208060101cf2d030a040231e601043c10050301ef010531e60111210e0907060201910a0001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f030204380601021e01d0021204021503020418021e0e0101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102d82008070603019007001e01030e0240030120010310010302043c0301200838030140010210010202200201081802011030020220200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e030401bd0a160a170109070201c0201f030401c03e01050408018e0700,405))) else (if page<49 then (if page<48 then (0x8010101c01b2403022f8624421e019f1011210e100a02019f1841030301c020020401b718111807060601040101221a02010306120703030a0102019302002d31b7020102be010502bb010502b6010502b3010502af010502ab1804024205012d32fa01a907070a0e0220260a0102a20d130b350d0601232001de01051a06040216200c0c0102af1801103007019207002f856b01e00f1005044708011b02cc020c200502101040030120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a2030050120200202301020030101f0030c091b1d1f070140010310021e03014001031004020201f0030c091f19031c08014001031008020202060202040418030102b10d020820191707012e31c1400302103002022f85038a020320200202200103101010030140010320020e0301400103200402021c0308042905031c030809081c030c080132af010340010320080202020602020404020202ed0303090103030801910900,377) else (0x221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101c020020501cf111c030306060101c02018070302019407000236950201358d01015b34b6020101e301025b34b4020160010133df57020148010144010142010133ce0f012036050102b804290425050120010102c72d0f1b0401040e430302029030e03b0f02b3012011080301c31029031015060101b70641011105027301c00c32010b0613080103040e4711050102b10c0b2b0213090d01930900,351)) else (if page<50 then (0x20010308043c030120010308100202020e0202040c30030140010208200201021e02011010020131ef40020208380202202002022018020233ab1010080401400103200206030132f912091c13050707024001032004040199040001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c10030120200202200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a71806011130060101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101c0201e010504060102cb281703061803040301960a00,367) else (if page<51 then (0x200103040838030120010304100202020e020208083003014001020420020103901e020110100201202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e100601712eae03ad02019c050020010201fc03111104020401020240020110010202af1c020930050101fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030120200202201e02023c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c0201113006010207083003050302b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180840030120010308023e01990400,331) else (0x1c0300807030201a4070020023e030102023c03012008020202060202040438030120100202020e0202040c02020808300301202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c0504080f21070101c03e01050418060101c03e01050c050201c03f020501fe0105040810060101c03f09090f019e06001c0440030120010304023e019d0400,389)))))) else (if page<61 then (if page<56 then (if page<54 then (if page<53 then (0x801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c0300803040301a607005001010801020440020101fb0411071824060120010201f00c032004011801011401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102cc010602bc0c041904060e070102b00c030504030c10190c01a40b00,323) else (0x1fc03090731050101f00c020401f9030321040201f00f020401fc030918200501339001026f32a3020202d90804020e02260702019d32970c0201ac05002d34aa02032d34a81003022d34b00203080802025b34aa0f03035b34b2020402ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010621060201ff03020c102f06012d34ba02032d34b802031001030801032f34b1020502b70801200402021e0202041c020201ff03020c07182007010c03050403150c0318090133b30102400102081002012d32ab01f8030421200f0801020e02016f31e04003020838020232fd01036f329002033010020230080803010c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a80700104001a70300,389)) else (if page<55 then (0x1f00f061b040201f00f0306040301f00f05030401ff03020404035b32b301f001020c060502a901020b01070218080201f00f0505172006010c060a1103050201ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c0101100103020838030110010302200202081820030130010201f00f0504290502551a820204571a814003033e021003010c010140010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e010101f00e0109390501100103040838030101fc030903152f06015001fc03212d050101f00f03061823060110010304200202081820030101f00e011e0401400102300102041002010e01013c010237199202053919910208360502301002020c0402010201ad020032bf010101f00c03093801ac0600,372) else (0x21e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c1005025201ff050c010f20070101f80711070c1d060101f80703022b11060101fb04031e170901b80700060240030101f80304030e3106010801030210300301080103022002021010200301083802023e0208030101fe0105011b20060202040b10061a060201fe01051c07190707014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c2001b00700,384))) else (if page<58 then (if page<57 then (0x404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b1501c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe011414040201fe010504150a1901be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc0303190c19060101fc03090310141101bc08002f850102432eac039003010202400301300101040103022020030102f520080e04013c01023e02040301040201bb0300018501fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e3001b90400,404) else (0x10100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0100807030201c4070002023c030102063801c10400,305)) else (if page<59 then (0x101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c0103020202030101f00e0101cb04002d34aa02032d34a61003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c030102ec09200302081802021b02d119100801c90600,327) else (if page<60 then (0x8021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1001d8060006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d4050010021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081801cf0400,316) else (0xe020803010401010e010208080202060201e703005b34b6040301e605005934c00201080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f03012d34bd02022d34bb02022d34b902025b34b902032f34b1020402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e030104080202020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030034c401da0200,318))))) else (if page<65 then (if page<63 then (if page<62 then (0x28c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f504002d34ae020133ff01015b33d602015b01022d2e02022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb02002c5834e90301018734b902015b34b00901ea040008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302a40701070101e9060006021003010c0101080801e70300,316) else (0x1f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200,276)) else (if page<64 then (0x1c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae02a90200,278) else (0x1940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d10200358802cf0200,280))) else (if page<67 then (if page<66 then (0x1940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b0101019702f90200,278) else (0x6001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b0200019803990200,244)) else (if page<68 then (0x3303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014f01014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016403c50200,216) else (if page<69 then (0x2b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013703e90200,224) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d302002b36d102002b36cf02001536bd02002b36a502005901012b01010236a302002b36a102002b35f902002b35f702002b35f502002b35f302005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb01012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd02001533eb0200019b01012b33d1020001b301014301011533bb02001533a502002d33a30200,194)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4458 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4458, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨831,0x34d811807983c019c0c1054829813a04101c0080032016,48,0x2244359c5918d640f1e454442808b81310457845b80d107940f601df8340067e3d5c5a209a11dca27287830ef21ecc3d9c1ee08ab0ac616483a381fb03780aa489f1140228c013802c805403aa05d018280a800ea00885150c0f⟩,
⟨832,0x3757a6c079830417007803081740b4059010007403200c,26,0x895111e1c2637c871f8988141622dc22d820a07b03d5c4d09140228c27287830f661ece3da005400221454303c45588d9⟩,
⟨4458,0xdd5ec8f4d80f307803841b00c105e02e016e0b005001e008203c01d00e006e020,15,0x283c6f4849b19ce180871c098013103d5c4d089ca1ecc3d9c7ed1169⟩,
⟨507,0x1a6c08c03cc1e00ce06082a414c04101c0080032016,72,0x93616c4507897e0b2e291c6b2026c0f1e20448a88f6b22d4092c23f83fa08ec293052288831bbe194c14f8bd105e224301df834010ce08181010450088a0cfc7ed0fad1f4c45a43c588b603f63d5c4d083021ab827287830ef21e823d9c6ec8f6d1156075402a0059009c158c2c901bc055201d489f1140228c05d018280a8004428a86078747⟩,
⟨831,0x69b01e60f107083601520a604401e0090010,19,0x3dac8a889880f1e35cc525829f17a23d5c4d089ca1454303c2b182a9227c45008a30592⟩,
⟨4458,0x3645af5cd104701e60f106c03041600a9044021c090041010005002000c,10,0x52582900f1e081c8a888b71ed63c18154913e⟩,
⟨4458,0x69b01e60f106082a414c08803c0164090041010006402000c,30,0x89010a21ace2bb06b9898822d43e988b4878b22b40f601df833f1eae26844e50f661ece02a00110a2a181e22ac2b182a9227c45008a30592⟩,
⟨4459,0x7c83cc1d00d805802a414c088,6,0x89010a21ace2bb07b30f67⟩,
⟨2772,0x3647b21d3603cc1e00e006c03041780a9053028013a09104702200f005b02080e0040016,15,0x39001a3047115a8377c78e0d5c0ac616483a38f4d131026844e50f57⟩,
⟨2772,0x1b23d3604601e60c105482980c204101c0080032016,56,0x223e37e88390e3814a02b501480445040e22e0428115a04140c1c1e503d81ab83b947830ef21ecc3d9c1ee0a7903f645a8027115e1f4c45a47a691510f1e35908b585630b2407544558988134206f01548075227c45008a3030513943d5c02a0174015000885150c0f⟩,
⟨2772,0xd91e9b02300f306082a414c04101c0080032016,35,0x447c8390dfa14a038e05e883bf15a826207ab89a11ab827287b30f671156158c2c901fb22d406f0154913e22804518027005403aa05d018280a800ea00885150c0f⟩,
⟨4460,0x7c83cc1b00c905802a414c088,2,0x6b2116b⟩,
⟨838,0x3645af5d3604041fc0f307803601600a905301e009004101c008003e016,6,0x1a3078b116e45684e50f06⟩,
⟨838,0x6c8b4d80f3078033c1820a90530244110078030016409004101c0080032016,63,0x126c7ed0602141e45a44bf03d5116c231c1a3009a08a011145218a9008fe291886590be08ec19dc8391071148e291408d8a501498377c3298bd112180efc7ab89a1228045186ae0ee513943c187790f411ece37647b6802407b802a0011074714f22f845608a2a181e45b03c791511ed6158c2c908ab⟩,
⟨507,0x69b02300f306082a414c04101c0080032016,61,0x342091c11fc329842008e23c7060b0a43186e2a4057390cb214242f8844107220e22b5c1480445040e3eb47d3020a22d21e2c45b915a07b00d185f0878f22a23dac56a0a7903f645a86ae0ee51e0c22ac0ea8054009c158c2c901bc055201d489f1140228c05d018280a8004428a86078747⟩,
⟨838,0x1a400cd04781b40b6057026c0bc041010007c034016,6,0x3260d8808fe0fb81a10493⟩,
⟨838,0x6bd74d80f306c03241820a9053826012208804001e00bc05c0280104040016,69,0x6020d76282c2fc08cc1b1e26a05a98b2c192a11d81a30420169a2d8465e10361f5a30a88b488b7183227984bf09881ca434286b2097b15e2297486590be21102cc8840907420e441c48380ad717c4292c8a58f57168826846ae0ee513943c1879b0f661bb2158c2c90a7d15742ac45e88f1c1bbe2ac85150c0f0e8e45008a3115a⟩,
⟨507,0x34d8118079830415204101c0080032016,62,0x83a8ad7224408846fd0ff91c7045a47b608b813103d348af08501ed645443c783461148228044f083517a20c1c1e503d81e3824306ef8ab214fa07ec3a38f571342357077289ca1e0c3bc87b30f6707b822ac0ea805400b201382b1859203780aa403a913e228045180ba0305015000885150c0f⟩,
⟨545,0x1bd7ce803cc1c20c005c02d81600ad052024411c08803c016409004101c00dc05e026010005802800c,41,0x900186843f060c907320e2238c566824b196c2d802148445040c219c509027105e212b425008860c600d481a68fda1f9a3eb47d30302227c27287b30dd91156324846405dd124638d45e89140⟩,
⟨838,0x6eab47c0f307502a412208702d0164090019,11,0x1e3c6b21151151e3dac1ea8f4d1e0c3d987b388ab⟩,
⟨545,0xd3603cc1800a9053824411007802c8120082038010006402c00c,52,0x7e0092c1030f9f113e227413882f8095a12801e508860c600efc1a9034d0442177468886521af415045590ab114fa14b0181113e228035704e500a8004422ac2b1859207de3e987d68fcd1fb445a41a306b40d9638384640e35228c28a86078f57⟩,
⟨2772,0x1a6c08c03cc1600a905301e00c205a01c0080032016,29,0x11510f1e21408b608b81310457845b830707940f607ab89a12280451877289ca1e0c3bc81ee08ab060a075402a0174015000885150c0f⟩,
⟨4458,0x33a026612586401f40e1058022010e010,8,0x1d6a3a8452802a617a20aa489f1140⟩,
⟨4461,0x1bab08083e41c20c002080e0060020,6,0x50584a51e4028487ed1169⟩,
⟨4462,0x6eaf537a6c07983c01c20d806002a414c08803c017008804101c008002000c,45,0x5be0b54087868887dd10902b9c1530a40214841d48910dfa22da18087b60980131045787b591511eae26846ae09ca1e0c3d987b38a2a181e158c2c90c9222901ad03658e0e1c6a3fe48b48bd1055244f88a01146⟩,
⟨789,0xd1f66883c019008e04001c20d806482c014009b044021c0c005c0208080028010,7,0x1140222831505442f88154913e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨4463,0xdd5e8fb3441fc0f607802000fa07a03c01c80e106c03241700b0054829814009b044021c0e206002e0104060024010005002000c,20,0x1416171070a82140b6e35fc2d50d111a382b9c8509072062a23f08a40fa622d22f88154913e⟩,
⟨4462,0x1babd3603cc1c20d806002a414c08803c01800b80480220104070024010005002000c,48,0x85211f022805cf09421298509116f225c442887f0618148025f84f48be222d81e3c8b70f57134235704e50f361ecc3da05150c0f0ac6164864906b40d9638387b708b6119038d47b68f061fb445a45e882a9227c45008a3033f⟩,
⟨4463,0x6eaf4d81e008083cc1c20dc06c03241800a905302441100780300104070020,25,0x5e00b9e283c25084a61e28186047d89e917c445b02b185921edc22d84640e351eda3c187ed116917a245008a30a12⟩,
⟨4463,0x1babd3608c02020f307803a41c20dc06c03001520a604882200f00600240104070020,18,0x4c006021ed645b48a88e770f1e45bc88210fe1eae26844e50f361e821b2c71a9146⟩,
⟨4463,0xdd5e9b02020f307803a41c20dc06c03001520a604882200f00600240104070020,35,0x18084c004a11ed616dc8a885aa0f1e34445f10ae7148042908b78a121eae26846ae09ca1e0c28a860785630b2432488a406b40d96383871a8fda22d22f448a01146⟩,
⟨4464,0xdebe9b04620f307803841740a9053026c1220880240104074024,33,0x4e50c043db04c0115e1ed616dc53c11510b542cc03c78d1117c42b9c52010a420ea3d5c5a209a11ab827287830a2a181e158c2c911480d682f448a01146⟩,
⟨507,0x1a6c08c03cc15204101c0080032016,52,0x1cee2f886fd08fc2244441087f117022de23648b7033f053e2f441df8ad4044245a41a306b41c1c23203658c921c6a07ec0de056300aa013802c805403aa22ac1548174060a01d40540f57227c45008a305921ab83cd87a08f661ece00885150c0f⟩,
⟨545,0x2b00780300164090018,3,0x21941c6038d⟩,
⟨838,0x3757a6c11803cc1e00e907083601900b80240104070020,21,0x6cb0c0438d44c0116d1c703dac6fd11511cee1e3c7ab91461342272879b0f411ecc3d9c8821122⟩,
⟨908,0xdd5e9b028010107983a41c20d806002a414c09104401e00c004802080e0060020,7,0x282c78684a522de284819f82e7⟩,
⟨909,0x6c874d9a3e0f005002380f307083601920c00548298122078030017009004101c0080030014,31,0x324c54f039015c841f4840907220e00c541c60e0e1924186071a8d5c1e0c3db83c5829f178a0b9c4f4916c0ac61648535039c228045185150c0f⟩,
⟨909,0x1b21d3668f846014008e03cc1c20d80548298122078030017009004101c0080030014,30,0x5988d11188615642ac0a54153e377c4860747071a0d1819f829f0f163d5c5a20d5c1e8229a85150c0f05ce158c2c90bc5073845008a310fe⟩,
⟨4462,0xce803e81c20d805802a414e0a004c821c0c0010,9,0x107320fc45a84860ae41bbe2a8c5590a6a⟩,
⟨909,0x3643a6c12588c028011c07983841b00a904881e00c004802080e0040018,43,0x282c6610731088a1284054833a071a236447e038c0d68186070706cb0e8e00887b710fe17c427a44bf116c068c0a7c3c58d5c1eae268419f916e178a158c2c90f6814d40e708a011461454303c17389ca⟩,
⟨4462,0x1a6c12503cc1b00a90530264122060,21,0xb31188634442ac855814a82a7c6ef890c1c6a3d5c5a20d5c1e8229a85150c0f0ac616485e29146⟩,
⟨789,0x3643a6c12588c01e60e106c02a414c0a004882200f00600240104070020,55,0x1cc450584a11c2a16dc6bf85aa1a22347057390a120e40c5446c88fc22900e3005406b40c300e3470706cb0e8e32488a011461e6c3d987b400221454303c7b70fa61fb445a487f110a225c2f884f4897e22d80d1814f878b1ab8158c2c90f5713420cfc17389ca⟩,
⟨908,0x69b049411807983841b00a905302801220880300104070020,21,0x36108ec07ec522839c1bbe194c8b7090c1c6a45008a30ef21e823d9c6ec8a2a181e35702b18592⟩,
⟨789,0xd90e9b01e60e106c02a414c0a004882200f00600240104070020,18,0x2808ae722e0429018a8e0e0d9632481c60f9922d21e2c19f856305ce45182c90d5c⟩,
⟨908,0x34d824b0db04702300f305c029813009003c0180090041,27,0x191832903610108219c178837a06fc01d4075839c060427287b38dd9004428a860782a9227c45003a388c80d681b2c7071146⟩,
⟨909,0x4620da06c02e81700a004d8264110087,7,0x324c6180a9e15282b908401086⟩,
⟨1560,0x1b607b03041700b7059029813e087,3,0x311466a0aa1⟩,
⟨4463,0x49419a06d02e813c09b,2,0x1f70420⟩,
⟨4464,0x1a6c06082e81620a9,4,0xd8c15208a58592⟩,
⟨2247,0x36400f3,5,0x8c7116c45687830f6d⟩,
⟨4465,0xe407101e60e806c032418c088,6,0x7248e5215e62bdc7728f36⟩,
⟨4466,0xce809283340da04d826010e04f01d00dc03e011,13,0x24a1f2611fc1b0808604be112001102ae07720e708a00718⟩,
⟨4467,0x1a6c112072036c19e0cd06601e60e806c03241780b105602a414c09604a016c09e024,43,0x11640198768088a245064a847622e43c70486064c1bbe311402780a80738321c54a06c61a981d0059407391c6a1c60464114b1eae2d107830f671ed037640110a2a181e357015485630b2444f88a01146⟩,
⟨4466,0x6bd34d824a11206d83340f305e02c41580a9053026012c04f,44,0xc808087d084451f2832540c3047607b045c8486064c1bbe10806228c870d8c35303a00b2807720ab871a871822963d5c5a20f061ece3da06ec8d5c0150013c1ce00221454303c15485630b2444f88a01146⟩,
⟨1931,0xdd569b01e60d805482980f0048,82,0x10785be1f0e1f800b50ddf00ca31142e782e40b5436842f609840d5245205980b290a901ad01580e0e0d9645c8027839c116e3ad4570117310222b0455291711a22140461b8d1c15d0433085f10a4210c42c08491080223e448088f111d224437d86b20a6d0f1e0aa48a885630c323dac3c589e61e9a45a07ab8b44134244f88a011461e0c3d987b38f681bb200885150c0f1edc231c2c90d5c⟩,
⟨4466,0xd36092c36c14008e04601e60c005c029813009003c012006e030,22,0x44e8084094c061018902b0009e02a0075838c073800885150c0f055244f88a006560d5238383659146⟩,
⟨4467,0x34d8266125850023811007983801620a901c008003c008,32,0x1a9a260048205d905cc20dc0b2016a09420190228008408523d5c4d089ca1ed000885150c0f0c320aa42b1913e22801ad035485480b2438383659146⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨4468,0x34d826612588c428011c08803cc1c00b10548284070008,35,0x34442d50c1d0b6e325c61984a0192600d824991731e0c3d986ec80221454303c6ae06190552158c89f114007de32488a406b40d5215202c90e0e0d96451884304e0⟩,
⟨4469,0x33f82310a003cc1800ba05c02a414209b02080dc06001f,16,0x1a2216a860e85b7192e30cc2500c9308fe124c7830f661bb2421832b04e0⟩,
⟨4468,0x69b0496231079836016c0b105482980f0048,63,0x44a88980a081c44326c46a82140b2e283c2ee86e7142430e825004a111b22b802280c9c01080e14214847622ea0154027117418ea13801c68a6a07b845c832b06521bbe3c180110a2a181e35707c60f991f4c3f688b4878b0c320aa42b1913e228032488a406b40d5215202c90e0e0d96451884010b0⟩,
⟨4470,0xce808c41ec0da06c03001740b805b82c81520a604d8264120087,12,0x175e326c6180c4515c031d454f838d14d442008581098⟩,
⟨4468,0x34d824b11883cc1b00b105482980f0048,32,0x6fc191803a9172073845d88ba10b01e0c3d9c6ec80221454303c6ae0f991f4c3f688b4878b0c320aa42b1913e2280324835485480b2438383659146⟩,
⟨4471,0xd36092c36c14008e04601e60c005c02dc14c09804801e0090030,17,0x64622e43d9c6ec837e00ea0e703548e0e0d9600885150c0f055244f88a01146⟩,
⟨52,0x6eaf4d824b0fe03cc1c20c003c01680b205602400e006c0300100050022008,30,0x5020a120da81b6c2530445006800d8041808410d2219c1788923060444f88a009ca004428a86078f8c1f4c3f688b483ef0d5238383659146⟩,
⟨4467,0x6eaf4d824b0fe06681e60d805882a40f005a02c812006c019,44,0x958262064988b7006c124c1ec1173077e00d03298f57134227287830d5c1f183e987ed061907de324835a00a8009e0ac01dc837a00ea1aa42a40e0e0d9600885150c0f0552158c2c9113e228045187cc9169⟩,
⟨4467,0xd36092c1e60d805b82c41520a604c01e00b4048,38,0x22804a008520dd40c21173210442b08bb83b9056001d402780a801d60e700110a2a181e35707cc8fa61fb445a43c586190552158c89f11400d5215202c90e0e0d9645188971174⟩,
⟨4471,0x3757a3e0ff03cc1800b102080f006e020,16,0x1b4638902ec8a0f0bba1b9c3788a12094012847b38f681fb445a430c8656⟩,
⟨4471,0x6eaf4d9a3e0ff07f01e60c0058810406e020,18,0x70a8a121b0e129850585aa0bba1b502db85cf0db645dc7b30f681fb445a430c9148⟩,
⟨4472,0x19d01258104042011,3,0x10a415b82b2⟩,
⟨4473,0x1babd3607f03f00f307803701b00bc05c02040f0041,11,0x1cc44bf0a081bf428487ab89a113943d987b388c7⟩,
⟨4474,0xdd5e9b046010007983801b00bc05c01e00ba01d,11,0x24104c4045d1bf43d5c4d089ca1ecc3d9c891112e⟩,
⟨4475,0x8003fc1ee0f404041f40f807b03c01d20e607203801bc0c706002f8162087,6,0x6ce8da31582387c73b8e31⟩,
⟨4467,0x69b04960f306c02dc1620a905301e00b4048,85,0xe11141626a022d85f805cc22b84c0115e1ed23dac8a8878f1ac845ec8bd1179023e236464d8c9c1732020c6ab097b175e11145740c75186030dc61d0ae415c0427c849907b215c2a683230a9f14d445cc7ab89a113943c1879b0f411ecc3d9c7b40dd9004800885150c0f1ab83e9881b11690c3232488821110224444e4329917722f00aa42b1913e228044d089711740d5215202c906b40d9638388a3078b⟩,
⟨4467,0x34d824b07983601620a905301e00b4048,19,0x19488b9917722f044d089711740d52152035a0e0e0d961e2c15485630b2444f88a01146⟩,
⟨4468,0x6bd34d824a08c03cc1b00c905f02e015c0ac053028006c011,19,0xf60040039c155041fc857890c0c921930329914b228045187b38dd9004428a86078718⟩,
⟨4471,0xd7a674023811807d03d81ac0d405f02f01760b805b82c814c09802080dc022005,16,0x190c42b064a8c4508ec11141bf018400f00ab803a804f01500e708a00656⟩,
⟨4471,0x35e99d008e04601f40f606c03581a80c905f02f01760b805b82c814c0a0043810406e011,7,0x42ac83d8c4515502a7c8bb8022⟩,
⟨4475,0x4941b707d03681b00be05e02ec1700b20500264110087,11,0xfb06180a9e15282b90210107f190c420885790ac⟩,
⟨4476,0x34d8140040010406e030010007c02200f,5,0x5cf093e097823f8656⟩,
⟨4477,0x37561fc08003cc1780610208074022005,4,0x8ba020c7d31169⟩,
⟨4471,0x34d823007983601620a905301e00b4048,72,0x19c62e10507908e0936321836a0c95140811148be847622f80a0803982e50e500af878e090c1bbe45dc32b11740f1e454445b8f6b12fc26206fd112e22443d5c4d08ee513943c187790f661ece3da06ec80221454303c4638d5c1f183e647d30fda22d21e2c30c82a90ac6164889f1140228c1ce46a98d470e801cfc6a607410e3045c071a9173⟩,
⟨4478,0xa001f40c204101b80c004001f,3,0x128c23f8656⟩,
⟨4479,0x1a400db03cc17c0b805702b014c036,4,0xc9219307b38dd9⟩,
⟨4480,0xcd1066833011806d03601700a004d821c070037010007c034011,6,0x54a0c3007d802182498022⟩,
⟨4480,0x19d00cd066023811806d03601760b8050026c10e03801b8080034011,9,0x64040402a42228c9508ec46008a00022⟩,
⟨4467,0x1a6c07983601620a905301e00b4048,42,0x54f047607120e7015b82ae230019588bf84201914429084310b0210045dc8b80d4c0e7e1d006a387391c6a1c608b9914b1e0c3da06ec8a2a181e35707cc8fa622d21e2c15485630b2444f88a01146⟩,
⟨4471,0x67401b00bc05d82e01620a0048021c082021,11,0x2eac54f0476088a0e7015b82b2055c0aa489f1140⟩,
⟨4481,0xcd109282380fa07b03681b00be05e02ec1700b2054829814009f04c821c0b6011,13,0x8308b224302228ddf187e186054f117b14d4008838c0e35⟩,
⟨4481,0x6f5f4d8100079836017c0bc05d82a414c0a004801e00b603a01b80c004001e,47,0x20fc48602461ed6377c53e0282131018605bf8dfa2158423888e8c86190a3254222837e00ee01d41ce118108ec3d5c4d089ca1e0c3d987b38f681bb22fd80110a2a181e35707c60f991f4c0aa489f11400e3038d44641146⟩,
⟨1168,0x1babd3604001e60f006c02f81780bb05c029814009604401e00b6037018008003e011,37,0x117c049a1ca02100490121832148978ddf12fc41ec6228ae315c83d5c4d089ca1ece231c7d68fda08fe45ec04311401f3245a401106560e3023208a30a2a181e37647b40f06⟩,
⟨1168,0x6eaf4d810007983c01b00be05e02ec1520a605002400f005b01d00dc060020,35,0x44a8502107c22fc11141c40f1c1218020c6ef8348153e0df82480a6a07b8021823f91810cac00885150c0f1ab83e647d30fad1fb445a4154913e22801c604641146⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1168,0xd3603cc1b00b105482980f0048,63,0x171010a006501b014d412f00730da811d81728a04192a25f82228dfa22fa4474643112a215642b078e090c22fe194c248117722e01b183a08d4c0e7e1d006a38d530e7238d438c08c822e60aa42b1861922963d5c4d0913e228045184e50f661ece3da06ec80221454303c46385921ab83e308b4878b⟩,
⟨4467,0x375610107083040c205b02080c004001f,15,0x1a9036804a31180121845d86d4141e282c71d0e3914243f688281169⟩,
⟨4481,0xd36092838211c08c03cc1b00be05e02ec1700a60500104040011,19,0x460032b042022fe41f46429081215642e485b914b228c3c187b40dd91454303c6d30d88⟩,
⟨4482,0xdd5e9b02020f306082f81780bb05802a414006102d810403e011,31,0x321c2100a5414d40934043117c08fe19586ef86531e3845cc2471140228c3da06ec80221454303c6ae0f991f5a3f688b48747056e0b4c3648a12⟩,
⟨4483,0xcd1099c49411807d03d81b40d805f02f01760b805902a414c0a0043810403e011,10,0x622917b153e29a804306561bbe194c01102b7⟩,
⟨4468,0x69b01e60d806082f81780bb0548298140078024010403e011,40,0xf1e45d08a8917e116e3dac50589881c7238e08c10f1c1218460c67411811eae26848a0114613943c187b38f681bb228a86078d5c1f323e987ed11690f1612403a382b71b4c362016986c9⟩,
⟨4468,0x34d80f306c03041780bb0548298140078024010403e011,35,0x2a98661044514161134043072b22fc195878e090c141e19306ef8e0619443790378917405a636206d306c9229645008a300221454303c7cc8fda22d21e2c3a382b7⟩,
⟨4481,0x3757a6c12504001e60e105e02e814009e04c818408203e01c00c0040011,14,0x469044d010610f02518b44228045180110a2a181e3e987ed1169⟩,
⟨4482,0x47007602000f8074022005,4,0x4040fe803200a9⟩,
⟨4481,0x1babd3609282000f307083601780ba05482800c204101f00dc03e011,32,0x16ba10fc60b116f21104194840907c20f6344454a0c6e010e11148c102d323023c186ae0fa609260b9c0430656228045187cc9169004428a860782b7⟩,
⟨4483,0x69b01b00c105f82e816e0b00548280132087,10,0x6888b2b0ab215606d20f57168816486ae0a6a⟩,
⟨4484,0x6eaf4d80f306c030417e0bc05d02c01520a002080dc03e011,18,0x8c08f1c1218377c8c180860cac45008a300221454303c7cc91690e8e0adc3788746⟩,
⟨4485,0xd3602e816c036,9,0xd820b9a16a82ef85b60d68193c329114b⟩,
⟨4484,0x34d80f306c030417e0bc0548298140078024010403e011,59,0x24c44a709660dc21b404c7048311801b504f48a041bf41114894911d01062a681d2089e06fc0ee4040007509221cac1ce0a0f230637a48c28f1c1218194c8c207460de23d5c4d09140228c3cd87a08f661ece00885150c0f118e35707cc8fa620a0415c8b4878b09201d1c15b9174⟩,
⟨932,0x1babd3603cc1820be05e02e81600a90530280130078024010403e011,37,0x97e05aa38e071b917319d00e9085b8f1c15344614329837e030806141dc808000ea013c054039c1eae26848a0114613943cd87a080221454303c4638d5c1f3245a43a382b7⟩,
⟨4467,0x69b01e60d805f02e81700b004c822006c028,8,0x2156156432091851ece37645150c0f⟩,
⟨4486,0x34d80f306c02f816e0b00548298140099,11,0x310c2ac8558153e3d5c7a085921ab829a85150c0f⟩,
⟨932,0x1a6c07983601820bc0548298140078024010403e011,36,0xda8126c16a8a0f141625f871d0e391c7038dc8c08f1c1218377c8c3047f0cac45cc53503a4230845d07ab89a1139428a860788c70b2435707ed11690f1612403a382b7⟩,
⟨4468,0x69b04940f306c030417c0b00548298142099,14,0x8558c450ab22a7c6ef8f1c18e629a87b38dd91454303c2c90d5c⟩,
⟨4481,0x1a6c08e04601e60d806082c01520a6050810403e011,22,0x418445113c32d478e0653030806141dc8080009e02a01ce11740e7845008a300221454303c3a382b7⟩,
⟨932,0x69b01e60d806082a414c078024010403e011,26,0x4311860cac377c329890c0410019005484450e8832e01d21181056e45008a300221454303c7cc8fa622d21e2c2480747⟩,
⟨4481,0x1d40c105e82e01600a9053024410e041,11,0x290883a10652146428084f8ae70e7632e068e0a65⟩,
⟨4484,0x1a6c12503cc1b00bc05482981480a004e01e0090010,40,0x1cee37e85f1091c053e0cfc56b8f1c14f4377c572055822dc30a8882112020fe41d060c90a42144428c8500ae71dca3cd87a08f661ece37642c90d5c09202994154913e228045185150c0f⟩,
⟨4487,0x69b036c11807982b01520a6020808003e019,12,0x1b4c19308c2864606c20df80fd83b922963d9c6ec8d5c⟩,
⟨4488,0xd3602d8158036,4,0x1b4c19308c2914b⟩,
⟨4462,0x34d80f306c030416c0a9053028013809903c012008201f,48,0xc041134363872814f025f856b916c17c40d1823f865623100cfc78e0ddf229626844e508c71fb445a43c58446088a34448b7108020e62bb0851107e152830dc8c211811eae1d1c6ae049014ca0aa41d2113e228045185150c0f⟩,
⟨4462,0x1a6c07983601820a9053028013809903c012008201f,21,0xb31230c45b883e8a94168830dc688918423020aa489f1140228c12406ae0a2a181e3d5c1d20747⟩,
⟨4462,0xd3603cc1b00c1054829814009c03c012008201f,41,0xc8616582cc453c044823102b4c8410361215a42ac85601fb230e0ee41ce116e1a224610223044516883c187b40dd91f3245a43c5874714ca460415483a4227c45008a304901ab828a86078f57⟩,
⟨4484,0x6eaf4d80f306082dc1600ac054829814009d048810403e019,43,0x9341410491090c108056b8a0f182e247071d0921186e3c704860ce80ab4194c59890b7214441cc8440361215a42ac85710ac03f6461c1d283b9168816487cc8fad22d21d1c53291811ab828a86078f57⟩,
⟨4484,0x6eaf4d80f306c030416e0b005602a414c0a004e824408201f,13,0xb3114a846181ce11841eae2d108a011461ab829945150c0f⟩,
⟨4484,0x3757a6c07983601820b705802a414c0a004e824408201f,28,0xc8c0d8453d01fb159a0e941dc907421560e70851909f0ab02b9c5b00d11230845008a30f671bb216486ae0f9922d229945150c0f⟩,
⟨3182,0x1a6c08c03cc1c20d805e02d815a0a904e810404001f,10,0x1b081fb0738195863711851a2236208a01146⟩,
⟨4487,0x1a6c08c03cc15204101b808003e019,3,0x7ec1b08656⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨671,0x69b01e60d806082a414c0a003c012008201f,44,0x15e2394853f8a4315ae2f881a310cc20e642f8840107e20f80e408c38656231031b814f833f08f43c704860ddf230845b87728f361f3245a43c5874714ca460415483a4227c45008a304901ab828a86078f57⟩,
⟨671,0x34d80f306c03041520a603c012008201f,19,0x7ec1b083b90ca60e7078e0bc5179c138014f82a907481d1c89f1140228c3e648b4878b⟩,
⟨831,0x1babd3608843f80f306c03001520a104e810407c019,35,0xefc3950bd114100aa450902d3095a12802db85aa1a22306464c0c33192e3d5c89f11401ecc37645150c0f1ab83f688b48c9222901ad03658e0e1c6a45181d803b9⟩,
⟨838,0x6eaf4d826607983601800b705802a414009d048810407c019,43,0x28203950a1216d612b456685b714f016a86bd0d111a380efc2ad116a14ca0b9c7b405921ab83f6864911480d681b2c7070e35228c41c084f912915340df80fd83b007723e648b48f411e6c28a86078f57⟩,
⟨52,0x34d80f306c02a414c078024010403e019,53,0x834077e12980398034009e0b4c07582a9068c0cfc85611290c8c2a688c2865306ce09981b1037e230e07ec1dc83b001500f707ab913e1e6c3d047b38dd9004428a86078d5c1f183e647ed11690f1612401f786cb1190383822284491c6a0a7c8a01146⟩,
⟨831,0xd3603cc1b00ba05c02c013208802080fc05001f,3,0x45cc23f86f1⟩,
⟨838,0xd3603cc1b00ba05802a4132036,12,0x15342a7c2ac91850ca63d5c79b0f410b2429a85150c0f⟩,
⟨932,0x1a6c10e85001e60d806002c01520a604c825812807802080f8070020,52,0x1cc02fa04c0811f15ae25f84f48a78178a37e81548a120c040b4c25684a00b6e16a85958d1115d82b9c89090a220e641fc83f0ae01eae2d104d0913e228027287790f411ecc3d9c0120022118e35708a406b40d96383871a914614d428a860790c3⟩,
⟨3182,0x3757a6c13303cc1b00c005c02c013a099048823811007802080f8070020,34,0x25691790b6e2fa02d50eb516d62d805b50ea1159a2b5456b907320fc44b88910a94071a2f147830f681454303c7ed11691924452035a06cb1c1c38d48a30c30⟩,
⟨4462,0x33f80f305c02c01520a604a022008203d,9,0x10a218362b9c68885aa0b6e1b6c7b30dd9⟩,
⟨3182,0x3757a6c07983601800b0054829813a09903c010407c020,29,0xddf18dc2a7c53d03a420f62a505e282a905a6128089f11401fb445a48b70c3014d428a860791480d681b2c6ae0656068c383871a9146⟩,
⟨4467,0xd36099849619007983441980b004401c00c0010,16,0x17d0260075a89041d4245a87ab89a113943da05150c0f055244f88a01146⟩,
⟨4467,0x1a6c12588a438c0f307483441980b0053026411c0880380180090010,25,0x9801ed62fa08a88e600f1e399408f8a9f1bbe45cc7ab89a113943bc87a08024004428a860782a9227c45008a31073⟩,
⟨52,0x1a6c07983601520a603c012008201f,60,0xbde45e430109b722e62dac5668ad515ae29e05958d111a382bb057390a220e641f883d912e224443201548a94071a0adc26784e018dc19588b70346067e30c0535039c0068452022286b4089238383658c921c6a0a7c7ab8b44227c45008a30f061454303c2c90d5c1fb445a43c58490⟩,
⟨671,0xd36092c43a1900c602c015809f044021c082021,15,0x2db05668ad514f60aa45959178196838387ab8b44227c45008a304e0⟩,
⟨671,0x34d80f306c02c01520a604f8264082021,36,0x99a0aa448e02be1e3824306740ddf19a0186071a829f1a22347057390bb214441cc83290ab20fe41f883e107b15c8138089f1140228c3d9c6ec8d5c14d42a785150c0f⟩,
⟨831,0xdd5e9b01e60d806082c01520a604f82640f0041,55,0xb4c15486c7093629dc53d86d4141e2e0c505897e1c74248871c8e381c6e1958674118819a03c704860d111a38377c573861821764288855908d20fe41f883d8ae418de1d1c8a58f57134244f88a0114613943d9c6ec88c71ab83f688b48a6a153c28a8607829f⟩,
⟨932,0x1babd3603cc1b00b0054829814009f04c81e008201d,47,0x45e86718f171706283c5c40a7b0148196c3788b2b0748344461b8d1c15ce4288846907d20fc41ec1c68ae41eae2d107830d5c1f4c3f688b48a6a153c0a7c64906b40d96114005480221454303c32b03461c1c38d419f9146⟩,
⟨671,0x6eaf4d80f306c02c01520a604c81e008201e,46,0x5058f0b225423544d41130042803607110597141e28482ee865b11b21284250006401080b4c1548c9b19382f081d2065608a00d182148e0e0d96324871a833f053e44f88a00f68004428a86078fa61fb445a423b1146⟩,
⟨831,0x1bd7d7a69b04960f306c028413e04101b808003a019,17,0xbcb077e0aa405d80781eae44f88a011461dca3bc80110a2a181e3e647d303b9⟩,
⟨932,0x1a6c08003cc1b00c00548298142078024010406e020,42,0x5e583bf071812a45078e22225e42c088e91221bf4262045b833f1eae26844e50f061ecc3d9c5150c0f1ab83e647d30fda22d20e7014f84900f16450046404500852327064d8c921c6a11d801a1146⟩,
⟨932,0xd3604001e60d806002a414c0a103c0120082020,60,0x17122cb075a0d631a222b045760ae7024029b43c791511ed626206fd110e223a427c85790ae21582a5854d0641230a194c1d20f57168826844e50f361e823d987b38dd9004800885150c0f1ab80df80fd83b907380a7c24811401f3245a43c58e0e1732327064d8c921c6a11d801a1146⟩,
⟨3182,0x8a419e0be05802bc14c096047022010e04f,5,0x828023e2e240120022⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨831,0x69b01e60d806002a414c0a103c0120082020,68,0x1ee8262050788b709540cfc8c28c45215c31b875a881214161f8022d80a0077e08185e58a6500d60de015485d90b2e12b4156849914240e9064d8b991eae268489f09ca1e0c3d9c7b40dd91ab83e987ed0476015000885150c0f06fc07ec1dc839c053e12408a00f9922d21e2c64908c80d681b2c7070450085238d401a1146⟩,
⟨789,0x1a6c0db03cc1b00c005482981100780300120082020,21,0x315077e0e307ab8a2a181e231c6ae0f991f4c45a41dc839c053e00d0248078b2280451871a833f⟩,
⟨789,0x1a6c0db03cc1b00c00548298110078024010406e020,35,0x45443c7885022d822e04c4115e116e02ec05a83151eae268477289ca1e0c3bc80110a2a181e23202148e3506c807ec1dc839c053e00d02481140228c3e648b4878b⟩,
⟨908,0xd3606d81e60d806002f81520a603c0120082020,30,0x16991720552299418a9185188a44f87b38dd91454303c6ae0fa61fb40df80fd83b907380a7c01a049022803e648b4878b0d96383871a9146⟩,
⟨932,0xdd5e9b03fc0f306c0300152098044810404001e,29,0x3bf094422745090084055a0b4c154804614ca07547ab913e004428a86078f991f4c3f688b4847607720e708a006cb08a010a471a9146⟩,
⟨908,0x69b01e60d806002f81520a603c0120082020,68,0x22f20ab46b188d905523980736820615a6047c5c1806b171229ec2d50b2c1a2234705760ae7074844c488e9091218c428889510ad215642bc85710ac07183d5c5a2113e1de43d040120d5c1f4c3f6805400221454303c1bf01fb07720e7014f849022803e648b4878b196811d822804290068452035a06cb1c1c38d48a3033f⟩,
⟨789,0x69b036c0f306c03001520a603c0120082020,33,0x646230a0c547b38dd91ab80df80fd8f991c1c299415482d309401bc41c603b907380a7c2480fda22d21e2c228042900681b2c71a913e228045185150c0f⟩,
⟨789,0x34d80f306c03001520a603c0120082020,36,0x1a222b9c56990a2215642b818a8a6505520b4c2500b9a0de20e3019f8450196810a43658c921c6a44f85150c0f1ab83f688b4847607720e7014f803409201e2c8a01146⟩,
⟨831,0xd36092836e0f306082c01520a604b024411001e,24,0x1d9411c45c18ce815ae2b4c5e50a771454303c8399091215e42dc8558d1c19a0344457390a2215c357023b1146⟩,
⟨908,0x7b82020ef07483981be0c7,4,0x1d683d1c78b8e6d⟩,
⟨932,0x1a6c12508a444219e08e04041e60e905f02c01580a6050027c12c08e0440080028011,21,0x640404111464a8b2c17120e302100b83023e2dfc7ab8b44228045187a08024004428a8607910e⟩,
⟨1186,0x1a6c11084401e60be05e02b013e08f0208080022008,20,0xc811140af8c95190c0b4c59606c714f60a088a58f57168845008a30f681bb200885150c0f⟩,
⟨932,0x69b0494229110870033c11c07983a41820bc05c02c01580a6050027c12c08e0440080028011,3,0xe906740cd0⟩,
⟨831,0x3757a6c0db83cc1b00c105802a414c088020808003c019,41,0x3bf22fa10a0667873d0748128802782a9067e33406888d1c15d82b9c85b9091214444a885590af215c42b07ab913e228035707c60fa608ec451805400221454303c1bf01fb07723e648b48747⟩,
⟨932,0x34d8100079836017c0bc054829811c08803c0120082020,64,0x5aa126c15486d41302462056b8a0f14101e3c688891b19c624808a88aec15ce2e0c7b5907422544284846898813d242ec85c10b9216e339c6740f57134244f84e50f66118e3f681bf01fb07723e648b4890c199e3c706ef8618067e0e7014f914009201e2c6ae0a2a181e37647b38747062a11d801a1146⟩,
⟨1186,0x3757a6c08083cc1820be05b02c01520a604f825811c08803c0104070020,37,0x49b05aa46201548d1115ae2b9c83990a12120423c36a0b83141625f85078922123838e471c0e371c743d5c4d0913e228045184e508c71ab83f688b4890c199e3c706ef8747⟩,
⟨4466,0xdd5e9b01820bd05802a414c0870308104040014,12,0xc80aa4222820a230232e07ab913e228045180110d5c⟩,
⟨932,0xd3603cc1b00be054829811c08803c0120082020,29,0x3a409440df80fd83b91f3245a48b9090c1bbe186019f84761ab837647b38747062a02a01ce029f006845008a3002209201e2c5150c0f⟩,
⟨932,0x69b01e60d805f02a414c08803c0120082020,53,0x97e1c7038dc67410ba21442b9c68886c705aa0b4c0b688350100013c1548a7714f60a081d2114b1eae268489f09ca118e3e307cc9169199e3c708b9090c1bbe186019f84761ab837647b38747062a02a01ce029f006845008a3002209201e2c5150c0f⟩,
⟨1186,0x1b7ed3607203880f306c032415209f0478220082031,14,0x16a8981055245c453b8a7f1eae268489f1140228c28a860788c7⟩,
⟨4467,0xd3609983e010007c03cc1dc0c905682a40f0070,10,0x6c80e82130225f87ab89a113943da046389e9⟩,
⟨831,0x34d80f306c02a414c08803c0120082020,79,0x1b8435f88220c0445cc40e88111b3c2b0408e04a20f1e45447b584a3131027a45020dfa1854444c89010cd183244a885f110b2142428885190a0213e2b9c3958d11141e334066c0cd20e8c1bc41d211721e3824306ef8618067e3d5c4d08ee513943d047b30f671bb200906ae0fda20ae11d805400221454303c1bf01fb07720e7014f8034092045008a30f9922d21e2c3a38315⟩,
⟨932,0x6c8f4d811807c83cc1b00c105802a414c09f02080e0062011,32,0x19ce024878e0cd0230a377c6918618214842ac8910d251a4837e86b98e3c13001b2416a82d31eae45184d089ca1ecc3d9c6ec80221454303c6ae0747⟩,
⟨1186,0x34d824a08c03e41e60f106c03041600a9053027c070011,24,0x124339c78e118819a0377c6918618214842ac8910d251a4837e86b98e3c228c3d987b38dd9004428a86078d5c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨4466,0x6eaf4d810007c83cc1b00c105f02c01520a604f8104040014,17,0xce7199e45c878e090c1bbe186085811221bf43d987b38dd91454303c6ae0747⟩,
⟨4467,0x1bab08083e41820710208064022005,11,0x1b5003f0a0b1e3838fc71c0a121f323f688b48747⟩,
⟨789,0x1a6c07983601520a603c0120082020,56,0x140830a82518c1d1e3824306888ddf2254334066a07440de2447889111721bf445cc4c004a2074826207b591510f1e0aa45368a65067e1d1c18a8f57134244f877289ca1ecc3d9c6ec8d5c1f323f688b48476015000885150c0f07720e7014f803409201e2c8a01146⟩,
⟨52,0xd3603cc1b00a905301e0090041,29,0xa4514ca377c15483bf12181d1c15703ad0760138018a839c053e11d801a0f57227c45008a30ef21e823d9c6ec8a2a181e35703c58490⟩,
⟨671,0xd3607003500f306c02f816e0b00548298080021,19,0x29941548ae7056034701ce0708230c138089f11401454303c6ae06a90d96383838c1146⟩,
⟨789,0x34d81c005f02dc1600a9043810003c010,13,0xa4c0e10299414902a9227c45006ae06a90d96383838c1146⟩,
⟨831,0x6eaf4d99fc07983041520a503c01680900380100074032011,27,0x8181a0044c05e216a802f8d110a020c0889f09ca1ab83e98032037a008c0f708a0114602e8013c7cc9169015200885150c0f⟩,
⟨832,0xdd5e9b33f8221079830415209c03c01680900370100074032011,31,0x219c178820604141b6c60c833f06f405d0023004f18540edc1ee0302227c45008a30ee513943d986ec8d5c1f323e988b480a900c800885150c0f⟩,
⟨789,0x1a6c13383cc1b00a9053027c0f0048,38,0x535039107380d0018a829f216e41fc85110ab215e42b88560cd4154218606ef865322803d9c6ec8a2a181e35703c5849011901aa48a406b40d96383865a042909261c6001a1146⟩,
⟨932,0x34d822110e03cc1b00a90530250112078024008002800c,35,0x8284570c191c702c446fd0d25131045787b48f6b22a21e3c5368f57134245004e50f061ecc3d9c6ec8a2a181e35703c5849011901aa43658e0e0e30451801a111d⟩,
⟨1186,0x4fe22905f02c015e0a604b0238110087,3,0x31b875a8812⟩,
⟨671,0x34d80f306c02dc1520a604f81e0090011,61,0x7600fc03a84251020617321a6c596002e0e100cfc68885011a382b9c1d2004f053e30a81ce10b721440d1885590ae2158335055086810c303d5c5a211401dca3d9c7b40dd91ab83e988b4878b0920324846406a922901ad03658e0e196802a418a80640852124c38c0034228c00885150c0f⟩,
⟨789,0x34d80d805f02c01520a6043810003c018,19,0x34703840ae72176428883f907e15c829a83820385073845006ae06a90d96383838c1146⟩,
⟨671,0x69b01e60d8054829813e0780240080032011,55,0xf2848188501c7037e845c098822bc3dac8a8878f14da2b9c1bd111e214005d0023033f06803d5c4d091401dca27287830ef21ecc3d9c6ae0f9922d21e2c24808c80d52452035a06cb196802a4214849307b80edc8c2829f1c1c1c6001a1146009e00885150c0f⟩,
⟨671,0x34d80f306c02a414c09f03c0120032011,5,0x2b0053e451838c0034⟩,
⟨789,0x1a6c06c02c01520a604f821c080018,19,0x4288573907e1a222b906680a6a0e080c541c2839c2280357035486cb1c1c1c608a30493⟩,
⟨831,0x1e60c105c02c015a0a90530270130088,9,0xc19185442805738d891a223b947b30dd9⟩,
⟨671,0xd3603cc1b00a9053027c0f0048,34,0x521107420ca428c8500ae71a381c205698ad219a00cfc53b8a6505240aa414f83dc062a32d02498f57227c45005150c0f1ab8124035486cb1c1c1c608a30034⟩,
⟨832,0xcd1046006e02000f8064022005,3,0xedc04303dc⟩,
⟨932,0x34d81a908c03cc17c0b8058010003e019,24,0xc8246141a0029009c01c2085d10ab2144427c7b38dd9004428a86078cb8088a11248a006a90d96383838c1146⟩,
⟨3182,0x3757a6c13f09984961f807983c01b00c105c02000f004501c80b4048011,22,0x6f90a0b12fc1b3c04487600ec21f807508f57134227287b38f68004428a860788c720a045a434d86a4⟩,
⟨3182,0x1babd3609984961f807983c01c00d806082e010007802280e405a024010007c022008,18,0x482098005c60b980b0025f102431b87ab89a113943da07c6116900ca00885150c0f⟩,
⟨4466,0x1a6c08083cc1e20e906082a40f0048,9,0x11511ed61e3c4c40d631c783d5c4d089ca⟩,
⟨3182,0x69b01e60d805f02a414c08803c0120032011,66,0x45b898010aa0b981bd016002e806280b7805f18dc45c850907110e24447485b90ab0c9200b88c2865300ca0d0002782ac1eae26844e50f061ece3da06ec8f8c07de232065c04450892450035483dc015000885150c0f15d814042d50d1115ce0e9023b029f1f3245a43c584901ab8452035a06cb1c1c1c6001a1146⟩,
⟨4473,0x9fc1de0d1,3,0x20b075a8812⟩,
⟨4484,0x11087f83f01ee0f407782000f307783a41b00d105f02e013c091,16,0x1d682fb45f08be21cee37e87728f061de43cd86078f411ecc3d9c7b40ece⟩,
⟨4486,0xb802000fa07103701a00a002d,2,0x41885c4⟩,
⟨932,0x34d80f306c02f81520a604401e0090019,74,0x8a8878f1ed645b04c0097e230c28488c20a0b1c222dac6be8ece10902b3456a8ad7135841d08951106223e44045c3112f221643cc85d90b8217242dc3840a7805200aa463705aa1af425ec6888aec15ce3d5c4d0913e13943d987b40a2a181e231c81b0c9222901ad065c04450892450035486cb1c1c1c601d20476053e451801a04901f3245a43c58d5c⟩,
⟨932,0x1a6c079836017c0a905301e0090019,52,0x183230cc58887081a4a42dc8560988153419247b591850ca645441a002ac0f1e0aa45348a6d14ca0e907ab89a1227c272879b0f411ecc3d9c6ec80221454303c6ae0f9922d21e2c2480c92197011142248476053e450035486cb1c1c1c608a30034⟩,
⟨932,0xd3603cc1b00be05482980f0048,22,0x590870818601c101ce03a41688303c6ae0490197011142248476053e450035486cb1c1c1c608a30034⟩,
⟨3182,0xe083601700a004e826412408a,2,0x5908c30⟩,
⟨2772,0xd3604601e60b005482980f006102d00e0032016,3,0x2b501d69146⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨4489,0x1ac7d3607e01e60d806082e00f0060,11,0x38e06fd0903131045787b58f57134227287b30f67⟩,
⟨4490,0x34d81c1079836015e0a905302800f0048,64,0x197823ec750890419943ad44c40e65158245b0576011c14da1e3c8a8918915a80edc1b08c4e230a377c5d08da71b483d5c4d089ca1e0c3bc87b40024004428a87cc91690f16124046406a90d9638381d2107621e642dc850911f217243f485d839c18dc11142248476053e1c6001a0d5c181e2d108a01146⟩,
⟨4490,0x1a6c0e083cc1b00a905302800f0048,39,0x19188c2834005580aa45348a6515ce3444595918a073831b885090ab217242dc7ab8b44227c3d9c6ec80221454303c6ae0f9922d21e2c2480e0e088a112423b029f0e3000d08a01146⟩,
⟨4491,0x34d817008083cc1820b705802b41520a604e826c11207f03c012006c02f,40,0xbf80b3c2f589a813002d488b9097b16cc348c7b58c18213e42b88a88a9a0c8c1e3c1548a6914da29947ab89a1227c45008a309ca1e6c3d047b30f671bb228a86078d5c197028483298d11⟩,
⟨4491,0xdebe9b02020f305f82c01520a605001fc0f004802000d803e019,65,0x2e00cc1d883f002f110241234245849109f4092c0ba817404bc013c15602a9159a29e81bf0a9a16cc427c2ab86fd15ce462c68885d91af436908c286531eae0c0889f09ca1e6c3d047b30f681bb216486ae0f991f5a40d864908c822901ad065c04450892450035486cb1c1c1c608a306f1015000885150c0f⟩,
⟨4492,0x69b01e60d805b82a414c0a004401e0090019,59,0x24104c40be222d81e3c8a8918914e8448015490a2010e2d9857385571a2235e837e8da41eae268489f09ca1ecc37640110a2a181e164864911480d682b501db83612316283c71287092314357065c04450892450035486cb1c1c0e9023b029f11901c6001a114609203e648b4878b⟩,
⟨4493,0x6b1f4d810107983040f0060,8,0x1c70240c4c4115e1ed63d5c4d089ca⟩,
⟨4494,0x1ac6cbb099849614e07d03841920c705e02e01600a9053028013a08804381fc0e201f,14,0x12f82a904b41f8c521882209161f8075088111d6a2b043c08e80⟩,
⟨4495,0x668823003700f8064022005,2,0x1a002ac⟩,
⟨4492,0x34d80f306c02a414c0a004401e0090019,62,0x5788e52219c43085200a43231c25f871b8e80120826208b60ddf23183d5c4d08ee513943c1879b0f68118e400064906b40f1e45448c68ad4076e0d8446402a9231e462c5078e250e1246286ae0cb8088a112435486cb1c1c1c601d20034092011d814f8f9922d21e2c0110a2a181e44f88a01146⟩,
⟨2772,0x1a6c07983601520a605001e0090019,34,0x536918c0f1e45448c68ad4076e0d848c58a2a181e3e648b488c8141e3894384918a1ab832e0222844908ec0a7c8a0049007481aa43658e0e0e30451801a078b⟩,
⟨4491,0x1a6c07983601520a605001e00c0048,62,0x2fc05c405980b98505916a1c7224104bf098822d81e3c8a8918d1eae26844e50f68118e40d88b4878b1424377c83985aa198642c483d8e2523060e908a406b412f645c857610a220fc2a506180a6a07382b505150c0f0e1246286ae0cb8088a112423b029f2280124035486cb1c1c1c608a30034⟩,
⟨4492,0x4cc24b0b803e810007103601a005a011,3,0x17e016602e6⟩,
⟨4493,0xd3609984962000fe07b032017e0b804041fc0f807983c01c00bc05802b014009d04702200fe078034017807c037,32,0x1c2235f45b58ad5159a0aa48c605c0126219644c70f1b12fc27a47ab89a1227c45004e50f361e823d987b408c7192428482d511480d681b2c7071146⟩,
⟨2772,0xd3603cc1b00a905302800f0048,87,0x1f7407b0ad501e00aa44a7118c125a171032c8f6c130045787b591510f1e282c8b60df2231a1244491918b22e425ec2d50ba115d8330c66290a220e642c483f107b227244b8891110a1bbe2a501c6918318600d18535039c15a8283c7128a120e1246284c789a11eae44f84e50f061ece3da00110a2a181e357081b105722d21e2c2480c9222901ad065c0445089211d814f91400d521b2c7070718228c00d037883a4⟩,
⟨52,0x69b01e60d805482980f0048,46,0x54d0a691830155c6888d7a1b4846143298340073830cc636029009c02b501d20cb8088a112423b029f22901aa435a0e0e0d96324838c003409203e648b4878b1ab816487ab9140228c3cd87a08f661bb200885150c0f⟩,
⟨671,0x34d821c07983c01b00c805c02a00f0048,15,0x26207b58df622a235083c78f571342272879b0f411ecc3d9c87f911d⟩,
⟨932,0xce8092c2300b704b821c052011,10,0xba02b0076802a01ce0a9f06fc45000280022⟩,
⟨1168,0x6f5f4d826612587e03c019a07983601820b804c01e0052011,56,0x11e23ad43ef87e01c6e019864f897e00be24102c4085507b024c445b8f6b131c26204f48df612f60de80ba0193008c031c15803b401500e707ab8b44134245004e50f061e6c3d047b30f671ed0231c06b8c92119001400110a2a181e0b2435a06cb1c1c45187cc8fc0⟩,
⟨1168,0xdebe9b04cc24b079836016e0a603c0120080011,37,0xdc80e1018dc66a0c93053e30c061d0aa8182a1c10248111d216e43f483f9082215642bc856064607481a046f10f061ece37645150c0f0ad800d064906a91c1c1b2c8a30f99⟩,
⟨1931,0x1bd7034819406002d0120030010005,5,0x33a042800b84a18765⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1168,0x6f5f4d826612583cc1b00a603c0120080011,58,0x4f18a6b1bfa0e701c282b009c038e0482078f04ba0b048a889e902c205a87b5898e05cc249849887890f1601942cb85100116064c0460580230a12407e00f8c131e26847ab913e2280272879b0f411ed0231c06b82e700a000885150c0f059215b001a06b40d5238383659146⟩,
⟨2531,0x11104001fc0fa07203881a00a0030,7,0x24e44a485fa0bf040d07c50f86⟩,
⟨2772,0xdeb69b04cc24b0fc03e41e60d80648304052011,47,0x165c12f0065085205a803982b413c60b041730904141c26105050e381c802848748097b1be437e86fb09a1227c45007b30f671ed03db84e188c713940b9c02800221454303c16486b40d9638388a311681e9a45a47ab8dfd⟩,
⟨692,0x34d824b08801c40c2050014804401e005,16,0xb2e0978032842902d40ad089f114005ce014016486b40d9638381609146⟩,
⟨3267,0x1b5007981c40d2029,6,0x49885880b1a3cd87a088c7⟩,
⟨692,0x37ada6c133092c2020f90798304052011,34,0x15a007313c6330c16082e61208282850709841c7038fc7200e3c14243da00110a2a181e3db84e188c713940b2435a06cb1c1c45187a6898e22d045a44d08f57⟩,
⟨4466,0x358c266125878033410007983841b00ba05002280c004c,7,0x23c475a87df0fc03c187b40c92⟩,
⟨4490,0x1a6c12588c41e60d806482e0132040,9,0x38d14d61c107830a2a181e32487071146⟩,
⟨4491,0xd9169b04cc24b0f00668252100079836018209801c0090022008,29,0x66005245c864f8762120821541ec037a008c05d07cb8fbe1f762d106490e0e1ed622dc4640f06015000885150c0f05600e708a01146⟩,
⟨4493,0xd1f03c41820b1,3,0x35e86d10d84⟩,
⟨1168,0x34d826612583cc1b00a603c0120080011,62,0x6d68eb51af41f806c707fc1b7a36f88c68e5215803a084c20cc312f6064c8c583b40738462815a10fd2228433085f10862242448088f112215a81e3c8a88dfd1ed626384f30f4d22d045a424806a91eae26848a00ee51e6c3da07b708c701ae01400110a2a181e0b242b600340d681b2c7071146⟩,
⟨2772,0x133092c2000fa07c83d81e80f107203601a80c905c02c015e087,16,0x1d6a1f806d687fc1ca436f86de8ac02228433085f1120223c3a406fd0e82⟩,
⟨4494,0x1bd703c01c80e006a024010407803001680a4022005,11,0x1e2429309430116065010a0fc001ae01402c08065⟩,
⟨2772,0x6dfb4d826612584001e60d805c02bc0f00700240104052011,60,0xe6a12947eb8a0a04223ac84d40e52141c3b105600e242228433085f112f1b463684890111e223a2b507480dfa13cc45a48c700650b2e173c2f60ee51e6c3d987b389c31394035c0110a2a181e0b2435a06cb1c1c16043a39178228c3a083c791511ed63d307b409841eae26847b708c7⟩,
⟨4496,0x65d818004402080f007003001780900400140088030010005,8,0x2063e047c38fd5004a00a401202e7⟩,
⟨4496,0xdeb6ea76439a2133092c2000fa07b03d01e20e406c03501920b805902b410e07802080e006002f0120080022008,40,0xfac20a861a0eb5102411143f0006400cc464036a0a0a067c385460c8d1616e4360c6de8d8e1ca41da06c80ac02228433089510d6217c448088f0e901bf427988b4913e004432483a38e82⟩,
⟨2772,0x1b7ed36099849610007983601700a603c01c0090011,63,0x37d84f3111d140642b485587df0c8c019836a03a402be12808c282700a3414404bd808b03283f687e00f991f1846402ec8d7a15a81e3c8a88f6b13083d307ab89a122803b9479b0f661ece3da06ec8f6e1386231c4e500d7192401400110a2a181e0b2435a06cb1c1c16042b600340e8e45e02481146⟩,
⟨4496,0x34d824b0db04601e60b805300d8052011,9,0x646074846147b38dd91454303c7071146⟩,
⟨2772,0xd36099849610007983601700a603c01c0090011,31,0x46382cb85cf0a204640858008b22443f007cc8dfa22d227a48b40ad4134227287b30f67004428a860782c90d681b2c70711460b0212402b60034⟩,
⟨4494,0x69b01e6071028010407403001700a4040011,24,0xb1a24ac0ca05c01f78083c7c50f881f0e05a803285970b9e268489f1140228c272806b82e700a000885150c0f⟩,
⟨4497,0x9401c80e206a028010406002f0148080022005,11,0x3e280b6092b04e016202c6808b0328035c0280581⟩,
⟨4498,0xd3609984960f30388104052011,33,0x450020601902248fd61f143e0001b8fbc1f7c3ee88c8918e05cc268489f114013943da001202e700a000885150c0f05921ad03658e0e0b021d1c8bc1146⟩,
⟨4499,0x69b025210107983000f007002080e0060020,17,0xf631414261025289e622d03f588b48fbc1f803d5c4d08f6e1386231c4e50a12⟩,
⟨4496,0x34d824b07983a01b00b805302000f004101780a404e011,17,0x111d215637d88c809e61f2a45a47eb0fda092c14682880f661ece231c8bc1146⟩,
⟨2772,0x34d826612583cc1b00b805301e0090011,35,0x3f5410780650942165c2e7919012861e24293097b011606508c98a1215a826844e500d700a000885150c0f05921ad03658e0e0b021d1c8bc1146232412402b60034⟩,
⟨4496,0x69b049614108083cc1b00b904801e00e0041,29,0x3d8077e03ac1ce0f1d18f222dc4c209e61e9a45a07ca91691fac3f687ab89a122803c180110a2a181e3db846386cb119038388a30747⟩,
⟨4496,0x69b049610107983601720780380104052011,20,0xa34173c25304a12320022c8c98a12004428a860782e705921ad03658e0e0b021d1c8bc1146⟩,
⟨4499,0x1a6c0a0030010004101c00c004e020,4,0xa34173c25304a1⟩,
⟨4496,0x34d826612585002500f306c02e40f004802080bc052011,75,0x20b448103bf197a3ad44090ec41d040f603ef87e021fa44503c7816b00cc44b48960f9922a2365c0128a0522d222dc7b58a0b085211141ce097e13cc262036a0450067431dc6f184a0230a16a828d05100b5a3d5c8a00f061ed0231c46411480e8e45e06fe119012f61d943c48526011616044d089ca2324065006b8050004428a860782c90d681b2c7071146⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨4496,0x1a6c133092c28012807983601720780240104052011,36,0x20600d87c20f8a0424019425005970b9e46404a187890a4c022c0ca09a1227c45004e5002401ae0fbc1738050004428a860782c90d681b2c70705810e8e45e08a31192⟩,
⟨4500,0x1a6c12584a41e60b903c0104070011,29,0x42900f002181ce118518f2378c45b89e61e9a3e5c7d091691f7c3eec7e00f5722803b947830ef2004428a860788c7119038388bc1146⟩,
⟨120,0x1a6c133092c1e60d805301e0090011,36,0x85201e0043039c230a31e46f188b713cc3d347ca8fa122d23f587ea8fda2320465056a11780b0212407ab91401dca3c1877900221454303c463856c006823207071146⟩,
⟨1168,0xda869b049620909404601f20f305c8104052020,29,0x319128a0db049885cf032805d006000c7018802a00e1039c230a31e46f191401e6c3d0446380d7004428a86078e0e0b0215e83659146⟩,
⟨2772,0xdbf6bd34d824b09404601f20f306c032417009102080a4040019,34,0x6bd0bd917b62a308908bd1130837d81df8cc312f60f600ca017e015007088a00f661ece3db846380d7004428a860786b41c1c16042bd06cb228c26384d08f57⟩,
⟨4496,0x1a6c0a083cc18007d0388104074029013808002800c,25,0x94e12620c44288851a0a20165c10a86d41e6c3d0446380d7004428a860785810af43f544c7116822d23f684d08f57⟩,
⟨1168,0xd36099849614107c83cc1b00c90488104052020,68,0xb80165c49c851b0bf417e041e0a0e12083dd079006af141446400270052130803740c98a121d2025ec6fd0df622440e345e2839c15a812408a00f661ece3da07b709c3118e272806b8022192438382c087470af41b2c7ea90441fa83ef07ca8fd620663f5c4c71168134222dc7a691691fb43d5c46411461e0c29985150c0f⟩,
⟨1168,0x69b04cc24b0a083cc1b009103c0120082029,66,0x4a489310bf8144428d8597042a1b500270a0a130803740c98f2014243a404bd8dfa1bec44881c68c7912080e7026783b009c01240533078f22a23dac4c709e61e9a45a08198fbc22d23f5c7eb0fd51fb43d5c4d091401e0c3cd87a08f661ece3db84e188c71394035c0110a2a181e324870705810e8e15e83659146⟩,
⟨2772,0x1a6c07983601920ba0530280132036,11,0x42ac83d864615502a7c63b91851ece37645150c0f⟩,
⟨4496,0x7c83d81e80e806d03601740a004d8264110087,4,0x224437d81c68c79⟩,
⟨4501,0x68fb3a026612583cc1d00e106c03401920b0050026410e010,16,0x154a2b908b8907d219c43088390a4022d43c187b40c9214c80aa489f1140⟩,
⟨4502,0x1a6c133092c1e60d805002640f00690300120052010,34,0x6bd0bd917b646545f4878f12fc454466189041ed626384c409e9232025ec7ab89a113943c187b30f67118e324835a06cb1c1c29905150c0f055244f88a01146⟩,
⟨4501,0xd36099849612807983a01b00a603c0120082021,60,0x12fc17005ed82140bb2165c2e78931232a14402710e8015a81e3c8a8916912083dac4c709e6131027a48c80f57134227287830f361e823d987b38f68118e324835a0e0e14c80aa489f00dd009c064c8cb039c07601d1c8a004cf09c001e006b857a0d9645182c0856c006800885150c0f⟩,
⟨4503,0x69b01f00f307801e00cc03c01800b404800c,14,0x2e00214126245a44c7097e13cc27a47ab89a113943cd87a088c7⟩,
⟨4504,0xd36092c2800f307803841b00a004c82200f006602080f007003701800b404800c,32,0xb88261010a116813fc2838507865b0bde3c807908a121bf444881c68c79232e3d5c4d08f061ecc3d9c5150c0f1edc270c46389ca192438388a30747⟩,
⟨4504,0xd36099849614007983a41c20d806482bc14009903c01980c004101e00e006e030016809002000c,42,0x78f0a0b22e417042de9081042824c487f107022d23dac4c70a4022d427984c409e917b63a408cc0e801eae2d104d089ca1e0c3cd87a08f68118e324835a06cb1c1c29905150c0f055244f88a01146⟩,
⟨4504,0x34d826612585002500f307483601920a605002640f00680300104052010,36,0x42817004c28e9022d2249879689881e9a24108cc05d90b2e173c28804e215a8263c4d08f5713943cd87a086b41c1c0374027019301ae15e836591460b0200885150c0f⟩,
⟨4501,0x69b04cc24b09403cc1b00a603c0120082021,40,0x1e9037e86a1112222080e3463c89881ed645443c79198232a4658532039c099e0ec02700f57134227287830f361e823d987b38a2a181e3248707074709200aa403c113e228045182b60034⟩,
⟨4504,0x8003e41ec0f406d03601740a004d8264110087,4,0x224437e81c68c79⟩,
⟨4505,0xd3605002500f306c03001740a604d82440f00680240104074020,49,0x31e1294147810a04a00b2e173c498851009c42b503c7915122d23dac4c709e6131027a48cc0bc514240e708c98053009c01480ea80dd03263d5c4d09140228c27287830f361e823d987b388c701ae00885150c0f0b0215e82b60034⟩,
⟨4506,0x34d9a3e0a003fc1e20e806c03241800a6050024410e04101c00c005c020,9,0xb8a15181bc46d90bdb14f012802ec85cf⟩,
⟨4507,0x1babd3668f828010007983c41d00d8064830014c0a004d824410206102080e0060020,21,0x112e1c2a29006c58d9717b216a82d6919a141e282c395872a1e0c3d987b4114814cc28a86078be3⟩,
⟨4508,0x1a6c0a0030010004101c00dc060020,4,0xbba173c25304a1⟩,
⟨4502,0xd36099849612807c03cc1b00a604c81e0090041,37,0x119b1424467056a1196178a1ad02c0857a12f627984bf0cc3131c27a48cc919509201d1c1548078227c450070706cb228c32482b60034118e1e3c8a88f6b131026844e50f57⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨4502,0x69b04cc24b09403e01e60d805301e0090041,66,0x8968a8c140a2f642d506d40b6e1b6c5e884a0077e041050903d806f4464c0bf01740180031c05401c2073846583c7897e1f3245446619169116e3dac4c709e6131027a47ab89a113943c1801200221454303c46383ef1190452035a05810af425ec8cc9195092015b001a0747055201e089f11401c1c1b2c8a30c92⟩,
⟨4507,0x4cc24b0fc83cc1d00d80648280122087,18,0x3fb0ace15802f803f00ea11d6a29fc529117114cc3da083a9122217c44788661120⟩,
⟨4509,0x1ac7d36092c3f814007981a40cc041014809c040019,39,0x16a850286d40b6e1b6c250010406f405f80ba0f99130045a42c8095c1ed6263c4d08f5713943cd87a0802407de452035a0e0e038402a00110a2a181e28488c987470b0215e83659146⟩,
⟨4509,0x69b04cc24b0a004a01f20f306c02440d204802080a4040019,53,0x3d802fc22dc7cc8f4d1414282c78587fb0ff82b003950be0077e1f807508bd11d6a466c5290a660f1e45448ce90cc2254448088f0ef41424464c06000c7015007087ab91401e0c3d9c7b400221454303c4e188c7139423202c087470af41b2c8a3097b⟩,
⟨4501,0x34d826612584a01e60d805301e0090041,26,0x8c80bc514c80e708ce919612f646648ca8f061ecc3d9c5150c0f19241b2c707074709200aa403c113e228045182b60034⟩,
⟨4502,0x19d007c83d81e80e806d036017409b04c8244110087,2,0x8c80bc5⟩,
⟨4505,0x6f5b75214008083e41c20c002080e0060020,4,0x141412947900a12⟩,
⟨4509,0xd36050022c0c00400158082038018008002e006,6,0x88047c0b9e467025304a1⟩,
⟨4510,0x1a6c08003e41e60c905d029812c036,9,0x111d215637cc3230de3230a3d987b38dd9⟩,
⟨4511,0x37ada6c125882428011807c83cc1b00c90530260082029,39,0x26c2500450085206108cf119910d20efc42a83d806f40df80bf0174076002a00e1039c228000885150c0f1386231c4e506b41c1c16043a3857a0d9622dc7a691691eae23208a30f06⟩,
⟨1168,0x1a6c133092c1e60d805301e0090041,50,0x2f786d40cb628285070f201e422410267919c1424466056a0bc5233e29983c791511ed627987a68f9722d23ef87dd8fc0232a12402bd07470b023d5c7830f661ece28a860789c3118e27282b6003419241b2c70702a900f044f88a01146⟩,
⟨2704,0x1c80e203601a80cf0660324122087,2,0x5f08a90⟩,
⟨4501,0x9984961c80e203e81b00d40660324122087,3,0x2a4075a8ea1⟩,
⟨4511,0xce8092c1b00cf06683241700a6050024410e018,15,0x41cc83f0ace07202d84222844908ec28f05608a79073845005330be0⟩,
⟨4512,0xdeb6ea41fc0fc04001c80e206a034013c09a03801b80c0052005,17,0x4e8129c249c2710fbc00b240c88189030032417e03f988221414283806b87e3⟩,
⟨4490,0x1baad3609984960fe07e03cc1e00e006c02e014c091040012008003801b80c0052021,47,0x1fc449885f809c440d87e011a00fc61f804088eb5233e465486710c223140e703c783ad22a2330c4820f6b130826387a691681eae26848a00ee51e6c3d047b40f6e1386231c4e500d7004428a86078bcf0d5238383659146⟩,
⟨4512,0x6f5f4d807d034013407403801b80c0052005,10,0x10a05bf0b72165c288004e01ba064c06b8fc0⟩,
⟨4507,0x1a6c133092c1f20f307803601700a004881a4090029,18,0x4c005901ed645443c7919b1bec25ec4c789a11eae272879b0f411ecc3d9c5150c0f⟩,
⟨4490,0xd36099849610107c83cc1b00a8053024409004001c00dc060021,48,0x1520467c6a11104219c43081c691961d6a01843f00053009c01640ea91a00326466c7e00a0b22d2462871c0e3f1c8038f05090ee51e0c3cd87a08f661ece3da006b856c004428a86078c9222901ad05e78dfd0d5238383659146⟩,
⟨4490,0x69b04cc24b07c83cc1b00a8053024409004001c00dc060021,17,0x7071640447c88e8dfa231437f47ab8b441e0c3d987b38bcf0d5238383659146⟩,
⟨4511,0x34d81f908003681820ba05c0280122040,6,0x3838b20223e44747ab8b44⟩,
⟨4512,0x69b04cc24b08003cc1b00c905c02c0122040,30,0x6498cd2166432e038607092176420483a1070149c2f808ca90cb217e1c1c7ab8b441dca3c187b40c92179e1aa470706cb228c29985150c0f⟩,
⟨4513,0xd1f0304162091,3,0x35e85ed0bd8⟩,
⟨4466,0x1bd7da86c8b4d826612584001e60d8064810007003701800a4042010,44,0x22e4420487f006f20e029003c5916a1d00165c48209310326030c1d680c703840e7063c11a016883c1879b0f411ed0231c06b802219242f3c8d086a90d681b2c7070f6b1f8029985150c0f055244f88a01146⟩,
⟨4514,0xd36092c2020f807983040f003801800a4042019,22,0x4bf0e37198624100c983ad0384451806b80221454303c4c409ca131c27a44d08f571f8045a44f308c7⟩,
⟨4466,0xd3609984960f306c02980f004801c00dc060021,49,0x6fb20fa42048391070149c2f808ca90ce21840e3463c039c234445c8533078f22a245a47b5898e13cc26204f4918a1eae268477289ca1e0c3da05150c0f118e15b001a0c92179e46843548490055201e089f11400d681b2c7071146⟩,
⟨4490,0xd36099849610107983601820b804881e009003801800a4042019,18,0x8b48fc01e9a064c482119b1c7038f08d103ad03843d5c06b80221454303c5e79146⟩,
⟨4514,0xce8092c1ec0d806082dc1640a6048821c06c018,9,0x10ab20f619181c88a9f14c80e708a00de2⟩,
⟨4466,0x69b04cc24b079836014c07802400e0060021,30,0x8a891890f1e467c8d0118a075a46886f1118522e43c187b38dd91454303c2b60034179e46843548490055201e089f11400d681b2c7071146⟩,
⟨4490,0x1a6c12583cc1b00c10530244072029,10,0x8c291a20b000ed07b38dd91454303c7071146⟩,
⟨4514,0x69b04cc24b08003cc1b009904881e0090040,24,0x22a23dac3c78988234046607ab89a113943c187b30f6719242f3c8d086b418f01aa470706cb228c29905150c0f⟩,
⟨4502,0x34d81e808083cc1b00c806082e815009b04c82440f0048,19,0x35088cb0e3c13103dac8a8878f1eae45184d089ca1e0c3cd87a08f661ece29905150c0f⟩,
⟨4514,0x69b04cc24b079836015009904881e0090040,29,0x6fb20fa42048391070149c2f808ca91962344441086710c2071a299063c0ee51e0c3da05150c0f19242f3c8d086a90d681b2c7071146⟩,
⟨4515,0x1a6c03880e8062029,3,0x165c2b70570⟩,
⟨4516,0x6c8f4d810106081e00e4070,5,0xe3c130026207ab89a1⟩,
⟨4517,0x69b02020f306081e00e0060,9,0x97e1c6e38e048211a41eae26844e508c7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4512,0xd9169b04cc24b07983600f00700300120080010,46,0x6498c9e19781c3047e919517d642ec84090fe219c43084bf107420e029006fe916a1d004680533078f22a224107b58f5713423b944e50f061ed028a860788c719242f3c8d082a9227c450035a11a50d5238383659146⟩,
⟨4466,0x1a6c133092c1e60d805301e0090021,30,0x8cf8dfa1bfa26208d011a523460eb48b90f57134227287830f661ece2f3c8c506a91c1c1b2c2b6039c234412401548078227c00d08a01146⟩,
⟨4518,0x34d810007c83cc1b00c105d0280122040,6,0x8cf8dfa1e0c3d987b38dfd⟩,
⟨4519,0x1b23d3603cc1b00ba05002440f004001d00e0052008,20,0x326468c2c811a4234c3f008b489881e9a263c4d08f5713943cd87a080d7004428a860786a9⟩,
⟨4507,0xd9169b04cc24b08083e41e60d8060826012207102400e0052020,25,0x1861f2e0f607df0904032638e08cd8dfd01ae2f3c0e100a8073845000110a2a181e22dc4640f06136e468c3659146⟩,
⟨4520,0x1a6c07c03cc0f007101c00c0052008,14,0xc98fc0198645a44c709e613d23d5c4d088c701ae00885150c0f⟩,
⟨4507,0x34d826612583cc1b009804881e00e204802000e0052020,13,0x119b234c46a08d191a703840e708a00bcf0d5238383659146⟩,
⟨120,0xd3609984960f306c02980f0048,40,0x1c7846984c209e622d045a47cc818607b046808cd88b7234e45c805401c2073846888c50bcf0d52124015480781c1c23203658f57134244f88a011461e0c00885150c0f1edc231c2b60034⟩,
⟨1168,0x69b02020f307083040f0070,7,0x25f871b8e381eae26844e508c7⟩,
⟨4466,0x6eaf58d9a20fe07c02000f307883a01c20c104c02440d806503081100820380120080010005,18,0x3604450fbe28105ee0e1714161c8c01708a4113c02a0023039c1f3241408b48bdd⟩,
⟨4490,0x19107983a01b00c90500264110087,8,0x154a45c457210cb20fa42f88391071⟩,
⟨4490,0x3cc1d00e106c03401920b00500264122087,9,0xae4210029e88670ad7054646281738a66⟩,
⟨4466,0x6eaf6a1ac6ce804001e60f107083601a00c9060824410e06102080c0052008,25,0x3ad22e40e708c509430eca44548968931151814984bd818f03283cd87a088c701ae00882c08fc022d22f448a00bdd⟩,
⟨4507,0x6eaf34410007d03d01d80e106c030414009104382040c2041010006002800c,15,0x42001c8112e088a38541030a0b11a41ca836a8fa622d231e01ce020a⟩,
⟨4512,0x37579a208003cc1c20d805e02e0140091043810407a018,7,0x420089703901408111436a0450⟩,
⟨4521,0x6eaf4d81c108003cc1b00bc05c028013206101e008002800c,12,0x8ba0818222912a18dc42e05a21140228c303c7d31169⟩,
⟨4466,0x1babda86b1b4d810007983c41c20d806803241820910308104060029,37,0x21e0fbe3ac84d40a0b2336234841f04a3093e1bc467411a9234008282668c780738014c027005900a445c85ee8a6617a245008a30f661ed000885150c0f0b023f687fc9169⟩,
⟨4507,0xd6369b023c1100708360182099043818408203a014809c02200d,14,0x41d816c049809c028d0a9e06fc165c0340065228c014001102be⟩,
⟨4521,0x1bd7d3601a40ca03a018009c0480200088030010005,5,0x59704e01e2c0af8f8c⟩,
⟨4507,0x6b1b4d826607c03cc1c20d806483040f00700308104074029,44,0x2d820d413801860b2e466c0348065235224c4293008b01200af802802a922e43f007d68f991f183a088b4898e12fc27984f48f57134244f88a0114613943cd87a08f68118e035c0110a2a181e16042bd0490⟩,
⟨4522,0x37af9a207082600c2041014804401c005,8,0x106a01180b60f991f18160402802be⟩,
⟨4522,0xd3603f01e60e104c018408203a01780a404e011,36,0x632253831109311faa3f504c704a30da845a0505116923541444138051a0a203d5c4d08f361e8237644e188c71394035c2c0857a057c02a01ce1140228c00885150c0f⟩,
⟨4522,0x358da6c0fe04001e60e106082600c204101d00a402200d,43,0x44023e05dd06f4128c03a80461fac3e5c7c68a0a1f783ef87dd0fc0031e46a87098cbc197011142cb87df00c801940330f661ed000904e188c71394035c2c0857a00a000885150c0f057c0e708a01146⟩,
⟨4523,0xcd108541c209804801840700300100030010005,6,0x41a816a008c3e287cb913e⟩,
⟨4524,0x6b1b4d81fc079838418209804801e00e00610240104074029,31,0x20d4023016a1f2c3e20015802a0eca1e2406380901f7c46ac8d500a8073826844e500d70b0215e82480050004428a860782be055244f88a01146⟩,
⟨4524,0x6b1b4d80f907983841b00c104801e00e00610240104074029,37,0x98422d03a408be9171088a2a946180c3a15c62a4c5358c7323580aa47ab89a1227c45008a300221454303c7b708c70f1e454485f112a223c43308900dfa1ecc3d9c2480dfd⟩,
⟨4525,0x69b049410007c83cc1b00d00648280132091,35,0x32142240b200e8011d856b8445153c29e861d039015c62a4c1ee0f57168845008a30f061ed0376438c111d210041d484311221bf43d987b38dfd1c6a29985150c0f⟩,
⟨4526,0x2210c803901a00a80528280122088,4,0x15a034585b80d0c⟩,
⟨4527,0x1c80e206401c80d806a03401920b00500274122087,7,0x39485788b6114fe2b4056b8a66⟩,
⟨4528,0x34d823111088743900f306c03401920c105e02e014c0a4050026012207002080e0040008,38,0x7cc818422d211d88b40c95190a45fc4c20b2017b41d005ec0bdd235e30a860e914b1eae2d104d08ee51e6c3d987b40dd91edc231c83a90b0217c02a01ce1140228c00885150c0f⟩,
⟨4507,0x358da6c13303cc1b00a603c01c009003a,43,0x290839f8cb8236046b81d68053073846b45f10a6617a246b0866106920ea448088f111d224437e86fe919b09203d5c8a011461e6c3d987b380221454303c71a890c1e38160438c00780ad800d03c79151⟩,
⟨4524,0x11888743901c407a03a81c80d806a03401920c105c02c81600a40500260122087,7,0x30746170a42235e299883a9069⟩,
⟨4524,0x34d824a07c83cc1e00e106c0324150091,54,0x7120d9d199429e46768ace192a30d05b30c2a190a30745900bda0e7e1d008d611ae21fa433085f112f221643cc83a91212240447888e9122235a37e871c0dfd1eae2d107728f061de43cd87a08f661ece3da06ec87181c6a2f448a0114614cc28a86078be2⟩,
⟨4475,0x1a6c12503e01e60f007083601620a604882200f003a014809c03000c,33,0x597232e1440271917f22f61ad08d011a117b41d0439f874017b0452c7ab8f061ed0376406b80221454303c2bd071817a227984638c78073845008a30e35⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨4475,0xd3609281e60e106c03241500a604881e00e203a,39,0x29e856b8ae420ea42008820d46231445ec06e839c1f80330c029804e22d226388d409e613d246b05f10a6617a23d5c4d09140228c3cd87a080221454303c46385810af415b038c09b7⟩,
⟨4475,0x1ac6d3609981e60d805301e009003a,38,0x2fd0cc304e62638039116820643e288b48fbc1f7c3f008c8918e05ca0af8154917b0e50466c2bd0f57134244f88a01146139400885150c0f0ad800d038c090c1e3801e03c79151⟩,
⟨4490,0x69b036c0f305c029807e03b,7,0x19248c286580de23d9c6ec86c9⟩,
⟨4497,0x34d80f307083601820a603c01c40c204101d80c0052011,28,0x1986263804811681f7845a47eb0fda093e462885811221bf438e06fe91a80e503d5c4d08f661ece160435b8050004428a860782be⟩,
⟨4503,0x69b04cc0f9079836014c08003c0120076011,52,0x7382a50054033e063218a00490116128a1e24293008b01203e547de0fb41fac3f547ea049f231442c084011221bf437f44d09140228c27287b30f670048035c0110a2a181e16042ef86b7057c12408c882d62296243038c056c00683c7071a8078⟩,
⟨4503,0x34d8266079836014c08003c0120076011,31,0x2ab0507918508ec1ae432c0482093e3f688b489e6232e45185150c0f118e160436486b7057c12408c882d62296243038c056c00683c7071a8078⟩,
⟨4507,0x1babd6369b049410007983841b00c905d029812007c03081700b005001f00e0060008,27,0x2a9451e043c00d029ac639828201060118039816a1f4c3e647c605f022d22d100110a2a181e38d415f02a9227c45008a30718⟩,
⟨4497,0x1ac6d3609981e60d805302400f0048,67,0x36c84ff0b301d6436387290dbe1b7a2b0088a10cc217c448088f11221d043a403640dfa1bfa26104f311682336234841f08a40e561ca837411970920464416b00500552452c7ab8b44134244f88a011461dca3cd87b30f671ed000885150c0f1edc270c46389ca1c6a243078e05810e3001e02b600340f1e4544364917b⟩,
⟨4503,0x69b049410007c83cc1c20d806482c0150091,15,0x29347481121235837e86fe8f661ece38d45e89140228c29985150c0f⟩,
⟨4507,0x358da6c12503cc1c20d806482c015009104081e00c2030,16,0x22e426384bf09e613d2465c3940a121eae26844e508c70ad81c6071a8be2⟩,
⟨2772,0x1a6c0a003cc1b00d0064830414c0a004c824410006102080ec070030,13,0x49f0cb0133456a0c78228c1b2435b8a661454303c362914b⟩,
⟨2772,0x1ac6d3603e01e60e106c03241820a604882000f006102080ec060029,24,0x22e425f824811a800a60e7056a0fda22d226384f309e91eae26844e500221454303c463858117a245008a30be2⟩,
⟨4466,0x34d824a07c83cc1c20d806482c0150091,3,0x465c71c0e35⟩,
⟨4503,0xd3606d81e60ba05c029812c036,4,0xc8c46147b38dd9⟩,
⟨4512,0xdd5ed433442660fe04001e60e1060816c07c03c01d80e006e0290120080028008,16,0x140832e04a7044512620c340ca831e0c501a0479b0f41118e3f007e69169⟩,
⟨4512,0x1babda86c8b4d826608003cc1c20d0060829812208803080f807803b01c00a4040019,31,0x37888cb9185234044a8855907120e02b5c25788b707b00df80bf01740150014c78300d7004428a860786c917a245008a306c522963e647d69169⟩,
⟨4528,0x1babd36092833210007983601a00c905c02c01500a00488184078020,26,0x103045d067c11141228c1e235e2b408d710cc20e644a885f0a5120fe41f883e1140228c3b9479b0a661454303c7d31169⟩,
⟨4512,0x1b22d3609984940f306c03241500a604881e0076031,48,0x8ba0c2c89503fa20e211d856b8c3a067c2a7853d044515282b901c811b018f00e708d004900af61824262090c0b0215b035b871817a245008a30a661454303c5f1098e13d226847ab8fa622d227988b906c5229638d478e08c7⟩,
⟨2772,0xd9169b04cc0f306c02980f0048,18,0x56a119b234045c8362919122f61e3c8a88f6b229615b001a07181c6a243078e0078⟩,
⟨4475,0x674033014006c02e014009104382000c204101f00f0070030,6,0x1c80445075a113424f9140⟩,
⟨4497,0x1b23d3604001f20f306c03041740b005002440c204101f00f0070030,30,0x6d38b30141e28144c0072b0e541ca08bd8ce70be02d104d09140228c27285150c0f1fb445a47a68f5721004488895111e1bf43d987b38dfd⟩,
⟨4507,0x37561fc0c604001e60f107082f011a07c,4,0x16d828145020a07⟩,
⟨4512,0x1a6c11888902300f3068030417e0bc05c02b01500a004880ec070020,28,0x30829900ea833e15ae11d83278c1d14f02cc466805aa1a202cc07ab8b442280451879b0f661bb228a860790750b6c1b24362914b⟩,
⟨4529,0x6b235379a208e02b412208d03080f0040005,6,0x5000a9088a1f745b00b63⟩,
⟨4497,0x1b23d3609281f20f30708360150091030812007c03b,51,0x4680673820a01500e705320ad714f02cc08d8824514e82fa44c0057b098846443c791720d8a2f448a58b44134245008a309ca004428a860785810ad83db08af0f991f4c45a47a68f57223e41d48910dfa1ecc3d9c71c0dfd1c6a1b2435b8718⟩,
⟨4490,0xd91e9b04940f907983841b00a8053018409003b,34,0x2228a0422fa128c2f802be05ac0aa48c8918a229644f88a01146004428a860785810e3015b07ed11691e9a3d5c8581122225444786fd0f661ece38e06fe8e35⟩,
⟨4512,0x1b23d3607f01e60e106081e00c204802080e8052011,36,0x946281065c051a088a165c032006523521e2429305900116024015f0050228045184c78f361e82035c0110a2a181e160471c0988134227287e00fda22d23d347ab857a⟩,
⟨4521,0xdd5eb234d824a07c83cc1c20d805e02440c204801f00e0060020,37,0x11ad008c1e3c02708a40fba081822680a001521140222891a11b228105040a07094600885150c0f0e303e647d30fda22d244a888f0dfa1ecc3d9c71c0dfd1c6a2f448a01146⟩,
⟨4479,0x3647a6c12503e41e60e106c02f01500a60488184090020,47,0x38786718476141e11fc24b917f1a8446b04c00bda17b02f7467386d30de246a48a589a113943cd87a08f680b023db08af0fda22d23d347ab90b0224444088900dfa1ecc3d9c71c0dfd1c6a15e88c5056c0e302f448a01146⟩,
⟨4525,0x33a01980a003601820b8050024410e06102080e0060021,4,0x22f6132c26484d0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨120,0x69b04cc0f306c02980f0048,54,0x358597041002b02f6044513c42cc865c0c3a22fe46b45e882a9234015e88c5112a2100447888e91221fb43e986fd0e381bfa45a44c40f4c1e9a2b502c08f1c121838d438c00781eae2d104d09141228444f88a0114613943d987b380221454303c2b60034⟩,
⟨2772,0x1f907b03a81820be05e82dc1640b00530280122087,10,0x5348c45148441a48581075223a44886f10cb8⟩,
⟨4479,0x6eaf4d824a05e82dc0c203701800a4040005,15,0x634027072a0414035c38c00a9088a32e08a0114622d2282c70b8e35⟩,
⟨2772,0x1a6c12503cc1b00bd05302440f0048,49,0x36102e8014c223039c08ec294c5288a4114cc1e3c7cc915122d23dac4f309881bf42b5005484451c0a1cec39f874419701d1461d0f57134245008a309ca1ecc3d9c6ec80221454303c46385800ca615b001a07181bc438d46ef8078⟩,
⟨4474,0xdd5eb1b4d810007983601920c105f02f016e0b0053028012207801e008003a014,18,0x3602060fbe45e85f10be0217829186740f671bb200886f10fa622d229985150c0f⟩,
⟨4474,0xd3609282000f807983601920bc05b82c01500a605002440f00370100074028008,44,0x199423f4528090421f641cc87991b020fa41f883d8be3155025f80c2049708ec283c66a0de922f445008a30f061de416002b60de21c6a3dac4c409a113943d5c7cc8fda22d227984638a661454303c2280718⟩,
⟨4490,0x34d80f8079830416209103c00e0052008,8,0x12fc46a05ee86191eae26844e508c7⟩,
⟨2630,0x19d008c04001ec0f407203601a00c906082f016e0b205802a014c0a004e824410e03801b8080028008,14,0x8d71073183241f883e0c301550061023b0cd4148c45006f10a66⟩,
⟨4512,0x1a6c07c03cc1500780388104070008,4,0x2350182c8a5856c⟩,
⟨4530,0x37afa6c13389280f007203801200600290120080028008,16,0x63c251436a85210f1214980c6818f032826846ef85800ca61c6071a8fc0⟩,
⟨4531,0x37af9a212503601a00c905b82c01500a0048821c0ea06501b80a4028008,16,0x20fa41c85540a74073809140c0802e128a1d9c06b80220e3038d47cc8fc0⟩,
⟨2630,0x69b04940f807983601920bc05b82a014c0a004881e00ea03b01b8080028008,46,0x2228a4622f41d1862290af151825ec1bf019106a0144c0cc0931236645008a30f361e823d987b38dd901ae00885150c0f1bc426384f48f991f803f348b489e6231438d45f1897e23401c602c0056c1eae26844e508c7⟩,
⟨2630,0xd3609281f00f306c02981220780240080028008,37,0x184178a0a48523031e0c5015e830311b2234045008a300d7004428a86078ddf0b00194c03c056c00681c6071a82e715a83e648b489e6118e1e3c8a88f6b131026844e50f57⟩,
⟨4474,0x69b049419908003f81f00f306c03241700b0054028013c09103c00f006e020,32,0x199423f44820a7923602b5c5f1897e092e3c1877905800ad81c604c409a113943d5c7ed116914cc28a860790f320f641cc83f10fb20fa283c4f308c7⟩,
⟨4474,0x69b04940f807983601920bc05b82a014c09904881e006e020,33,0xb6014721114228117a22de2cc46f48de40e8c1d006228618210242ac83e907b153e2aa05e28f57168845008a30f061ece376438c0de21c6a29985150c0f⟩,
⟨2630,0x34d824a07c03cc1b00a604881e0090020,23,0x29180540053073845e88a01146004428a8607856c0068194c6ef807815a81e3c8a88f6b131026844e50f57⟩,
⟨4474,0x34d824a07c03cc1b00b7053024411007801c00a4042019,20,0x148a11d81df918a074a0eb40298f57228c3bc87a08f671bb200885150c0f0e30378871a84e0⟩,
⟨2630,0x1a6c12503e01e60d805302440f0048,46,0x5b00a39088a45bc2230b311bc811d86228618210242ac83e907b153e2aa01ce117a09c02918533078f22a23dac4c40f57168826848a0114613943c187b38dd91454303c2c006530ad800d038c0de21c6a377c03c0ad4⟩,
⟨4474,0x9281f20f306c032416e0a60500264110087,12,0x188a1d188558ae320f62a7c5540f671bb21c606f10e35⟩,
⟨4466,0x1a6c12503e41e60e106c0324150091,4,0x17ba46b08b90e35⟩,
⟨4524,0xd36099c4940f907983601620a604880a4040019,40,0x1f2e3ef80c2019308ec330c30c0984131c42c08b4112222d237e804e874117ba18647ab89a1228045187b30f671bb23db846380d70b00194c38c0de21c6a377c1ee0053015000885150c0f⟩,
⟨4528,0x69b02320f307802a0082008,20,0x328330c3058984131c45a07de91691f2c3e648a58f5713423db846380d70ad800885150c0f⟩,
⟨4531,0x67402300f907b03d01b00c906082dc1640b0053024410e03801b8080032008,23,0x37d87328ad7223a047c83990ab215c186053b837e052411d80ba0184228000906f102e714cc0f700540022⟩,
⟨4524,0xd36099c4940f907983601920bc0540298122019,40,0x1a3034306de8c1d222830b8890111e224429106fd0be31d2038f08d811b323580eb41df805307b83d5c8a30ee51e6c3d987b38dd900441600329856c0e30378871a8ddf14cc28a86079172⟩,
⟨4474,0x69b04ce24a07c83cc1b00c905e02a014c091,10,0x8bd0bc5073846b05331140228c28a86078ddf⟩,
⟨4524,0x33a024a07c83cc1b00b70530264122087,14,0x62290ab0e8c41ec5718ae4153e2f145320f671bb21c606f10e35⟩,
⟨2630,0xd3609281e60d805302440f0048,42,0xc203a508ec186085811221bec25ec0c080a800a60e708d60fc01f3245a47a68f6b22a21e3c8bd0a4615a83d5c8a011461ecc3d9c6ec80d7004428a860785800ca615b001a07181bc438d46ef8078⟩,
⟨2772,0x36a1a6c13384641e604101800a4032011,22,0x4a283190b9e24c429080c30118022c0480fbd1f2c3e5079b0f41118e035c2c00653015000885150c0f⟩,
⟨4474,0x69b04ce0f306c03041500a603c0104032011,43,0x1b5024f8a0a142437c86fd111d21563f5830c0fbc08ec01d81bc118f00ea2b504c709e622d045a403e02ae1eae26848a011461ecc3d9c6ec80221454303c4e188c713941600329856c1bc4377c16b114b⟩,
⟨4489,0xd3609281e60d8053027c0f0048,43,0x3d348be91a423123dac22289b722a230c061d029f0f1e3054554111d20fe44a885590af215818606378f5713943d9c6ec80221bc42a7c1ce117a0552291889f0e350e3000d08a011461454303c6ef8078⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨4524,0xdd506dc1e60ea06c030416e09904381e0090041,16,0x15501e3c39e91511bf43dac4f30f4d1ecc3d9c4638de220fe42bc88e90ab⟩,
⟨4531,0x1a6c12506dc1e60d805301e0090020,47,0x29ac570078f067c45448d90f6b234026206fd0a12031a45a48d6111d20fe42ac8578f57134227287b30f6701ae16003298de200a015b001102d622962a7c1ce117a0552291889f0e350e3000d08a011461454303c6ef8078⟩,
⟨1084,0x34d826712504001fc0f807982f01740a8050027813207802400c0040008,28,0x878241005487350e5606348d90a0f22d246804f309881eae2d104d09140228c272846380d7004428a86078ddf0b00194c2b60718⟩,
⟨1084,0xd3609281e60d805301e0090020,57,0x49723643f68507916908a03d342228f6b18600cf88a88c150f1e4200535912215c637e821e0de91bc81d183a2073c188a46cc7ab89ca1ecc3d9c6ec80d70b00194c6f100500ad8008816b114b153e0e708bd02a9148c44f871a8718006845008a30a2a181e377c03c1189⟩,
⟨1084,0x69b04940f306c02980f0048,10,0x15b843c08ec46241548a460e3044f88a01146⟩,
⟨2630,0xd3604001e60d8053028013a09904881e00c0048,37,0xc19193446b847e0be20f1e45444820f6b13102b8c7ab89a113943cd87b30dd9006841f087f038d1c1c4518649043c18ee3c18839907e15c8299054f8a2a181e377c03c0c30⟩,
⟨4474,0x3757a6c13387e037c10107983601800bf05d02e013c0780300104060029,29,0x90413103c886fb0cc612f6282c2f603160da8173c36c033a0bde3f688b48f57134227287b30f6701ae00885150c0f0b00194c3788a12⟩,
⟨2630,0x1a6c079836014c09e03c0120082021,54,0x56b8be21b4229e03c78cc622a23c844820f6b13cc3d348bd0a4619263d5c463857a0ad800d036584cf22440e347070c921e0c4204858907320fc3114855907b15c829901549178227c138063b8a9f07380ec03a3843c228045185150c0f1bbe01e07b38dd9⟩,
⟨4474,0x1b210fc05041ec0f406c02e00f003801800a404c005,8,0x12f637d806e89e61f7845a47eb0fda⟩,
⟨2630,0xd3603cc1b00a603c0120082021,63,0x2f883c788fd22a224107b5898815c628482f7917a0a2011402ec842919a232782498a460de23114855912221fc41ec1c68ae4153e31dc53202a9073845e026783b009c03d5c4d0913e228027287830f661ece37640110a2a181e231c6ef85800ca601e064906b41c1c1d1c2bd056c00681b2c21e1146⟩,
⟨4489,0x1a6cd1f03e01e60d8064830016e0a604c81e008203f01b80c0052020,32,0x12fc46685e10cc312f60aa423b00dd0116283c23f85dd0a461b9c89f1140228c27280110a2a181e26384f489a11eae3f008ce0fda22d227984638580⟩,
⟨4489,0x34d80f807983601700a604c81e0090041,55,0x44a883e0a0515c025f86180cc3088a16a818b06d408a016dc36d86d8067412808c48a1214d646703c78fda22a245a47b5898e13cc26204f48f57134245004e508c701ae00882c0065322901ad070707470af415b001a06cb087845185230a9f1454303c6ef8078⟩,
⟨4506,0x8003e41e60d805e02e015a09904b02500f803801800a404c024,20,0x1f8028280c78e1503aa3460570112a183a420088f11221bf43d987b38f681bb2270c46389ca⟩,
⟨4506,0x69b33f80f907983601800b804c825808203d01b80c0052020,36,0x198626104c700dd1ec645a07de0a0a22d23f587ed119c1424466861804450b54144036a04500b6e173c36d8f57134245008a30f6e1386231c4e500d7004428a86078580⟩,
⟨4474,0x34d81f80a083e41e60d806482e00f003c01d00dc060029,33,0x20f0b8001382cb89311308064c28805131d2025ec8bd0df61e6c3d047b30f671edc231c06b80221454303c2c00fd51f783f584c7116822d23f684d08f57⟩,
⟨4474,0x34d814107983601700a604c81e0090041,44,0x175e326c6198c75178a3114570038d213042c0840112222f429ac3c791511ed63d348b48fda1eae3c187b38dd9192446688c48a9f1454303c6ef8a460af41d1c8a406b40d96383821e11460ca601e02b60034⟩,
⟨4474,0x1a6c07983601700a604c81e0090041,32,0x216044886228dfa0de22848250119c22f446688c48a9f1ecc3d9c6ec8a2a181e377c2c0065300f0452035a0e0e0e8e15e82b600340d9610f08a30a46⟩,
⟨381,0x14105b81c80b403c01c00dc04802000c8050024008,7,0xd900ba02f31f2a05f47eb0fd4⟩,
⟨4489,0x13380fc0600290100064010005,10,0x7de8f96018005d029183781bbe160032980a8⟩,
⟨4530,0x6002dc0e405a02080f807803801b80c004802000c8050024008,2,0x250017d⟩,
⟨4531,0xd36099c4960f304c0104052020,28,0x1f2e06107df0429018811402e791b2231202a00e1039c060444f88a009ca01ae00885150c0f1bbe160032988c80e8e15e83659146⟩,
⟨2630,0x69b01e60d805301e0090041,9,0x117a18ee46cc523056c0068377c03c043c⟩,
⟨1792,0x34d8128079836014c09903c012006002f,59,0x25f85f18cc3147e26388cb1073210227a4882070020fc41ec8c8038d072846840ea897b0552063c06e808b1eae268489f114013943c187b30f67118e035c01105801924378835483dc0e08291854f8a2a181e377c2f605100ad800d032980780b5416b48a406b40d96383821e1146⟩,
⟨1792,0x1a6c079836014c09903c012006002f,66,0x32c89310922252423b05de0bf817ac30c0a0a141c24104c210ab1c7e390071c0a121d2025ec83d8ae323202aa0535878f22a23dac4c709e61e9a45a0819105122d23ef07dd0fc00e003d5c4d08f061e6c3d047b30f671bb23db84e188c71394194c6490de20d523838365843c228c1c105230a9f1454303c6ef8078⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨671,0xd3603cc1b00be05302640f0048,28,0xe10463461d029f15282aa085b907f215642bc6228f671bb200d035a0de20d523838365843c228c1c105230a9f1454303c6ef8078⟩,
⟨671,0x69b01e60d805302640f0048,64,0x1c7e25f874f0be317c046588d70b4b220441cc60c90ee2110124083f107c0df02d80532039018600aa422291a3059211243800d8908ec17646bd0cd41b480a7c38203dc1eae2d104d0913e22803b944e50f061e6c3d987b38dd91454303c463856c0068324835a0de20d52291870706cb087845186ef8078⟩,
⟨912,0x34d81f809403cc1e00d805c01e007403701780a4032008,18,0x6fb097e12f6468c0c880c30a203d5c4d089ca1ecc3d9c46380d7004428a86078580⟩,
⟨1784,0x7203881c00db04a01e60d8064830417c0bc05b829814008702000e0052008,13,0x97b032645c430c8aa514d21c206228f671bb2035c0110de2⟩,
⟨1792,0xd3668f83f01c009403cc1b00c105e02e014009803c010007403701780a403e008,26,0x7cc818422d20eb44f311a51bec1c244bd918d136e06441c805101ecc3d9c46380d70b0002a01ce1140228c00885150c0f⟩,
⟨1792,0x69b347c1f80e004a01e60d806082f016e0a004c01e008003a01b80a403e008,23,0x25f88d40df612f6064c6d106190e1036902ec87001eae26844e50f661ece231c06b80221454303c2c00de2⟩,
⟨4474,0x68fb2ec1c109403cc1b00c906082dc15e0a8053028013a09b04380e0052008,32,0x5522b341648619032625ec8b88b66154a29a453d0c19188a34346d20d821e6c3d987b38dd901ae00886f10cb8217042ac85b90bf219642e483a10bb⟩,
⟨1792,0x1a6cd1f07e02500f306c03241820b7054029814009d04d82600f004001d00dc03e008,25,0xa4d14cc25ec154918d032202281c805100bb245e885d8700227c035c0110a2a181e16002b60de2073845008a30cb8⟩,
⟨1784,0xd3668f82500f306c03241820b7054029814009d04d82600f004001d00dc03e008,39,0x29fc566917116c029984bd82a90c32064404500c30a2017645988da40df0433085f10bc216041d488f9120223c44883800f57168844f806b80221454303c2c0056c073845008a30cb8⟩,
⟨1784,0x34d824b07983601920b7054029814009803c010006e01f,35,0x38e08d30904055205e48c789e61e9a3e5c8b48fbe1f743f0037c044508923d5c89f09ca118e160064906b40d52383836581c20ad802a01ce1140228c00885150c0f⟩,
⟨1792,0xd3607e02520f306c030417007802d00e0032008,23,0x5f81ec03ad120838e06fd08b713cc3d347cb91691f7c3f007ab91461e0c3d987b388c7015000885150c0f⟩,
⟨912,0x1a6cd1f08702500f907983601920b805002700f003a01b80a4032008,24,0x15a6299853c0d820552176416486190720064c748097b1bec44f88a011461ecc3d9c06b80221454303c2c0111d⟩,
⟨4474,0xd1f08701920c105f02e014009f04e024410e040,7,0x36243840ad314ee29988d090b7⟩,
⟨912,0xd36099c4960f306c03241500a605002600f0040,38,0x4e82b005920aa48bd116913cc0e40380111d2156186066a0cb408ec1be089f0f671bb2231c2c0065311901ad06f106a91c1c1b2c6ef81c20ad802a01ce1140228c00885150c0f⟩,
⟨1784,0x34d81f807c83cc1b00c105c01e00b403801800a4032008,10,0x4bd81931bec1c007b30f6701ae00885150c0f⟩,
⟨4502,0x69b04ce24b07983601820a80530284130078,50,0x2cb80c30b8e3ef46860f96183206106198cb808ec324c30c10862160447889106f813cc45a404e82c905522f3c270113e1e0c3cd87b30f671bb2231c2c006531924232035a06cb1c1c37886ef81c20ad802a01ce1140228c00885150c0f⟩,
⟨120,0x34d80f306c02980f0048,38,0x3b017405600b247e00f99055245a48d38f4d1ed645443c78390232c02a00e1039c053e1aa452306b41c1c1b2c21e05801bbe194c03c056c00683d5c89f1140228c00885150c0f⟩,
⟨671,0x8941e60e806c032418c088,3,0x45c486590bf⟩,
⟨912,0x34d824b09403cc1b00c105b81e0090019,47,0x324c66a0b600e102b3485c908320e40a7c3c791511ed6469c5e782a912f618640450191018044f88a00f060a5829f455d0a6c01ae00886f10c920e8e17646c48d7a0d681b2c7071146156c07081da056c156428a86078078⟩,
⟨2630,0xd36092c3f20f306082dc14e091,26,0x66a0c930e1029d48d08bcf1eae3c1853e8de219241d1c6c48d7a0d681b2c7071146156c28a8607911d20ea421885e1122⟩,
⟨912,0x1a6c12583cc1b00c105b81e0090019,52,0xca619e88c58ceb193e38e048203d802fc0ac01548a46116e43f485e108613cc3d3489091221f2e45a43800fbe1f800e401da00a803840f707ab913e22803c1846380d70ad82ac80110de2192423206c48d7a0d681b2c7071146156c01e05150c0f⟩,
⟨1792,0x34d824b0c804a41e60d806082e013209604401e005e029,53,0x11a1149c0aa43ef82e510901fcc2fd05fc0bd6468c4820a0e1308282871c0e4014243d204bd8df215c646407b589e61e9a45a081911691f783f007ab89a1227c45007b30f671edc270c46389ca0d681b2c891038d1c1c451864907040e8e28a86078f06⟩,
⟨2630,0x1a6c12583cc1b00c105b82440f0048,27,0x19e83298708234446845590d891af41ad03658e0e156c1c101ce11400e8e42ec83f8391072037888a30a6c154601e05150c0f⟩,
⟨912,0xd36092c1e60d806082dc0f0048,50,0x8a88f6b0f1e26208b8919012f606401648050055229183801073219c430883f038d0e080e441ce03900bb21ad03a38e0e0d9632487ab89a1227c45008a309ca1e0c3d987b3852c157429b05518ab601ae15b05590078004428a86078de2⟩,
⟨1792,0x37ac14007983a81b00c105b8280132096044021c0f004802080e0060011,22,0x15f04a30cb624105050a0e0c8238e071f8e400e8c2b8c8d60f671bb2270c4e50de21e9a27988b488c7⟩,
⟨2630,0x6f5b75214008083e418204101f00e0060020,5,0x6d41414127c71f8a12⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4491,0xdeb69b028011807c83cc1b00c9063030417c0b705702a014008802080dc032011,48,0xfc1cc436a0a0a1c2a361c5d889841d2045c467410cc225442f859910bc2154448088f111d224437e852303750d023d5c5a209a11ecc3d9c7b40f6e1386231c4e50de20b0215b017382d6229645a08b48075004428a860782ae⟩,
⟨4491,0xdeb69b049414008c03e41e60d806483181820be05b82b81500a004b0220032011,13,0xdfa223a38e08558f1c0c90194c8c58f661ece37646f10718⟩,
⟨1792,0x1a6c07983601820b705001e0090011,60,0xd6e46a824f912a23561cac88f0f1c121828386fd06531bd21d1833d06f123160ab81ce0700228045187b30f671386272855d0a6c15462ad86f102e71f2e3ef87eb0fbc13cc231c3c791511ed63d348b48fc0031e0b588a580d70a58160438c039000a015b05590078004428a86078f57⟩,
⟨1792,0xd3603cc1b00c105b81e0090011,65,0x273231c17e803982ca05ca1ca04c209041d2025ec04911710c82433085f10b0224044788910dfa0e781cf427007000f1e45447b589e61e9a45a08190fd61f143e5c8b48fbc1f7c3f000c782d600a0452c7ab914613423d987b38dd91edc231c2960aba14d8035c0110de20b021c601c8056c156428a86078078⟩,
⟨4491,0x67402800c105082000c204101c00dc060010,5,0x47f089a0a481481140⟩,
⟨4494,0x36fda6c13384001f20f306c032418c0c105f02e015c0a804b023811006102080dc04c010,51,0x2c782228476089a06108c480a800a60e7067411ad15c6462c7eb0f971f783ef806e87280c162610748097b22e2433085f0b3221784200890111e223a44886fd114b1eae2d104d08f661ece00885150c0f1edc231c2c0856c055244f88a01146⟩,
⟨4475,0xdeb69b04940f907983601820b7053812006e010,69,0xa76187e41cc23b039c088a41f883e047a075a11348bd849b1fac3ef006e86d40cb6330c3058a0a141c261071f8e401c781d1439e87411424463848211720f1e45447b5898e1e9a45a08b4914b1eae26847b40dd900443db84e188c7139414b053e8aba14d82a8c55b0de20b021c602b60ab21454303c154913e22804518340867a⟩,
⟨4494,0x66882500f907b03d01b00b8050025811003801800a404c005,8,0x210044885720df6073825ec06000dd⟩,
⟨4502,0x7c83cc1d00d80648318170088,8,0x22e2433085f1120223c37d87b30f67⟩,
⟨4514,0x34d80f907983601820b705001e0090037,74,0x24886b808ec19b45408931073802980298052032225ec8cb042007c81afc3c78a0b141e45448b40f6b130a26108d211a51c7e390071e0ce70c5016ac2bd056d0af61824303060c0c3246387ab89a113943cd87a08f661ece3db8463852c157429b05518ab601ae00886f105810e3015b05590a2a181e0aa489f1140228c19e87e0105722f61c001c80078⟩,
⟨4475,0x1a6c07c83cc1b00c105b81e0090037,28,0x2e8014c1b080ac07380a485e40bc509c046887cc917b2282450801105810e300e402b60ab21454303c03c02a90e0044f88a01146⟩,
⟨941,0xd3603e41e60d806082dc0f0048,48,0xaf446a48c88f6c0de23d348af06411ed60eb459910b022a20e7088e91220f1e2b8c6fd11721c702f4478e090c0ca645ec7ab8b441ecc3d9c6ec8a6c15462ad86f105810e300e402b60ab21454303c03c02a90e0044f88a01146⟩,
⟨4466,0xd3603e01e60d806483181820a8050024411c08803c010404c008,22,0x8390ad7053e2f8c4bd897e032246288d00f571342272806b80221454303c2c0856c1f8045a44f308c7⟩,
⟨4466,0xd3603e01e60d806483181820a8050025812208e04401e0082026,23,0x2b5c5f18bdd1a8c45c488110cc20e642f883f107c15c80e7002991722280451879b0f41004428a8607856c⟩,
⟨912,0x69b01e60d806082dc0f0048,45,0x1840ca6014c78e00ac07380a485e70bc8178a13808b9078f1f3245448b48f6b13cc26201d682a90e00160438c03901eae26848a09142227c45008a309ca0044231c2960a7d157429b0551856c156428a86078078⟩,
⟨941,0x69b01f00f306c02dc0f0048,51,0x2b5c5ec8be320e42f144bf029f0738330c4bd82a901800374045078f1f8045448b48f6b131c27984c409e91eae268489f114013940088463852c14fa2ae853605810af41aa42b60ab21af4176435a0e0e0d9638d41c81146156c01e05150c0f⟩,
⟨1792,0x1b22d3606642380f306482e816e0b00538280122041,23,0x28022580a908a0241022287df17c429d856a8ad71eae45008a3002214fa29b05150c0f1ed641f0839907e⟩,
⟨1792,0x6c8b4d819908e03cc1920ba05c02dc15a0a70500264122041,29,0xa00896114048207df088a2f885f00c30067c2b3860c8b721a2c360c3801140228c3d986ec802214fa29b05150c0f1ed641f0839907e⟩,
⟨1792,0x34d80f907983601920c005b829c140099,49,0x653233846488bc02a90e0028485720ae3227c35e835a0ab61f423eec7eb0fbc1e9a2610748119615743d5c4d08f6e118e45a08b48fc0231c15e82c086a90d96383871a8de30ad82ac85518a6c0a5800885150c0f1ece3d988a01146⟩,
⟨1792,0x69b01e60d805b82800f0048,75,0x2b3883a8245224400a46fd076223322f8815482f1077e46481bd03d8236605d00c303b0015007081ce070013083a408cb078f22a222dc7b58f4d22d03f587cb91691f783ef87dd8fc0231c3d5c4d08302227c45007830f661ece3db84e188c7139414b053e8aba14d82a8c06b8022119016042bd06a91c1c15b05590a2a181e01e03658e35072045186f183ad⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨4466,0x1a6c12583cc1b00a10488104052026,26,0x1ec08b7008c3d347cb91691f7c3f0006001c2077e0e705e88bc51eae450078300221454303c46405810af41b2c8a304e0⟩,
⟨912,0x34d80f306c02dc0f0048,53,0x4a00bba46688d986532324261074811960f1e45447b58f4d22d03f588b48fbc1f80022c154917209c01c006f183ad0bb215e82c086b41b361aa470706cb1c6a0e402b60ab615643d5c4d0913e228045180110f6e118e14b055d0a6c154601e05150c0f⟩,
⟨941,0x34d826612583cc1b00c906302200f004101c00a404c011,20,0x1d2046584c209e622d045a48ca0fc0011646487ab89a1004428a86078f6e118e0b4c3659146⟩,
⟨1792,0x7c83cc1b00c906302e0152088,2,0x6b21196⟩,
⟨2565,0x3645a6c07983801b00780240104040011,49,0x112b140a0a7c4c209810db61ca050904a3094046707ed116913cc27a43800d7a0bba2ac46ae05410ad60eb43c7915112083dac7ab89a11edc231c2960aba14d801e05150c0f0e8e0b4c8a406b40d9619588c28e0e1e38377c8a30390⟩,
⟨1196,0xd3603cc1b00a104c81e0090011,40,0x8a0111425004ac0bba15042b5808b1fb43f0063c916913103d3450286562290461435a02d30e8e38383658c921e3831d43820f57134245008a309ca004428a8607852c00f0377c1c804e0⟩,
⟨2565,0x1bd7d63e9b04960f305b0260040011,31,0x81827d886700be2140032037a085205d00c3118f076e461445c0e0e11903b947830ef20150013c1ce1140228c00885150c0f1f323e988af0f6b⟩,
⟨4466,0xdebe6884cc24a0508064022005,11,0x20c222889e196a020078e090c1c6a1c607cc8fa6⟩,
⟨729,0x1bd7d3603cc1b00a905081e0090011,37,0x9212080b641ec08b713101c000c3078f076e45448c28a051c1c23208b90f991eae26844e50f06157429b003c0ddf07201380054004f073812b08a01146004428a86078d5c⟩,
⟨729,0xd3603cc1b00a905081e0090011,16,0xf1e45443800f6b13cc3d348b482d91ab83d5c4638aba14d801e05150c0f⟩,
⟨2565,0x347c03b,3,0x16802db05df⟩,
⟨2178,0x1b1e,6,0x4320865110445647708f00⟩,
⟨1740,0x19eb,6,0x35b06cc1b1036048a51147⟩,
⟨3457,0x1baad36092c2200f305b01c40ac030010006402e011,18,0x214806406c2059431a02e60d963bc87b4114622a027104e50ddf009e00885150c0f⟩,
⟨3457,0xdd569b01f20f3074832416c0a10148098032011,38,0x2228083196a22784860f1c1c6a1c606c0837a02e805f87c50f971f420b207df0fbb13080644748097b1ea23db846389a1228045188b404e01bbe02a002783b401ae00885150c0f⟩,
⟨729,0xdd569b01e60d805081e0090011,34,0x35483ad1c1c1b2c71a8dfd232c36041da056c0738377c55d0a6c0a580b64256039000f027a05150c0f228045184c689a11ea23db8463878f22a23dac4e209ca⟩,
⟨941,0x1baad36092c1e60790148080032011,28,0x126206780638fbd1f2c0b240bf06b407aa383836588c81e0c3cd87a088c7228c26388b409a11ea227b42c10050015000885150c0f⟩,
⟨3457,0x1b5009403cc0f20300148064010005,6,0x498819e018e3cd87a088c7⟩,
⟨3840,0xdd569b01e60a103c80a4032011,28,0x124194c482090c1f2e02e47df0d81058e38d438c03ad118e45008a309c4139426388b409a11ea213804f6858200a000885150c0f⟩,
⟨4423,0x33a024a0a002841320800308104070030,11,0x113423f844508ec194c6360c6f1e3838d48a00c75⟩,
⟨4441,0x69b02520a104c82000c20380180044010005,16,0x852114001b04a1094c1d1c36583ef228e3f587c50fbc1f7c45182700704⟩,
⟨3840,0x6eab4d80f305081e4052011,30,0x4988526033c064c0c791590e520b1c482070418ea0e70780005001ae160879b0f41118e45008a300221454303c4e209ca131c45a04d08f51⟩,
⟨4441,0xd3609281e60d80548298142099,5,0x11740e721cf071a8704⟩,
⟨4468,0x6d435e9a6c07983000f2065030816808a0410180080022008,19,0x173c13904a1094c057c177872700e01d944e508c7013000885150c0f13da1a74394894d⟩,
⟨751,0x36a1af4d36092c1e607903a01a00c20410180080022008,21,0x42908a000d825084a605de1c9c4e508c7013000885150c0f13da1a7439483ef11901b2c8a30747⟩,
⟨4475,0xd36092c28008002080e0060020,8,0x8f810a42e78450094212988a30747⟩,
⟨4490,0x82408802400e8044010005,3,0xa403200a9⟩,
⟨4494,0x69b042a20908801b008804101d00c004801f0088030010005,5,0x20f0b2e0ce80b1802c⟩,
⟨751,0x6eab4d824b079828413207903280c0022008,62,0x5a88c1a1b1c352068887df0b540198032918e16d0325c6180445085246287c48fd81fae3f548bd898412862510177917422901ad045b87471c1c1b2c4640c921e0c3d986ec8f6e118e45004c7116813423d447b584e01ab815b0780069d0e52241063a91461388272838200da004428a8607894d⟩,
⟨4441,0x69b04940f306c02a4142099,8,0x1564377c8ac8f1c1454303c63a9146⟩,
⟨4468,0xd3668f826c0ba053821c0ec04101c00c8050026,6,0x2ee8505230a1504559056c⟩,
⟨2776,0x37adba9d3668f826c0f106482e816c0a9053021c0ec05702080e0064026,15,0x2b606a68a7b08ec28382ec86f106d6196c2ee8505069c46148a30a6d⟩,
⟨2776,0xdeb6eab5e9a6cd1f05041e60e006c03241800ba04d82641200790338104050020,53,0x4b9103220fc4088ac122e24338861117615b045d0429063213081a28293069012c4258c7728f061de43d9c6ec8f6e138645187b58d5c14da15b05150c0f0d3a228c7e38fd4207e3f5880d8fd812f61c9c39489ed131c45a04d08f51120827104e508c7⟩,
⟨4468,0x1a6c10481b008203a01800b804800c,3,0x83c2e78597⟩,
⟨1831,0x37adbaad3603cc1b00a104c8240090030,83,0x44a86c90f6514142364507086d065419bc17690a0068c2ba46a40d110b5416b48ba0984009c014834b076512862510177894d01b424c456c097b207e1c9c7ec8fd61faa45ec79b0f411ecc3db84e188c7013000884c7116813423d4427009ed1ab829b43c791511ed628a8607869d0e5232483a38704114622dc4640f06120831d44e209ca22901ad070706cb22b215b078002d9055244f88a01146⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1831,0x1bd6dd569b01e60d80508264120048,12,0x5a61c9c36591590e0815b078002d9055244f88a01146⟩,
⟨2776,0x7f02000fd079828413a09b,5,0xe131930325c7b30f68⟩,
⟨4494,0x1976125850022010e04801040700300100074010005,7,0x40c228044900c800901548747⟩,
⟨4497,0x37adbaad36092c1e60d80508240090041,60,0x14ba2ca4895912915b011148c70e7f120826044c207370e521cc0509117b05a63db84e188c7168826848b40a6d0ad83c003c791511ed627104e50c920d9638387c00f931f123e587ec0f9702fc0f544640f0613da3d4427000a807740b64027839c0e4e00885150c0f055244f88a01146⟩,
⟨4500,0x37adb7ed3603cc1b00c905802a414209d04d82040f2061,20,0x15740a7c591912b225c2b605050981122224385090f511386231c4e50b44134229b45150c0f⟩,
⟨4506,0xdbf69b347c22508803cc1920bc05802a41280610180080022008,22,0x4c082e515d8059455880651af416a86888c1a21423d447b30dd9118e26840110d5c14da28a86079148⟩,
⟨4512,0x6eab4d99fc11208242f00f305e02c015208c04001e40e805801c0050022008,29,0xb511b1c34443ef85aa00cc019401489840eca251006d09310d281a4079b0f411edc231c0110a2a181e26388b409a11ea23dac4e209ca⟩,
⟨4514,0xda86bd040a17807982000f2075030816003e019,15,0xd643bf088a11180d88246093110a425344390ee51de43cd87a088c7⟩,
⟨4500,0x1bd6dd569b04960f306c03241820a104e81e4032011,48,0x15742bb014f90a112f6468034a11a2232824102148b68196a32e022f098e22d026845368c92116e27104e511481f263e508208f9702fc0f544640f0613da3d4427000a80774013c0110a2a181e35542b60f000d6838383659146⟩,
⟨4506,0x6dfb4d9a3e11284401e60c905e02c01520940308080022008,20,0x15d8260455882cc1af416a8688919a18343d447b30dd9118e26846ae0a6d1454303c8a410a1⟩,
⟨4512,0x37adba908e030417a061010007402800c,5,0x45b1414081870b86db⟩,
⟨4506,0x6dfb4d9a3e11284401e60c905e02c015209c04c0184040011,10,0x8cd0c2b1dca013c1ce1140228c00885150c0f⟩,
⟨4518,0x4700fa061010007402800c,3,0x81822d8451⟩,
⟨4497,0x1bd6dd569b04960f306c0284120048,75,0x207408582cf106005800b282e5141c26107208e3d141446985090712217246688d00904199e326c23b044900c811148ca0d550d52464480c8f891f423e007ca8f961f283e4c0bf06b407aa383836588c819243d447830f6e1386231c4d0802422d013803c791511ed627104e509ed1ab815b078003ba05b202a0027839c0e4e00885150c0f055244f88a01146⟩,
⟨4500,0x1bd6dd569b02000f306c03241780b0054827013009003c8184082020,44,0x15742c8c14f912b225c25ec7098721141422dc820845b08b223647cb804702fc0f583948f061ecc3da04e188c7168827104e5098e22d026847a88a6d077402a0027839c004428a860782a9227c11148a01146⟩,
⟨4500,0x1bd6dd569b01e60d80508270120048,49,0x3803c00b4c0b1809a1f1211fc1b08f951f2c11d80490ccf0ca62410486119408a0019022289a103f213803c791511ed627104e5056c1e000ee816c80a8009e0e7039380221454303c154913e2280451839e873b0e7238d438c1191⟩,
⟨4506,0x36a1a6c08c83cc12008003c816008203e01e00dc032016,15,0x24c41aa00a50c500ef479b0f41118e0ee805400221454303c7ec0f97⟩,
⟨1831,0xdeb6eab4d80f306c0284120048,43,0x45f012506060d6e46687ec0f971f2611fc1b0817e0ca60f583948f1c120810a065a845e232838d438c1191009e02a01dd039c0e4e0b640110a2a181e27104e5098e22d026847a884e0055244f88a01146⟩,
⟨4497,0xda805e02900f303c81840b00500248104070008,10,0x3c001a70f561ec049886830e523cd87a088c7⟩,
⟨4500,0x36a1a6c07981e40c20500248080032008,25,0x9310f5c1ec001d08c80e3046448208fe91f2e3e580bf03ba13943cd87a088c7228c268404c00a8004428a860783c4⟩,
⟨4519,0xd36092c4121a806082e010e0690328124028011,18,0x68885aa155c01942a4056c0052160c3b280da00a200888a406b41c1c1b2c8a3097b⟩,
⟨3498,0x3755a6c12584641f20f306c01600a00490200080028011,61,0xea81b7c36a86d587120bb234701388aae1c7805800b287df0a9015b04c2007001e216103d781a51262469c88a10bc214844808910df612f63e247f4803a1f2c3e5079b0f411ecc3d9c7b708c7013026388b409a11ea23dac4e209ca0f6601440110a2a181e232035a0dfd0d5238383659146⟩,
⟨3498,0x37adbaad36092c1f20f306c02840b00500248100032011,62,0x4f18165059801942d50d11183228384c20a0a19e639005090d7312f637c86fd10ac1850349488e8a9915342ac832906530a9015b01bf03b7076805d40bf0daa1bfa1aa47a88ee51e6c3d047b30f671bb23db84e188c7139426848b404e000a20f7005400221454303c64911480d6838383659146⟩,
⟨3498,0x37adbaad36092c1e60d805082400c2019,44,0x14243bd08bd911f12f63f6084a803a1f2e2eb816981830e8e0ee46d509230d9623204e50f6701300f7005403c413d0465016e8051055244f88a01146004428a8607872709c026388b4098d13423d447b708c7⟩,
⟨4520,0x69b041811006082840a004101d0044010005,12,0x4bc10a00f0006400ca05b40b282d3228c26840fc84e0⟩,
⟨4521,0xdeb69b04942210ff0778280110079828412006102480ec070030,27,0x1cac507049e17da32d4659804a1dca3c187790f681386231c4e504e000a20aa489f1140228c00885150c0f0e7a1cf071a8718⟩,
⟨4522,0xd6369b049411e08e03e41e60f107403601520a103080ec032011,38,0x8c10476088a333c1588f1c1022377c6d68a98170c29a4531916b15621b1c6888b221ea2452c5a21140228c00885150c0f09c01cf039c9122223a37e839e8f661ece1ce871a8718⟩,
⟨4522,0x6b1b4d824a08f04701f20f307883601520a103080ec032011,2,0x6b991aa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3498,0x1bd6dd569b01e60d805082400c2019,54,0x8d5098405ac0b548d491a8225e43cc88f111d1fb03e247d08fa71bf43e547cb8f961f283e4c39d073d03060ee471a87181b5427a08ca00a81ecc3d9c8a5898d1edc231c4c7116813423d447b589c41394138002880221454303c16e8727055244f88a01146⟩,
⟨4522,0x36a1a6c12503cc1b00a104c82400c2049,33,0x931011803cc7de00291f103e1c03200a90094035c222865305ac15b06360f1c22b238d479b0f41118e452c02882a9227c45000110a2a181e31d48a30704⟩,
⟨4524,0x1b5009403cc09203801800a4048008,8,0x1262160c2930193031e3cd87a088c7⟩,
⟨4532,0x36a1a6c12583cc1200500248104052020,28,0x4bc07802148065231c05940b60fd61f143e007de0fbe1f7446b02c080d7134207e402880221454303c16986cb055244f88a01146⟩,
⟨4533,0x674049620c04801a80c20490180080014005,15,0x9780f0042900ca11780b6816500943e2002882dd055244f88a006cb⟩,
⟨4534,0x1a6c125844012006102480c0040005,15,0x9782cb842900ca11780b681650094014416e82a9227c45003659146⟩,
⟨4535,0x1baad3667f02800f306c03001780a904a018408203a01800b004001f,20,0x1bf427a088f0729142430642530d1108f816a82cb8f661ece37644c689a11ea23db84638d5c⟩,
⟨4469,0xd3667f046214007983601800ba054829814209b04c824006001f,11,0x46148ba91761e0c3d9c6ec91461454303c3820d5c⟩,
⟨4469,0x1bd6dd569b01e60d805082400c201c,65,0xa0a0b7e38443ea8e48225c436886a10c222ea26a02a082120b6e019406c05ad236e32605b40c97186011142148ee51e0c3cd87b30f681386231c7b589c413941ecc649074722901ad0707056c23680b747ec0f8a236c0b4c3658704055244f88d5039c1b5445008a3098e22d026847a8872709c000885150c0f⟩,
⟨4470,0x1b5010a08242900f303e01600ae05002601240780300168074022005,15,0x69c3d787700f9424c4079918a0424036079b0f41118e01448128064⟩,
⟨3498,0xdeb6eab4d80f306c0284120061,77,0x9e81bf41ca450904a60bc2447c858112b225c38446c78d8b0b54165c8bb07a005e628283ef845611b24698050008308a0019005491751fb03e847c50f871f0c46d87f411b51ab815b08da11480d680b4c3a38e0e0d9623208d50704073836a816e8f661ece3da04e181f9131a3db84638098004428a8607898e22d026847a88f6b1388272827002a9227c45008a30727⟩,
⟨4469,0x3645a6c08883cc092041010007403200c,14,0x45b80b4040e3e547d08f881f0e3c188a01146015000885150c0f⟩,
⟨4470,0x6c8b4d80f3070828409204101800bc03a011,26,0x5a0f95116e3f5846404a01c6a333c139047602c63c181dc845002be45d41ce0c75228045180288064004428a860784e0⟩,
⟨4535,0x41a05102480e004802000c8030010005,5,0x75602fc00a87ca80a8⟩,
⟨4469,0x6c8b4d80f305082400c004902080e806001d,42,0x46a803b22f80614085918e010608407c10fa21fac46dc06c06530b2e1f248bb081205b609940af816702ca45d422800641ed000902700051055244f805400221454303c1dc839c18ea24108a01146⟩,
⟨4470,0x1a6c088030008203a018008003e0190088030010005,12,0x1fb03e5c250016f0b9e00d80af816301500ee41f78e35⟩,
⟨4536,0x19a208882600e405a0248104040005,7,0x3507ca82e81f103e1804c039c⟩,
⟨4469,0x3755a6c07982841200600248104074030,58,0x5a88c1a1a9034446ae056c236636383e4898410240b7816e016d04bc1f7c2d5059700cc01948bb11b822901ad06198b68192e10a470708c8192438d465a844522ea3d447b30f681bb23db846389a122d03dac2700051055244f80110a2a181e0e7063a8904138827288a01146⟩,
⟨4537,0x67401c20a103000ec070005,16,0x1340d8432c044508ec194c65a8ccf121838d436584e001500e7063a9140⟩,
⟨4469,0xdd569b01e60a10480180092041,16,0x22ea0b4c8dc83b9004428a860782a9227c0e7063a8904138827288a01146⟩,
⟨1831,0x6f5b755a6c0798360142090,17,0x449088a11d865a8ccf0d523838365871822ea24106d50727228045184e209ca⟩,
⟨3498,0x19d012583841820a1,6,0x224844508ec32d46679140⟩,
⟨4538,0x6dfb4d824b0fc06a02320f907983040b00500248050022008,26,0x4c207af1c7824c46fd91a712f600e87ca09ca1e6c3d047b30f671edc231c04c00221454303c4c709a11ea223208a30dfd⟩,
⟨4538,0x6eab4d824b07983801b20c104c0124040011,46,0x54d06520ca615b01bf03b7076805d40bf11ba13d04484852119421d6439c87602dd18d01ecc7728ef21e6c3d044c68f6e118e26388b409a11ea222ac35a0e0e0d9602a0027839c228045180110a2a181e24104e209ca⟩,
⟨4539,0xdd569b02300f306c83241820ba01d0080032008,30,0x576109f15642a685368e880ca4194c2a4056c13d00df81db83b4077405d40bf0f361e8226344d08f511edc231c45586b4015000885150c0f⟩,
⟨4540,0x6f5b6fdaf410e05801e60e006c83241820980350184040011,29,0x85510da222025c04b905ca26105050a0e1c7838fc7200a121bf637f47440c6b223a439c7a88ee51de43d987b38f6e1386231c4e508ab⟩,
⟨4541,0xdeb6bd02c010107c83cc1c00c103081600a0020,13,0x85510da22205050a0e097012e471f8e401424270c46389ca⟩,
⟨4542,0x33a02050b003801820a104001f40e406102d01600a0012,8,0x9180bcc214086d08b612e025c84e0⟩,
⟨4542,0x6f5b755a6c10287f82c010007983801820a103e81680b0050,33,0x48a102211d87610cd81e2638884718984141c12dc487891311a246f87a88f671ed03db84e188c7228c268404c00221454303c8b40f6b09c024104e209ca⟩,
⟨4542,0xdeb6eab4d82050ff05801f20f307003241820a104d81680b0050,26,0x7570cae1c2a384c70b8ad8141446f889510ee223c37cc8de8ee51ecc3d9c7b409c3118e138045b8f06120827104e50dfd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨4540,0xdeb6eab4d80f90798284120040,62,0x6bd0d8e1b5a36f46df1114224037cc71e118d13081f7c41f82e505c221208df0dfd1d103d447b30f671edc231c4558c920d683e4c89791bc20323e548dd804f004428a8607839c0f1e46e88a88f6b120836a835486cb1c1c22dc46407181388272878307040e4e0aa489f1140228c13808b409a1⟩,
⟨4542,0x6dfb4d824b11883cc1920b005481840a2011,16,0x1564377c59187e01302204817282e105c63d447b408c7168826845150c0f⟩,
⟨4543,0xd3668f84620e806482c0152092,9,0xd7a156234445918aae168828a88520d5c⟩,
⟨4538,0x6f5b755a6c0798284120040,61,0x2f3111221c844c0694106024384c0897b237e46f82a4056c21d80ee87800c6b13d046f080c90411f2a3e5c7c991bb0f1e46e84820daa009e1ad0354839c1c1c1b2c46407040e303b94779098d13423d447b708c7013000885150c0f22d045447b589c413941380154913e228045184558727⟩,
⟨4540,0x13309281b20a1,3,0x24584860f1c⟩,
⟨4542,0x1b50d3606d81e60d9060829814209003c81c40d0041,32,0xe3e1b60820919a1f2e0e7023f808618a40df823b0c450c303d9c6ec80221454303c27002a9227c45008a308ab0e781ce83298ddf23781d1c34e8730⟩,
⟨4544,0x1b500bc03cc0f20710340160082037,8,0x12622534334871f1e6c3d044638730⟩,
⟨4545,0x6eab4d80f307483641920c105081c4082011,34,0x8a38904073802480400fd91f2e410882091c00e601a744f40e8812f645008a3098d1edc231c0110a2a181e27104e5098e22d026847a888ab0ca646f03a382d5⟩,
⟨4542,0x37adbaad3603cc1920c105082400f2071,31,0x24c44a20962237c42ac84f8aec156429b42b60f001e6c3d044638a2a181e26388b409a11ea21ce46ef91bc0e8e47048dd0727055244f88a01146⟩,
⟨4542,0x1bd6dd569b01e60c90608284120071,37,0xb23156446c0040004f22440e706f98c7d13d046f88e089b71ecc3d9c5a2098d13423d447b708c7004428a860782a9227c45008a308ab0e7a1ce839c8ddf23781d1c8dd0727⟩,
⟨4545,0xd3608c41d00c905b82c0152092,4,0x16462ac85a20a2a⟩,
⟨2772,0xda869b04ce10007c83cc1b20c905c02c0082011,20,0x15a80b582b611c1010044881ce0df31d1031f47b30f67229645008a300221454303c4558ddf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<72 then (if page<36 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x7400e48d40038231400dc01b0035006600c8018878b235646dc018002f005c00b4016002b005400a4014002722ec00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e11b500b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044231c010c02100411b0201008c4803f007c00f401e003b) else (if page<3 then 0x16202c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a02108be8083010402048c1117222e6020003f807e00fa01f08c7807b068001e803c8077 else 0x1d803ac07511b901d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa46e006a11b101a646d88bf80d201a2034006780ce019a033006580ca0192032006380c6018a031006180c20182030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2)) else (if page<6 then (if page<5 then 0x25604a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045808a8114022604488ce81110220043c087010d0218042c08501090210041c08301050208040c0810101020003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed else 0x2d605a80b4816802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c029605280a48148028e05180a28144028605080a08140027e04f809e813c027604e809c8138026e04d809a8134026604c80988130025e04b8096812c) else (if page<7 then 0x34606880d091b0232206800cf819e033a06700cd819a033206600cb8196032a06500c98192235806440c8018f031c06340c606f8232846ec0c5818a031206200c38186030a06100c18182030206000bf817e02f805ec0bd017902f005dc0bb017502e805f48d9017305de05c80b8817002de05b80b6816c else (if page<8 then 0x3c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4 else 0x444088010f821e043a087010d821a0432086010b821622e8085410a021304240844108020f041c0834106020b0414082410411a0234c081c10302050408080c1010201040007fc0ff01fd03f807e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e4)))) else (if page<13 then (if page<11 then (if page<10 then 0x4c2098012f825e04ba45f012e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c08941120223 else 0x5420a8014f029d0538462c14d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca09901318262) else (if page<12 then 0x5b00b5c16b02d505a80b4c16902d105a00b3c16702cd23180b3016582b407483c008c902ca05920b2016382c6058a0b1016182c205820b008bc02bf057c0af415e02bb05740ae415c02b7056c0ad415982b223000ac415802af055c0ab41d682ac05560aa88d382a905500a9c15302a522d40a9015182a2 else 0x6300c5c18b031406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b212b056a02da)) else (if page<15 then (if page<14 then 0x6b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a3834506880d0c1a10341233407ec19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d0319 else 0x7340e641cc0397072c0e541ca039307240e441c7838e04420e2c1c5038907100c541c38386070a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a) else (if page<16 then 0x7b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb01d583aa075246881d403a7074c0e948c383a307440e841d0039f073c0e741ce039b else (if page<17 then 0x834106420c0417082c105420a041308241044208040f081c1034206040b081410242040407080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db else 0x8b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843b087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041f083c107420e041b))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then 0x93046cc8da0497092c464c24a849409261248248848f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c117e08ee11d823a847408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c else 0x9a413448bb84d0099e133826684cc0996132826484c8098e131826284c40986130826084c0235a12fc25f04bd097812ec25d11bd097212e025b84b6096a12d025984b2096212c025784ae095a12ac25504a90950129c253116d233245ec2528a460948128c25084a0093e12788ce049d0938126c24d0499) else (if page<21 then 0xa241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d3 else 0xaa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a0513)) else (if page<24 then (if page<23 then 0x198616402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e0afa15f02bd91a30af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa0553 else 0xb9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c0230c16fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c90591) else (if page<25 then 0xc18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec4f185fa0bf217e02fb85f60bea17d02f985f20be2451c2f805ef235217b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d0 else (if page<26 then 0xc9419241a30648233c465c32386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32185c30b06150c28184c30906110c20183c307060d else 0xd0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc619888e006610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c8c2864e0c9a4620326064b)))) else (if page<31 then (if page<29 then (if page<28 then 0xd8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a283448688 else 0xe0a1c103818702233e1c048dd06ff0dfc1bf437e06fb0df41be48bd06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac45b836a86d40da61b4836886d00d9e1b383668a050d961b2836486c8) else (if page<30 then 0xe881d0c3a107410e801cfc39f073d0e781cec39d073923021ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039307250e481c8c39107210e401c7c38f071d0e381c6c8ba871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c203838706 else 0xf081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a30745)) else (if page<33 then (if page<32 then 0xf801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad23541eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e301c80078087800d03c507890f101e1c3c30785 else 0x10001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c1) else (if page<34 then 0x108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c4010801 else (if page<35 then 0x110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841 else 0x1182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a22104418881)))))) else (if page<54 then (if page<45 then (if page<40 then (if page<38 then (if page<37 then 0x1202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047391a511cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c6118a231046188c2 else 0x1282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a24104818902) else (if page<39 then 0x130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a18942 else 0x137c26f44de09bb137426e44dc09b7237c26d84da89b4136626c84d889b0135e26b84d68490234826b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982)) else (if page<42 then (if page<41 then 0x13fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf else 0x147c28f451e0a3b094428e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185020a031404466c5008a00) else (if page<43 then 0x14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a846608c8038d14a629485288a50149e29385268a4c149629285248a48148e29145220a43148429045200a3f else (if page<44 then 0x15702adc55b0ab515682acc5590ab115602abc5570aad155818605558aaa15522aa08c18aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a448ca8a90151e2a385468a8c15162a285448a88235e2a1c5430a8515082a0c5410a81150029fc53f0a7d else 0x15e82bcc5790af1232c1c005780aef15dc2bb4576116b15d645b05750ae915d02b9c19f8ae615ca2b905718ae215c22b8056f8ade15ba2b708d70adb15b42b6456b8ad615aa2b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab9)))) else (if page<49 then (if page<47 then (if page<46 then 0x16622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2218dc2c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be414f917115f02bdc57b0af5 else 0x16e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b32) else (if page<48 then 0x17601c9c5d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b72 else 0x17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc46845ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f288c20bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb1)) else (if page<51 then (if page<50 then 0x185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc8df91c1 else 0x18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d) else (if page<52 then 0x195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b22de326864c8ad81930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7122b231c06378c6d else (if page<53 then 0x19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab else 0x1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa46f067e0cfb19f433e467c0cf719ec36a867a8cf419e633c86788cf019de33b86768cec))))) else (if page<63 then (if page<58 then (if page<56 then (if page<55 then 0x1ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c8b80d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a else 0x1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d69) else (if page<57 then 0x1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9246346e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab else 0x1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea)) else (if page<60 then (if page<59 then 0x1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a else 0x1d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e71071839c07378e6e1cda39b07358e6a) else (if page<61 then 0x1dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da645e47690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea9 else (if page<62 then 0x1e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee8 else 0x1ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f29)))) else (if page<67 then (if page<65 then (if page<64 then 0x1f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db84638f6d1ed83dac7b50f69 else 0x1fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa8) else (if page<66 then 0x204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe8 else 0x20ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028)) else (if page<69 then (if page<68 then 0x214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a88349068 else 0x21ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8) else (if page<70 then 0x224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e8 else (if page<71 then 0x22ce45988b2916422c645888b0916022be45788ae888222b8456c8ad115822ae45588aa915422a645488a89150229e45388a6914c229645288a491480d9845188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128 else 0x8b49168))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 2, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4546) : wantedMask i=outRhs i := by
  by_cases hh36 : i<2304
  · by_cases hh18 : i<1152
    · by_cases hh9 : i<576
      · by_cases hh4 : i<256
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
            · have h := outPg192 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
        · by_cases hh6 : i<384
          · by_cases hh5 : i<320
            · have h := outPg256 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := outPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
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
      · by_cases hh13 : i<832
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
        · by_cases hh15 : i<960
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
    · by_cases hh27 : i<1728
      · by_cases hh22 : i<1408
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
      · by_cases hh31 : i<1984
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
            · by_cases hh35 : i<2240
              · have h := outPg2176 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := outPg2240 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
  · by_cases hh54 : i<3456
    · by_cases hh45 : i<2880
      · by_cases hh40 : i<2560
        · by_cases hh38 : i<2432
          · by_cases hh37 : i<2368
            · have h := outPg2304 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := outPg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
          · by_cases hh39 : i<2496
            · have h := outPg2432 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := outPg2496 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
        · by_cases hh42 : i<2688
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
            · by_cases hh53 : i<3392
              · have h := outPg3328 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := outPg3392 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
    · by_cases hh63 : i<4032
      · by_cases hh58 : i<3712
        · by_cases hh56 : i<3584
          · by_cases hh55 : i<3520
            · have h := outPg3456 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := outPg3520 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
          · by_cases hh57 : i<3648
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := outPg3648 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
        · by_cases hh60 : i<3840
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
      · by_cases hh67 : i<4288
        · by_cases hh65 : i<4160
          · by_cases hh64 : i<4096
            · have h := outPg4032 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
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
        · by_cases hh69 : i<4416
          · by_cases hh68 : i<4352
            · have h := outPg4288 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4458, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) j)) : ∀ i<4546, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
