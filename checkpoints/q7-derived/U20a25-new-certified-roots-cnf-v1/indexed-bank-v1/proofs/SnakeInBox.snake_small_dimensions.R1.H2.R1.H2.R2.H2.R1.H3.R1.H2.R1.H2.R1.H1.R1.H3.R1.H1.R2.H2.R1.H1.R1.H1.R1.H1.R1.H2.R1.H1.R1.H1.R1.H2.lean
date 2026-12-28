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
    let pair : Nat × Nat := if page<72 then (if page<36 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x1a708020e02080737080301a005020a0e020a0512250a0b0230e001fc4f20510f0729080301af220705020a020110090403c520070c04031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c35080418031d07090309070203cd0818080808040808020425040c030306070236ee043503091806032f8d02b449082f29081014090303bc08111404070d070301af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508060332dc507f070a10010608090401c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a5010503a038040321050131cc201805057a0414080103c5010503b038040311050135ee40163949050201952b3906040301952b3b04180d060101c020100f040201c0201c0309050136b84402210705011001d70a0e10080706080101c020100807050231e847300f01050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050215010233dc0201800a040232ec01030189010334c45a2656040378010408010331e801800604040201c02018070302040700,500) else (0x71018007071206060201d7280305040201a708020707020f37010c0a0101c020100304019f2127090f0309070133e5040801c8040238010220010333b1040c04080601290f0a3f1b200d021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f0703260a0905031506040c0807031203050708010601012f853f02fc260918191016050a01061ad20202061ad102023c01022ed903b3086704032f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807022d33d901e003071b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f20210c0201af143c031e050232860408340417210703318a018040201818060230dd59304f050408030d02160b02713402082608020208070c0b032eab028b30027e4f090810090414090818040315070204872f8503d61d033c06032d33fb01b73018050434a8357a4904052d33fb01b33d080710070304a80f07090705032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e0335db7c032404281907032f339177330214300f0a1f1f11010e150f03019d0c340c030d03090c03050b00,543)) else (if page<3 then (0x2f9002f8041f14240f1a130901318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0236da180206039b142904061e06026e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f01f0019b152b02030513040c0d0236da21040335050401bb14111c040432a55940241b05041803090a0233845020470917091f080332f004af08070907060336bf3c041721030405080230b50395330203040120030902328a5a03030117010207090301db100e01020304020f09010e01012f30871b028301804e121001460a0201e00b0c080339060201e001100a0438060233d43003040c1406032d01f92fd601b0301c0606780b300b0231b83720206901260702319248200807063218191f0a0201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050236e605300f0913060260019007080c0431010f0f0a02318a7b085d01180603318a01806001170504349e085c180402042010010e0b0232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070301e11b01020c050204b52ebc1c03a90188050335aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf6721070603318a01e1020501c021180304318a01e1170106050301e535b1020533b10280240304338d03d8310703190104080c050b00,591) else (0x31b87710390f083c070132d458062208381e35080132a420018040010f0f050c090231ef4041250333060136da0c09032409062d080101f730cf01801031372b070132f003a641071424060301b7091f030414040b0d0818060232f003e7071818110f070201c11e11010e0502338d03ca0f09010e29072409012d33f901df11010e060301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022001020801020420020133e5040874182506020c03840802050602151e131f0b013191792618110504318a0180400f082106022d01f931866f1c042c251c090231850185241802021c0401170a0230a102bb01802f181910070202bf30a2038d06562a0707091b0a01318a0180410e08220602318a0180370a1f18011a080133d161163804022d32cf018060170b2d0702318a0180410e082418070102e81f0243061203031509013001cf12120c30060201e0130c032d0502160a08781f28060232d45806620f0f21070202eb33ab0a43330a0509080301c137020433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e032316010410080201f80702045729040f05030d070202d001072d02a5318a01cf08210603019f301118040301e302a42f8502d8019220090117090336de2419040612060302ff30f9310197380906030a430a290a0702050306070b0204b532ae380505120106080204872f8503ea0c38050336f60c1424040302d2318a2501aa0821060401e535910917040720401f07020b0c090117030414050e00,601))) else (if page<6 then (if page<5 then (0x18010308080202060202012f33fb42027c3008072109021001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201bb25020401c0201807040201c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c02010080703060101b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c184805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c3c050a00,498) else (0x2f8502b301804020240705080130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670804019f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e05060201c0201f030401c030020501e0100f0302040601318a0180053b2001171608020a764019120f050a050202080c0010100202180802021e01030e0103060240030136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e01030e0103060220030102b201c0030c111f060201807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c010101e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e0102308a01e0180d01820503380802070400,413)) else (if page<7 then (0x1e0100f030401e018020501f0080703023c060132d32603486739060133d830557a180908070809300b0102ba2f31c3113f782807013d582b38040301af1435030335ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e060101b1102f03042f050309101709070435ad7e12070920060f08030e724f2906010509080301c02711030401c001060f03020430050534a83501aa11080705070201c0300f030401c038020501f0080703021c0601318a7b083d2018060202eb33b5373f0a050632db01913f030707070504180a0130f401ff061b1709401e220807100c0201e432f97a18110729070302be32d4251a10080701801a090332f004aa0508070907070202b301c02018010611070101c0201807030e060101c11e1907140d060131b80180370c1d240602318a01804020180c06022ed802b201803828190603318a0180600117010b070201b718082804031e625f1906010519080310570a0f40270a0e050b0a0334a9780a021c172107042d33af01bb25040501c02018030436d6084108070506052f12063803020407080301b70a3803044601ed01a6112919060401b70a370106050301d90719040205060201c0201f030401c038020501e0180703020c0601018a45181e04011307060945181903020401070c040705020a0f0101e00118060533060202be30a102d852082014351f09022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306080800,600) else (if page<8 then (0x3af010503aa010503a7010503a20105039f0105039b0105300c022220300c022209013e5722091f1207071f090104b5328a052209100f11180902318a4f36020831210703318a0180053b0f110117160901318a0180053b0f2a15070136c42b380709070f0701318a0180053b0f11180c0a0a0a00018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180810030140010308020e030132f94a18182018091807030d0b014004020202020c0301083802022020020204a2010320180202300103101002023001031008080301400103200103211ab20204231ab11e020605014001032004020202020403014a201f03026a100f0109050061480c0305071d1807420f0f410d0101e0100807033e060101e01002050180610f0807050301e0100906053c080700,370) else (0x2d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060b01020907022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c708111c0311060101c0201c03030e0601048931e1045c410c06025b651b10140503358f01082d358d5b045c0505019f1c41030401c11a21030401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc03030608050101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f03020c070034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010122010133c601801d030110010108010101c020100f060501040101020b020001f00c03030201f00e01410401048732b805220907090f112e0a0103211904030c240a0800,447))))) else (if page<13 then (if page<11 then (if page<10 then (0x3001031010020230010310010302010332ac01c03f0a0710010e020f0a00018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060101c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c060230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803014001021001020420020102a432a302020818020110300202201002023c0410030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e0c0800,367) else (0x2eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060131907f20211f20090107200a01318a1c03110c03090416025c0b0201c0300f03021c060133811076130402019e2f85038a107712060201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea40090180050202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040201a131802017097106021009000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201002023e0210030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e020f0400,415)) else (if page<12 then (0x2e338006127705022020020233986702033010020232914f37030334ab0104019d3390070920050101ff060a201105024330b70180403f0a071f08014001031002020201f70809010631011e08011b01db767a0f05043b080240010310041c030102ea30861b02ca080632019808022f8502b36120105e060202be32f9522850050230861b02d8018230180602028a60601f26120602348d0103400103100103019d339709080402020602020404020233f801ee020107040318080136f018110e010915070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030130b61801a83f0a070106090f0a010180403f0a071106020180403f030f10060240010320020e030103db2f8502af5b045c4407020180403f090b10060240010320040c030130b6027c043e021d031805144f0117060910012f8602ac7d043c123607022f8504aa02034001032008020232ac0180403f05021a070302be30a102d87a500907070202060202040408030103db319047051309211311223a0718070e0130a1426101e709311e041c3503110c0031e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d012eea1b01bb0196193128070338019711071805073801a807090f19100f0901770b015001901f090f1913020a0a2750100d00,511) else (0x3903804060e050236960a3e050c270a0e080302eb308503f30c2711070510090133aa6f1c0438191c070202eb32fb07011c1d0c04070602110804020e0820011b140232ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a01318a018708022f21180b0801038c0441060e07060236fc1d020109120309080136e33903140907060101c01b21030401c0201c0303060601019f221f0117070602402817050401170106050a01318a0180370a1f180a070201be1d021c010207070201c02018070302140700368f010135e1010132e30101018001016001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010308040c0411330701039803041f0406039807051a02041c0125090103da010403d6040321040132d618061940021d0701038c07180140050203931801103007120700018001011b02d10189200402101040030120010310023e03012001031004020202023c03011b03d12903032001031008020202060202040438030102be32f91b3729050332f91b3708213037070101e4308502e707061a1011086f0a0232c51b02ce7c1020050b30110a00,470))) else (if page<15 then (if page<14 then (0x38f1806011130060136a136072101190707020180350b350405012108014001883601051c1e060418600b05018040380305019907120f1a0601051c090102eb33f60e01260a090513090101804038030501a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070103ed453287431d020a04020c0a0b0101a320020532e101cc601d0401841e070501c1021d030432e102c901881e1a031e070336fc010801be0108241d020109120109080101c0201e010504060132f90330473b061f070201e432d32663100721170302051e0c0232d4254a680918070316090001800101600101080102044002012801012401011e010110010103e016370904013801023c0408030140010304020603013c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e31309030809300701018830b0018037090f080924090136e437020432fc7d03340414060201872d34e24803020330080436964803020c270f070336e3010603a5010603a00106039c01060399010603953804060e10140700,454) else (0x2d31df02022eef02f04303022eef0390230302732eac03ad0204018006012ed702f4407f0401308a01c0192c7b05012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e70080131b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b0133942807030718472808012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b479060401328801047331db047c040201c0201f030204060131d90c0804030c1f7d0804329f01067331dc037a0201031808000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c001020180010340010308100202040c100301200103081802023e0208030140010320010302040403012d31aa02d423180601500803201e02023808020238010318010302060217040036e1010603a20106039f0106039a01060397010603921806011130160700,425)) else (if page<16 then (0x2d34ce020334817a2003023481019202032f34b43203031808020235b20509100180050334c6126e0303358f320703035d33e76719060140070101e12f01f732bd1a0809103f0901338701f80a023c5f060320010308023e030101ff030e130402338701f80d3b5f050320010308043c03010233cf019e01053b060101f807030f1e05022d34ee02032f34b43a03032001030801035b34ef02045b34ed01100402020e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012d32cf01f80711012f1f0801021e02013298710b0401205717080101872d31bc03a6483818070210010236960a3e12260a0e070232c40195220a2d02010707100a012ff001e01f03020c01af070233ac019f0202309a01c03e1213720602060a410d02700602083802022020020220180803012c33fd0240200609200117070b015c31ef018d01857307041409390a0201804035090105130702081801c003034001032002020232d4254a680a17010608010a08781f23050201b334c41f201b261f071c09022eef03bb4f20030506014001032004020202020419040030a201a21001c0012e01910701328a01027131e10180180400,466) else (if page<17 then (0x2020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc0309182105024020020204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a05000180010134f92040190400,363) else (0x1c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e0202080830030140010204200201021e0201018633ac28083820011a080101c01f200306081307011010020120200403012d0a1811250228112f09030b0104ac010201c03f146804024001032002021d0400328601027131dd02022d31db0180030131a21827030608070306090731a2182703060807050401050402030e0231ae271514040d02750801308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d9401003033299080873040231d03f050507100a060a680a022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e0201801b0400,434)))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then (0x19d31910180403f05040c0c090130851c02d85b57050301e430a102d86340070818080201c10e300504010e0702028b01c03f030f0609070132ac0180403f0908090708011801b70a0620030608070306200c002ed70390019c030101800101328108087204011e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e0220030134e8437e0a080d060334ad018001850e0a23060201fe0102071b1d1f07010204020235f7661f1a03031c07014001030208020201fe01060822110718080140010302100202080810030120200202021e020301019d31910180403f0908070301c31c200a0710060235ab601e22072006020f011f0b0032b2010245328702021732850180030130b201c01d0a17060478080130b201bd0624210870070130a202d7131f1803090c08030283111e0f010905096a090130b201bd0624170613070230b201c32426040330a701bf0a1f0a0e09030c09032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b0132ed41020e020c030d0a680a012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe010504081006012eef03b3372020031e07000180010133af01fc0d375b050333af01fc0c0f384c04401d0900,534) else (0x40c0202080830030131f81c010307111009460902404002022f8503ea020332880c2f0303328018081708090126080320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709180f0a262009080f210e001b01eb0180600f10063b08015f3070030403db2ee901b1183e6753060d131f050c030180601f030204380701018732f304180a08027c08020180601f03020c060201e233945f0806131f600909030180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0903050710020180601f0307080607020180601f0c080429070135901d019b030204080f21090135ec10102638051c070131b2018d020826061d031b090132ac018047083505030180403f030204060232ac01c7083003020202180901018040013e04040180411e20050506025801f82f850285720e0a06012f17090c0302bf338b21101109050917350401170d010180403f030e050235aa01082d34e93f0818217f070430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050501c31c20030605030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f09050435aa08380180040633b301ff2120013610070701c10e3005040535b0404a300302040107100a010180403f0504090f200800,551)) else (if page<21 then (0x3808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f08060121200601018040380601050c07012c32e102cd3f02010912010504160a08300e010912012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d0703040394090c03180425070134e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c03008070302240700018001010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e30210400,393) else (0x2d3329010043d050302d33290102021093f070101f0080703023c06015a33a026182f1029070101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f0c032d01b531cd01ae300306010722074c130d0133ab070977040231e6436e030233c6160c4c040233c63d31030234c43822262612060132cf30100183040230a102e307182d0b03600802339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f04023291186814040232ff0105713290020532d1301001830403339801047132a97a0303338110091763050333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02270400,410))) else (if page<24 then (if page<23 then (0x34dd018202032f34bd02730403080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080110010308200202021e0202041c2003014001020810020102010201f80102043011010e080101803d122907050907010838020233fd01033010020233fb37020334ab0104019d3390020433de4f0709040230080803015b31bc020d5b0230e001ef083018380671130520110e025001a807123005035001af1206200a070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a902022f3293020201b430a302f5022c05023383311203027132a3020433b40c02040180050133bb010332cf40020332ff10206904012d01b731ab01cf0821110107280a02018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f001070c1c060330d002c4210717050433942001070c04071108033288380401050203190c015f0b0133c60103339801030390133d03021d2043280400,437) else (0x34ab040f030132be02081c610c0601338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e02010c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c040201022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e05013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001012f34bd026b1040290700,403)) else (if page<25 then (0x404002023398370203103010030101800103400103018701e332bb0e161a020e0801018001034004020202020c030101e32d31bb647c1f0938200f110f080e0a0f0133fb0104019d32e0020433c63730070905010180010340080831040032e102d10e02681041070101f00f03020438060101f00f03021c0502019101020b0109060301f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f20090802048931e1045c20030607020180403f030204060202ea30a2292320019e301d52112f180e03080f0132e15201ff21200136103a09022d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac0180110301300102318801c34a224605033e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe010918202e0600,465) else (if page<26 then (0x1b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060232ec07062a0f14060331b601c3390212050301c0380711040301c03e020601f80601050c050301c80f2c060107070310600a01318801f80612135d060101b12a070e03100e52080101c0380601052b060201b718290601210f07022e213e0801b603070215190604020201090107080805090151180171329b4b35040101f806011130050101f8060121040201f807020401fe011110200501010d180613050401070a1004520d02070f0227030204010707220b030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a501024001020408020106010140400202780103380802020404020103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d0201090601452d99067a063206000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030101ea01807f0603081f310800,440) else (0x5b2d33e0450183030507032d33ab01ff03020330070201fb04111017050201ff0503091116060201ff1404180809060101a001fa020601030208040408041408380f0003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c70030140010308010302200202041c0202101060030111030d1c0401050207155d0b010711101705050710010d0c4f0c0101b72d33e8105605035b2d32ed01cd3101241a0803060240030134a30f07121703020507100a1e0608330f0108010302103003012d01b431f70187086919062a09013484018e0140161a050a12090201f80711010f210601080103022002021010020201ff050c070a20060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090233d801857a08091017070234ad01807e1514050335ad01930a0a1605023485018006731e0c14070201ff0809110e080a0701400103083802023e0208030101fe0105090a29060201fe010e0a092007070104040201400102080102780602030101805f100c030137070004b101013388010232cb01024332c902024332c7020233b20401800301019d329b077904017132c3040878050133b60a0202338a010433b404080276360600,469))))) else (if page<31 then (if page<29 then (if page<28 then (0x33920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe010207182003070104023b0300338901022d338702022d338501800301019d329002080b1161070101807c020141050132c62031030101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b08016c02053a08000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020001f80703020c30060132fe20044d07142d070101800e57200207020e08025b32d101f807050c070722090101f80703021c050233d7018e01021e361f0208120a0201f80705030401ff03020c040301ff060b030333ab018e6a070703050210090201f807050d040332fa01f807080a050301d201ff050c010f060201ff030e030d20060101f807050c111f060101f807030e13050201f807031e031d060101f807140418050201f807140d0f11380700,456) else (0x1fd16290502110960080133cb080202030306082b031e070802018a019a161019070a1502590a0130f301f9261907050501991629050202180f5109012c02be32f95211500601019c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d009010707030618090232ec490e1011050231d20201be02201f070a08023f03020408040c040b0306480c013f03020c07050d10080230a202d30803061801030b0a470b0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010102043c030103f001020404380301040c02020808300301041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f152d070101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810050234ad018001880b0d20060101fe0111150219060101fe01020f130c113e080001800101308601c736144e050104023e0301380101020e300301101020030132893b080703120c470802404002023c040201018001034002023d040001fc0303060830060101fc03030618050201fc0309030401ff0306081020060134af018001910f07193c0700348301012f850102432eac049003010180010132cf3010763b0500,492)) else (if page<30 then (0x2027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301290405080703150a08020e01cf2101050405050401460b012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070135af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d17040201ff09090f04020389030b0602040a070201fc0311030401ff040d07091b06012f2d32fc0185730711070301f807050c040301ff0503091017060134ad01800184010b100716080101ff03150c14050135af018912140c05012f33ab01920264070a0707180a0202be32f952113017060201f708061b070806010b030c040b081810123f0403410d00048a0101338301022d33810202019d329102022f2ff4038b018004012eac038b057b040101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a071060400900,458) else (0x18a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e01030e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a012d32cf0180600b0c05060802018060100c030306070101d709100108050301d70a0f08010605070101e01008070302440700038a0180020140027e030140047c410400,325))) else (if page<33 then (if page<32 then (0x401020210020160200403010180700c03040160200202700103101002020c020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012f34bd02730403080820030110010308021e030110010308041c030101e430a202d71b3708092f080201f708060a040201f807030f061806012f33cf65211905021010020231d101fb0735095706032f34b4320303180802022eea1c01b27c73222c0208025b34d00204358f1a1f0110050130861b02b357090107071805340f0c0120010308020e030101e2349e361c0d05013585060199030320010308040c03010818020232b601f00f0504012607031b03d1190303101002021001030808080301200103100206030120010310040202020204030130891b5101f94050200503490a0033d2010233a701022f33a501800301050304030e1f030e40090132f91b213f040232f9010530a202d71b32040332f91b2f032e30060101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d5001261009480a00,416) else (0x101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e04010c042003011001030408180301600103101002021c0410030120010304020e03012001030408080301600103041c020210100202700103100103040c040301200103100202020180600304180a0701024d0a00181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c0802120f0c032d0304084509012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120104b0300,399)) else (if page<34 then (0x40418030133f83e2f0302602002021001031b03d109101005010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d390a0101f00e010918050101e01e010504084e070003b20102039a010202fd01804d0300,343) else (if page<35 then (0x2d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b050135b20e573204040e572108040203070103560b0035cd0186020101800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02023499018502022f33ce180801830502349e01042f33f302042f33f1027e040201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c030110080202020618510400,402) else (0x7c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101807c020121050135bd0103358f201903012f35831e62110d06012f35831e621205022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b41a0303081808030101800103200206030101800103200402020202045904002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c04050135ec1c3c030435ec2335023705022e2360030335ec5802290e025807000180010106022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011801021e020803010401011e0102338701f80a023c570603180802020602570300349c0180560300,369))))))) else (if page<54 then (if page<45 then (if page<40 then (if page<38 then (if page<37 then (0x5b33ed01030d69060101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f06030835060201e01f03060833060301e00f1009010832023b090134c201035d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326070c0305050731061128070134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b0401018b349e0f0829490602060a600b000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe010504081006010201fd050705020529023e025e0c000180010104021e030104080202020618030104100202020e0202080810030160200202041c0403011c03eb0202018001032002025d040032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012f33f1027904012eef039060030130a302da40084e05012f33ce20403e5b0600,477) else (0x5b32b301f0153b37100301650a005935c102011734c102022d34bf02022d34bd02022d34bb018003012d34b640310a0e0601029230bc02c7053b16230c080103860d01020b0501339e427d0604012d35bd02022d35bb02022d35b9020233840185020201b234bb04018004022f34bd02042f34bb027e04022f34b0084043050231d90180120302028f348502032f34b90140310e060303a6010403a20104039f0104039b010403970104039301042f34b9780304080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012a01b607090f05061f090f260b0102021c0301020602020404180301020e0202040c02020808100301028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f0302040870600800,377)) else (if page<39 then (0x5d34b701202039060234b30678030334b108012057050334a9080672040434b1080171040402b301041c361b0602066a0a000180010108020e03010804020202020c030101b533800204020216050f020a020c07060209160913012d35aa02032f34bd026b040308080803011002060301100402020202046904006f2ee50202592ee30180680400018635be0201018735bc020101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e010208080202060202015a2f01f72ee901ef01842b25111a080901670e005935bb02012d01b634e103015e01f632eb030101e333d4018d030134d701022d34bf02022d34bd02022d34bb02022d34b9018003015b34b207012063060134ab060c026c12060134ab0e6f060f05015b2d32ab01ff101117094704070b0103ac31d90e720e050234b971040b040234a90806720602060466090001800101080102041002010e0101048931c5080854080c07010801020c040803010601016f19e802077119e7086806020e07020c0102080802020404020102650200,414) else (0x2d358902024334db0180030102983f0402142404081e0901358501042f3583067a04022d34ba40310402338101fc0608064f210406720a00018001012c02be32f92a0820111f080102020c0301020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1018003015b34b9014039050132eb0e12204908060101b732eb404906027007000180010102040c03010404080301020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040104025128040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b7020134e901022d34e702022d34e502022d34e30180030134aa070801403f060102d231d90e720e05017134ad0878040234ab0e72030334b10107018934af080140310608080134e101042f34df02042f34dd02045b34af067a066a0600,394))) else (if page<42 then (if page<41 then (0x35ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a06000180010133f501c03e1213120807010202047904001735990202358701022d358502022d34ab0202018934a9020233d101800201338701f80d124821060134ff0d12291807050d0f780a000180010132c401b11e01c017181011010e0a020206027704000180010134fe023e030234fe10304c04012f3583067508050104020603015b2d31f702c331251a0702040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301025b01022d01020234d402010180010103dd2ed803914604015d34b420030108010104010102730200018735b10201018735af020101e134d7020101e134d50201358d01022d358b0180720400,390) else (0x2e120070907080907020f0504010f08071b08080806080d0212200601060b0603011e19071305045602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df0108029e41100e01050406080202bb2019080706030a080101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001810200308101800180030001807f020035ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060101fc03090f092f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e080133af70018c0d0210252f110901029c0312131c041f0704338f029c0d262d07030e0c7c0a00,488)) else (if page<43 then (0x300103101002020801023e01031e01030e020803010191010b018d01a63003070907030c03070b0101c0201003041c140c0309040f0703028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05210a0208020e0208071907031e0a0201c0310e051c05022202af11010f3f06035b32af01b7072317060402c9310e030502ed010707090706030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e010090638050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060433ab04060e040519010809100f03070d080304190709070401cb26120604090915180805040105020a060f0c0310050b15090105020a06010e0c03028809100f191306041103110408070306030c0a03018d0401a229040d1004080402ca3f0703071001030b0903308d02d70a201005050a01b60a20030d050a090101870b00,477) else (if page<44 then (0x3010020238010308080202221ab60203221ab502033e01030e010306022003012d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060101b001c3320304010c12200a18060201c0350901050c0718080101c007191e010513070101f0010707050b060209130903110c18070301c00f121704033394170205030707090709025c01c2271a06011701060902041724030112060130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a0907020609060b1e0106030f090101c020020507050a2111180705080202a937040c0c0703020d09010c01011b01830401ca22040807040401ec0405030338070232c503020c102f06032fd81b4f01fc01020903090c200c07180e0202ac03300f0915060202bc09100f191006036001900f091820030d08030f05041f1907090f080201c31a0a17040409012b060107070405010e0b02043401ac0c0404071910030c0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f300806020f300302041801050409031a1e010501030507022d01e332be070718022f17010a0b0138010220200202180801870300,521) else (0x1e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030e0f060202a501075001a807111028060307140d20080721070101a708120807031f1f080101c0380204060b10030503110d280404061b0f1904042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c06013209080304030a0410090131df0907090f032d070301a201b20e310e030d070301c038020407061b201807060301d72404030e050101c020180705050201c0201f030401e0180703020c060101b102020c0c0336070201b718111f040301e01807060b0501019101ac142803050f070201e71803022b0806022c0408030409030306030a0231dc0a320809030b0602090a0101c0010601020b01091820070501c31d100f040302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f05140717080201880b00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e0103060240030101e0100807053d060102aa110601210f30070101cf10190601052b070102af05090121172807012d32fb01df030501c31c11080722060120010201e0100f051d2001870700,495))))) else (if page<49 then (if page<47 then (if page<46 then (0x2ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070101b001c0201e0111060102bd011e1904040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b3290709200706012d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040002b00f0504010f080741090102b201060401d10b100f05030198070812040501e0100807040301e70c0804040301b1040c040803033e01880900,375) else (0x1c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c007190718050301c020100f0302018c070033e10101019d32c6020160010140010130010124010122010101bd03271814050101bb05201f12050110010101e01e01090b050101c0201f0909050108010101c020100f06050104010102018b020002bb072907092706012d01f00f09011703130a260a0102b329040f24018a0600,372)) else (if page<48 then (0x1f00f0302041806012c02be32f91b3711060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102d82008070603019007001e01030e0240030120010310010302043c0301200838030140010210010202200201081802011030020220200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e030401bd0a160a170109070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420018d0300,355) else (0x2a20d130b350d0601232001de01051a06040216200c0c0102af1801103007019207002f856b01e00f1005044708011b02cc020c200502101040030120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a203005012020020232fd0103301020030101f0030c091b1d1f070140010310021e03014001031004020201f0030c091f19031c08014001031008020202060202040418030102b10d020820191707012e31c1400302103002022f85038a020320200202200103101010030140010320020e030123060a060a01de0d0406110713061a0d0f01400103200402021c0308042905031c030809081c030c080132af010340010320080202020602020404020202ed030309010303070201c02019060208060101cf2d030a040231e601043c10050301ef010531e60111210e0907060201910a0001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f030204380601021e01d0021204021503020418021e0e0101c0300f03021c060101c0300f0306050201c0300f05040301c03f0302041801900700,418))) else (if page<51 then (if page<50 then (0x2d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101c020020501cf111c030306060101c02018070302019407000236950201358d01015b34b6020101e301025b34b4020160010133df57020148010144010142010133ce0f012036050102b804290425050120010102c72d0f1b0401040e430302029030e03b0f02b3012011080301c31029031015060101b70641011105027301c00c32010b0613080103040e4711050102b10c0b2b0213090d080108010101c01b2403022f8624421e019f1011210e100a02019f1841030301c020020401b718111807060601040101221a02010306120703030a0102019302002d31b7020102be010502bb010502b6010502b3010502af010502ab1804024205012d32fa01a907070a0e0220260a012e308d02c91f19050330bb02c91f1207071701920800,400) else (0x2004040199040001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c10030120200202200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a71806011130060101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d938040301950500,365)) else (if page<52 then (0x20010201fc03111104020401020240020110010202af1c020930050101fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e020201fc030a5204033c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c0201113006010207083003050302b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180840030120010308023e030120010308043c030120010308100202020e0202040c30030140010208200201021e02011010020131ef40020208380202202002022018020233ab1010030230a202d71b2f08080601400103200206030140040401990400,315) else (if page<53 then (0x18b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c0504080f21070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020103901e020110100201202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e100601712eae03ad02019c0500,387) else (0x2aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c0300803040301a607005001010801020440020101fb0411071824060120010201f00c032004011801011401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102cc010602bc0c041904060e070102b00c030504030c10190c0a0101c0300807030201a4070020023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003061801a00800,353)))))) else (if page<63 then (if page<58 then (if page<56 then (if page<55 then (0x2d32ab01f8010621060201ff03020c102f06012d34ba02032d34b802031001030801032f34b1020502b70801200402021e0202041c020201ff03020c07182007010c03050403150c0318090133b30102400102081002012d32ab01f8030421200f0801020e02016f31e04003020838020232fd01036f329002033010020233ab0709030230080803010c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af080601212001a60700,353) else (0x551a820204571a814003033e021003010c010140010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e010101f00e0109390501100103040838030101fc030903152f06015001fc03212d050101f00f03061823060110010304200202081820030101f00e011e0401400102300102041002010e01013c010237199202053919910208360502301002020c0402010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc030918200501339001026f32a3020202d90804020e02260702019d32970c0201ac05002d34aa02032d34a81003022d34b00203080802025b34aa0f03035b34b2020402ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f807212f01a90900,363)) else (if page<57 then (0x3e0208030101fe0105011b20060202040b10061a060201fe01051c07190707014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f061b040201f00f0306040301f00f05030401ff03020404035b32b301f001020c060502a901020b01070218080201f00f0505172006010c060a1103050201ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c01011001030208380301100103022002020818200301301001af0300,380) else (0x2200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe011414040201fe010504150a1901be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc0303190c19060101fc03090310141101bc08002f850102432eac039003010202400301300101040103022020030102f520080e04013c01023e02040301040201bb0300018501fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c1005025201ff050c010f20070101f80711070c1d060101f80703022b11060101fb04031e170901b80700060240030101f80304030e310601080103021030030108010302200202101020030108380801b70400,423))) else (if page<60 then (if page<59 then (0x200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b1501c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c020208083001bf0400,321) else (0x41c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c0103020202030101f00e0101cb04002d34aa02032d34a61003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed120603071806012001020801020210020110100202100802021e01030e020801c70400,330)) else (if page<61 then (0x80102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e030120010304080801cd0400,308) else (if page<62 then (0x2be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e030104080202020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1001d8060006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600,333) else (0x801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb02002c5834e90301018734b902015b34b00901ea040008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e605005934c00201080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f03012d34bd02022d34bb02022d34b902025b34b902032f34b108040201e40600,310))))) else (if page<67 then (if page<65 then (if page<64 then (0x1e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f504002d34ae020134ad010133ff01015b33d602015b01022d2e02022d33d401f30300,292) else (0x1bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9029f0200,278)) else (if page<66 then (0x1a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c402c90200,278) else (0x19c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a702ed0200,278))) else (if page<69 then (if page<68 then (0x7301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a0038d0200,267) else (0x4303d902005f01015c01015801015301014f01014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017803b10200,217)) else (if page<70 then (0x3101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014703d90200,214) else (if page<71 then (0x2b36fd02001536fb02002b36d302002b36d102002b36cf02001536bd02002b36a502005901012b01010236a302002b36a10200369e01002b35f902002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb01012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020033eb0100019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003503fb0200,274) else (0x2b37ab02002b36ff0200,10)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4546 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4546, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨769,0xdeb6eab4d80f30648304142090,66,0x1b384740ee211a47348d0a1a9e32f81e08094094832941d2049a19302bc888190f7230c451059a8c40137e2be4558059905dc28a018089f71e7a3d287de8fbe1f7e38bc5020a0b13963f187e2802214d431884e611c013be3ea028682c8232c46608cf08e90ef01ddc3bb07750ee838d4346868a1aa41e085ff0739⟩,
⟨2551,0x1baad3609281f00f307403641900a905081840a0008,33,0xb2b16b2329487e03c12288068c7660a281e7a3d287df1198233c272c7e30fc5139847004ef8fa80a1a1f348d48fc2140a282c4aa0af914d4318871a8d52⟩,
⟨2551,0xdd569b049410007983a01b20c805f02e01600a905081840a0008,16,0x15582cd464c10fc221045e872889f715f23ef47df0e2f14d4318871a8d52⟩,
⟨4546,0xda869b01e60c1054028412006102c0124082038,20,0x197e01480728fe21fde40580d580e905fa16648d1850d00b20b208cb1198233c00885350c62⟩,
⟨4547,0x6f5b6fda6c07983a41b20c806082a41420990308124082011,52,0x20603f88311017b05f81db04e10a4e1b9430f87661189229e450c0369105220e44102348c98197e33046528fa81e7a3d747a50fbe1f7e38bc7e30a041f8a282c4ef9198233c14343bc07770eea1a3434500590044255057c8a6a18c438d46a90782⟩,
⟨769,0x6f5b755a6c0798304142090,56,0xc3e00f48c3914b0c8041c48180fe1228044fc03e8fed1fde3fb865d80e5238626e44fb91c2060c25503aa80590f9a0c04346868a1aa41e083ba07750eee1de079e8f4a014c00885350c62139847004ef8fa823523f085028a0b0a1a0b208cb1198233c23a45ff0739⟩,
⟨1567,0xdeb6eab4d80f30640284120068,44,0x12de1eac083031b038401540e18fde20800c1807100640eaa01643e68f8d1f303f1410a80a6004429a863109cc2380277c7d411a91f842814505850d11d22ff848282fa0e063a2c1808739059046588cc119e⟩,
⟨1567,0x6f5b755a6c07983a4142090,37,0x1097205c1d70267076a137e166436a82ee14503b7c30f89b913963f187e289cc2380277c7d4050d11d22ff847a8905140a282c7ae82fa0e063a2c1808739059046588cc119e⟩,
⟨2551,0x1bd6dd569b041a0f30648284120068,32,0xeb81d8c514094219a0332007f10971fda272c7e30fc5004429a863109cc2380277c7d408e917fc1ce43818e6411ea24147458301233c28145058f5d⟩,
⟨4546,0x1bd6dd569b04180f80798324142090,52,0x16ee31048c0918619d811a402580570782333c4e109420ee21da83b18a52099c166436a82ee145028105c909cb13be3ea07e30fc5004429a863111c0140a282c2868bfe19ca0be839c82c8232c466037607031cc83a2c180919e0c3e40b87f00fda⟩,
⟨4546,0xdeb6eab4d820c0798324142090,39,0x2928676076414a411a4267004b23040f7802b90ec07822ff04a10cd01dbc47087ed0fe0205c28107e2802214d431885028a0b0a1a2ff867282fa0e063a2c1808739059046588cc119e⟩,
⟨4547,0x1a6cd1f07f41e60f107403241740a9,7,0x2ddc6209181230c3ea06310b92⟩,
⟨4548,0x41214403201840a804801e009004001d00a0044010005,4,0xf1800ec0570ff9⟩,
⟨391,0xdeb6eab4d824b10485e02880f3074032414209904001e40d205801c00c0022008,48,0x1f62399c6760ceb19d411a48e211c31494270850c852d0e220d9036109a00d9026844b781871f1a3e607de8fbf1f8c28107e29198004429a863109cc2380277c7d4050d19ca1bb03818e640fe42508664119e140a282c2cc82ee⟩,
⟨1730,0x6f5b6fda6cd1f05e01e60e806482e81520a104e826c100079034819c0b0038,19,0x3ec47338cec238629284e10a1913401b207d40fbd1f7e3f185020fc51416277c6750ceb⟩,
⟨1730,0xdeb6dfb4d82090bc03cc1d00c905d02e01520a104e826c12808003c81a40b004101d00c004800c,28,0x21f42bd46370d9e1ace17642ee0233138426044c1096f0d8433a87c68f981f7a38bc7e30fc514d431884e609df1f50468037606d5⟩,
⟨4549,0x10c083440a0b204001e40e805a02c015007803a01c0090028012,3,0x195018b0341⟩,
⟨391,0x6f5b755a6c0798324142090,86,0x6f085d91cce08b078491c3101227084d0096f13164714525081e08f4245811180ae012011d023486c200ba015802d018720fa3fe4818902d205813382cc86d505dc1d8c5140942190833406640cc501fc27dc81a90971fda47087c68f981f7a3efc7178a0413963f187e280a6004429a863109cc2380277c7d40fc2140a282c28688e917fc339448282fa0e720b208cb119823401bb03818e641d160c048cf061f⟩,
⟨1730,0x69b040a1600a004701e60e006002000c20580280104060020,26,0x42c08510636207c23d00ae089c1a28216868d0da60d8027104e309a213385058fbf014c00885350c6208282414745919e⟩,
⟨391,0x37adbaad3603cc142090,67,0x2de857c0d67166a2cc05bb90fc22ec45d48bd0e51138428a03b1076314a41b082cc8b59198a41c88180ff9097a03987f08fe21fbe3f78183095401c41d543e681870c3e0be87320703120a3a2c180873911d22ff87de8fbe1724272c7e30fc5004429a863109cc2380277c7d411a91f842814505850d059046588cc119e⟩,
⟨769,0x3755a6c12583cc14209004081840b0041,30,0x66807cd060428a007103c10ec60be804509cb13be3ea07e30fc5004429a863111a91f842814505850d059046588cc0fe41fe2061c381919e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨769,0x1baad36092c1e60a104802040c2058,49,0xe50197645d489f867b15be2be4344868a0b3228a01ee03d907be1b781d2004e0318015c05b03c10e7c0c0479e8f4a1f1a3e607de8fbe1396277c7d40fc61f8a00885350c620a1a0b208cb11981fe2061c37607031cc846785290961⟩,
⟨769,0xdd569b04960f30508240102061,25,0x2fa0e7c03881e0830307fa23844748301004429a8631050d059046588cc0fe4030e1c0c47a8905233c28145058f5d⟩,
⟨1213,0x6eab4d824b0798284120060,26,0x18188e90eaa0ff807f06e1078235286640942004429a863102c8232c46607f881870e06399047a8905233c28145058f5d⟩,
⟨1567,0x6eab4d824b0798284120059,25,0x2fa0e7c03881e0830307fa2384474802214d4318828682c8232c46607f201870e0623d4482919e140a282c7ae84bd⟩,
⟨1849,0x6eab4d824b0798284120041,35,0x334051403030f9a1b5407103c1099c0be804509cb13be3ea07e30fc5004429a863111a91f842814505850d059046588cc0fe41fe240c80c38703233c0c0425e861f⟩,
⟨1877,0x1baad3607602300f307003641820ba04c00e8040008,7,0x32ec0d10f3d1e940f048cc119e⟩,
⟨769,0x3755a6c12583cc142090,65,0x8940742015427189b9060c1fc872603030eaa45d489f8adf0d121a282cc8a2807b80f641ef86de074806700c60057016c0f04370873e0e72187c1808961097a1bb047a8e640e0624147ae8f8d1f303ef47df09cb13be3ea07e30fc5004429a863111a91f842814505850d059046588cc119e1fe2411083a8187⟩,
⟨1213,0xdd569b01e60d805082400c2019,17,0x30307f606640450057016c00885350c62059046588cc119e1fe2061c3a90301⟩,
⟨750,0x6eab4d80f306c0284120061,16,0x5dc16641818cc30fd60f0425e89cc2380277c7d402c8232c46608cf0301⟩,
⟨750,0x3755a6c0798284120061,48,0xf9a0164668017e145021d83b1862205f40240046806d08d2126865f8cc10d1a0f04345008a1aa423a417709cb13be3ea07e30fc5004429a863111a91f842814505850d059046588cc119e1fc83fc47ff1032030e1d487458301⟩,
⟨391,0x1baad3603cc142090,20,0x1401a34345094a12840bb8745875206023fc40c382c8004429a86311196233046785028a0b⟩,
⟨750,0x69b02300f30208080032016,9,0x5b0b32062c1b300b6004429a863103de⟩,
⟨769,0x3755a6c12503cc142009,69,0xa280d3236ec4df89b916e246187348a4a122c2be43e682230442166402e005600b63ef47df8a041724272c7e30fc5139847004ef8fa823523f083bc07760ee838d47f88ff91fd842647f783fd11ea0cb8177047409481d4828683870d143dcc05b002214d4318815702b01d160c407ae89421842281450583c11828061c8cc119e⟩,
⟨771,0x10007c83cc1920b805802a414c08a,7,0x45e85b88e491b7631887de8fbe⟩,
⟨1213,0x10007c83cc1d00b805802a414c088,6,0x87e117a166a39447de8fbe⟩,
⟨1567,0x6eab4d811908003e41e60b805802a414c08803081680b0008,22,0x3eb09c2007e37284dc84bd0f9a0c0c7d40fc61f8a2e484ef80a6004429a863111c023523f085028a0b⟩,
⟨974,0x36a1af410a08141e60b703c818408203c01b807c032005,14,0x59896f0cba1b2036703ce0ec63e347cc0fc5016c0f7884c83fd⟩,
⟨974,0x3755a6c12503cc1520a1,48,0xc3e2aa057c87780eea1dd01fe830114500f3847a832e094802d87ae8fef1fd60bb81c3850d08e80ab871a868a1ee60ac074583100ea425086108a0514160f0460a0187233046784e611c0004429a863109cb13be3ea07e30fc5⟩,
⟨769,0x1baad3609281e60a1,43,0x10024e01fe13f0169c06901bc0b320f381809030202a3fbc7f702ee015012901c384740d140ac015703de1ee63a2c3a909df042a143418809421842281450580b6078230500c39198233c00885350c62⟩,
⟨76,0x2320a803a01c80d404402080e80700300148074010005,2,0x260474⟩,
⟨974,0x3755a6c08c83cc1500a1,64,0x99017fc25200d20d0a39188bb918319d81138234804c14941e804c1876414a425bc4dc8a28099c03540d700470b4e016c07485991f1a3e607df0a0413963f187e2802214d431884e611c013be3ea02868942184228145058ce507bc1b8460f8e640e060c041e08c14030e46608cf0ff1202a3fb88180fef⟩,
⟨1849,0x1baad3604641e60a101e00c003e008,44,0xc3e17e851404a109481d8c52904c8099c468c4e589df1f503f187e2850d07fa23d44828f5d128430845028a0b07bc1b8460f8e640e060c041e08c14233046788180fef1b662aa05350c620b2017041e70187⟩,
⟨1877,0x37ac0f307882e016e0b0057829811c08702080fc06c01f,12,0x17ae381c8830a4e0ce612ac3950fbe1c5e28107e28a0b⟩,
⟨1567,0x1baad3604641e60a101e00d8038008,59,0x28a030f876314a4135c3aa8abb1ba2161057c86891f7a38bc4e5850d07fa23d44828f5d128430845028a0b23401bb01ef03c118283fc48180fef1b662aa05350c620b2017041e70cea190c11a48cc0ce5138418d439c844e0dc2307c0c38e640e060c048cf0fa813be3f187e291c0⟩,
⟨1567,0xdd569b02320f305080f0038008,57,0x1177230639447348dca149428a03b2076314a40cc030f89c20c6a1ce47de8fbe1f7e28104e589df1f503f187e291c00a1a02d80110a6a18c40ff447a89051eba25086108a0514160f783708c1f1cc81c0c1e08c14030e3fc46d983ce089c33a86758469233046786728301⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1567,0x6eab4d81190798284038008,36,0x6e60e1c3428af90ab2128438705ff0cc4187c643044e08d233948d006ec07bc1b8460f8e640e060c041e08c142330467880f8feb1b662aa05350c620b2017041e70187⟩,
⟨1849,0x37adbaa07f83cc1bc0cd05f02c015209104081a80c2041,19,0x45b06160dca231427085250a281cf01d883b2076314a4281050589cb1f503f187e291c0⟩,
⟨1849,0x6eab4d811907f83cc14201d,57,0x118c1cea2f6870389c20c1215b831a84c0099c1ce47d40fbe1f7e3f187e289df23801bb01ef0ff120603fbc2c805c1079c20780570ff91fd8143423a06e1183e399038180b6078230500110942184246607e10a0514162ae80c38a6a18c433c0678849a08da46786728301⟩,
⟨1849,0x3755a6c08c83cc14201d,58,0x53d9106103e18242fd067c0d121a2826004d40eca293839c8ca819e02ae824d00ae08da11d07df0fbf1c5e28107e291a30a1a25086108a05141602d80110ce50dd80f783708c1f1cc81c0c18083c1182846608cf0ff11ff23fb08180fef1b662aa05350c620b2017041e70187⟩,
⟨1877,0x6f5b6fda6c12585001e60c0054824410005801e008003e019,29,0x7551576270834486090bf418d426b8330098013387d40fc61f8a468c4ef80b6004429a863106ec07bc1b847320703233c36cc2c805c1⟩,
⟨2027,0x37adb7ed3668f81e60c905d02a414209d04d82040c2041,14,0x8e18cec137e270852507620ec829487d40fc614083f1450589df⟩,
⟨974,0x1baad3604641e60a1,61,0xe671bda470c52505d9137e270838605e60c6a1d5426707eb0f9a01706758cea0c3e11382348739079c40c07f78ff11f503ef47df8fc614083f144ef802214d431888e011a91f84143467283fd11ea24147ae89421842281450591a00dd80f783708c1f1cc81c0c18083c11828061c8cc119e⟩,
⟨1567,0x69b04960f3058028411004101e80a0032017,23,0x1a242c20387190c113823485d908e8179838a0fbd1c5e29a8631119819ca46803760e640e0646786d98599⟩,
⟨1849,0x34d824b079832414209104400a0038017,44,0x1d762e500998abb166a374487b90c8220c161056f8ade15f21a243450387190c33a85d6844e08d23ea07c68f981f7a3ef87178024004429a863103c11828466067291a00dd83990381919e074816406d98599⟩,
⟨2027,0x1b7ed36092c1e60c905f02c01580a904b023811006102080f006c024010007402800c,35,0x8bc7fe06350bda02b84df881f166a29ec87b910615be19f0344868a1f503e347cc0fbe1f7e38bc7e289df004436cc2ec91a015f037443760e640e0646785350c62⟩,
⟨2027,0x1baad3603cc1580a1,74,0x7e60303149c292851404d4116422c481800e31ff8088423d0894071403243f58af81ba228105c909cb13be3ea07e30fc523801bb01d2005600ba36cc2cc861f0b202ae8678049a08da1ce43e680d723523f0802d81f103280cb41e703fd11ea24147ae89421842281450580b6004429a863103de0dc2307c7320703078230508cc050d030e46786728301⟩,
⟨1567,0x1baad3603cc142037,65,0x117a188239446dd8a5214501300458903001c63ff0110847a11280e287de8fbe1396277c7d40fc61f8a1bb002b0db30b32187c2c807390f9a035c8d48fc200b607c40ca032d079c0ff447a89051eba25086108a05141602d80110a6a18c40f783708c1f1cc80f0460a11980a1a061c2e305f70fd61c0c180919e⟩,
⟨391,0xdd569b01e60a1,45,0x10f70b0e2b7c344868a0c3e359c3f58db30b20166402d81f10748065019683ce07bc0ff437086ec11ea307c7320703120a0c0405b09420782308460a01870a1a3ea07ae8f8d1f3046608cf002214d431885028a0b⟩,
⟨769,0xd4d69b03500b805b82c015a0a904c021c0e406102d0160070020,19,0x1f43e682c8009c2ac055401f11372161c6bc8d6713be46588cc119e014c00882e08af9⟩,
⟨974,0x1a9ad36092c152098044821c0c205802080e8070020,15,0x19017d0fed0f9a0b200270ab0155007c44ef8215004446588cc119e⟩,
⟨1567,0x34d80c0048016008203a0168080032005,17,0x271fc201347f7006e00ae0be807f02c8232c466020083de1cc83a2c8cf05e6⟩,
⟨769,0x3755a6cd1f03cc1800b805802a412c06102080d8040019,46,0x4328f0c10a23be058e813316362aec30f83ce0bb2374418083fd1f7e009001111a91f84061c8d0070408022be48830ade1f7c38bc86410f715be3e607c68a6a18c41a243450fa807bc23d44828e8b233c28145058f5d⟩,
⟨974,0x33a026612586401f40e105802a4122087,3,0xb0c5540310⟩,
⟨2027,0xd4d69b347c1a807d03001700b0054824010e05802080d8040019,41,0x851103e070003780790f9a009c558044e1372161c0258d791ace40c07f090411fb017647f78fee1fd6187c07f11a008021a282e08af90d120f787320e8b05f41c1002b82c8232c46608cf0022⟩,
⟨2551,0x1baad3668f81e60c005c02c015204101b0080032017,31,0xf943e4889407fc0e8047487eb079c250818088f5120a3a2c7ae8fbf233c46a47e10a051416432087b8adf1f303e345350c620d121a281d20fa8⟩,
⟨1991,0x69b04940f305301840b2019,4,0xf8e0fa41fd88e9⟩,
⟨3267,0xdbf69b33f81a808803cc1920b805b82c015209003080c0040008,21,0x6e02fc17641870d67137e161c59a8ab01f503f144ef80220b822be45350c62059046588cc119e⟩,
⟨4546,0x1baad3668f83f01a807983841820b805b82c01520900308104040019,42,0x4dc8e5103843a3803c8a2802fc068c18307cd19863f848208fee0114015c17d02c81f7a3ef84e58fc61f8a00888cb1198233c27308e009df1f5046a47e10a051416468038207c70f042be45350c62⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2551,0xdd569b347c0f305c02c015204101b0080032017,36,0x163a256855d8d3c1ba22dfc6b385870ee62aa08e1094a1ee61e084fb8b92030e170457c910515bc3ef871790c821ee443c8ba8adf1f303e345350c620d121a281d20fa8⟩,
⟨4546,0x34d82240e006a01d40c105c02dc1600a9050024410e040,8,0x16fe1d086b38a8c0b0e2aa05c905c1⟩,
⟨4549,0x11207001d40c105c02dc1600a90528280114040,4,0x16fe1d086b38d72⟩,
⟨4550,0x68f8452224075030416e0b0056029811c08a04001c40d00500100044010005,12,0x211a3f8c316017913d40bc80370bd70bb237445bf91a0⟩,
⟨1252,0x6eab4d9a3e12588a444810107983a41820b705802a412008e0308124040019,41,0x107209c83f847f200e205ec17182fb91c61384372851401a3060c0ff44b08b9213963f187e289cc2380277c7d4070415f223d44828a0514163d745290057059046588cc119e004429a863109b9⟩,
⟨2551,0x6eab4d9a3e07982e01600a901b0080032017,45,0xece1d1c3a344a104e40f9a2a985580d550b0e47148e107410dc239903a909f722ae443c87b9105220c2b7c56f0af90b823ea07ae8f8d1f303ef8717919e172429a863111a91f84281450581870e081a2834483a4⟩,
⟨418,0x3755a6c13306202020f305b82a012008902000e8040019,26,0x7f881a205e01f2451407f2059a2d3416409cb13be3ea07e30fc5232c4660200805b0b3200885350c620dc239903a9119e⟩,
⟨4546,0x7e03d01d808083e41e60c806082e0150098,11,0x39306cc0cbb1d243a3879e8f4a1f1a3e607de8fbe⟩,
⟨418,0x3755a6c07982e016e0b0054025811204001d00d8040019,58,0x9505550a8a23580d501ad213240548060fef1fdc3fac06505b407f428a08e107cd15520688529074122ea450c8ad10b9220a440c88391060cf42abc7ae89cb13be3ea07e30fc5004846a47e10a051416061c200868a01d20f6402d8599004429a863109050dc239903a9119e⟩,
⟨419,0xdd569b049619008083cc1820b004882200c204901d00a4040019,36,0xfa0068c40f0a28151e3a484e105a80356272c7e30fc5139847004ef8fa81f84061c07490151fdc01381fe88f5120a28145058f5d07b2100402d802214d431888cc119e⟩,
⟨419,0xdd569b04cc24b0cd06402020f306082c012208801d00a4040019,23,0x2c746190abc1e183be056387cd0346250816183101eba3efc5350c6223523f085028a0b030e3394732119e⟩,
⟨419,0x1baad3609984480f305c02c011004001d00a4040019,36,0x3280ff47f8894205e03a3851402cd0590068c3a090db2194272c4ef8fa81f8c3f148cb1198030e02d81ec805b004429a863108f5120a28145058f5d0dc239903a9119e⟩,
⟨420,0x3755a6cd1f092c3f00f306082e005e0290130080032011,23,0x1387f788e9202c0690514009805d60b348cc09cb13be3ea07e30fc508020f6402d802214d43188482919e⟩,
⟨752,0x3755a6c08083e41e60c102a80e8052019,27,0x40540d68fee0b5016fc0ce89c212843a487470fc61f8a46785028a0b139847004ef8fa8080202d807483d900b600885350c62⟩,
⟨420,0x6eab4d9a3e07982e016004001b0080032017,74,0x4b786c800a0426480a8fef1fdc013845883fa14500bc052907432226433058a02c803482edc6ef889408d23744304838808da2bf45600559093419e057a1177220a068c0d106e111ea39904828ce50ea43d747c68f981f7a3ef871789cb1f8c3f148cb1198233c281450589cc2380277c7d401870e081004345068907480f6402d859913ee00885350c62⟩,
⟨752,0x1baad3603e01e606101800a4040019,16,0x8e031c5141198233c272c7e30fc5139847004ef8fa800b600885350c62⟩,
⟨1659,0x1baad3604a02000f907982e812c03801b00c0052008,17,0x67b0f9a15640d581a8139847004ef8fa823523f085028a0b01d200885350c62⟩,
⟨4546,0x69b02300f305b81e00c204101c0080032008,8,0xf9223a40cc8194016c00885350c62⟩,
⟨752,0x6eab4d826612503cc16e04101800a4040019,25,0xede0f921f340d590151fdc470851682f012943dcc4e611c013be3ea08d48fc2140a282c07483d900b600885350c62⟩,
⟨1659,0x3755a6c12584641f20f304b010407003601800a4040008,9,0xa52099c19ec81810151fde3fb8732119e⟩,
⟨4546,0xdd569b01f20f305b810406c0300148080032017,23,0xf9444a07c9074023a40ca067b145a02d81d203d900b600885350c6211ea2414178068a233c28145058f5d⟩,
⟨420,0x3755a6cd1f03cc1700b001b0080032017,32,0x1fde4058027004707f428a08e1090505e0169c0d2005b07b216644fb8f5d233046784e58fc61f8a00885350c62139847004ef8fa80e0810043450689⟩,
⟨752,0x6eab4d80f305b81040740360148080032016,65,0x894069a12c4485844e128409a4573004c1dbc23a42a3828e0cf61e804c188f50f921f3409508ee12de133848281ab035c011c06a81a805e0169c02d80e90b823d747c68f9823763f187e2919e004827308e009df1f5046a47e10a05141602d80110a6a18c41a281ef0fec20183ffc7f590151fdc40c07f782ee⟩,
⟨1659,0xdbf69b04cc24b08c83e41e60e90548160092008,20,0x10a2207c3e987d1138400fc6e509b91f50282c7df8fc61f8a277c053002214d43188482919e⟩,
⟨1659,0x3755a6c133092c23210007c83cc1700b705802a4032008,28,0x15be45d45560e51097a19ec18887cd06063ea07c68f981f7a3ef85c900a6004447008d48fc2140a282c7f58af914d43188482919e⟩,
⟨769,0x1baad3668f84960f907982e016004101b0080032008,46,0x24d075515cc1c3018088e91494250859a0fba1ee8372855409c2059018d417d04ce14a419ec3c10fa81f8c28107e289df232c46608cf11c0140a282c34503de1fe240c07f782ee15f2166417801a40e0829a86310689⟩,
⟨1659,0x36fda6c0b805201f20f307482a40c20580248104074008,23,0x25bc3dd07a10c58070808607d60ec4188c31a89c21b9426e47c68f981f8c3f140110a6a18c427304ef8fa8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨769,0xdd569b347c0f907982e016004101b0080032008,38,0x56f91751558394425e867b0f9a0c0c3e38e8e12943dcc74583011f503e347cc0fbd1f7c2e488e011a91f842814505868a211641047f702ee15f2166417801a40e0829a86310689⟩,
⟨769,0x6eab4d9a3e07c83cc1700b002080d8040019,55,0x3b6458e8abd1384433056f863521f643dc2670f73166a29487a88dbb06061f243e682c800b8015c0f88301145a3ea07c68f981f7e3f187e28b9213be00888cb1198233c47008d48fc2140a282c0c3868a07bc40c07f782ee15f2166417801a40e0829a86310689⟩,
⟨1659,0x1baad3609984961780a003e01e60c905802a414c09804402000b004101d00e0040010,37,0x2c3197c43308a210fb16e22cd454509c2137218d43ae04ce1e7a3d287df8b9214d431884e611c0030e28a04e589df1f503f187e282c8232c466047a8905233c28145058f5d⟩,
⟨1659,0xdd569b04cc24b0bc05001f00f306482c01520a604c02200b004101d00e0040010,25,0x10f921942cd41e709bf12841da83b1867b1f7e29a863111c0140a282c51409cb13be3ea07e30fc5059046588cc119e⟩,
⟨472,0x6eab4d9a3e07982e016004101b0080032009,69,0xdd11ace37e82c3867e21f2440c86510c8163a0a8013404ab096a293824d0a8718662a183b9894a1ee63a2c33d81d80f9a0b2002e005703e23d287cc0fbe1c5e28100111196233046788d48fc2140a282c0c384010d140f787f88fff1fd640c084c8fef05dc2be42cc82f003481c105350c620d1228a018089cb13be3ea07e30fc5⟩,
⟨1877,0x34d9a3e0c883cc1820b8058022006c028,16,0x1ba2359c6fd05870cfc43e488190ca21903ef87178af90b3229a86310689⟩,
⟨1907,0x6f5b4d819008f03cc1c20c906082e016e0b005482801220880308104040016,23,0x9a015004ab096a293858e849a150e30cc54307731f503d287cc0fbe1c5e28107e28a0b233c2be45350c62⟩,
⟨1907,0x37adbaad3668f84942050c805002200f306482e01600a9044020008203801b008002c008,33,0x27c04ce18242388dfa0e54126833f0af4220643dc66182fa05901dcc7df0e2f232c46608cf11c0030e46803820fff15f229a863106891d163dcc4a5068a⟩,
⟨1877,0x6f5b755a6cd1f092840a1780a405002200f305c02c011007902c0104070036014008002c008,29,0xa900590214018307d203761f343b9875514d431888cb1198233c27308e009df1f5046a47e10a051416061c2cc8e8b1ee61d8c4a5068a⟩,
⟨1877,0x6eab4d9a3e12503cc1700b002080d8040019,45,0x1bb060c1f341640ab015501d543e3894a232c46608cf09cc238046a47e10a0514161a281ef0ff11fd641047f08fee206042647f782ee15f2166417801a40e0829a8631068914500c044e589df1f503f187e281d8⟩,
⟨1907,0x3535a6cd1f03cc1800b805802a411205802080d8040019,13,0x10f715be1fac5560aa81f503e347cc0fbf14d431883450689⟩,
⟨872,0x3645a6cd1f092c1f00f305c02c015209003c8160082036010006402c008,46,0x68b8de812840da023487710ec6294830891822206012c26705d90b8c43e087b82fa0c3e1fac1640fbd1f7e28107e28a0b004429a86311196233046788d48fc223401c101ef0ff11fb03fac7f08fee20603fbc1770782⟩,
⟨443,0x6eab4d826612586a42f014807982dc1600a904882200f20580248104070008,24,0x376221c4a10b1d05862af48660adf21f643dc7c68f981f7e46785350c62140a282c4e611c013be3ea00c38310⟩,
⟨443,0x3755a6cd1f03cc1700b002080d8040019,70,0x5ea0e071bf643205270b1d13841db84438abb09b01d7001f8dd10e1c26e46b38c8a166a161c0dd87cd0cf60c401b4077307f423d43c109050eaa0760514030115f216641781099206041047f78fee1fe20bb81ef0f5d140846784e58fc61f8a02980110a6a18c427308e009df1f5046a47e10a051416061c8d0070408021a2834481a4⟩,
⟨472,0x3cc1820be05e02e016e0b0050021c080036,6,0x88891050e8419cc7df0e2f⟩,
⟨752,0x69b347c0f305c02c01520a004c0244080036,28,0x15be2af487b8b140b0e2eb86b38b2d1ba237e80ec073615182aa07d40f8d1f301a283708e640ea4467838205c115f229a86310689⟩,
⟨515,0x1baad36099849611908083f81e60c104f01b007c02000f805802200e,42,0x11a030b1054041c0378a4a1384207c7478e8d0406214444a0942096012c825a8269209841147ff8a4e1fd83fac7f88fa81f7e3f185020fc513be08540110a6a18c4470047a8905233c28145058f5d⟩,
⟨515,0xdd569b347c0f305c02c015c0a904400d8040019,58,0x747094207f40ff40c6020313cc1d045cf027c21f243e02270e3f0e542ed02c38d09090407602c20d67165a377c6e886091f503ef471791a0016c1a280d20ce511ea24145028a0b1eba1b8473207520e08170457c868900ae0b2017801bb0802061c8cb1198233c00885350c62⟩,
⟨472,0x6eab4d9a3e07982e01600a904400d8040019,21,0x58721f435c888301d80ce637e81018fbe1c5e29a863101870d121b847320752233c06ec38205c1⟩,
⟨472,0x3755a6cd1f03cc1700b005480d8040019,45,0xece1d1a3a384a104e41aaa47143a09157221e43dc882910615be19e03e68aac154c2ac00ec02f015f23ea07ae8f8d1f303ef87178b9214d431888d48fc2140a282c0c384010d141a243708e640ea446780dd8704⟩,
⟨418,0x1baad3603cc1700b705802a011204001d00d8040019,4,0x3442ab05350c62⟩,
⟨515,0xdd569b347c26609404001e60e105e02e016008802000a4040019,38,0x3e68e49035628a017582cd0586433088987431f7a3ef87df89cb1f8c3f144e611c013be3ea08d48fc2140a282c0c386e11cc81d488cf00e907b2016c0110a6a18c445dc0d18704⟩,
⟨515,0x6eab4d9a3e13304a01e60e105e02e016008802000a4040019,23,0x11c2d40a2813843a38746820313963f187e289cc2380277c7d406e11cc81d488cf070400b600885350c62⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨418,0x1baad3668f81e60b805800d8040019,50,0xd4028f051c09a425a89420406377c6e88609149c37e871f872a093419cc57a11050346068880a8fff1fdc3fac7f8818b00b60f64074859903b01b847320752037606907df0e2f14083f148cf0a0514161c1005b002214d431883450689⟩,
⟨71,0xdd569b347c0f305800d8040019,34,0x80a80471fdc169c02706e107f4016c73209050b323a2c5140daf1c7038e436f01a20d123d748cc119e13963f187e2802214d431884e611c013be3ea03820401⟩,
⟨418,0x6a6b4d80f9079838416e048,4,0x1dbc1f243e68a2d⟩,
⟨419,0x14003c81d40b204101f00e0060020,3,0x131c4738711⟩,
⟨420,0x8842000fd07983c01780ac,8,0x1bac39ac734918222bc3e347de8fbf⟩,
⟨443,0x12506601b20c90500264128087,5,0xe351ee62a4c6678aae⟩,
⟨472,0x1baadbd83e00f0072,3,0x3f144fd8a26⟩,
⟨515,0xd3602dc13e097,3,0x29a85730c4c⟩,
⟨717,0x24a08003e41d00d806082f817a0a004f825811c08a,7,0x45d45b60e4d1cb634347380e53⟩,
⟨752,0x8c010407001d00c8058028008,2,0xc583c4⟩,
⟨769,0x4420fc07a83c01d20cc05e02c015a08c,5,0xef7173c3e246bc115e⟩,
⟨872,0x11803d81c20d806b831813e087,3,0x32805738d33⟩,
⟨1252,0x49419a06d02fc13c09b,2,0x67b8cef⟩,
⟨1415,0x19d008c035c12e0870208064028008,6,0x1e5049a03162b9c1d203de⟩,
⟨1553,0x69b016c036,3,0x37783428682⟩,
⟨1659,0x69b036c0f605f025812a036,4,0xc2219f06458c8c⟩,
⟨1666,0x19a208c026008203801b807c028008,3,0xf280cd03c1⟩,
⟨1669,0x13303f417809d04d026412c088,10,0x8700c6a21a8345c5940cbf1ee63a2c6728c83⟩,
⟨1806,0x8c01f20f206d0364192092,3,0x312076e8edb⟩,
⟨1877,0x369c0f3,2,0x7e30fc5⟩,
⟨1907,0x364023007903681b00d006482e0152088,14,0x5808b2f16842a906db0d691efe2a8c53c0fae234a46a48d69126⟩,
⟨2027,0x44009a0490180080022005,4,0x2f20c1002c806f⟩,
⟨2551,0xd790364192099,5,0x8a4114623006668cce⟩,
⟨2694,0x36400da06c8350192099,7,0x224446288ab11e827dc66711b1⟩,
⟨2695,0x1af406d81840b2019,3,0x224c1f983ef⟩,
⟨2704,0x364011c07083741b6011,13,0x4690120345448b002214f046603a90f5f233c46948d491ad⟩,
⟨3267,0xd9006781c20db05b828013a01e,8,0x19d2124c24d0a78233c46948d491ad⟩,
⟨4038,0xe703781a00cf065022410e04e,3,0x21205598aa6⟩,
⟨4546,0xd9008241c20dd06d8110048008,14,0x150075016e20782348f021a2a008853c1198233c46948d491ad⟩,
⟨4549,0x6f5b7221fc08003e81f00dc05e01f00ea065,5,0xa4a145439a44c58a1f⟩,
⟨4550,0x6a01d00e705802a4122087,3,0x2cd457d0aa8⟩,
⟨4551,0x6803081600820300148064028005,8,0x202a3fb80d7019407a2016c07485af⟩,
⟨4551,0x3401840b004101800a4032005,2,0x8e380b6⟩,
⟨4552,0x7f02000fd07603841b60bb,3,0x3d8872f8f59⟩,
⟨4553,0x1bd6d9085e01f80790340160082038,4,0x1494281035e86ca⟩,
⟨4554,0x92c1b60bb,3,0x11106728414⟩,
⟨4555,0x12507301d80dc06803341940c4,2,0x40d0840⟩,
⟨4556,0x1a6c0408104062029,5,0xe8b0e0618fc2d3919e⟩,
⟨4557,0x49417a03f01f00f605a,2,0x51d08f2⟩,
⟨4558,0x49410005d02dc16009f04e0264122087,4,0x154e2a086608e8b⟩,
⟨4559,0x21c080030417c0b0050026412c088,6,0x6468d3c164a443c8698ccb⟩,
⟨4560,0x36a5b2303c81d40d4066,5,0x9701f2a3e284c7898b⟩,
⟨4561,0xef04041fa0df06d035819c0c1,3,0x3c2874b8e8f⟩,
⟨4562,0xbe02000fe07d03a01700b603c,2,0x47f0708⟩,
⟨4563,0x1fa0fa07083601820be04f8264126061,26,0x5b68fa614c83d885f7095e1a7832505e691132304439486b90d421a631386258ccb1cda3a3c6290ad6170c313062d8d23⟩,
⟨4564,0xdd586d81fc0f807803a81700af053026012608003d81b00c2059028010407e030,21,0x3c107f646604de06840c5c19dc3930692211c293c8e0872a1410274c6260c5b18cc469c8d50c61⟩,
⟨4564,0x8b02000fe07e83e81d40dc06082f016209804982000f606102c814008203f,27,0x46788cc11a5078246a41fd8c64144c47506c60b7d1bba27987e40b821ec439a466e1185220e1ca831e0c52170c316c6330779⟩,
⟨4565,0x1a3f08003f41f40ea06e02f01740ae056026012607203501840b203a,17,0x9c618c63f201fd91a91cd20f048d2918623301bb05bf0dce170c469c8d50c61⟩,
⟨4566,0xcd103e01d409c04c024c0f606102e0164078020,16,0x6643ff821f11c1111428984e303f307de0fec1ab0469078228204e98c66⟩,
⟨4564,0x2000fe07e83e81d40dc06703041620a004f826012608003d81840b8059028010407e020,54,0x847062a238216e84df0a2718c8318c8d491a50b2e46788cc11d613523dfc4f30f8f1f903d88734918619ba47546170c28184a30b45300bee18d42f3487190c621d24750395070b0c781bc86290ad61894313062d8e6d1398274c5008c621410469c8d50c61⟩,
⟨4565,0x19f08003f41f40dc06082f81600a0,8,0x1cae34f07349113230443a48730e6d⟩,
⟨4567,0xd4d83f81fa0ea06703041600a004981ec0c205e02c814007e00e,27,0x34e872989c611c023cc47b080004f21c9882c0a4f23823190631884e23521ca84748c601cda31848dc89cc13a628046310a08⟩,
⟨4568,0x19a211084001fa0fa07503701780a004c024c0f606102e0164078020,8,0x1f9047587348c6a230443806290c4a⟩,
⟨4564,0x2000fe07e83e81d40dc067030414009f04c024c10007b03081780b8059028010407e020,25,0xa4f0d2428983088e531c7034f088811d807f60f048cc119e234a475c1500bcd23aa4750395070b18a431306330e6d⟩,
⟨4564,0x1fa0e106f830413e09303d81840b203f,60,0x12e01ee44c082770c5818b8393108e20b027c41500a4f23823e106180bcd18c8318c8b60a6421d421388d491842302461863291a51ec43ebc7d70fa61f2a3e2870311d423a61ca847488e20a0c237846e08740c781d4851d096118a42b5862611bd140231885040d231a6234dc4b0095e⟩,
⟨4567,0x1b24d6383b81c20c105f027c12607d03d81840b2019,23,0x462c8748e77192834dc52788fe1d1c23d84fe03fc07f6282051d096118a431806260c621a4631908dc0c63⟩,
⟨4567,0x1f80eb070830413e09303d81840b203f,57,0x5f40bb218b830307260c20293c4f88d37186032508b60a6421ca43588698c4e19960f048eb9198211c1bb47d58a4b23823e108d38c6418c646a88d48c65234a3ebc7d70fa71f2a3e287308e061bd81ca847488e210e818f03a909610de4314856b0c4c140231885040d23⟩,
⟨4568,0xd7b6b1c2f810007d03a81d00c105f028013209304001f40e406a03081700b203c,26,0x4df0987170425f06258d3c0e0e3e387380a1f1c9a27184700c63170c313062d89cc140231888bc911321ae313866588e9⟩,
⟨4569,0x375610007f03f01f40ea060828013209304782000f606102e016408203f,39,0x312c5c00b7a17da17dc33b85c60c2246948d491d811e623d847f06100d2442a05278a4b23821ca838586f218c02e186260c5b237227304e98a0118c4282086a110321a6313866588e9⟩,
⟨4570,0x7d03601820be05d8280132093,5,0xe5b1896313062d8ccb⟩,
⟨4571,0x19fccd108742200ea06082f413e08f0450140082020,10,0x164026417bc11a42ec8b801a1a377c1501196⟩,
⟨4572,0x21d075030417c0ba058828013e093,9,0xa6417dc2db456b0b86179a43946260c52⟩,
⟨4569,0x1f80e1060827c13209303d81840b203f,47,0x1a4852706751fc82fb48ed8b801a7847708d006ec23b446608cf11a5235231908ec89601a6e32505e691132206439486b90d3189c332c39508e911c4141846e08740ea41bc851d096118a42e186260a0418cc282069191d7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨4570,0x37adba90db03f81740b8053024c07e03a,12,0xdd8469433a91a90d24319052711c10e541d486728c52⟩,
⟨4573,0x6c882380e104981ec0c205901e008003a019,5,0x43e06640fe046e0356⟩,
⟨4574,0x6c8b4d821c08e04601c20b805802981480a004981ec0b203f01e00e004001d,20,0xb322cb80e281f105e00e784a511dd06ac0f0462708e90ea4339462910d321ee08548cc119e⟩,
⟨4575,0x4600b00380100074032016,2,0x1968356⟩,
⟨4576,0x1baadbde6884ce1980bc04601c20a004982000fa05801f80e004001d,10,0x3670a1c144c313c1e091df0e500e786310c66⟩,
⟨4577,0xdd56def69da9a0cc05e01c20b8050026412608003e81840b0038,10,0x4ba06c80d82287051307cd189e31346310c66⟩,
⟨4578,0x1a9a10e06d81fc0fc07503841740b805802981480a004982000f603f01e00e004001d,39,0x166459701c503e205c81e091e1129447808ef09cb1400281451f0a4f21363ff87f8869223b419d43950c62140828204e70c6613a61d486728c5221a643dc10a86ec0de446608cf11a5⟩,
⟨4579,0x1bd7d6369b04380ce05c02c014c0a4050024c120030016808003a00e,25,0x860782000c5970b22129405040f8887e02e609907f20329170c1d486728c5221a643dc10a8245059046588cc119e⟩,
⟨4579,0x6b1b53421c07f03f01c20ba05c02c015e0a6052028013e09304001ec07e03c01c00c004001d,41,0x21806ac3f841e08264189c21f84ae094a0d141a4852711e3048a0b205ef0bea054032505e690e9220e47883950c4c14083198504075219ca314825b8e0621a61718379061c232c46608cf11a5⟩,
⟨4580,0xdeb69b347c1f60db06601fc0fc07082e015e0a7050024c0f603f01c00c004001d,41,0x10151fdc06a00ca01c507f00d581e08c4f0a403d002cc8d8d1b0a19f04a506890d1423f83490a05149429388e0872a18be313062d8a0418cc28203a90ce518a408542e306f20c3846608cf0559⟩,
⟨4581,0x12804980e006002d014809803200a,3,0x6a00e28520⟩,
⟨4582,0x37afb22070824c0fa07b03080f007002d010007403200a,10,0x1815400e847741118329170c3fc47ff0356⟩,
⟨4583,0xdebe9b01fc0fc07082bc14e09303d80fc078038018008003a019,23,0x252871a91e6140a28f852786920c2236142cc91e514083198504075219ca314810a85c60de418702ac9018⟩,
⟨4584,0x1a9a0cc05e01fc0fc07503841700a004c824c10007e03d81840b0038,11,0x272c8f08a00147c293c6310a041410273863309d3⟩,
⟨4585,0x68f83ec1b607f03e017c0b8057829c126036,7,0x3d006c6867c0d12317c6260c5b⟩,
⟨4576,0x1ac6d4d08701fc0fc07082f41740b0057828013e09304001ec07e03c01c00c004001d,40,0x129447808f40a3e149e1a488f488e9189e31441e091e721363fc48f21171220a439c5e68bed23c61ca86260a041410273863309d30ea433946290e521ae4381886986ec0de446608cf11a5⟩,
⟨4579,0xdd56c842f00f807903c01d408003d81d80b0049,8,0xfe023584e08a26140028204e991b5⟩,
⟨4580,0x17004001f40e206e027812406002d,3,0x17d031707d3⟩,
⟨4585,0x1bd7d9083f01f00f207803a810007b03b01b80b004f02480e006002d,10,0x3670a191378479052591e32136423850409d3⟩,
⟨4579,0x353419807e03c01d40e105e828013209304001ec0ec06e02780e006002d,21,0x108b23c842604e091e3140029288e091e90f9a23a46278c4d18a2274c63111b5140831985040e52⟩,
⟨983,0x6c8b4d821c0b883941c20b805802981480a004c024c0f607103380fc07803801b80c004001d,16,0x3e2162c0b903d723bc3fb480a0ff92114422437910f7042a0f048cc119e⟩,
⟨983,0x6f5b4d821c07e03c01d40e607283841700b0053029014009804982000f606e01f80f007003701800b404001d,21,0x5991aaa16ec4dc862f07ae17d04cb09c1139628005028a4a2382274c63111b51408319850410f7⟩,
⟨4585,0x1a6c0d403941700b0053024c032009,4,0xb1607140f88215⟩,
⟨983,0x6b1b53421c070830417a0af04f824c0f603f,70,0x3a02271294000c7d2039e02b24778178017223d23ff87f883d706ac0f048f18f7b0cea21405110e051b1e380c70389ea1cf239dc8c5910521d2439c8730c941a6e47803950329170c31306310a3a09ee1c8438586d40c78348c7290d721cda1e003bd075219ca314870310d321ee08543760e5b0b8c1bc830e0469233046788d28d0d⟩,
⟨4574,0xd91ea6843817007e03bc1c20ba05c02c015e0a4050027c12608003e81ec07e03c01c00c004001d,31,0x16646aa85bb137218bc2fa0997137c381470391e2220a439c5e68d8f17e027a83950c521898273070309d31402318850410f70b8c4694379061c⟩,
⟨4576,0x1a6c0d402e01600a605201c40d2067,4,0xb3235542dd89b9⟩,
⟨4579,0x2000ff07d03b81c20be050027c134096,5,0x118b21d239dc64a0d37⟩,
⟨4578,0x6a684380e106082f415e0a604f824c0f603f,56,0x6ac088c1e0824514c40b205ef0d5517ae44188f10ad61c0c43dc2e306f20c3846587ff08f311fc25283450692149e478c8ef108e2382292c6318469233046788d28d0d0ef4396c7368d721ca418f036a070b0e4213dc3c00d23147431303950c6407ae1d486728c52⟩,
⟨983,0x353421c070830417a0af04f824c0f603f,49,0x1f10350473c29003c10b32479c2ac8d8523c41a243490a4f23c647788471018149647046320c6307ae11a48cc05c60dd846788d2872a0de4313051d04f70e421c2c36a063c1a4639486b90e6d1a1a396c3c0077a0ea43394629061c⟩,
⟨4574,0xd7b6b1c33010007503a01c20c105f028013209304001f40f60760308170078038,18,0x3670a19144e47606278a3a19ca31484e609d3140231885040c63213642a08e08c64⟩,
⟨4578,0x6bdb58e09804981840b803c01c008003a019,13,0x802a80cc8055035607f81d486728c521fe23ff88e08c64⟩,
⟨4583,0x3647a9cd3687c02c00ee07403841ac0c105f02f416e0b2057829c13e09a04b022810007b02f017006c020,30,0x4df07d61c2613803e589571dbc23a41668f400cf836348b8910521ce2f345f68a0813a639483bd0e0623c61e003a90d23147425283450ce5⟩,
⟨4586,0x1a9b0f806601dc0e106082f817a0af04f824c10007b03b017807803a01c00d804001d,61,0x30c04c80b204270bde17d40a805eb91060cee479c34205c5233c46601df83c123c4477823f8c5f170c316c729077a0c3846648ce11a7235431846318fe420ea23d863011b9139838184e98a0118c4282047988fe149e478c3c007521a4628e86260a4b1cda470463211a912941a286728c52⟩,
⟨4583,0xd6387c035019807703841820be05e82bc13e09304001ec0ec05e02e00f007003601800b404001c,59,0x1d782f889640aa607cc8f285971aaa0ea88f391de18be2e1862d91bd1ca435c83bd11992338318c80c1075215023d863011b91398274c5008c62141023cc47f0a4f23c61e003a90d23147431305258e6d238231904a5068a19ca31488cf02140d0846602348d0d234e46a86308e06⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨4583,0x4380ee070830417a0af04f824c0f603f,57,0xefe1c2626f8317081c122220b443b91e70b8a466023491ea129423cc34508fe0e481c983938692149e478c3950a0813a61bc86260a3a09ee1c8438586d40c78348c68687800ef41d486728c520c38469c8d50c611c0c434c87b916918c6292c736908e238231908d483d7⟩,
⟨4586,0x36fdb23d646a6c3e017008003bc1d00e105802bc10007d03d81840ba030,15,0x3c1c7090f811dfc38104df062e1038244441688771410274c70309ea⟩,
⟨4587,0x6c8c33011807503a01c20c105f02f413e09304701f40f607501c00a404001c,27,0x6500e288e907540b3462789c614320d9050409d3170c313069187800ea433946291199233808508cc04691a1a469c8d50c61⟩,
⟨4588,0x1b23d646a6c3e010007503a01c20b003e81ec0da02d,9,0xe121dfc26f840e05f40bdc279850409d3⟩,
⟨4587,0x8701d00e106082f415e09f04981ec07e01c,68,0x300d8c02b109c068a47940d406e80cb815403490e350d1425288f508fa04621c1c8f611eb0a40165c6aa872a140231885040a3a09ee1c8438586d40c7839486b907800ef41d486728c5221a643dc8b48c63149639b47f89018211c42a08e08c6423520f5c5f80d8f23ce08502e2919808d234348d391aa18c2381830e06f2⟩,
⟨4587,0x4380e106082f415e09f04981ec07e01c,36,0xc5e17d04df0e07149e23f847989b923d617148cc04691410274c37907210c781d486728c521a1a18708d391aa18c238186318a4b1cda42388e08c6423520f5c4f511e7⟩,
⟨4589,0x6a6c3981ca0c806301de0e905802bc1580a004982000fa07b01e00c004001d,44,0x1726205844388320c581c1c3fa89be04c40d907018e071d6608a01998a4f1f02200021f08fe08fc3e447c908f31372274c6300a0118c428203a90ce518a431847030c631ffc423885411c118c846a44f50bf0⟩,
⟨4590,0x36fdb23d646a6f4da22c0b803fc1de0e805e82bc10007d03d81b4060029,24,0xfa61f2c3160ea1103816ec6ae8832132e3e0442709be1c0a380c7038a081ce035c84e60e0613a646a84f509e6⟩,
⟨4590,0x6eaf6fdb23d646a6f48022c0f806d82000ef074038417a0b205802bc1580a804b02000fa07b036810407e030,19,0x1a1833b8692149e47b82ae05c60bb247b039506f21ca4381830e11a7235442388e08d8f⟩,
⟨4586,0xd4d87c036c19807783a01c20c105e82bc14009303f81ec07e01d,46,0x1e091e223bc46608f50684129423d833b868a11fc1c9c349072a18c0313062d84f70e421c2c36a063c1ca41e003bd075219ca31488dc89cc13a628046310a08234e46a86308e0618c6292c736908e238231908d48d8f⟩,
⟨983,0x21c070830417a0af04f824c0f603f,77,0xede138c1f2c49d89b423c01f4c42a88870c5e18b84cb884e137c38147018e071a6e293c8f511ee1aaa47b48f59105225043a487390e6179a363c5f809ea23ce423852591c118c8318c8d483d722d2454489690f721a642f0864072a1898316c27b87210e1618f06918e521ae439b46ef87800ef41d486728c521398274c5008c6214101bb48d391aa18c238183790e5b⟩,
⟨1653,0x10e84401820be05e82bc13e09304780e806c020,31,0xb2018611db232c21388cc11a50d081a18376094a0cee19d43450b861898316c3a90ce518a4394837691a7235431847030e5b22062fa85ef0bed⟩,
⟨4583,0x19fccd104a02000f107703a01c20d006482e01600a605202801260300130044014009,12,0x19c16601e080061aaa31340a090fc21b045b87099196⟩,
⟨983,0x70830417a0af04f824c0f603f,67,0x3b948f385501c6a1f344f7017312940c14186824510fc221c16411db08d246588d011980b8c1bb010a919e234a21408d48c641400293c349067520303f908ed0d3717da2fc05ef0bea054032505b6110321ca0f5c30e0e060e541bc85c30c4c18c428106330a0809ee18f06918e521ae4343472d87800ef41d486728c52⟩,
⟨4586,0x10007f83e81c20be05d02b81580a004f826812c08a,6,0x5bd10e61f4e32508f18d37⟩,
⟨4587,0x1b7ed91eb235361b70b804001d00e105f02e81600ae056028013e09a04b022810007d037018406002d,17,0x8550c5c21382fa0d3113e23e1064a0e171f2a3e28874916c16f4441c8831104⟩,
⟨1134,0x6dfb6a3a6dcfe65d82000eb07082e01600a404981840b4058028813c04001d,24,0x16602d4c87e059822dc11b870b88d013e21f2c16408550fa40c307f891aa18ca46d863188f3238231908d491a5⟩,
⟨1134,0x7583841820bd04f824c0f603f,77,0x9f11c280c388b482c814c8234c427046e110e13807c211d71f142b5827b8d7220ea4658392047f08d246606f90d0d1b2c19f033b91eb0bb2181830806ed12941a2847988fe0e4c42388e08a4b1cda1de831e0721140231885040e520d00469c8d50c65236c318c3490a4f23d41e006918a3a170c31908d491a50dd837441eb8ddf0de4396c3a90ce518a41ca86260c5b⟩,
⟨983,0x3841820bd04f824c0f603f,51,0xf048f111de21a82de8237047f129423cc47b068a11fc1c9c3490a4f23d411a48cc0df2234e46a86328a4b238246d86320c63235246943760dd107ae1e0072d8d0d1bbe39b439506f218c02e186260a3a09ee1c8438586d40ea433946290d23⟩,
⟨1134,0x6bdb58f9a204c024c0c205c01e00e004001d,2,0x1e091e2⟩,
⟨4567,0xd6384001d40e106082f81780ba057027c12608003e81ec0ec06102d00f007403801b00b804001d,29,0xd3c2226477086b90d323bc11b88cc119d1c7018182fe86ed1a46469c8d50c6111ec31808dc89cc13a628046310a0811e64704632047f⟩,
⟨4567,0x6b1c2000ea070830415c09f04981fc0fa07b030816807e01d,58,0x7a00d961c6e19f033b8e380bf646748cc095c08dc32508ef110421cc434c8bd117419b2336066e91d70e4e18403490a500e541bc862f8c4c18b628e827b87210e161b503a90ce518a4348c1eb91a4234e46a86308c6311ec31808dc89cc13a628046310a0811e64704632047f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨4567,0x358e10007503841820ae04f824c0fa07b030816807e01d,81,0x67714e21b7c6d5877923302e746b6846e0c1a27987c091de03fa1c1c7cb8a2204c408101b20e790bee1bb4114033323162df0879910521aa336421410e521d243a087390e61fee3250850909f23c634dc3740a4f23ae11fc39506f215ac2e186260c5b147413dc390870b0da81d486728c52096e348c1eb91a7235431846318ffe215023d863011b91398274c5008c62141023cc8e08c64⟩,
⟨4574,0x69bb3a226608003fc1f40ea07083041780b2057027c134096045021807e03a,26,0x6d58a711a78391433b86b91c7039e436f86ed2316444c5be10f3220a336487490e821ce439864a0d370e541d486728d23⟩,
⟨4587,0x6eaf6a1b23d3767442000fa07503a01c20d606082f01640ae04f826812c08a043018407e03a,28,0x1e8038dc6cb095c0cf819dc64a110421cc45e88ba0cd919ba1bb471c06060bf618403490a4f23bc4674395075219ca348c8d20962⟩,
⟨4589,0xfa07082f81780bb059028013e09d04d0258128061,7,0x257864a0c6a21cc437c66c8cd8⟩,
⟨4590,0x6eaf48022008003a81c20c105e02e815c09f04e824c0c203f,21,0xd3c1c7047702fe90df0c201a486350a4f12bc34dc64a111021cc1ca86250c4c0ea433946290d23⟩,
⟨1014,0x1ac708003a81c20c1057027c12607d03d81840b403f,55,0x26d01fb03fc137c289c1e08e121ca6332c8b4846114c825605e10bae178031a82318b7a21c047b837691ed08d246608f591d711e623d839506f215ac318062f8b861894313062d8a3a19ca314869183d7237227304e98a0118c428208d391aa18c2318c8e08c64⟩,
⟨4567,0x19d008003dc1cc0de06082f81780ad050027c12601c,20,0x1c62394c2240cd6175c2f00231846915ac317c62504b723304380873117121ce32506290c4c⟩,
⟨1014,0xd6384001f80ea070830415c09f04981ec0c203f,59,0x289c3670c4f23b20f041ab03640666475c7cb8a221cf2462c86a8b7a19b243a487390e6233032508ef11e31a6e293c21f08fe11f40fd8525872a0de42b585c30c4c18b628e827b87210da81d486728c521a460f5c4e609d31402318850411a7235431846318ffe213647046320962⟩,
⟨4567,0x7f02000fd07d03941780ad,2,0x7350dea⟩,
⟨4563,0xd926b1f3440fd07083741820be04f824c0f606101e00e004001d,16,0x66410f81ab08f6078211b88e9895b122c318051d0ce518a43ff88e08c64⟩,
⟨4565,0x6a6f3441fc08003f41d40e106082b413e09303d818407e01d,37,0x4e023a8248023c0826192820704df11d51bca37b46ee8f6223a61ca86260a3a09ee1c8438586d40ea433946290d2318c246e44e609d3140231885040c6320ea470463211a9⟩,
⟨4565,0x35379a211084001d40e106082e815c09f04981ec0c203f,14,0x6350d1708d247545bd118221c031485c30c4a1a460f5c1fb11a9⟩,
⟨4565,0x1a9bcd104001d40e106082e815c09f04981ec0c203f,38,0x5388c251b2c34f033e06771c7017f43080692149e298069b8d3119282f3488810f22186441087311d50dda1ca83790ad61898316c3a90ce518a4348c1eb91a72354318463211a9⟩,
⟨1014,0xd4de6882000ea070830415c09f04981ec0c203f,44,0x144e1b383938fc8143e293c73491d41a6e474c64a046921cc46188f68cd919ba47543950c4a1898316c51d04f70e421c2c36a075219ca314869183d7237227304e98a0118c42820631909b238231901fb11a9⟩,
⟨1014,0x6a6c2000ea070830415c09f04981ec0c203f,49,0xa711b28362433b8d3c2208443c87a0cd919b0336c3768e380c0c17ec3080692149e47ac8ef119d23300fd84b1072a0de42b5862f8b861898316c3a90a3a19ca314869183d71398274c5008c62141046908d391aa18c2318c63211a9⟩,
⟨1014,0x353610007503841820ae04f824c0f603f,53,0x5a1132e289c72285621c7c39e469e05f70dda462c8898b7a19b243a48730c941a6e293c71c060d0d2438d4345094a07ec426c80c11c118c8318c8d4872a0de42e186260c5b14741c8431e075219ca314869183d71398274c5008c621410469c8d50c61⟩,
⟨4563,0x1ba9d36099c2000fa07083041780ae04f824c07e03a,43,0xf0459111e520302d2c2c70a4e14c034dc6988c94179a34f0873110f21a6431466c8cd819b61bb02e306090aa038e030686921c6a1a283950ad61898316c36a063c0ea433946290d23234608548cc119e⟩,
⟨4564,0x1a6c0e004001820be05e0280122028,5,0xd3c1b6616382cc91a3⟩,
⟨4565,0x7d03a81c20dc06082f81780b104f8274126061,9,0x10df23b831a88f68c521894313062d8d23⟩,
⟨4569,0x1bd7d9169b01c209303f01ec0c203c01d00e006e02d010007803a019,20,0x43e015885000060dd405500b911e623ba0d5851d0ce518a408548cb1198233c10047f88ffe⟩,
⟨4573,0x1c20dd06082f81700b004f8274134061,3,0x33584af095f⟩,
⟨4574,0x34d819d07083041780b004f824c0c203f,36,0x2e43fc41fd8a4e144c319c52781c50d24166430883c11ca636c471c0ccb1a78258069b8c942226439487190df0e54313063304f70da81d486728c521a4608548cc119e⟩,
⟨4582,0x1fc0fc066024c0fc03c01800b404800c,8,0x46217b851f0a4e103c319c6320a4f⟩,
⟨4582,0x34d80fa070830416009f049818407e01c,47,0x38c47028e7923c6479829006090b8c1bb0306868f0d24462c8b885990c2243a48738e531b6238e064a026223ba257868b895f18d2118c63511de18be1c2c31e075219ca47b46868469233046786918c5b18983128629072a⟩,
⟨4582,0x1a6c07d038418209f049818407e01c,27,0x30a85d58b7c178043a02318c9421be42f04af0d1123b847548f311ed1a1a11a43950c52170c31286260c5b1a463eb88cc119e⟩,
⟨4587,0xc803401600af050027c12208c,2,0x5c98bde⟩,
⟨4589,0x69b036c0e705f02e0126036,6,0x6cb06770cf818446260c5b⟩,
⟨4590,0x1a6c02080fc06e02c,3,0x1718306868f⟩,
⟨4591,0x10007f83e81f00ea07082f81780b6056028013e093,18,0x7188e791c0a462c8b88b7a19b243a487390e61928478c69b8c5218be2e186260c5b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨4591,0x69b01f40e106082f81780b9056027c12607e03080e006e020,26,0xb90ff107f629385130c67149e47bc0e2859907821df87298db1199631983a90ce518a4348c7d702152330467835c8962⟩,
⟨4592,0x69b01fc09804981e40c203f01c00dc04001d,27,0x11f444500aa0eb000181cd0154065a0cc41fd8215232c0d581e09198233c3e907d70ff1213629386338a4f0d241d486728c52⟩,
⟨4593,0x6f5f645a6c04c024c0c205801c00dc04001d,18,0x445047d018602a8003038a02a80cb43a90ce518a408548cb0356078246608cf0ff1⟩,
⟨4569,0x1a6c07f03841820bc05c027c13009303080fc06e01d,55,0x36ec69d05990b1c28f80a982c81210000c122825900e81f3411008dc07d20fe047491f1144c47c08ec90a81ffc3fc452711a91f48319c6320a4f0e540ca45c30c6609ee1c8438586d4096e348c8d18fae042a4658349068f23dc1d486728c5206ac0f048cc119e⟩,
⟨4594,0x8003fc1f40ea070830417c0bc05c02b013e093,15,0x34f06fc911316f4336487490e61928478c69b8c52170c313062d8d23⟩,
⟨4595,0x1c107082f81700a004f8264126061,9,0x95c189c325086a90e52222443c6290c4c⟩,
⟨4596,0x7d03a81b00c105f02f01700b1050027c132093,6,0x8ee10d3189631386260c5b⟩,
⟨4597,0x69b02000fa070830417809f049818407e037,31,0x29886150da916f4336487290e6192825708fa0d3c23e647648f90ad6170c313062d8d231f5c47988f785f723dc1a4836a04f70ea43394629072a⟩,
⟨4591,0x34d80fa070830417809f049818407e037,22,0x86a90e7189c476464a095d1d2025808fa91ef0bee47b8349072a189813dc36a075219ca314869191e6⟩,
⟨4597,0x10107082f81700a004f8264126061,8,0x21aa439c6270c9412ba25806290c4c⟩,
⟨4598,0x34d819f08003e81820be05e0280126036,19,0x29c46d48d8c1a7847b433b911321e6441466c90e921ce43986290ad61898316c71c0611⟩,
⟨4599,0x1a6c11283f817c0bc05c024c11e036,21,0xc6d1f1c35a45388f7c17da3d008f686770cf845c4879910515ac317c6250c4c18b631887d70611⟩,
⟨4598,0x34d810007d03841820be05e027c126036,23,0x30a05300b7b17dc34f066d1111218847dc69b8d3119282f348fb0c5215ac2e186260c5b1a463eb871c0611⟩,
⟨4591,0x1a6c07d03841820bc04f824c0c203f,18,0x74611ed0cf845c488290e7192825808fb0e380c2247bc3950c5218be313062d8d23⟩,
⟨4600,0xfc04001f20f407283841920b8,3,0x39347710ede⟩,
⟨4601,0x64024c0d006101c00c0052026010006402800a,13,0x7cd235206646320fef238240580f981b30ea4339462901c5⟩,
⟨4602,0x34d819f07d038418209f049818407e036,63,0x1bc42e30a4e23ca319c80a91c11fdc3fc40ce08e9059a26e48fc91f8038a0d581e08c4f1e8016648f18d851b1e2fb42ac8f7c0cee47b433e06110e54317c6260c5b18c413dc36a063c1a4608548cc119e23cc394873807800ea4339462910d5220a45c48bb90e70c382de88730ddf170c396c8f78fae⟩,
⟨4603,0xd3608703f01f607d03e41d00e6070830417c0bd057827c1300930440184070037016808003a008,36,0x48a089063382c81ff2470458d0fec1fe22fc00b911e311d238c87268e5118be31306918215232c12087290e701bbe1e003bd075219ca314835c896206ac0f048cc119e⟩,
⟨4601,0xd36067c1f40f907283841820a804f824c0c203f,47,0xbc07f78393202c47e40da89b923f629588fc0f860e542b5827b86d40c783948738078021ca2de88730ddf170c396c8f78fae217045c48bb91ee23f41d486728c5206ac47980e283c1189e43548738d232330467810a8599⟩,
⟨4570,0x36c10007d03a41ce0e105d02e014009f04980fc074030014808003200a,11,0x319c8ed11c123c607cc6ca0f9213721ca86290c4c⟩,
⟨4570,0x69b033e0fa07c83841820a804f824c0c203f,41,0xa4e1fe2319c0b90a4f11d23e647268e5123b43dec8fc81c50782313c63104f70da818f06918fae042a46608cf0e521ce0396c3c011ef21cc4354882917721ce1a483a90ce518a41a3c8fd0599⟩,
⟨4601,0x2000ff07d039c1c20be057828013e093,4,0x1c0a478c6290c4c⟩,
⟨4603,0x6dec1fc0fc07c024c10007e03d018407801d,9,0x70808fe28708540a3e149c319c5278c62⟩,
⟨4604,0x6dec2000fc07d03e01c20de05f02d815e0a004f824c10007e03d018407801d,12,0x1c6247e473c91fb18be45c4873918b21d232506290c4c⟩,
⟨4605,0x44a10007d03e41e80ea073038417c0b805b02c015e0a9052028013e093,14,0x8f18e321b1e39446aa8dc21ef8314862f8c4c18c443e48b89177⟩,
⟨4570,0x1a6c07d03841bc0c104f824c0c203f,39,0x35546e30d8623fa47688fe06b90d2447e887c8b7a21ce439864a072a170c3130390870b1a463eb84e709df18cc25888f30e521ce035c87368ddf1cb61e003bd075219ca31481eb91ef⟩,
⟨4604,0x69b01fc0fc072024c10007e03d018407801d,16,0x139625ec500098c140c1c2023f90a8147c29386338a4f18c431987d709df⟩,
⟨4605,0x1a6c07d039c1c20c104f824c0c203f,49,0x26410fc3f846320218044e0d5812283c1059031445ef02a021ae2f34883860923f447b437605c60c201a4837891fc1f0c1ca862604f70e421c2c3a90ce518a412dc6919196233046788f30e521cda396c1eb91ef1a6234dc4ae11da⟩,
⟨4602,0x1a6c07d038418209f04981fc0c203f,52,0x1fc205cc10c11e906ac0f0462890d721f43dec1229107220c4410164067717bc2fb41500bcd0c1247e830886ec0b8c184034906f10e54313062d8c6209ee1c2c31e04b71a463eb88cb1198233c47987290e5b0ef447bc3a90ce518a425708ed11fd⟩,
⟨4570,0xd3603e81c20c104f824c0c203f,32,0x23401bb02ec843204b20cc811183640e10242023f90a81ffc28f85270c67149e47e869b91da07ae396c6ef8e6d23de479827b87210e161d486728c52⟩,
⟨4582,0x69b01f60e106082f817a09f04982000fc06101e00c004001d,41,0xfe4030247a4527087e0782319c6320c5123f8293c164095c1a6e2f785f50bed054032505e68c5a21f843a886c1180145c1de872d8e6d1ca4318062607521a463eb88cb1198233c28e86728c52⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨4591,0x69b01f80e106082e813e09303f018407e01d,30,0x8ec91f7189e394c8fd8d3719282f3487510d822fa46005170c601898348c4e709df18cc28e88f311da0c781c2c39084f70ea43394629072a⟩,
⟨4602,0x69b044a19807f03841b00c105e02e013e093047818407e01d,5,0xc4e23b247dc3950d23⟩,
⟨4602,0x69b01fc0e106082e813e09303f018407e01d,32,0x23e028983088e531c70332c8fd095c19282f3487510d822fa46005278a2f18c0313063306d41a4628e88f311da0c781c2c39084f70ea43394629072a⟩,
⟨4603,0x197612502bc13e08f01e00e806002d0100074028008,8,0x1fc208600b9824505902f7815004b7⟩,
⟨4604,0x65d84940e1048018407803a01c00c005a02000f0074032008,9,0x87402fc06507f08217043009141640356⟩,
⟨4603,0x1a6c10e07f032018c0c403f41c20c105e02e817209f049818407e01d,46,0x73409e61e0808bc10f8bba04c447ac5aa8a56163447f08fd86090bee1bb00e2852023dc183434783560b3218441e08db11c701de46658e5715ac13dc38586d40c781d486728c52096e348c10a9196233046782410e8f⟩,
⟨4605,0xd3608701c20c105d02c413e09303080fc06e01d,24,0x23f807141e08a62185c1bb08f7068f15ac13dc38586d40c781d486728c52096e348c10a9196233046782cc8da9⟩,
⟨4591,0x34d80e106082e813e09303f018407e01d,40,0x1b1829c433b91ed0c2247f46d48d3c23f6444c86590f3217044148c110bd21ca43a487410e721cc325069b91fa1d1e47bc56b0c4c18b6348c8f311da0c781c2c39084f70ea43394629072a⟩,
⟨4602,0x1a6c07c03841820b104982400ec07403080fc07402800f0074032008,25,0x11c11fc828980c0829007f621d02b1019623f8319827b87210e161b5031e075219ca31488d182c8232c46608cf0356⟩,
⟨4602,0x1a6c0cf83841820bc057027c12606101f80e806c01d,45,0x600ae05048fd03c11f1c287c59102c818da2d7c6128d5f0b8234f05388e8c14443df033b867c23da444c8b890f3220a435487490e70e542b5862f8c4a1898316c63104b71a463eb810a91962330467871c0611⟩,
⟨4603,0x1bd7dd569b01e00e1067024c0c205e01e00e0060029010007403200e,29,0x9740b6c267c4e089cb04f2280021c88fd06640fe046e0874032807cc0e2835618c446d463309df042a3e907d7085018c83fc47ff1058⟩,
⟨4602,0x34d80e1060827c12607e03080fc06c01d,51,0x29c433b91ed21e2440c8698b22078247ec6128c2d1696475069e0a60149c44448620c6723ee293c4b00d371a6224801500c94179a47e871c061115ac313062d86d41a4646608cf11e623b418f0385872109ee1d486728c520e541c046fe11ef⟩,
⟨4603,0x11084001fa0e506e02f0170093,7,0x35dc6360e681f1e312862d9182⟩,
⟨4605,0x6dfb4d8128078039012607901b80c0052008,8,0x138425ec2de81b8036a31987d709df⟩,
⟨2289,0x6d40126073,2,0x47888fd⟩,
⟨4606,0x1baada705c02000fe07d83a81c20df05f02f01700b1054028013e099049824410007103080c005a029,37,0x62a0be016f442a8974144c3f2063609a916423dec8fd8b4b14642f34865917b21ca435886a10d3189c21404ac895c12bc34c46300c4a1898316c6310c66147433946290c64⟩,
⟨4605,0xdebeeab4d810007f03ec1e00e105f02f01700b1054028013e099049824410006101b80c005a029,33,0x11fd23f628980f8895b189e2c886270a3221aa45f087390e6192847f86300c4c1474339462909cb1382280047889cc238031888da8c661f5c277c80c108e⟩,
⟨4605,0x6f5f755a6c08003ec1e00e105f02f01700b1054028013e099049824410006101b80c005a029,21,0x5b4036e28983e681f111d2313c6268b22189c43548738c941a6e47f46290c4c18cc3eb88d48c64⟩,
⟨4577,0x3755a6c08003ec1e00e105f02f01760b805882a014009f04c824c12208003f018407003701800b405201d,35,0x478484b88e92148313848410d50be811fc8738a4a1928398869b8a4e23fa27044e58a0011e246a44e60c6718c847006260c62236a3eb84e709df18cc28e86728c52⟩,
⟨4577,0x34d81c007d83841820be05e02ec16209f04c824c12208003f018407803801b80c005a01d,32,0x1378286462785f40ec21c2086a890808fe439c5258c941cc434dc8540a4f238247846128c2d23a831306330d231f5c277c51d07790ef81d486728c52⟩,
⟨4605,0xdd5e5d81f60e105d824010007e03d01d00c203c0180080018008,9,0x70810ee292c0bf0e6221503f9052791c1⟩,
⟨4577,0x1a6c0e003ec1c20c105f02ec16209f04c824c10007e03080f007003701800b404001d,52,0x212e1d6c7f007f002fc27041830a000f9a23c48d489cc144c31908e011fd143e31ac5ae81f111d2313c6268b22189c36a812290d314c40b2053211e115ac31286260c5b18c446d46330d231f5c277c8cb1198233c28e88f30dfc0ef21d486728c52⟩,
⟨321,0x1a6c0cc03841700a004982400c203c01d00e006002d010007803a019,11,0x1802b814123f80b206728c52042a46588cc119e⟩,
⟨4604,0x24c07003701800b405202000c8050014007,5,0x101523ca3fb80b20153⟩,
⟨321,0x69b03800e106082c413e09303f018407e01d,52,0x140c0d0c4b4854b130203540da91e5045e405810f8074000c47f00e2852023a8050486a90e7192834dc1ab11d90782478462606d4096e348c7d709df042a46588cc119e23cc476831e070b0e4213dc395070123de47b88fd07790ef81d486728c52⟩,
⟨321,0x34d80e106082c413e09303f018407e01d,21,0xd371928476487291f3221e05043bc8c4c1a4647988ed063c0e161c8427b875219ca314839511fa⟩,
⟨4569,0x69b01fc0e1060827c13009303f018407e01d,18,0x5130e5323e047645278c660da847988ed063c0e161c8427b875219ca314839511fa⟩,
⟨4569,0x34d80e1060827c13009303f018407e01d,54,0x5030969068626042a5822f01aa47940da821f018e01d000311fc038a14802cc8e531b6234f088990e9192834dc74811d906ac0f046260c660da812dc6918fae13be08548cb1198233c47988ed063c0e161c8427b872a0e0247bc8f711fa0ea433946290141⟩,
⟨321,0x1a6c070830413e09303f018407e01d,17,0xd3c23ea47cc66591d90282479839504f70e421c2c31e075219ca314869191da⟩,
⟨4569,0x19f07082f01700a004e8264126061,9,0x95b189c31a886a90e021ce43986290c4a⟩,
⟨4577,0x70830417c09f04e8264126061,14,0x86a90e1189c31a84ae095e192847646658c52189431306918d0d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4574,0x1a6c070837c18209f04981f80c203f,49,0x9740b6c16ec4e081f3185a47504e58a64140037f0478911323b829384e611de21c6437c63391c018d4293c4af09601a6e2b586250c4c18c446d463304f70c781d486728c521a463eb84ef82151a1a0f048f0846902821ca88cc119e⟩,
⟨4582,0x69b01f80f0066024c10007a03901980c805c,16,0x10642424525881e1400318c4e109cb12c825d063309cd1f5c277c5008c62⟩,
⟨4591,0x44a10007803a81b00b804981a40ce029,11,0x39347c709a51ef816ec2de09a918c431988bb89b9⟩,
⟨4582,0x69b044a10007e03c01b00cc05c024c10007a03901a40b8029,10,0x500090913dc26042db11e623de31886330fae⟩,
⟨4582,0x34d822508003f01e00d806602e012608003d01c80c205c01800a4040019,21,0x108b214a18a848408261064270440f0a0018c829288e081f323cc281063111b518cc3eb84ef8215⟩,
⟨4591,0x1f80ea04982000e605c,9,0xfa411141d8447e88cc11601d486728c52⟩,
⟨4602,0x3755a6c07c03c019809804981c80c203c01c00dc06002d0120080018008,19,0x3fb411681720bda0fec4e0881e144c28006320c62236a31987d709df042a0f048cc119e⟩,
⟨4602,0xd3608942000fc07803601980c104c024c0f406102e00fc05200c,32,0x7f626f00b905f41fe2242452591c123f414808f706111ca638e08f30c6609ee1c2c36a063c13be47bc7d707210ea4339462901c5042a0f048cc119e⟩,
⟨4604,0xdd587c02000fc078834016009304001e80b8030014808003200a,6,0x70909b913cc07cc48491c1⟩,
⟨321,0xd36038418209f04981f80c203f,74,0x2f7022c14943fb07f8817207f620785130c6423f814808f706111ca638e08ee8c2d23f407148ea048d140837786fe11ef146428b81310d1712b625604af891618d2118c635111322d845f087010e921d0439c8730c9423bc0f048f08d0d08d205043950ad618c031286260c6609ee1c8438586d40c781d4825b8d231f5c08548cc119e147447686728c52⟩,
⟨4573,0x1a6c0fd83f817c0b8050027c126036,14,0x62d0bed23ee19dc5e6910821d445f48c00c521898316c7d70611⟩,
⟨4574,0x4001fa0ea07303701780b805702a014e093,6,0x7bd91fb21e429c456b0c62⟩,
⟨4574,0x1a6c08003f41b80d805f02f01760b8054029c14009301e00e807003601800b405201d,23,0xd0032a1013202447941ab03c1189c287c86b8c57220e47b47c311de0ab2316c7d70215233046786fe0520⟩,
⟨4599,0x20905901d007803a01c00d8048014,2,0x1a00655⟩,
⟨3159,0x1a6c11203f41c20c105f02ec13e09303080f007403801b00c005a020,55,0x57409183f323ca0bc00ca0fe620263fb08fb81c506ac0f0450f8c4e18ae435c8fd9107220819dc8ef052008d230948ea0c6a14c025704af0d311a7832505e6911121c243108738ad61894313062d875219ca314825b8d23042a46608cf0e380c2237f072d8e8f⟩,
⟨321,0x69b01c20c104f824c0c203f,41,0xc6d1ad23e3c5388f7c0cee47b4879910518ae396c6fe0a32145e477471c05c60c22184034906f114a0050451d11da0e542b586300c4a1898316c63104f70e161b5031e075219ca31486918fae⟩,
⟨3159,0x6d3b4d80fe07a03841820be05e02ec16e0ae054829c13e093,24,0x1d1e28c88ea0a3a2220299066c117b18d831ac6b48f831b14170456b0c601894313062d8c6619ca31486918e38⟩,
⟨4570,0x1a9ad3604a01e80e105f02f01700ae054028013e09301c00c005a026,32,0x167e35d06b28c33224831b05320ccf21ae435886a10d30f9a2c884dc81c603e20f0428701a823ca14802cc8c5215ac31286260c5b042a46608cf05f7⟩,
⟨4574,0x1a6c07a03941c20c105f02f016e0ae054829813e093,20,0x1d18475064c111014c845bc8818c6c18d635a47c30c5215ac317c6250c4c18b6348c71c05c1⟩,
⟨4602,0x34800f4073830417c0bc05b82b81520a6052028013e093,16,0x1aaa3e502c70c9821f029908818c6c18d6314856b0c4a1898316c71c05c1⟩,
⟨4604,0x1baad3608802f00e7070830417c0bc05b829814009304881d80ca028,24,0xece27045130e8d1c88475064c11102208313062d91b518cc1d486728c521c70280047889cc2380277c7d70c62⟩,
⟨4604,0x37afbaad3603f81ce0e106082f81780bb05b82a414c09f04982440ec06501e00e0064024,36,0x68a0d584c58466144c0f047ca0e441816326086a91032222443c8ea0e8f146428e866c917c23f816386300c4a1898316c6330ce518a4348c8d19198233c38e084d85c1⟩,
⟨4605,0x6ea83f01c00bc03f41d40e7070830417c0bc05b82a414a0a004981d80d4065,20,0x1c8839185130767138235a06d50d3c1d1e46d4633075219ca314871c0a0011e227308e00c62⟩,
⟨3159,0xd3603f81e80e106082f81780bb05b82b813e09303f01d807803801900c005a026,46,0x231824504c408c42f88a3e23fa45d488790df059029908fe11fa0a4825ec7c191de18ae47684e58a00213640604788a4e235227306338c642380293c6290ad6189431306310c661a46468c7d709df232c46608cf0e38⟩,
⟨4570,0x1b4ed3603f01f00f4073038417c0bc05c02b81500a004f824c10007601c00c005a026,21,0x6d20b78287051310981494470480a901823b446a45020c63132c28508db8c62139c277c6330599⟩,
⟨4574,0xdd56df74d8093,7,0x23c44e60a00238031887d709df⟩,
⟨4570,0x34d80ff07e03d01c20be05e02e016e0ae053028013e09304001d807003701800b404c020,36,0x16440f040f891e5034c40608e091de139647682cc8d691ef6391464c0c5618c41d486728fae13be08548cc119e21aa4414873852e18d8439864a0d3718a4313062d8c4a⟩,
⟨3159,0x34d80f4070830417c0bc05b82b813e09304001f80ec03c01d00e006e03201800b404c020,31,0x36545388e761abe1acc8ed0d3c2316444c8798c6c21d2439c8730c941cc447c869b8e9018ae1bb06e88c5215ac31286260c5b1a463eb871c05f7⟩,
⟨4570,0x34d80ff07a03841820be05e02e015e09f04980f007403801800b404c020,44,0x43009141ab101508d2479468b83c123f629881640d620aea30a86d10d3c145c444c636117c21ca43a48730a3a192847c869b8e9015ac31806250c4c18b6339462904b71a463eb810a9196233046782fb8dfc⟩,
⟨4602,0x6f5f4d80f4070830417c0bc05b82bc15009f049820007003701800b404c020,39,0x32607460f8617da34f06b10bcd222631b08ee116f2206439486b90d421a62c881e081f123ca0698290059918be31286260c5b0ea433946290d231f5c08548cc119e1c7017dc6fe1018⟩,
⟨4604,0x6eab6f817808083a81c20c104981d80d4065,10,0x3b38a2613823a3874691b518cc1d486728c52⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨4604,0x1baadbe66882f011007503901c20c105f02f016e0af054827c12607603500c005a020,32,0x2e607c41228b3508c20b207ca0bde054032605e690f922064394888910f1a7847f04bd8f8318a42b586250c4c18b6319869191961c70272c6c28da2⟩,
⟨3159,0x1a6c07a03841820be05e02dc13e09304001f80ec03c01d00e006e03201800b404c020,32,0x1d1834f064c111022de440c6360c6b1ad23e188fe0da21b0a47e884d8fe4149c47786338a4f23b4315c62f8c4a1898316c6918fae13be46608cf0e38⟩,
⟨4570,0xdbe6c8758da6ccfe092843a11007a03941820be05e82bc1520a004f8258114020,24,0x1b4e3c1c4f707cd103c0c341828309059021408ed8bde17d42db07d71196233046786868e5b0f001de83a911a9⟩,
⟨4570,0x3755b7cd90eb1b4d99fc12505e02200f407903941820be05e82dc15e0a9050027c12c08a03e81d80e4020,19,0x1da44e08a1c1388372c6e60d5521ee47686c291b5139c38e06b9077a0ea4272c7d709df⟩,
⟨4602,0x6f5f755a6ccfe03d01ca0e106082f817a0b7057827c12608003e81d807003701800b404c020,42,0x8bc90d723f02c883e68a26078207180f885a123ca0698290059923b425d04c68b86189831886330d23042a46608cf0e380f001d486728c52235231904e591de11e227308e009df1f5c3f9080c109b⟩,
⟨4602,0x69b33f80fe07a03841820be05e82dc15e09f04982000fc07a03b00f007003701800b404c020,16,0xe1226302f8897b23f442a04e58a3e149c47786338a4f18cc3eb84ef8e6d⟩,
⟨4604,0x1bd7dd569b03c010007c03c01cc0e106f028012608003b01b80c0030,17,0x93b110e23a431608d6134026584e089cb144c47788da8c661f5c277c847109b⟩,
⟨4576,0xdbe6c874d81a80b803c01cc0b8058029814808003e81b806002d,9,0x62f23c017d04cb09c1139646d47d709df⟩,
⟨4605,0xdbeed3b643a6c0d405e02500f807903981700b0053029010007d03b00e006e030,9,0xd551372166436905a1143227f04cb0a14⟩,
⟨4606,0x36fbb4f0be03e01e40f007502000fa07a03901a807802d,6,0x38485f4143227084fe0a01⟩,
⟨4604,0x37afa6c0f006a02000fc07c03c01cc0e106f02e01600a6052028012608003d01d80dc06001e00e006002d,22,0x2fa09c30e1223c450311fe23fa478052591fc2150426c847101818c431987d709df0d1425286728c52⟩,
⟨3159,0x69b01e80e1060827c12603f,70,0x84b908a0ed2478050c89c11396292851311de18ce47048fe0e0713d41acc8fc91e31c7c39e45171151231643e48be10e521d2439c8730c941a6e47e830491a00dd80f5c3bd07801cb639b46b90c570e54318062611b518cc13dc390870b0da818f06918fae13be1ca0349068f0c1a47b83a90e380aa0197071a868a129405046728c52⟩,
⟨4602,0xda707e836c0ff07d83d417c0b805b82c415e093,14,0x7c18e451f1e32605170d8c1bf831806260c5b18cc28e86728c52⟩,
⟨4604,0xda76c8410007d03d01e40ec074038810407802d,5,0x10a3212c1c243b485f4⟩,
⟨4605,0x6eab6f9b4ed90e9004420f507903a81cc0c105882000fa07a03b010407803801800b805a026,14,0x84d10170da414382de05200ae027b88fe0a261f1c26587bd8a1f⟩,
⟨4605,0x37ada6c07a83841820be05b827c12608003f01d807803801800b805a026,43,0x365473b0c981c8a47f45250e6216f847e869e118b222644148be10e921d0439c8730a3a192847c869b8e90139629388ef0c6723822e186260c5b18c431983a90ce518a4348c8d18fae13be38e02fb8e70⟩,
⟨4607,0x3755b7cda76c8758da400be05e02500f5070830417c0b805002000fa07a03b018007803801b80c005c02d,24,0x2228455869e093a0ae023a42d086ce144c3e387468efe12e825ec4f7081e0be217d041709160e121c2050f8e70⟩,
⟨4608,0xd20668843812807883841820b1050024c07003001700b404c00a,7,0xf0453111e5185a15c06d50ad6⟩,
⟨4607,0xdd56df34819a20be05e02500fc07a83a81c20c105f027c12608003f01e80ec06a03000f007003001700b404c00a,41,0xd951f0639d87c70e4718ac28983b489c1240034f08c59113220a439487490e7192834dc7480a3e23fe31308da87521a461a2871c0e35129433946290a1f1ce0272c63191b8140823c48de0c66⟩,
⟨4607,0x6df34819a20be05e02500fc07a83a81c20c105f027c12608003f01e80ec06a03000f007003001700b404c00a,24,0x1a78480088989ee21ca43a42fa0c940e1234dc7480a4b149e47fc6260c661a4638e071a894a19ca314850f8e70⟩,
⟨4609,0x33441c10bc03e01c20dc05f02f01700a004f824c10007e03b01d0070015,21,0x8e9189c1b381e08a2606ac293c2348d3718d4325087010d521ca4440888910f18a431286260c66⟩,
⟨4610,0x36f9b21d2005e01820b104001e40ec074032810407002e,5,0x5700b6e27b83690767⟩,
⟨4602,0x1b7cd3603ec1ea0e106082f813e09304001f80ec06001e00e807003201800b805a026,46,0x8fd110522f8182487390e60dd832507310d37149e28989010d3c24020d14292097b1f1e3f207b38e8f23fe28e86260c660ea4348c8d182152330467871c0a1f1ce0406084d90a823fa38d44a50ce518a4272c7d709df⟩,
⟨4607,0x34d8128070830417c0b1057827c12603a01c00c005a026,14,0x1e091e514c447702ba8c2a1b442b586918fae042a46608cf0dfc⟩,
⟨4563,0xdbe69b02000e1060827c12603f,72,0x23ce3b944f707cd02e60c341828887048a099023082c810a02fc05ef0bea17da0a805e690e5221e34f08ff91a00dd837f08e98ad61894313063104f71a463eb810a91962330467871c0e701af03f9080c11fd140823c48de0c662352318c8dc11fa18ae19702a80e3523dc183434786920d141ca04a501410c781b5038587210ea43394629072a⟩,
⟨4563,0x6df34d80e1060827c12603f,34,0x5130769149e27047480e8e1d1a474c4e591b518cc3eb84ef8a1f213647f462b855023dc1834349068a0e5038d44a501410c781b5038587210ea43394629072a⟩,
⟨3159,0x34d80e1060827c12603f,78,0x62789fc07821b38478835611d211a44e18345127c31a82fa0525122c1c243840a4b1cc42de890011ff1a78454488990d521c0439487490e721cc28e864a11f21a6e3a4052791de23a642a084d901823fa39c050f8c570bee19702a80e3823dc183434786920e5038d4345094a0282466010a89df233c3eb88d1872a170c31286260c620e421c2c36a063c0ea433946290d23⟩,
⟨4563,0x11088703fc1b60d304001fe0f9075037817c0bc05c02dc162093,14,0x6358f8e1ad229c47bd8d951b1839d862b0e4715ac312862d8c62⟩,
⟨4583,0x4001fe0ea07083041780b805b02b815809f04981d00e203f,44,0xd0e18342ec05c5233011a44f105f408fe1c243840a4b1cc41c045bd11f2170c1c8438587522150470463211a4234e46a863291b618c646a487010e6192834dc6260d230e54252871a8ce518a40fd88d28c57⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨4583,0x10007f83e41d40e106082f015c09f04981d00e203f,41,0xf991cf23e005170f8e1f9031ac6b60dde23ce0fd86300c4a18b646f45008a09236c318c8d491a518ae31888be11d31a78444c8c590e921e6441487390e521cc32506290c4c1a4634dc729872a⟩,
⟨4563,0x8003fc1f20ea070830417809f04981d00e203f,42,0x4ad8e4d23f635d86360f7b1f903e645170a3a1cec47c86fc8dfc1bb0479c4a50e3523a634f06300c4a18b631886728e5321ca45f0873110521e645dc8739113231643a464a0d3718a43130691872a⟩,
⟨4563,0x4001fe0f9075038418209f04981d00e203f,61,0x9640ed01fb831607cb10ee47e04a509871ef627a871a87090e1047e48f18e3e16f4292c51703d71cb6377c7368e7023a6462c8bb917c21d2439c8730c941a6e1ca86300b8618981c84385863c0ea433946290d23211c42a08e08c64235431948de8a01141246d863191a9234a315c6310e53⟩,
⟨4583,0xe106082f413e09303f81d00e203f,35,0x466023485d80be811fc8d087090e101bb452583d71cb634346ef8e6d0e421c2c85411c118c8469c8d50c65236c318c8d491a518ae1bc44a5068a0d241d486728c52⟩,
⟨4601,0x1b52d91899849417e0be03a810007f03e81e80ec07403901c40d403c,7,0x268c4b20918130e24343848708⟩,
⟨4565,0x10007d03a81c20cd06082f81780b804f8274126061,9,0xd3c222647548718d1118d231486250d23⟩,
⟨4595,0x8003e81f20ea070830417c0bc04f8264126061,6,0x8fa0d3c19aa47cc6918e53⟩,
⟨4596,0x6bdb58f9a204c024c0fa06101e00e004001d,2,0x237047f⟩,
⟨4602,0xbe02000fa074038818409a03c,3,0x1c1c419082d⟩,
⟨4605,0x6bdb58f9a204e026012607d03080f0070020,2,0x23491f4⟩,
⟨4565,0x8003f01f20ea070830413e09303b01d00e203f,54,0x43b87070c5c17d02e2919823fa475440e11fa23e623d847f0726147447e452587680e54318027b87210e161b5031e108e215042bc8e091a7235431948de8a01141246d86318c621ca61bc4308094a0d141a483a90ce518a4479c52791d318c846a48d28c57⟩,
⟨4595,0x7f42000ea06082f81780ba05c028013e093,5,0xd3c23b844508c09186⟩,
⟨4601,0xdb03e41ce0be05c02dc126036,4,0xcf839106260c5b⟩,
⟨4607,0x2000fe07e83d01d40dc06082f81780ba05c028013e093,21,0xbee1a782df86b70bcd18e044508751180145e28e87340e6918c02e186250c4c18b6339462911f3⟩,
⟨4595,0x2000fe07e83e41e00ea070830417c0bc05d027c126061,20,0x1bac35b86bb8e5818d845f08af10e6192825788ff91f31894313062d8ce518a4348c7298fc8⟩,
⟨4608,0x6d4b64610007c83d01d40e106e82f81780b8050027c126061,14,0x7c00f9418b83940726917721ce439864a095e12b631486260c62⟩,
⟨3659,0x69b433e10007e83e41d40e106e030417c0bc05702b014009301c00d805c020,51,0xd5823483c103e408288cc07cb11d217648ce8d751c9617ec6b411f91a78313c6b10f8018d4444c8bb910521aa47ec63610e021d2439c8730c4a18b633946290ff1238231908de8a01141231888d211a7235431948db0c63235246947298fc8⟩,
⟨3659,0x4001f20f0075038418209f04981d80e803f,45,0x861109c246069889201928392c90003f61bbc37f08f98fc823aa479c4a5068a0c201a4852791d31ca61ca862604f70e421b503a90ce518a4348c63290af238231908de89ef140228248db0c632352469462b8c62⟩,
⟨3659,0x2000f0075038418209f04981d80e803f,43,0x4544872893b192834dc34d868a129421d0443862e13a0273c4e608e90d7c1b384fe0e4b0e54313039086d40c781d486728c521a4646e0847109b215e470463209ef140228248db0c632352469462b8c62⟩,
⟨4563,0x36fdb230b803a810007903881b80a0030,5,0x9cc1368273c316062e⟩,
⟨4565,0x3591a9b0e703b81bc0ca04701c40a204d,4,0x109821384110887⟩,
⟨4583,0x4ce19f08003f41e80ea070830413e09303c81c40c803f,68,0xbda158831505a1136825904e609d023a64754775881c1e0847ec6b28df917dc36885bd06ed1cc447c86b60d371a7831b05278e380c1a1a3c3490e350d141ca86300b861894316c390863c0ea433946290d232030423884d91c118c8469c8d50c65237a280450491b618c646a48d28c5718c439b489410e6226c43a088990e9⟩,
⟨4595,0x6eaf64626611087f83ec1c00db06982000f807a03a81c20c105f02f013e09303901c40de064,26,0x5388d5f1b1834f063606770d7238e07188e761a6e293c4d189a912c827a84e80ad618be31286260c5b1a4646f45008c62⟩,
⟨4583,0xcf84001f00ea070830413e09303b01d40e203f,56,0x1a7836c415985720c3417cc37b11d00b7a268046b030e10e8474c8f9894a23ce462c889917121e6441487490e721cc1ca8390863c1a4642388de8a012348469c8d50c65143e1d9c84d91c10ea433946290e6d149628644fe0c62141246d88dc0c6318c846a48d28c57⟩,
⟨4583,0x4001f00ea070830413e09303b01d40e203f,34,0x42a894a23a61a284308692149e213869b8d311928479c4fe072a18981c8431e075219ca314869191b818ca42388e08c64140228248db0c632352469462b8c62⟩,
⟨1014,0x8003a81c20df060827c12607603a81c40dc03f,42,0x4f18a4b0c5c47fc42a8dfc240025281fb03d70d1424603490a4f109c34dc69889200e541c8431e075219ca31486918c65211c42bc8e08c64237a280450491b618c646a48d28c5718c4287c72991e7⟩,
⟨4595,0x36fdb23d4e69b43f017008003e41d40e105c02000ea07203881b80a0030,12,0xf9647e03f7097c12c827304c409cf0c5818b88de8a1f⟩,
⟨4607,0x358e1f808003e41e80ea0708324170093,3,0x393462e8ede⟩,
⟨1014,0x4001d40e1060827c12607603a81c40dc03f,61,0x5c5233017d01e08a4b065a183434788e91e080e78345062f103824ec49e894a0fb21f443eb07cb23fe221c8f98c4f22a245dc86a90e521ce32501fb072a189813dc39086d40c781d486728c521a463fc484711c118c828045048c62234e46a863291b618c646a48d28c5706c8287c72991e7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨4609,0xd4d84001f20e1050027c126071037814409203f,25,0xe761c8e462c52790e90d24325071a868a1a62252842707d610ac1ca8626075219ca31486320c65236c318c8d489ea⟩,
⟨4611,0x37562670ff04001f20ee070827c08203f,8,0x1cec391c69b8a4f0d2438d4345072a⟩,
⟨4612,0x6a6c4421fe0e707182000ff07c83d01d40e106c832017c0a004f824c0e206f0308140092030,53,0xba9102421006b68bdf0fe8200c6ad084b109a1e8c4f109e6109c1e0c311885f0f74267c53a89971ef63d4c7cc8e7615ac318062f875219ca31486329044211c470463209ea139827405008a09236c318c8d48c6211d242f48701128225c25704ad8957⟩,
⟨4609,0x35361c60cf84001f20ea07083641900a004f824c0ea071037812407e030,32,0xc4626203f609641346293c902094a2406462c89b10e921d04398395075219ca314884711c118c846f45008a09236c318c8d48c62143e27404f51201⟩,
⟨4611,0xdd5eb235360e106f827c0e206f,5,0x861149e213869b8d31⟩,
⟨4607,0x11284001f20ea070830413e09303a81c40de03f,46,0x8f18a2e149e0f5c72d8e6d134631704cb8f7b1f28393472812010f9647fc8bb911d18c018f03a90ce52354287c72989ea139827405008a0918c445f08730c94240631948db0c6318c846a48d28c5718a43130691872a⟩,
⟨1014,0x10007803a81c20c104f824c0ec03f,22,0x87391ff1928480c1fb11e71c961ca86290c4c1a46319063289ef140228248db0c632352469462b8c62⟩,
⟨3659,0x2000f0075038418209f04981d40de03f,26,0x8ff90e713f832508e81203134827403950c521898348c63211b818ca46f44f78a01141246d863191a9234a315c63103f6⟩,
⟨4583,0x6dfb647a9cd3687e02e010007c83d81d40e106082000ea07203881b80c2030,6,0x3eb07cb23e639247298a1f⟩,
⟨4583,0x3757b23d6469b433e10007903a81c20c104001dc0ea07203881b80c2030,25,0xf041cd020704f30e6d104c18bc52591d3136c28644fe11e722ee460887390e6234a46e084711c1235428045110a1f⟩,
⟨3659,0x10007803a81c20c104f824c0ea03f,42,0x4b209880f762004317027704f221544270d3112400a8064a0bcd23ce392c3950c4c0e4218f03a90d2318ca416084711c118c846f44f78a01141246d863191a9234a315c631094a0e500fd86728c52⟩,
⟨4583,0x6d4b64617007502000ee07203881b80a0030,6,0x4b209a11302273c316062e⟩,
⟨4595,0x1ac70fc04001f20f60750384192093,3,0x3d3062e8ede⟩,
⟨4595,0x69b42000f607503841820be04f824c10007403881840a2038,49,0xd3c1cda36c415987680ae418682f986f612c826082de86c80eb427f08f9911322ee43a48738c941a6221383e5830e10aa21d03eb0c4c0ea433946290d232370426c8e08c64237a28045048c622348469c8d50c65236c318c8d491a5⟩,
⟨1014,0x8003c01d40e1060827c12603f,38,0x8c590e91cec325052792030e4a27a88f391f31c9625283940a2207ec27bc3950c4c0e421b5031e075219ca31486918c65211c470463211bd140228248db0c632352469462b8c62⟩,
⟨3659,0x67c2000ff07e03d81e20ea06082f817a093,15,0x28b851d0e7a1c0e2de872d8ddf18c02e186728c5222f843988c590e9⟩,
⟨4595,0x1fa07e03ec174093,5,0xa2e147431806728c52⟩,
⟨4607,0x1ac707e03e01d40e104982000f40740390184078038,22,0x4c089640d7a1b2046e07080e1242a084d89fc0ed0292c8e091b818c8318c3a90ce518a446f45008c62⟩,
⟨4609,0x3757b7ed91eb235361f008003fc1e20ea07403941a00b004001e40c203c,11,0x1c1c4168a191038292c78389e61c20384885411c1⟩,
⟨4612,0x6eaf6460fc07502000f20720320160082038,8,0x12c81b203b40a1914963e9484d91c1⟩,
⟨4613,0x7e83c41d00e50708334182093,29,0x8121ae82ea46380c69185a37683bc87741c2445b089810c121c846108c30e651e083bf86250c5b0ea439b47c78e931f1621006728c52⟩,
⟨4614,0x7f41fe0fd07883a01ca0d006082f8170093,18,0x7310cdd16fc37e06b68e0f18e046108c30c52170c312862d8c621f1439b47c78e93⟩,
⟨4615,0x8c43fc1f007f83f41e20ee07603a81d00de06082f815808a,6,0x5bf0df81cc4386073b8e93⟩,
⟨4615,0x7f41fe0fd07883a01ca0de06082f8170093,20,0x1cc433745bf0e07240e35b48b6118718e046108c0918618a42e186250c5b1f1439b47c78f8b⟩,
⟨4616,0xd3604a01500a104980fc06e026,16,0x19820f048f2849a233047b82cc8215233c1a3431e0e8b09481d486728c52⟩,
⟨4617,0x7c03941c00a804981d80c003f,26,0x1bc85bc234a27184b211a91f4a47042b88925124424c87d211b612562b587c5098d073c1a3c306868a12941d486728c52⟩,
⟨4618,0x69b84ce0e1054028412603f,31,0xbc010b8356048a071416405c50b2e085023483c1232c126824c0d231a143078663119c09ee1c2c36a0e8b073c1a3c252060d0d141d486728c52⟩,
⟨4618,0x3a816e0a8050824c0c003f,19,0x48208d29018235247044990fa4236c24ac90505500d14252856b0ce518a4469c8d50c61⟩,
⟨4616,0x69b01500a104980fc06e026,21,0x356078208601228cc1202a1134158049a233048208f7119e09ee1c2c745868f09481d486728c52⟩,
⟨4619,0x37af9d0050826012607203080fc06e016,26,0x1020003043405441f783f306ac477c04003c1089a0ac08cc0329170c13dc38586d41d161a3c252075219ca31487f88ffe⟩,
⟨4620,0x66932ec12804c024c12003f0148098014009,10,0x164013f000a03c036a063c0ea43a2c6728c52⟩,
⟨4621,0x69b81500a104c024c0c203f01b8098048016,31,0x306824c120c077e0f048f281a80b8a165c10a120b2332467036a063c1d161a3c252060d0ea433946290a09236c318c80c11c118c846a48d29208⟩,
⟨4621,0x1a6e13382dc1500a1049818407e024,36,0x6026409f82c7232c06a024c0597042830486608622241a40c880c11c118c846a48d292080aa012901cf068a065229745c30ad623381c8436a063c0ea43a2c6728c52⟩,
⟨4622,0x334812804c024c12003f014809804800a,10,0x1df920c038a06a036a063c0ea43a2c6728c52⟩,
⟨4623,0x67441ca0a504c024c12003f,40,0x58e016007d01ae0006154c0b2920e12c8406050491c1236c319063191a9139a46942cb89dd042846781948a5d170c2b584c691992338469c8d50c611f1418f03a90e8b19ca31482970d69⟩,
⟨4624,0x6f5c1c206101c00c004001f00c8050022007,7,0x60443a0149027c05507f20ff1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨4625,0xdebe6884cc0a1049818407e01f,27,0x8741020008000648400460ffe065213dc36a063c0ea40b1c8cb0c1e14ba2e1856b0356078233182348d0a1ee63a2c6728c52⟩,
⟨4626,0x19a2070826012006703080e00600290100030010005,4,0x202c00cc06a83c1⟩,
⟨4621,0x1ca0b7052828412603f,57,0xfed1fc00bc00b98158029200149090974139609140e291de0b8c166410a89df234a46a463211c124220d5816384a1094e0f042349196093446609078d231a1430786630f73241a48286330a5d170c2b584c691a7235431847c504f70da818f03a90e8b19ca31482970d69⟩,
⟨4627,0x82038018008003e01d00c8044018007,8,0x1fda3f80178017302b0052409f0356⟩,
⟨4628,0x33a00e1049818407e01d00c8044018007,23,0x21d00ce01791fe23f908e08c642352469462b849a242613dc36a063c0ea43a2c6728c522330100409f0356⟩,
⟨4629,0xdebe6881c206102080e006002000e8064022007,10,0xc08874029806701780ff11fc8100409f0356⟩,
⟨4628,0x33a00ea070824c0c203f00e8064022007,26,0xf84a1094e23c424d09cc0282277c8d291a918c847008e09215048a485027b86d40c781d487458ce518a446588cc0024⟩,
⟨4629,0x6eab3a00e5070829412606101f8064022007,33,0x8740302067c7f10fef202c06a00b2897402b005244e5849a23bc05042cc89df234a46a46320c661f14263427b86d40c781d487458ce518a414b86b4813e⟩,
⟨4630,0x4602200e103080e006002000f8064022007,6,0x43a019f030205600a4813e⟩,
⟨4631,0x1a6dcbb04401e80e507082f01700a004e824c12006102c80fc032008,29,0x10e422f42e548fc0e8e04c41f2c4fe017e07d20fec43a0c4a18c446a86308f8a09ee18f03a90e8b19ca31488dc0a09236c318c8d491a5⟩,
⟨4629,0x67401ca0e105b829412606101f8064022007,47,0x439424b90df1a622e542be0262035006040b9815d0298067c90b8c570934485880c0ff11fc8470490a8469242831286260e38234e46a86308f8a09ee1b5031e07521d1633946290d781ae414b86b4920d232c4660188013e⟩,
⟨4629,0x33a00e507082dc14a09301f8064022007,37,0xbab08c631a487010bd08d243981ab049702a234dc7f88a4f238231908d491a518ae126825206920d14252890a8c4a189813dc36a07521d1633946290d721ada48348cc0310⟩,
⟨4632,0xce806781c20b7050024c07e037,15,0x31908d48a4f234a34dc62b8497093412903490c4c0ea43a2c6728c52⟩,
⟨4633,0x67401cc0e105e02dc1500a004c824c12003f,27,0x29545910c4d217043548888d3c1b1829c474606770cf848608b790f1220643945310ad618be313062d8e381d163394629072a⟩,
⟨4634,0xd4e69b41900930308064028008,10,0x8e08ff118c806648d487cb234a1d486728c52⟩,
⟨4622,0xd3666933440e1054026012606101f80e805c0260120044014005,16,0x664058037120e0b8c166427b86d40c781d487458ce518a40c4002b83c1⟩,
⟨4631,0x34db9a207a03941c20bc05c028013009303080fc022005,22,0x2348090242e23700270ffe1fe23f908e08c642352469427b86d40ea43a2c6728c52232c0c4002b83c1⟩,
⟨4622,0xce803d01ca0e105e02e01500a004c024c07e0360120044014006,35,0x4a88081212006601b890705c60942129c24d01410b32485c4a5068a233246708d391aa18c23e2827b86d40c781d487458ce518a40c4002b8003170c0ca41e09198⟩,
⟨4622,0x19d0072838416e0a504980fc02200a,33,0xc64235247048d28ff10b3201f8022839b0d72483802b8003242a0f0490c831006522e1871c0f8609ee18f03a90e8b19ca31486bc0d720a5c35a49069198⟩,
⟨4629,0x69b73440e507082dc14a09301f8064010005,49,0xd8c14e234f033b911421ec44208bd11f81d1c27f01fd921a12940e6c1cf018b009c02d856b0c4c18b6318871c0f86235431847c5072a09ee1b503a90e8b19ca31486bc0d721ad2483420091b8141246d86318ff1238231908d491a5⟩,
⟨4631,0x34da0f407283841780b8050027c126091030816407e019,25,0xd3c222830b48bd03f623f03a383e589fc07d20fec6310e8b19ca31488d50c611f141ca88dc0a09236c318c8d491a5⟩,
⟨4635,0xd36e7401e80ec07403941c20bc05c02a0140093048818407e02400c805c010007,52,0x22d838488710c3a185a31a81fb12001d1c27f023486c806ac0d900ce121712c8160c0d4049a02ba05606250c62131a469c8d50c610e5413dc39086d40c781d487458ce518a4466020091b81f4a3e2850491b618c63fc480c109b238231908d491a5⟩,
⟨4635,0x1a6dce809981ca0e105b829412609101f8064010007,48,0xcf8391c8840a4f22f412ac8fc0e8e09341f2c4fe121707d20fec0cf921b0d7225286260c5b18c438e08d50c611f141ca827b86d40ea43a2c6728c521af035c82970d761aee35a490691b8141246d86318ff1238231908d491a5⟩,
⟨4629,0x69b73a00e507082dc14a09301f8064014008,37,0xc3a07ec24ec8a88d371d2023a4872849a149e05c890c04a40d242588345121b000a48547c504f70da81d487458ce518a44834164120e232c46602008ff1238231908d491a5⟩,
⟨4635,0x6eaf3a00ea07082f016e0a0049824407e037,17,0xc2d1a780fd88898e9021d21268527921809481a483a90e381d163394629072a⟩,
⟨4636,0x4001e20ec07403841820be05e02e0140091,6,0x8b611121c2434f061d0c2d⟩,
⟨4637,0x1a9b080039416e0b0052824c12208803880fc06c02d,31,0x2fb453885120cee433087891032226443c69e0ad61898316c71c0f8618c23e28395070b0c781d487458ce518a435c82970d69241a470463211a9⟩,
⟨4638,0x10e839817c0b705702a0126036,11,0x29c433b90f122062b586260c5b1c703a2c6728c52⟩,
⟨4639,0xdbe85e01fe0f707902dc100072038819c0c2019,6,0x46b09a007f627f07238a22⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4637,0x1a9bce804001ca0e105b829412609104400fc050019,62,0x7310cd924080fec88209fc0cf8394490f9175243c1bb4615058e243a157052784a1094e12ac24d09ef07ec48706260c5b1c703e1839507210da81d487458d781aec35dc8dc109b140231884b205831ad2469c8d50c611f4a47044c68a09236c318c4a5068a243631908d4920d1ae43e286728c52⟩,
⟨4629,0x34db9d0072838416e0a504980fc03200a,34,0x90203fb13f83a38747921d12941a2890d81c503e2485450491b62370319063191a9234a31887c5098d0e421b503a90e8b19ca31486b9120d059048388cb1198⟩,
⟨4637,0x6c8c2f80f007282000fa07a035019807802d,10,0x38485f4140c270c4b20997131a3e184e68f8a⟩,
⟨4640,0x6c88126073,2,0x47808fd⟩,
⟨4637,0x6eac1ca0e105b829412609103f01a807e03601680a403200a,55,0x394472391fe244048745258e62147433645bd0c2a1a7845d488789cb220644104cb06770aa6156490e01a81d2007cc8541018149e47045c30c4c18b631886330e381f143e1839504f70e421c2c36a063c0ea43a2c6728c521af035c82970d761aee35b490681c5⟩,
⟨4641,0x19a208c024c0b003f00f8064014008,11,0x140ac004e033e13dc36a07521d1633946290401⟩,
⟨4642,0x37559a207a03a01c20b704981a007e029012007c03200a,32,0x221045e833e0e4d1c8e28981fd88e924423fbc7481016149c06b80f98c4c18b6319871c072a09ee18f074581c50956252834504a40ea433946290c67⟩,
⟨4629,0x19d0072838416e0a504980fc03200a,41,0x121c1d1c27b851305bb0b7848884ba09cb23bc48742e304a1094e12ac252049a18ae16644ef921518cc1d4871c0e8b19ca31487c5098d0e5435e06b9052e1aec35dc6b4920d059048388cb1198⟩,
⟨4637,0x1baad3603b01d00e105f02f01700a004982440f0070,9,0x121c1d1c27b851311de18cc3a2c6728c52⟩,
⟨4637,0x1a6c07603a81d00e105e02dc14009904982440d206701f80a404801f,32,0x220619f08698e47164426f00f8921c03503a4080c0a4f238248742dd85bc0aa6313062d8c661c701ca836a063c1d161290255875219ca31484d389a2⟩,
⟨4642,0x2500b7050026412606801f80d8052024,18,0x88190d30cee2c882ac81f10a1c06b86260c5b1c701ca836a063c0ea43a2c6728c52⟩,
⟨4643,0xd4d03a01c20c405c028013209304880a4014009,9,0x1124167e30cc66790d60f9a2c880e301f1⟩,
⟨4644,0x6642000e605f02f016e0a8050024c122036,10,0x69e0c2a2226487886b90d31c703a2c6728c52⟩,
⟨4637,0xd3603941c20b7052826412609103380fc05201f,51,0x18b04d207d611ac1f344748a26189a31386279224138248708d48e9023bc319084c108a149c470480a90142030488890e91b51c703e287c3072a0e4218f07458d720a5c35d86bb8d69241a12ac4a5068a09481d486728c52134428104d38c66⟩,
⟨4637,0x3941c20b7052826412609103380fc05201f,32,0x138416ec90e12221d20406052791c1236e319063191a9234a487450089a2134e318871c0e8b1f141ca86b9052e1aec35dc90684a409561d486728c52⟩,
⟨4645,0x6b1c1f00f005b828013209301f80d8052024,13,0x5bd13de48884fe0a01203028248e091b6237031906318c62⟩,
⟨4637,0x4001ca0e105b829413209304880fc05201f,36,0x138428a42d985b4244440608e091de1396277c3e691a5235248946268c4f2448487071c0e8b1f141ca86b9052e1aec35dc6b4920d09481d486728c52132c48746330f86⟩,
⟨4637,0x1ca0e105b829413209304880fc05201f,22,0x746067c22de440c8698c4e12ba48744a5068a0948317c6260c5b0ea438e07458ce518a43e18395120d⟩,
⟨4597,0x19d007603a81d00e105e02dc14009f04c824c12203f,15,0xfd890e11f512941a2890d8c642352469462b8e381d163394629072a⟩,
⟨4622,0xce803941c20b7052824c07e00a,65,0x11d30d921f584d007cb11d2289c6268c4e189e27084e61224243825905008e90213642385048a4f238246d88db8c6418c646a44e691a51294160c2cc868a243a12ac252049a23ea0f0490a82c8241c318871c098d1f0c469c8d50c611f141ca839086d40c781d487458ce518a435c86bb0d771ad248348cb1198⟩,
⟨4629,0xdebea734db9a20cc02e014009904982440e206703080fc06e00a,21,0x7ba038618b03eb07ee0f9607d80f888e91644313827b87210c781d487458ce518a43fc4822108e⟩,
⟨4645,0x19d00cc84001fe0e507002f81780b7054028012601e,26,0x7b78c9819b229c48ee0bee1a7a2f3424b911321e2440c87290d721a8434c56b0c4c18b638e07458ce518a43e287c3049a⟩,
⟨4629,0xd63e7402000e505b8294132093048818407e00a,63,0x45dc72891111c8e34f04fe0c2d0fd226f83e5921512c816642b901a803ec07c44748b22189c489484d90181fe228245278fa5238246d88dc0c6418c6318871c098d234e46a86308f8a0e5413dc39086d40c783a2c6bc0d720a5c35d86b4920d23301ca0349068f09481d482a8068a1ee648386728c52⟩,
⟨4646,0x6eaf4d99d008003941c00b7052826412603f,24,0x164407c491281a6149e470471c072a09ee1c8431e0e8b1ae414b8906869209481a287b9875219ca31482cc8d69⟩,
⟨4647,0x3755a9a0cc04001e80e807002f016e0a004f826412609103380fc052024,40,0x169634f45e6911421d445e87288e47144c1a8484c05b2149c40543e681a603502d6c0f888e9164431386260c661c701ca827b87210da818f074586920ea415403450f7319ca31488d28c67⟩,
⟨4645,0xce806642000e507002f81780b7054028012601e,15,0x2fb07850bcd092e452c872922521a6318062f8c4c1d163394629049a⟩,
⟨4647,0x1baacbb06602000e507002dc14a09f04c824c12203f,22,0x4ba12271396166450009d1234a48808d48fa418c82b586310c661f1426346bc0d720a5c35d86b4920d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨4629,0x33a010007282dc14a099049824407e00a,36,0xae246d890a8c63235206a08d29018244c470491381f11644489456b0e380e541b5031e0e8b1ae414b86b4920d232c46603478550093412903450f73241c1d486728c52⟩,
⟨4646,0x19d011884041fe0ea05f02f016e0ac050024c12201e,14,0x5bf0cdd17bc3dc45e6849721d42e186260c5b1d163394629049a⟩,
⟨4647,0x11003d81cc0be05b82b8150093,11,0x29c464c10f222082b586260c5b1c703a2c6728c52⟩,
⟨4648,0x10107f83941be0be05b82b814a093,13,0xcd916f4489c7b80f7118a42e1862d8f8a1f0c35c86b68d69⟩,
⟨4649,0xec06601f00e005c0280132093,6,0x5ad8ecc1644313862f0c5f⟩,
⟨4650,0x6eaf3a0101072838016e0a504c824c12203f,31,0x2f789140bcd092e43948699229228848982620a4f189838e07c5072a09ee1c2c36a063c1d1635c86b6920d0d241268252068a1ee61d486728c52⟩,
⟨4648,0x19d00ef06782020e507002f816e0a5050024c12201e,13,0x12281e142f785f60bcd092e318062f8c4c1d163394629049a⟩,
⟨4648,0x6740460101072838016e0a504c824c12203f,33,0xa4e034c3a580f8922916444354873922822a0451071c072a09ee1c8431e0e8b0a5c483434904a40d143dcc3a90ce518a4319c2cc91a5235231909150d69⟩,
⟨4629,0x19d007282dc14a099049824407e00a,34,0xd301f1149c2c8891310d8245016648d291a918ce319091512151c703e2839504f70e4218f07458d720a5c35b46b4920d0d2412903450f73241c1d486728c52⟩,
⟨4646,0x1fc0a804981f807e03a017009803200a,16,0x23ca17182cc9018234a29388d48c6718c8293c36a063c0ea43a2c6728c52⟩,
⟨4648,0x66881f0098049818407e037014809804800a,18,0x1fd8172144c3fbc8e09016203006a00e28c6609ee1b5031e07521d16339462903c1⟩,
⟨4650,0x3344101072838014a09804980fc04c00a,43,0x1a844d003fb13f826f84b2109b141247048db11b818c8318c8d489cd234a160c2cc922824123a5874a0c62131a469c8d50c611f141c84745852e0e5048981e0860d0d1e1a483450f730ea433946290d69⟩,
⟨4651,0x2f011804001e40ec06101c0080032016,4,0x6c80cb436703fb⟩,
⟨4652,0x2000ff07c83d01d00e607002f81780b7054028013e093,18,0x5388bee1a7a31585e6911421ec4420875117a1ca2391c56b0c4c1c703a2c6728c52⟩,
⟨4650,0x33440e507002dc14a09f04c024c07e00a,43,0x48ac4fe109b1fe228248e091b62370319063191a9234a16649141209245848a891303c118c43e1839504f70e421b507458d781ae414b86bb0d69241a0e7839406920d1e18343a905500d143dcc6728c52⟩,
⟨4653,0x19807c03801700a80500264126090,8,0x217629548a20b5b24522c886270ad6⟩,
⟨4654,0xce806641ca0e005f02f016e0a8050024c12001e,23,0x3dc07850c9817d42fb45e6849714c8452c88190e5244a434c56b0c6018be313062d8e381d163394629049a⟩,
⟨4622,0x67401ca0b7052824c07e00a,38,0x7850c5617d42fb45e6849714c8452c88190e5216c2954668122d16443138917121524541268252068a1ee6483856b0c6018be31303a90e381d163394629072a1ae435a49069198⟩,
⟨4629,0x358f9d007a03a01cc0e005e02dc1500a0049819c07e029,26,0x9160e9613f8126852785a009481a4834509321ee63188395063c0ea43a2c6728c52237028248db0c632030426c8e08c64⟩,
⟨4597,0x67401ca0b7052826412603f,28,0x93448748fa92191aee48544b20a09236c318c4c689cd041c46a48d28215041248388d391aa18c23e289068d691aec35c86bc0f86⟩,
⟨4637,0x8003b01d40e807082f01700a004f824c12203f,6,0x1fb121c1d163394629072a⟩,
⟨4631,0xce8039416e0a504f824c12203f,46,0x4fe12041d1c3a3c90e921712941a2890d8c621c701c8436a07521d1633946290d7718c846e090a8964141246d8631898d139a08388d491a5042a082490711a7235431847c5120d1ad235d86b90d781f0c0f048fa9198⟩,
⟨4637,0x8800c005202000c804401c00c,2,0xe70173⟩,
⟨4597,0x33a00e505b829412603f,79,0x11a411409e210ee4380317862c2208155033e050e243e16ec4df121c1d20293c255894a09341a2890b921b059048741e091f5242a259084d908e20303ff87f20a09238246d88dc0c6418c646a48d289cd041208541028204041c082090711962330313062d8c621c7026347c311a7235431847c5072a09ee1c8438586d40c781d487458ce518a435e06b9052e1aec35dc6b4920d⟩,
⟨4622,0xdeb824c0ce03f014809003200a,12,0xaa606a00f981c509ee1b5031e07521d1633946291018⟩,
⟨4629,0xce883a81d00c405b824c12206701f80a404e024,42,0x4e408d61dbc23a459f8c330f9644900e301f11ee644180d7068a0cee15542a985400ab2313062d8e380e541c8431e07521d163394629021413ba469c8d50c6118c6406084d91c118c846a48d2919e⟩,
⟨4631,0x33a20ec07503a01880bc05b828012609103380fc052024,38,0x8b611121c2434f07490c2d186826f84e407cb0b7616f00e3050e0350485471c072a0da818f03a90e8b19ca314810a09dd234e46a86308a09236c318c80c11c118c846a48d2919e⟩,
⟨4650,0x19d107a03a81d00b8050026412606701f80a404c024,35,0x39348bc8e9219a0435c4df09c80f962c882dd85bc038c07c428701a80da818f03a90e8b19ca314810a09dd234e46a86308a09236c318c80c11c118c846a48d2919e⟩,
⟨4597,0xe505b829412603f,37,0x12220aa61500915120f242e259080c0a09238246d86320c63235227348d2859713ba46788fa920d1ae835a46bb8d760a5c35c86bc0e381d163394629098d234e46a86308f8a⟩,
⟨549,0x37579a406082f4130061010006002800c,5,0x3aa044a34347ff11c1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨4621,0x67441ca0b704980fc052027,65,0xeb5242a31b062e0225058e0efc59187cb00b401580e301f1035c435c04f00e91ee625288839104000607cc345067702ca154c2a00559065231286260c5b14ba2e1856b0e382332467039504f70c781d487458ce518a447d410a1018238231904b20a09236c318c8d491a5233c26344e689dd234e46a86308f8a⟩,
⟨4623,0x19d107a839416e09304881a007e029,53,0x1124167e4418619867c1ee62888474868a0da41b202d089c81f1c3ad47c48c4c18b638e039507212136259050491b618c626344e689dd0a5a14380f887cb038c06cc80c11c118c846a48d286d40c781d487458ce518a4483410a11a7233c46a86308f8a⟩,
⟨4629,0xdd5e69036e0f406802e01480a004c024c1220880308080030014,14,0x1310b17044a1de88658c6c220c44106250c5b0ea43a2c6728c52⟩,
⟨4631,0x1babd91e9bb3a20f707502dc100074034019c08c04101f80e0058026,12,0xde2293c2e28e470c24272029c06d21444277484d91c1⟩,
⟨4650,0x34dd9d102080fc06e02c,3,0x1714306868f⟩,
⟨4629,0xdd5e69036e0f407083241700a404c024c1220880308080030014,6,0x90a8c33183c3a2c6728c52⟩,
⟨2851,0x67441ca0b704981a007e029,59,0x4854907920c077e2c8c86b8f73220e252833e068a2454485c0a387cb000a07180f885200a5a0d7807781b30a1c07cc6260c5b1c7046648ce072a09ee1c8436a063c0ea43a2c6728c5223ea085080c11c118c8259050491b618c646a48d2919e131a27344ee91a7235431847c5120d⟩,
⟨4621,0x375624a0fc04001f20e8072832416e03f,11,0x1a483450a4f1ee6391c8fc0e510ea438e07458f8e⟩,
⟨4623,0x1fe08003fc1f40f907882f816e0af,3,0x39e87038e47⟩,
⟨2851,0x33a20e505b824c07e029,58,0x7098d8f1db219dc3450692149e483c8f98b800ef4396c736916c230e45ec638110822f045d48bd120d1d243e384df09c80f9616ec2de05b213722c8c4b20a09236c319063191a9139a46944ee919e170c31286260c5b0ea438e07458ce518a426348d391aa18c23e2839511f5⟩,
⟨4629,0x10e839817c0b7054027c126036,15,0x2fb433b8bcd243c440c8728c4c18b638e06918f730d143a2c6728c52⟩,
⟨4631,0x6eaf6460f907282dc15009303f81a807e029,42,0x90d019e03ba1f2c1e091f8189e45d4869921512c828248d491a51d1c315c6918f731294126834504ab0d2438e04c68f8623543184395063c0ea43a2c6728c5223302c8c7d28f8a203047048db0f8e⟩,
⟨4655,0xff07e03e41b20be05d02dc126036,19,0x47cc71f118922f8257088291041ee6252833e068a1898316c71c0e961d1633946290e47⟩,
⟨4656,0x6eaf64621c07f83e41ca0b704981a807e029,45,0x436066414b41af050f245e259023f08fd08d2292c47989b91cb634347368e501ca231ac8ba8c4a18b638e04c6872a09ee1c84385863c0ea447d48cc0b231f4a3e287ff1018215047047c70e961d1633946290e47⟩,
⟨4631,0x3757b2307c839416e0a804981a807e029,37,0xa092352482c8d28cc1241048285e6849a17da29c42a8039b0948315833e10f1220643949180e47149e485c56b0c4c18b61d4871c0e8b19ca31487c50f860e542c8c8e091b6⟩,
⟨4656,0x37afb24ce803a816e0a8050824c07e037,15,0x28248d4920b234a3304904120a1d160e6c2a8049a09481d486728c52⟩,
⟨4657,0x1bd7d9203fc1f00e505b82a012607303500fc06e029,59,0x2f781638bcd027e2e008728005244a434c74a005a189c270c1a49228035023a42de852024121b3836905c618ae085451491a5139846a44788a09140c313052e8b8615ac38e039507210e161b5031e0e8b232c466080c109b0d1e183434a0550093412903a90ce518a448c05918f8a⟩,
⟨4657,0x6eaf6460ff07282dc15009303500fc06e029,20,0xb4227f04b2123118c42634390863c0ea43a2c6728c521f4a3e2880c109b238246e08db1217⟩,
⟨4658,0x1bd70db02dc12607903400fc06c029,20,0xa5a14383690559144419dc33e0c4c18b638e039507210da818f03a90e8b19ca314880c109b⟩,
⟨4659,0xdebe6883300b8050024c0f206703080fc052026,18,0x1fd83c10d902c8829681f10a1c06cc39086d40c781d487458ce518a4406084d85bc⟩,
⟨4659,0x6f5f34419805c0280126079033818407e029,14,0x1e08c4e07f623a446b055524661c843a90e8b19ca314884d85bc⟩,
⟨4625,0x37af9d0133028412603f,9,0x49a1a464844745919812943dcc6728c52⟩,
⟨4659,0x37af9a205b828012607903380fc06c029,11,0x440c8699232246616f071c0e8b12941a286728c52⟩,
⟨4657,0x6eaf6460ff07282dc15009303c81a807e029,36,0x243248906270e6d078247bc1fd88dc11d21b3850391d012c848cc71c098d1f0c1ca839086d40ea446607d28f8a213625287480f731d16339462912110d1448c48e08b23⟩,
⟨2599,0x1b2307c03a80f006a,3,0x27305138a29⟩,
⟨4631,0x1babd91839416e0a804981a807e029,28,0x141246a44b211a5246605049088f731294126834504ab0d24293c9188a27242e1d487458ce518a426348cc0b231f4a47047c511b6⟩,
⟨4657,0xdebe9b43300ea07082e014009904981e4060029,10,0xdb85b403e21f2c4748b22189a31388d50c61⟩,
⟨4660,0x3757b2307f039416e0a804981e407e029,39,0x31ac7c78e6d24080fec1e0923121a648549088f731294126834504ab0d36293c6250c5b1c703e284c68f860e541c8436a063c0ea43a2c6728c5223ea466059190af238227484ef9217⟩,
⟨4661,0x6eaf64626607282dc15009303c80fc052019,32,0x242a31ac24d0f8f1cda488490201c507f6312862d8e381f1426347c3072a0e421b503a90e8b23ea46605918ff12382274810712171294339462906b9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨4658,0xdd5ec8c4cc0e507082dc1500a004981e407e029,46,0x76b07cb240216e82da09b91b1848c833b916c243c440c86b10d324620f0491a86b91294313062d8e381f0c46a86308f8a0e541c84385863c0ea4466059191c1134428044e90c62234a277c90b8e9024683a2c6728c52⟩,
⟨206,0x6eaf6460e507082dc1500a004981e407e029,31,0xc09d80ce038a0f0491890d521ce48602a8068a24640ca45c30e381f1413dc36a063c0ea43a2c6728c5223302c8c7f89018238208384ef9217⟩,
⟨4657,0x37560fc04001e40d6041,3,0x28643b40a4b⟩,
⟨206,0x3757b23133039416e0a804981e407e029,7,0x3389088f7319ca314859191c1⟩,
⟨206,0x1babd91839416e0a804981e407e029,40,0x78248ac9148932243048c0394039e0d1403388a190d721d231bc7c78e6d246228b46250c5b1c703e2827b87210da81d487458ce518a447d48cc0b231fe2426c8e091b6235246944ef9217⟩,
⟨4658,0x8003fc1f20f407302f81780b70540290140093,14,0x6c60d3c18ac489c888110418d8312862d8e381d1633946290e47⟩,
⟨3659,0x6eaf6499d007c839416e0a804981ac07e037,37,0xe4b07ec4860499047f08d2241c5258d0d1cda48c8723849a149e48c026204a40d243e287c3072a09ee1c8438586d40c781d487458ce518a447d48cc11c1235246944ef8f8e⟩,
⟨4660,0x6eaf3440c105e82000d6061,6,0x23f8469120e292c6868e6d⟩,
⟨206,0xdd5ec8c1ca0b7054024c07e029,38,0x6c60d3c0cee4878888110418d631b091a0e8e24223dcc4a5068a1c963e384fe00ce13a4485c8db11b81894313062d8c621c703e1839507210ea43a2c6728c5223ea466059191c1⟩,
⟨3659,0x2000ff07c83941780b7054028012603f,5,0x12321f1c3e1839511f5⟩,
⟨4631,0xdebea6b3a010007303841780b7054028012606701f80d8052024,17,0x7cd189a16c8912122224320f049070e381d163394629072a2330406010a91a5⟩,
⟨4661,0x1a9ace804a02000e607082f016e0a8050026412607901f80d8052024,11,0x1f3462685b42448488890c8e381d163394629072a⟩,
⟨321,0x1bab13303941780b7054024c07e029,43,0x48840e283fb078248d44fe09cb132c485c72585201d20171852784a1094e12ac24d014124221ae47b9894a18c431983a90e8b19ca31487c50f8623302c8c7f89018238248804ef8215234a46a463180ce⟩,
⟨321,0xdd583941780b7054024c07e029,55,0x2de466c8bde1ee22f3424b90e5245c489486a10d3164407c40d303c118ae14802fb91e50934293c8f712300aa01290349068a02822e186260c5b1c703e2839504f70e421b5031e07521d1633946291198164640608e08f90140248806310215234a46a463180ce⟩,
⟨225,0x1babd91674017a0b704980fc06e029,49,0x2c717bc04fc5b60003239e03840f8892b034c0f0462b86090a40479424d06ec23dc154030684a40d1e0ca46260a5d170c2b5839504f70e421b5031e1196233040608e08215234a46a46318d0d1cb61e003bb077a1d161d486728c52⟩,
⟨4654,0x1a9a08003fc1f80e807302f81740b705802bc14009904980d8052009,33,0xb4214ec256478a8e771b1e47cc33b9124199e461c8bd911b220643583e691cf164407180f88ad618be313062d8e381d1608548d2894a1ee61a286728c52⟩,
⟨4654,0xd4d04a02000ff07e03941740b7058028013209303900fc06c029,43,0x16d03e689fc189a313c86b89cb220e265833b85530ab206a091709b92444313062d8c6218cc38e07c50f860e541b5031e09df0c121bb029005c60942129c24d0c571ee61a288d28e8b16461d486728c52⟩,
⟨206,0x6eac1ca0b7054024c07e029,43,0xcc80c70356038a0f049170a4f0956126862b847f1ee6252834500e108d2292c3bd07760f00396c6868e6d028208548d291a92440318c06710181ffc3fc48e084f70e161b503a90e8b19ca31488cc0b23⟩,
⟨321,0x94024c0ce03f01680a403200a,11,0x154c0d711e50da818f03a90e8b19ca314829001c5⟩,
⟨4622,0x6ea41f809303380fc05a02900f807403200a,23,0x6381990fef1ff24058809814108fe29281ab120e038a13dc38586d41d16252834504a40ea433946290520⟩,
⟨4654,0x1ba912504a417a03f016807c03a014,26,0x3740a3a1210108012c8332044813dc390870b0956129c84e10121ff2428c809847f149440607368e8b12941a282520752⟩,
⟨4654,0xdd489282520bd01f80b403e01d,28,0x86c08a0374025914741c1c3840364245c11fc8518ff9213829288099012203013dc390870b1cda3a2c25584a712941a282520752⟩,
⟨4662,0x94019c08203801800a4048008,3,0x154c0d401ae⟩,
⟨4622,0xdd503941c20bd05b824c07e029,53,0x117923f0435c51307cd164416f00e301f1244448d891703c1241c14802e304a1094e129024d0c571c701b5031e0c67042a46948d48c6412e8272c5000c6213a248807d20f8a15ac4658633098d1ce039b43c007760ea411a46868e8b19ca31488cc0b23⟩,
⟨4581,0x1baacd104a02000f405c028012606701f80b4052026,27,0x45e47268cd021ae28983e68b220b7826e40e301f1078214380d411e518cc1b5031e07521d1633946290215234a46a46320520⟩,
⟨4571,0xd6367f334421d08803a817a0af04f824c0c203f,16,0x10fc476c5f50bde16d82e18626072a09ee343472d87760ea43a2c6728c52⟩,
⟨4642,0xdd507e03b01980b004001fe0f4072838016e0a004c824c0b803f,29,0x9ee1f101f5872884e20f9a391c4748b5b245231385910c661c7013dc39087521d16339462911a918c828009100c6212562b587d20f8a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨4571,0x6ea81ca0bd05b824c07e029,66,0xc58356038a0f049111175227e434c8ed847f1fc43fbc8398a4a149c405880c11e50c12468024d06ec23dc154030684a40d1e1a481cf068a12563dcc90704690eec1e0072d8d0d1cda39c071c04f70da81d487458ce518a4319c10a91a5235231904ba09cb140031884e892201f483e2856b119623302c8c633098d⟩,
⟨4581,0x2000e507002dc1500a004c024c07e029,27,0x48a07258520244c47b82a8060d0d1e1a48345092b1ee62b583a90ce518a43e907c50215234a46a463211db019c0f048cc0b23⟩,
⟨4581,0x10007282dc1500a004c024c07e029,48,0x7f628989108e4b1fde293880b1217028214804a505c60d14128425384ab0948126862b91e50ea43a2c6728c521f0c319c4ba09cb140031884e892201f483e2856b119618cc26348ed81c5078246605918215234a46a463200ce⟩,
⟨4622,0x37559d0080838416e0a0049819c07e029,19,0x293891984ab0948289824d0e8e1d20315c63307521d163394629119818ce46948d48c64⟩,
⟨4581,0x7282dc1500a004c024c07e029,38,0x9140e960a4048988f705500c1a1a3c349068a12563dcc90711e50ea43a2c6728c52042a46948d48c6412e8272c5000c6213a248807d20f8a15ac03388cb0c66131a0f048cc0b23⟩,
⟨4631,0x69b016e0a8050824c07e037,2,0x9040550⟩,
⟨4581,0x39416e0a804c024c07e029,46,0x9090245000a171890a04a1094e11a4164049a1a14307862b8f730d14485c90511e5038a0f0427b86d40c781d487458ce518a408548d291a918c825d04e58a0018c427449100fa41f142b58067119623302c8c633098d⟩,
⟨4618,0xd36674016e0a8050826412603f,6,0x3450f73242e33206728c52⟩,
⟨4622,0x39416e0a804980fc06c029,62,0x33e1104144447ec3f491c9213040542de1235246614803e68a2612b623a42e30c4d189e313825084a72448126890c920e18ae3dcc4a5068a1898316c71c0f860e541c8436a07521d16339462909741396280063109d124403e907c50ad6232c4660633098d23b648288f291a5235231900670b23⟩,
⟨4571,0x4001ca0b7054024c07e029,56,0x144c1fa47259098149c40543e681a603502d6c0f88c4e1644489471c072a09ee1c8436a063c18ce25d04e58a0018c427449101196233031984c691db2414479434906940aa014808f7092b18ae1268252120e0ea42c8c8d291a918c83a2c6728c5215ac3e900670f8a⟩,
⟨4581,0x6eab6f610107c024c0ec06701f80dc052016,28,0x143829283690e972130293880a83790a1e16f05130c6218cc1c8436a063c1d16319c349060d0a4047b88d291a918c81d486728c52⟩,
⟨206,0x1ca0b7054024c07e029,38,0x2dd8379138229387490e9623ca476c34a039b0c1a1a4890709741396273850009d1234a48808d48fa418ce3190067119623302c8c56b0c62236a31983a90e8b19ca31487c5098d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<73 then (if page<36 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x7c00f401e003b007400e401c0037238800d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008c0114022004300840104020003f) else (if page<3 then 0x17c02f405e00bb017402e405c00b7016c02d405a00b3016402c405800af015c02b405600ab015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c00970fd6025804a8094012602480488090011e0238046808c011602280448088010e02180428084010602080408080 else 0x1fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038006f80de01ba037006d80da01b2036006b80d601aa471c06a00d301a4034406800cf019a033006580ca0192032030f80c7018c031406200c30184030406000bf)) else (if page<6 then (if page<5 then 0x27c04f409e013b027404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0434086010b021404240840107020c041408201030204040408000ff else 0x2f405e40bc017702ec05d40ba017302e448840b8817002de05b80b6816c02d605a80b4816802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a6054890b121402a248400a8014f029c05340a6014b029405249098148028e05180a28144028605080a0013f) else (if page<7 then 0x37006dc0db01b5036806cc8e101b2036206c00d781ae035a06b00d59236035406a40d401a7034c06940d081a0033e06780ce819c03361a080cd121a0b0e06640cc0197032c06540ca0193032406440c8018f031c06340c6018b05e006280c48188030c06140c20183030406040c0017f02fc05f40be017b else (if page<8 then 0x3ec07d40fa014103e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f091e903c0077c0ef01dd03b8076c0ed01d903ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e488c0e3120c038a07100e181c2038207000df81be037a06f00dd01b9 else 0x46c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c089011182220442088010f821e043a089410e021b0434086410c0217042c487410a8214042608481088210041e0838106820c041608281048208040e081810282040404080410001ff03fc07f40fe01fb03f407e40fc01f7)))) else (if page<13 then (if page<11 then (if page<10 then 0x4ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237 else 0x56c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c0277) else (if page<12 then 0x5f20be017b82f605ea0bd017982f205e20bbc17682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7 else 0x6740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c445480310061e0c38186830c06160c281848308060e0c18182830406040c0017f82fe05fa0bf017d82fa)) else (if page<15 then (if page<14 then 0x6ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836705dc48ac1b311df06ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d208fb8347068c0d141a2034306840d041a0033f067c0cf419e033b else 0x76a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839207220e401c78739071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f24160df81be837c06f60de81bc8378) else (if page<16 then 0x7e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f581ea83d407a60f481e883d0079e011c8f303cd07980f2c1e503c907900f1c1e303c5078847881e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6 else (if page<17 then 0x86410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041f083c107420e041b0834106420c0417082c105420a041308241044208040f081c1034206040b081410242040407080c101420204030804100490f840007fe0ff81fe8a870f8e0ff01fd83fa07f20fe01fb83f5 else 0x23e811b88f891f008da11b0917046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a0433))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then 0x95812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930330c24b9225092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f else 0x9d213a027384e609ca138c27104e109c0137c26f04dd09b8136c8eb04da09b213608fe84d709ac135426a04d309a419d436104d109a0133c26704cd0998132c26501a30992132026384c6098a131026184c20982130025f84be097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad) else (if page<21 then 0xa50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac8ed04ea else 0xace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a66482029905310a6014bc297052d0a5814ac2950529)) else (if page<24 then (if page<23 then 0xb4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16388ea058d0b18162c2c505890b1016182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b48568 else 0xbc0177c2ef05dd23c047902ee05db0bb417642ec05d70bac17542ea05d30ba417448f7122a0ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b1019c16c02d780e10b5c16b42d605ab0b5447302d485a8) else (if page<25 then 0xc3a187030d861a0c32186030b86160c2a185030986120c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff12020bfa17f02fd85fa0bf217e02fb85f60bea47b02fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc47f88fe05e50bc8178c2f105e1 else (if page<26 then 0xcb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc8e991e70c5c18b4316062b0c5418a431406270c4c189431206230c441884310061e else 0x2430486c34a06930d241a44348068f0d1c1a34346068b0d14184434486880d0e1a1834206830d021a0033f867e0cfa19f033d06790cf019dc33b067b23da48bc8fc921e23ec48548ee92240ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d)))) else (if page<31 then (if page<29 then (if page<28 then 0xda01b3c36706cd0d981b2c36506c90d901b1c36306c523d01b1036186c10d801afc35f11c90d7a481035e06bb0d7447fc35c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a9230 else 0xe181c2c385070924021c20383870623a4476038291fa0e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d1) else (if page<30 then 0xe8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a241a47d49088e4b18ae0fd81eb87290e501c9c393072524121c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870d else 0xf0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee41dc43b8076f0edc1db43b6076b0ed41da491887680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a40747)) else (if page<33 then (if page<32 then 0xf901f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c48788 else 0x1010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f9606883e507c9) else (if page<34 then 0x108c21147e30844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c105620a841491d51050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c4050809 else (if page<35 then 0x110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847 else 0x118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887)))))) else (if page<54 then (if page<45 then (if page<40 then (if page<38 then (if page<37 then 0x120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f3239a23c847808ef11dc23b447608eb11d423a447408e711cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7 else 0x128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a23de24244840907) else (if page<39 then 0x130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9920023b247844a9095112a0253c4a7094d129848d04a5894a129225204a38946 else 0x137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c8899023a0263c4c7098d131847144c5898a131226204c38986130a26104c18982)) else (if page<42 then (if page<41 then 0x13fa07604fe09fb13f427e44fc09f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a090189e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb1394272451389c8138e27184e289c4138627084e089c0 else 0x147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a29145028985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628284789220141228205038a06140a28105018a02140228004ff89fe) else (if page<43 then 0x14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d else (if page<44 then 0x157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a8f151c2a345460a8b15142a245440a8515082a0c5410a81150029fc53f0a7d else 0x15f42be457c0af715ec2bd41b40af415e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b680dd8ad915b02b5c56b0ad515a82b4c8e303ce15a42b445680acf159c2b345660acb15942b245640ac7158c47385628ac415862b085608ac0)))) else (if page<49 then (if page<47 then (if page<46 then 0x16702cdc59b0b3516682ccc59904bd16622cc05978b2e165a2cb05958b2a1652473c5940685164e2c985928b2416442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb else 0x6062dd08f50b7316e42dc45b80b6f16dc2db41668b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16761dcc59d0b39) else (if page<48 then 0x17642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba306022e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca91eb17282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b75 else 0x17e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb3)) else (if page<51 then (if page<50 then 0x186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838487060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb922d17ec2fd45fa0bf3 else 0x18c8318c8ef0c6218c2318062f8c5e18ba48148f99207240c31708fd8c5b18b4316462c122718ac315462a0c53246447c88ee122c18a431446280c4f245231386268c4c189631286248c48188e31186228c4418861c386210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31) else (if page<52 then 0x194632886508ca0193e327864e8c9c1936326864c8c98192e325864a91e31928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c65 else (if page<53 then 0x19c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a227dc6680ccf199c33345430ccc199633286648cc8198e33186628cc4198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c080c6568cac195632a86548ca8194e32986528ca4 else 0x1a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e013906778cee19da33b06758cea19d233a06738ce619ca33906718ce2))))) else (if page<63 then (if page<58 then (if page<56 then (if page<55 then 0x1abe35786ae8d5c1ab635686ac8d581aae35586aa81871aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d21 else 0x1b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d60) else (if page<57 then 0x1bba37706ed8dda1bb237606eb8dd61baa37506e98dd2034837446e80dcf1b9c37346e60dcb1b9437246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da11c31b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da0 else 0x1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e89078df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c8eb8dde)) else (if page<60 then (if page<59 then 0x1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9439248fc0e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c else 0x1d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d1847447458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc247287300e5f2390397872e8e5c) else (if page<61 then 0x1dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c91cb else (if page<62 then 0x1e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed8 else 0x1eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f18)))) else (if page<68 then (if page<65 then (if page<64 then 0x1f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f58 else 0x1fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e1d547e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f98) else (if page<66 then 0x202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd8 else (if page<67 then 0x20ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018 else 0x212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c9058))) else (if page<70 then (if page<69 then 0x21ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098 else 0x222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d8) else (if page<71 then 0x22ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118 else (if page<72 then 0x232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac9158 else 0x8e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 42, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4650) : wantedMask i=outRhs i := by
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
      · by_cases hh68 : i<4352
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
            · by_cases hh67 : i<4288
              · have h := outPg4224 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := outPg4288 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
        · by_cases hh70 : i<4480
          · by_cases hh69 : i<4416
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · have h := outPg4416 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
          · by_cases hh71 : i<4544
            · have h := outPg4480 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases hh72 : i<4608
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := outPg4608 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4546, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank8544) j)) : ∀ i<4650, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
