import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<80 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x19d0c340c030d03090c090201a708020e020807370a090230e001fc4f20510f0729080332dc01c0160a10010e07030f1c0d040615060401af220705020a020110090403c520070c04031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c3508043782082910040418031d07090309070203cd08180808080408080236ef01093801a8100807290f07045b33a10401a404070425040c030306070236ee043503091806032f8d02b449082f29081014090303bc08111404070d070301af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c0201008040332dc507f070a10010608090401c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080103c5010503b038040311050101952b3906180d060101c020100f040201c0201c0309050136b84402210705011001d70a0e10080706080101c020100807050231e847300f01050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050233dc0201800a040232ec010334c45a2656040378010408010331e801800604040201c02018070302040700,513) else (0x33e5040801c8040238010220010333b1040c04080601290f0a3f1b200d021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f0703260a0905031506040c0807031203050708010601012f853f02fc260918191016050a01061ad20202061ad102023c01022ed903b3086704032f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c0548070201882d31c201bd5e71070812090501cf140d0804042d33d901e003071b028301ce12100107074109023192740c2f1819280702018632fe67100937392f08032d5b2d32d357200937390f0a0401e30d08072021060201af143c031e050232860408340417210703318a018040200404318a0180411f18050302fe31c8043e2e060a19110709180c0230dd59304f050408030d02160b02713402082603070208070c0b03070802022a04060903090a032eab028b30027e4f090810090414090818040315070204872f8503d61d033c06032d33fb01b7301805042d33fb01b33d080710070304a80f07090705032d34887136082e020208070c04110d0235db7c032404281907032f339177330214300f0a1f1f11010e150f03077501e01c0309201c031120100c03050f00,551)) else (if page<3 then (0x33845020470917091f080332f004af0807090705070230b50395330203040120030902328a5a03030117010207090301db100e01020304020f09010e0101018934a1170a1f0a0f2f21171009160d0233ac095d190302020a0710070b0204019722260e0c063660010303070b06091a020103010e090806190232c33702b0020c0107092005020d340708121703030406080a0b020d1a012f30871b028301804e121001460a0201e001100a040401e01008030438060233d43003040c1406032d01f92fd601b0301c0606780b300b022f8502b30180402005030199070f09090f080927090231b837202069012607025b2d2c5b01f72f8502ca40191037092007200f0201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050236e605300f091306025b02ff31b80a481801061803061a0d110e0301c3041910040360019007080c0431010f0f0a02318a7b085d01180603318a01806003065d2c018730b43702b0020d070925020a03101d4202010301171604349e085c1804020420080532dc01af180f0a10010e080232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070301e11b020532d001db100306338c601f030617030d1101020c0c0204b52ebc1c03a90188050335aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070301b55b01f72f8502eb60032527180a0302eb308503bf672107060302d12f8502b31a04020602700e1a1a0d120e04318a01e1170106050301e535b1020533b10280240304338d03d8310703190104080301b55b33e760260227120402080b02710180070712060602378a04251003050201a708020707020f37010c0a01029001f62f8501bb018f10111f1110190f0818200f1009120201a910706001020d0f0903350c040b0e0101c020100304019f2127090f0309050800,735) else (if page<4 then (0x1e0130c032d0502160a08781f28060232d45806620f0f2107022f8502b301b709200f060302eb33ab0a43330a0509080301c137020407091711040433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e03231601041008025729040f05030d070230e7018d5001802807150c20140b0b0202d001072d02a5318a01cf0821060332d520304f1f01210704019f30111804035a01f92f8503ea0921060401e302a42f8502d801922009070501c13707140d1c06065b33c61007290a3e18091703020401170f0336de2419040612060333ac303817070d0d070302ff30f9310197380906030a430a290a0702050306070b0201c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c1424040302d2318a2501aa0821060401e535910917040720401f07020b0c0901170304140d012f9002f8041f14240f1a130901318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0236e31309030839060201852f34bd026401020c3302010301230e0236da0107038c180206039b1429030530da0f02dd280705100c1c04061e0c0201b35d33d5020a0204260c022c01021d1f03020401061d1502019c0b08042a05075b33ae1b027c0e0110230204010902180f022d01f931862b210f050507030d07080a26251c11036e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f01f0019b152b02030513040c0d0236da21040335050401bb14111c040432a55940241b05041803090302d02fe6743b3110184d1b0102090f050e00,651) else (0x1b502d22f8502eb290f104021090201895b33c60512290a3e090f0917050d0401892c5b33c90245060b2d01885b33c902123337071809170302040132110136da0c090324090603038c0903090329060410038c0913090319070401b55b34c7031404040b150504060c0201b55b30fd02c9030509066d0d0604052302010301052d1401038031a11709201910400805038031a1170a1f0a0f101f210a0531a110111f0a0f10202017060a0c0201b45b01f72f8502ca211f19102020210c0302d230c0018f170a1f0a0f0808112f1809060f0203802ebb02e61106290a0f10200818170609012c110101f730cf01801031372b07015b33c605120a1f0a3e0918170302040a0227110132f003a641071424060301b7091f030414040b0d0818060232f003e7071818110f070201892d31ba03a6410721170a090301c11e11010e050201b55b33c9060e333703050e0920030201030105091302338d03ca0f09010e29072409012d33f901df11010e060301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022001020801020420020136da1104031829060233e5040874182506020c03840802050602151e130a0236da28020636f210020636fa081904060e1f07013191792618110504318a0180400f082106022d01f931866f1c042c251c090201ca2ed802c94019101f0f1220180b025b02a531a110111f0a1f20200a0631850185241802021c0401170a0203802ed802cc0204080609391018080e12170302041204048931a402641807180917050103070d035b33e7382801020c0c0d1703020401060f0301b55b33e760010b030c08085b31be01a9018060010605030702030d1c0e0601b55b33e760010e0c0d0319040b0504892ebb02e902451f1810181703020103060111110230a102bb01802f1819100702318a018040200f091b0701318a0180410e08220602318a0180370a1f18011a080133d16116380402318a0180410e08240602012e2d2d31ba3702b0020c013005023a07071a1705040105090c18190102e81f0243061203031509013001cf12120c3014050800,791)))) else (if page<7 then (if page<6 then (0x38b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f11150901691809016008019601061b20030503130107120e0132ac2a56402a15090810090a0201bb25020401c0201807040201c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c0201008070306013796020f070504050205090301b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c184805012d2d2e2d3284141101f8070304081217096f100236da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080132a420018040010f0f050c090231ef40412504035b33c610070a1f0a3e21170302010333051000,547) else (0x1c0201f030401c030020501e0100f0302040601318a0180053b20011716080201952b013707100f07020a764019120f050a050202080c0010100202180802021e01030e0103060240030136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e01030e0103060220030101c038060105090a18080102b201c0030c111f060201807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c0101082f01802908100106080331e6094e3222220408080201e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e010238010318010308080202060202012f33fb42027c3008072109021001e0010707090711080236d101070393402010080601070800,391)) else (if page<8 then (0x1c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b12020103010e0f04192603020408060502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339170601328a183f030707110703318a018060011701021508015001a807120f0f110f10090232f004aa0508070907070232d401853b38040402b301c02018010611070101c0201807030e060101c11e1907140d060131b80180370c1d240602318a01804020180c06022ed802b201803828190603318a0180570901180b07022f33a5353248050331b841401046050401b718082804031e625f1906010519080302c3010b10570a0f40270a0e080536960a0f2f0f11181008050b0b0334a9780a021c172107042d33af01bb25040501c02018030436d60841080705060543380401100306052f12063803020407080331d702d9020601093739060a08390c0401b70a3803044601ed01a61129050502b301c0201906050301d90719040205060201c0201f030401c038020501e01807030401d7091b0403020c0701018a45181e04011307060945181903020401070c0a060b02d2433802021103040705020a0d0101e0011806053306022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090202d030e61f1010416010030c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670804019f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e0504080800,627) else (if page<9 then (0x4a2010320100202380103180810030140010308020e03014004020202020c0301420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e02060501400103200402020202040301308a01e0180d6a05034a201f03022e30ce019005035116031c09026a100f03024a3802037a010401853b3f08070109070061480c0305071d1807420f0b032d32d357101069030d0f410a0101e0100807033e060101e01002050180610f0807050301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f7828060101e502a4308601a0401c0d131b0425040105090f023d582b38040301af1435030335ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e0601329702a80402019720060201b1102f03042f050309101709070435ad7e12070920060f080301af122f010e05030e724f2906010509080301c02711030401c001060f03020430050534a83501aa11040501c126020601a708062309080705080201c0300f03021c080700,434) else (0x38b018702010180010160010140010130010124010122010133c601801d030110010101fc030909040108010101c020100f060501040101020b020001f00e0141040103211904030c24070103af010503aa010503a7010503a20105039f0105039b0105300c022220300c0222090136a0241a142e05043e5722091f1206040e2807050c2c04252b01290707070e025b34b76a070f121707030902031f0d0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952c28120410060232f003d463030536c42b380709070602029034b4322302010306090903040f0d01318a0180053b0f11180c0a090135af722909170918030407080b0160010e1003061a0409110f0b02318a0180053b380c03070201b45b01c92ff90189047740194707021e0207081701071301318a770e5c0e0a0f060a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c030110300202202010090400,468))))) else (if page<15 then (if page<12 then (if page<11 then (0x40010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060b01020907022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0601048931e1045c410c06025b651b101405032d358d5b045c0505019f1c41030401c11a21030401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b701870b0400,444) else (0x4001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e02021010020230010310010302010332ac01c03f0a0710010e020f0a00018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060160673701111020070560673701111f060601c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c060230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803014001021001020420020102a432a302020818020110300202201010030132880a02065d0c060e0d0900,376)) else (if page<13 then (0xe52051b172a170304080a0130a1426101e709311e041c35030b017032d63737091f06027032d6181f3709091601110a0031e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d012eea1b01bb0196193128070338019711071805073801a807090f19100f0901770b0101a001901f090f19100f08045001901f090f1913020a0a27500c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060102d431b870070e332f21080131907f20211f20090107200a01318a1c03110c03090416025c0b0201c0300f03021c060130e901d501882f0709290609090301885b31c2018d482f050b30194e02180602070819120133811076130402019e2f85038a107712060201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea40090180050232810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040231802017097106021008000180010160200202700103101002027e01031e01030e024003010180010320010310043c030101800103200103100103020802020404380f0400,547) else (if page<14 then (0x32c51b02ce7c1020050b3009012e338006127705023392023b400402202002023392026b0303339867020333b54a0203301002026551020332914f37030334ab0104019d3390070920050101ff060a201105024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d01033392027b0303400103100103019d339709080402020602020404020233f801ee020107040318080136f018110e010915070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a070106090f0a0132dc7d32180f0a06030180403f0a071106020180403f030f100602400103200202025b33c9140a60010618090f08030201030117110335ad1e29371f091a03040611010e0d0103db2f8502af5b045c44070201c00f300302041b07020180403f090b1006024001032004020232ce020189371e07061101020c0b0130b6027c043e021d031805144f0117060910012f8602ac7d043c1236070201e007090f032d06022f8504aa02034001032008020232ac0180403f05021a0703018d33170a1707060202010332d401853b3801060602040408110400,482) else (0x1c0201c030432e14e01fc020a387e020109120303060e012d31c2018d6001980707010712380b03019f221f0117050301895b33cb1c600f191a020103010611070f0202b2381f692712060301c021020535ab473707071a1a060806402817050401170106050a01318a0180370a1f180a070201be1d021c010207070202d22f8502b3383850201f080301c0201803040707080210170a17070302140c00368f010135e1010132e3010101800101600101480101440101420101200101080101040101021302000391010603860d11020b050203a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010308040c04113307012f2d01b22f31a501d60110481207010204071103061703020103261801067e7a010611070304011b04030d02039803041f0406039807051a02041c0125090103da040321040132d618061940021d070132d4516e0304038c071801400502039318011030050233ae21060c0264180e231e07120c0034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d129030320010310010331e601e01f033e033d0f08090202060202040438030132f91b3708213037110800,487)))) else (if page<17 then (if page<16 then (0x1be0108241d020109120109080101c0201e010504060132d42501b221040360019807120f201807080201c020180304031607000180010131b81a1603071007080a720a01600101080102044002012801012401011e010110010103e01637090401380802014001030402060301308601e01c157205023c0102380802020404020140020203014201b607122906012101150a0001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d0701018830b0018037090f080924090136e437020432fc7d03340414060202d73e3802020212070201872d34e248030203300f090336e3010603a5010603a00106039c0106039901060395010603903802050703021c040607061b03060705020107121c04060e0a0236960a3e050c270a0e0803070801101d040609080302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d0201091203070232e14e01fc020a14247e02011b0102090e0136e33903140907060101c01b21030306140700,476) else (0x1c0201f030204060131d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb0180601f0908032d090a01200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350405012108014001883601051c1e060418600b0501804038030535901b7e070708120706019907120f1a0601051c090101804038030501a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070104b23287431d020a04020c0a0a0101a320020501c1021d030432e102c901881e1a031e070361241d02011b060336fc1d020109120109160900,419)) else (if page<18 then (0x400102082002012d32cf01f80711012f070201f80304110729060234b17a027c0711010609201f0b012d01b733c609060c0223410720180302050f02021e020134a21709200180101807013298710b04012057070201c31c20030e17060101872d31bc03a648381807021010020133ac019f02022f8503ea400302083802022f85048a020320200202201808030131b85a020c101533170804318a018d330f080a060301f631b2018d020826230708032c33fd02402006092001170a0202be2e32cb437a160707010180403509010513070232d401851a18380a0602081801c003034001032002020232d4254a680a050460019807031529011701060a010a08781f23050201b334c41f201b261f071c09022eef03bb4f2003050601400103200402022f34af05320520041803090202010301c020011701020419080030a201a21001c0012e01910701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b0133942807030718472808012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b4790604013288010431db047c04180500,560) else (if page<19 then (0x18060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a061a0500018001012e2d33e701870402028e2f32f5306f050230f501ff0303090a37232d090234f901032d34ce020334817a2003022d34e6020334810192020334997a02032f34b43203031808020235b20509100180050334c6126e0303358f3207030334b11337034605045d33e7671906014007012f2f2d33e10264070807123f0b0120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c206018001100502020e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524120190500,408) else (0x394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d2021c220205170d75090231d9401003033299080873040231d03f050507100a060a680a022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc0309182105024001032f8602f21a1e0703050a2c200a0204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c02011b0600,389)))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then (0x1c03e01050418060101c03e01050c050201c03f020501fe010504081006012eef03b3372020031e07000180010133af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e03015b34e6040739050134af01ff12160402200103040838030120010304100202020e020208083003014001020420020102010236d70321011d02011e080135bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a0713080110100201202004030133b301f807030e0829371f033e0b022f02a5328a05161c250418090201b501b633d4053209200117030a0104ac010201c03f14680402038d023f020104180702338d03ca251d0e050301c03f030608110602400103200202026003031903061a02011b01021d0d003286010231dd01022d31db0180030131a218270306080703060105040203750f0130861001a12f1c060604740901308601e01c06010d0602308601e01c030531a24206081006060870090131b110250c100708066f090131a23f0306081001050402040a6a0d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d010603983c03030e101c0700,521) else (0x328108087204011e01032c012c30eb02b2085d030f0f06080902400f0120010302043c030101f8318a5030053b390701200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030534ad018001850e0a23060201fe0102071b1d060232e102cc01850e2a031f07010204020235b2024037031c23070335f7661f1a03031c07014001030208020234e8437e0f040635ab027c040b0a0623080301fe010608221107070201fe0102160623030408025d2d31f102b00e08040534101d01410d0636d70102162902010301180a0101091b1d020109130801018934a4021c4d2e2a0a12090140010302100202080810030103802ef202b00a050709200203050f08070719211710130333d601f801060708060a0204130306010501080a120120200202021e02030101895b33c97e07211a07075b32cf7a060e6a071f020f080302010301171102019d31910180403f0908070301c31c200a0710060235ab601e22072006020f011f0b0032b201023287010217328501800301338201bd062417037f070130b201c01d0a1706047808012fb3029f1e2207170d75080130b201bd062421087007010283111e0f010905096a090130b201bd0624170613070230b201c3242604032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322307191e0b00,603)) else (if page<23 then (0x3db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0903050710020180601f0307080607020180601f0c080429070135901d019b030204080f21090133e701f00f0908303001091503061a1e0e012d01f92efe6e2674260c1a12060107100f09012625130231aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d03080201b55b33e760031c08100b02011b0c0132ac018047083505032f02a532860405161c2508030180403f030204060232ac01c7083003020202180901018040013e04040180411e20050506025801f82f850285720e0a06012f17090c0302bf338b21101109050917350401170d0135f760031c060b12020109120b011c0180600309031005041c0a031c018060030c100903190b0a0201b55b33e760030c19021802010a0c02019d2f3286040503173b0709035b32c91e018060010e19041603040c0301892c018701f931ac0511220204010f080a0f070102170e1703020401061a0235f760030c10061d02010901110c0130e701a52024291320401f09080f110d020180403f030e050235aa01082d34e93f0818217f070430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030501c7041c18030606030180403f05040401807f020601c03f0302040503028a6060450308060210043d15130e340205090332ac0180403f09050432e15201ff050c313942080535aa08380180040633b301ff2120013610070701c10e30050401071008010180403f0504090f0701019d31910180403f05040c0c090130851c02d85b5718060201c10e300504010e070235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a0620030608070306200c002ed70390019c030101801f0200,726) else (if page<24 then (0x394090c03180425070134e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d70309080403101918090136fe041904060e0601028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c030080703022407000180010131e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132860104329c020457040231f81c010307111009460902404002022f8503ea020332880c2f0303328018081708090126080320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709180f0a262009080f210e001b01eb0180600f10063b080101b5328d01800f401107203909012d31ab0190600f0306083030031c090d0232aa3c0180240f0d030914090532e8750b3010030c0a080632e8760a26020802050306030c0703071f030612025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c30200800,462) else (0x33c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07180425240700,332)))) else (if page<27 then (if page<26 then (0x10040429040033c4010232d40102019d01032d32a9020232930102338343020201b430a302f5022c05027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f69080133c61d630301018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c4210717050433942001070c04071108033288380401050203190c015f0b0133c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f4c130e0133ab070977040231e6436e030233c6160c4c040233c63d31030234c43822262612060102d22fa002b00a0507092005051707073a1710100231d802cc02040806093928083703020b090f0132cf30100183040230a102e307182d0b03600802339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f04023291186814040232ff0105713290020532d13010018304037132a97a03033381100917630204280800,506) else (0x318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001012f34bd026b10050234dd018202032f34bd02730403080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080134b96a070708040e2f080135e3010310010308200202021e0202041c200301400102081002012d33a901f807051c0604018730fd1a02b0020d10250f2d0205071a17091002018730fd1a01b878020c0135023a01060714061703060f140101f807120f210502018834a5146a07070c2508032d33a901f80721050434b96a07070812170a080202010201b5015a33c61729480906121703020103010e110101803d122907050907015b32b101f015018205030838020233fd010333eb4002033001032ef202b00a04010709200203050f0807071406060829140302d231cf05120a1f05050f0807120e210e04048631cf10070a1f031e07030f0f2017100f0233fb37020334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d5b0230e001ef083018380671130520110e0236d70106038d01065001a807123005035001af1206200a060301852f34bd022d370741080436a03707142d01070708014330e570503807051b1424120b0201af14240a0805024001031002060301400404290400,528)) else (if page<28 then (0x1fe01091820050134ab040f030132be02081c610c0601338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e02010c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002012e33d301840602066a030308082e0f0d010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc0309182005012f33ff1074067201020d0c28010f0d01019d32900401830e050134ab0104019d339002080b050133842b06070705115d0a09013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e0301001830502019d2e2ed803ad700502338f081863022c0600,443) else (if page<29 then (0x1e32d31bb647c1f0938200f110f080e0a0f0135b208061032301e20080233c467020301f831ce184f040333fb0104019d32e0020433c63730070905010180010340080803012d34a0090e0920070c02340608290a0e0202eb019c32af080655070702018834a21709204838090106310b003299170d6304012d2d2e31d902d10e340e28510a0101f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a070806042f33b301866a090501031e090201f00f03021c0502019101020b0109060301f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f2009080230e201a404183f0504018041023c0404048931e1045c20030607020180403f03020408070132e15201ff21200136103a09022d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f0918202e0600,519) else (0x4080201060101404002027801033808020204010201c1370721200104070103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d03040236d703041e0405038c030919040536da1e04030536d822021d0201090701452d99067a0605012e35ab027c040835aa4041071e1d060559015a33c64048090f081b02010405320f00018001012fa002ba3505050e096f080133b51a40030110023e03011004020202023c0301100802020206020204043803015b01b530a402c90318020320070c023320280f012fa002ba0c290302051748270a0110200202021e0202041c0202081820030101b55b30fd02ea60071110080301ea01807f0603081f07012fa002ba0c29030205170e510a0203802fda01c71709200a0f1011460b024040020201b532eb030c080603204906310b023392023b030333983702031030020235aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96a01060305070103280d0b01018001034004020202020c03012f33a7019602640102030902330b0201b532ee020406020606640806310c0331f201d42801020c0c24050b310b00,463))))) else (if page<35 then (if page<32 then (if page<31 then (0x34a21007294116060431f302b0020c0e0a1e020337070f12200e022d33a901f803062f33a90192026407210f11090234a20f0e23410721070401883488184041071110080434a5146a07130e17070334b96a070f120f0809080201805f100c04032d012e595b33c90204067207140409170510045c33c6170a1f4110171b09052d5934d202116b0708161a0a062e01875b33c9027c0712060917030201030137110004b1010133b601023388010232cb01024332c902024332c701800301019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050301c80f2c060107070310600a0131b601c03828015f060131b601cf290625050230cf02b32c030401cf290724040233842b060e0505032a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201a33e01070710060301cb380601170712070201b718290601210f070201c038072808050201c038072e0205022e213e0801b603070215190604020201090107080805090151180171329b4b35040101f806011130050101f8060121040201f807020401fe011110200501010d180613050401070a1004520d02070f0227030204010707220b030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a501024008330300,578) else (0x8010302103003012d01b431f70187086919062a0901018834a20f01304227070235aa202048040335ad027c030433bb01f0020d2120032d07210a022d35a302062f34bd026401060819080234b3066a070f05033484018e0140161a050a12090201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201ff050c070a050201f80711100120060101e2349e36110b1f060132cf770f010729480f12090301ff050d0f0f1206012d33a50601f8010608131d09022d33a901f8030634a21729410711060433d801857a0809050434b96a070f040501990707080210060301885b32cf018078180e0217090234ad01807e1514050335ad01930a0a1605023485018006731e0c14070201ff0809110e080a070103db31d0060c0d410d540802400103083802025b2d31d902c9177404082b09023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080135aa103048040536d70102041e050434a00f010729490611061d02050c0104010201fe01020c0a2903070234b96a01020b0133070435901b027c0e01072c080401b55b34c70102160623080436d701061e0405015a33c6100729490e09061d0201040e0140010208010278060203012d2e2d34a22020410741090235ad027c07113006022d34b96a01060807042e090234a20f0107294128070335aa01072d34b17710304806042d34b17a027c050533af01847802040e303c07090401f8010204212001370800,563)) else (if page<33 then (0x32fe20044d07142d070101b22f31a550018710481207071305290d015b32d101f807050c070722090130d002b1183907410721080201f80703021c050201f807061b040230fd02b11809063141070f09032f35a307030507060334a50406020604660e0206120b0201f80705030401ff03020c040301ff060b030302b1184041070f060433ab018e6a070703050210090201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05025b32cf7a027c07110e08035a34c90711010d0220080101f807050c111f060101f807030e131d060101f807140418050201990707080111060301f807140d0f1106015b2d33e0450183030507032d33ab01ff03020330070234a20f0e03204128070334a70c066a0721060301b533a97c0183040535ab027e05040501fb04111004030199070f02020e0603018834a7126a07070e0c17090201ff0503091105030199070f0207090116080201ff1404180809060101a001fa0206010302080404080414080e0133cb040e094e130606021125040c012d018834a3027c0708090a06090e03030e0234a00f0809204f060734a302040602066a0e021817050c03720204780f41300102041b06170302010338120003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c700301029c07050c30010707056d0a0140010308010302200202041c02021010600301048731ef400e5c0501200107070907080302550a010711101705050710010d0c4f0c0101b72d33e810560503060240370400,592) else (if page<34 then (0x1fc03090310050301fc0318041411060136d701020702191d023c0900348301012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe0102071820060201fe011110031d030701040202012c012e32ff0180106c08060d0434101d010f3411022d31ab747c0f0a063130010218290d022f33ff018406720311111f09025b32c90201fc01020715080401882c5b30fd1a01b2027c02020a0135023a010607112314032c018731ab72027c0f10313001021c03200f035b30fd02c917092051171b02013b0c00338901022d338702022d338501800301019d329002080b1161070101807c020141050132c62031030101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b08016c02053a08000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e200301404002023808020101800206030104390200018834bb031c11080710061307073a0d0135af7c07030e050201f80703020c30380700,500) else (0x1ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f80711031c12780901019d31d8112b060e0511080204872eea03c50e0402338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af09052111220701028d173085028b33210601041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030334ad018001880b0d2006010601f80106120504010608090109061a080101fe0111150219060101fe01020f130c11070135af7c010c120818033e0900019c309201c03e010182060101800101308601c736144e050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906012d5b5b2d31ab01f0010e0702031520300718100202a430a6018b3011100703050a070303061325100101fc03030618050201fc0309030401ff0306081020060101fc01020918011f070134af018001910f0719060101fc0304081014113c0800,512)))) else (if page<37 then (if page<36 then (0x10106003010e01cf2101050405050401460b012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d1704020389030b0602040a070201fc0311030401ff040d07091b060101fc030c0c0a1a06012f2d32fc01857307060433d8018573010611060301f807050c04032f33ab01f8070a05021017090134ad01800184010b100716080101ff03150c14050135af018912140c050101f708061b070806010b030c040b081810123f0403410d00048a0101338301022d33810202019d329102022f2ff4038b018004012eac038b057b040101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e070802018a019a161019070a1502590a0130f301f9261907050501991629050202180f510901019c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d009010707030618090232ec490e1011050231d20201be02201f070a48090130a202d30803061801030b0a47400c00,536) else (0x6020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e010504460800018001012d31f102bc0324293b24080110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d709100108050301d70a0f08010605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081860410400,311)) else (if page<38 then (0x1f00e020301fc020101814a0500018001012d35a81003022f34bd0273040308080202038c07080120050110010308021e030110010308041c030101f708060a040201f807030f06180601308a01d92c1a2005021010020231d101fb0735095706032f34b4320303180802022eea1c01b27c73222c0208025b34d002045b34ce1f03035b34e6070110050120010308020e030101e2349e361c0d050120010308040c03010818020232b601f00f0504012607031b03d1190303101002021001030808080301200103100206030120010310040202020204030130891b5101f94050200503490a0033d2010233a701022f33a5018003012e32f306122a6f06012e32f3063c1e510601050304030e1f030e40090132f91b213f040232f91b322e04020e22351b30050101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f03020448070001800101100102080102022002012001020801020210470300,414) else (if page<39 then (0xc042003011001030408180301600103101002021c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c040301200103100202020180600304180a0701024d0a00181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802120f0c032d0304084509012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c020203010180700e030201807c02014b050001f00c0301814a0500,424) else (0x4040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e4d0500,338))))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then (0x35aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d010503880403111005015b34c81e020b0501359c01022d34f102023499018502022f33ce180801830502349e01042f33f302042f33f1027e04022f319702b10d010205020702070f43300e0201e134e40f030235c601035b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002025b31dd01e0100f0a06042d328b01e0100f090116080310101003010180010320020e0301181b03d11d0402018001032004020202020c03010180010320080202020608510400,395) else (0x1d001fc020401807c02012105012f35831e621e0501358f20190301022d3589187405022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a05030818080301018001032002060301018001032004020202020403015b33e7671f04025b34ce1807015906002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c045806000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b050135b20e573207010356080035cd0186020101800101080102042002011e01011010550300,385)) else (if page<43 then (0x1b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090134e806045a1c0504018834b80a6e080402046009000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c03090314080302a4010b2d01f931e1051c070305090b0a0302a431b13011100703050a0a0a03041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012f33f1027904012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee56395a0400,427) else (if page<44 then (0x39301042f34b9780304080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030120031f0204063207012a01b607090f05061f090f260b012d2d338401f80712302412200a0102021c030135ab027b080402020602020404180301020e0202040c02020808100301048931e1043d0403028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f030204087007015b33e607011069060101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f06030835060201e01f03060833060301e00f1009010832023b090134c201035d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326070c0305050731061128070134c20103090a5a26600500,449) else (0x801020e020803010401010e01020808020206026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05015b2d32ab01ff101117094704070b0101e433e25229040203ac31d90e720e05022f35aa020434b971040b040234a9080672060206046609000180010132aa2001c01c030a130318090108010233da01fc06021c2040070802041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010201015b32b301f0153b37100301650a005935c1020134e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b0084043050231d90180120302028f348502032f34b90140310e060303a6010403a20104039f0104039b01040397080402640500,402)))) else (if page<47 then (if page<46 then (0x1e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801400504018932a901f80a0408122f31090301e302ff2ed001f80a0401070929081007081906081101358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067208050234b108012057050334b10801710602066a08000180010108020e03010804020202020c03012d35aa02032d35a802032f34bd026b04030808080301100206030110040202020204030101e433d70b521a0f0602038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906012d31ab01f00f090731311008670b00,411) else (0x1ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603015b2d31f702c331251a0702040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301025b01022d34d4020133fc01010180010103dd2ed80391460401358f01025d34b420030108010104010102730200018735af020101e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f358301800302358501042f3583067a04022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f21040609010188018730fd1a02b0020c013502410403720e000180010102020c030132ad181b02ff4b080602020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1020201885b33d70180040134b3067a03015b34b901403905013282019101a60931100e010b160a0101e331aa2501f80a04081260090232eb0e1220490806012d018832a501fc0c020d0920400a0b0201b732eb404904032f01b431cf01f80a040809291807120f06027010000180010102040c03010404086f0400,454)) else (if page<48 then (0x38f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001012c35aa0841170d1201810800308101800180030001807f020035ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d0244050201fc03090f092f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e0801029c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a090135d8010435ab027e027c05000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a0600018001012d5b3286029d1633170d12080a0102020479040035b00102358701022d35850202018934a90180030134ab067a030134ab0e72030133b201f80d1b040332ab01f80d091220400701338701f80d12482106013585010431d90e57030230f912073c15050231d049170d1b050134ff0d12291807050d080201885b328601e701211807070b0f780c000180010132c401b11e01c017181011010e0a02020602770400,476) else (if page<49 then (0x1b338060111060707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e010090638050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05055538019e010712060702bc010938019f09100f05063801ab0d0b041906052eea1b516a018f10301110090433ab04060e040519010809100f03070d0803041907090f0803028809100f191306041103110408070306030c0a03018d0401a229040d1004080402ca3f0703071001030b0903308d02d70a201005050a01b60a20030d050a080302e120070907080907020f0504010f08071b08080806080d0212200601060b0603011e19071305045602eb0e010910060411190e07030601090804029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df100e01050406070202bb2019080706030a080101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b0103039701030393080401860400,514) else (0x2bc09100f191006036001900f09182006056001900f091f19030d08030f05041f1907090f080201c31a0a17010e0602019f241d0305043401ac0c0404071910030c0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050302ca4603071103030808021a1e010501030507022d01e332be070718022f17010a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e020803010e2306070b05020191010b018d01a63003070907030c03070b0101c0201003041c140c0309040f07030289083007080505070104010101cb1e1a06011707070809022d6001900e0107210f0a100f07030d013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05210a0208020e0208071907031e0a0201c0310e051c05022202af11010f3f06035b32af01b7072317060402c9310e0907110101870800,482))))) else (if page<55 then (if page<52 then (if page<51 then (0x1e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e2306022d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060102ba1509011127060201b001c3320304010c12200a18060201c0350901050c0718080101c007191e010513070101f0010707050b060209130903110c18070301b718020501c00f12170403339417020503050602ed0107070404121e0201070205090709025c01c2271a060117010609020a07070507040602041724030112060130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a0907020609060b1e0106030f090101b201bf1029040401c0200205019f221f0305019f241d030507050a2111180705080202a937040c0c0703020d09010c010101c80718012105050185019f0718041e18070401cf18111217070707020185019f071822180705020b0a011b01830401ca22040807040401ec0405030338070202aa0e330707011e070232c503020c102f060301c0013703042eea1b01bb0196193106042fd81b4f01fc01020903090c200c07180e0202ac03300f09150a01870800,504) else (0x31f002be18020807110703061b0f030e0f060202a501075001a807111028060307140d20080503018801b608023001070721090101a708120807031f1f080101c0380204060b10030503110d280404061b0f19040407060b300805042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c0601182703020408070504180a013209080304030a0410090101a201b20e310e030d070301f807030401070941080401c038020407061b20180504029c3f030e1007060301d72404030302e9411f0301030e070101c020180705050201c0201f030401e0180703020c06010201de020e0f05310702030d0f0d04080716080201e01807060b0501019101ac142803050f070201e71803022b0806022c040803040903030603090b0101c0010601020b01091820070501c31d100f040302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f05140717080201880b00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102aa110601210f30070101cf10190601052b070102af05090121172807012d32fb01df030501c31c110807220601202001870300,509)) else (if page<53 then (0x7062a110807060301cd022e02080205031c090101b001c0201e0111060101051923040c020c0105040c0c0102bd011e1904040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b329070920070601070c02ab08010526040a0406180c0202ca0711101703011d01090a032d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040002b00f0504010f080741090102b201060401d10b100f050301cf1103100c05030198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e3001880800,416) else (if page<54 then (0x1e7090c030401400103200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102a50705071d100c0321090102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020101fc0201700401600101400101300101240101220101019f1e2a030301bd03271814050101bb05201f12050110010101e0071701060e060101e01e01090b050101c0201f09090501080101019f1031030401c020020401af1819100f05020807030607030506080104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e0107021b040f0a260b0102b329040f04022101fc01020903070e200e240b0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f018a0800,437) else (0x20010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e030401bd0a160a170109070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e0100c03018d0500,331)))) else (if page<57 then (if page<56 then (0x1f0030c091f19031c08014001031008020202060202040418030102b10d020820191707012e31c1400302103002022f85038a02032020020220010310101003010f05040720030204180f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090132af010340010320080202020602020404020202ed030309010303070201c02019060208060102b32c011d010c060201cf2d020401e00f0d030a050201ef010531eb2d0f090706020191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f0302041806012c02be32f91b3711060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102d820020501a018281008070603019009001e01030e0240030120010310010302043c03012008380301400102100102022002010818020120200202201010030140040c018f0400,406) else (0xf090304111206080c070a02019f1c020503120a25040402a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a070108010101c00f110f100502019f1841030311030429040402ad01064001a01828040401c020020401b7181118040302a00f290a0204100808031f110807050407060801040101221a02010306120703030a0102019302002d31b7020102a407110701470601040308040c0444070102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e11112609012501f80703150722052109012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0101f903090208040c0429100b0b0102af1801103007019207001b02cc020c20050210010301f00f0302031040070120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a203005012020020232fd0103301020030101f0030c091b1d1f070140010310021e030101f00f03060734060240010310041c01910400,449)) else (if page<58 then (0x2d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060160019c03091f19060501bb14110f0d0309070101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e301025b34b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a9112b082405012001010103030503092a0403081c0b0102c72d0f1b040101020c090329040f0802029e1533030303040f020130060302c7022b060e160601040e430302029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029d01020c07020130080331eb2e1703020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b32903040911060301030b1023040b0f080302df0d0809010c01930700,435) else (if page<59 then (0x1f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101050c0d23050501c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d438040301950500,358) else (0x1fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc030903350c0309070a0201fc030a5204033c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180840030120010308023e030120010308043c03013499010320010308100202020e0202040c020234c601050b30050140010208200201021e02011010020131ef40020208380202202002022018020233ab101008040140010320020603014001032004040199040001e0180703023c060101e0180711040201e01f03020c3001980700,333)))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then (0x2043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c0504080f21070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc03120a4405011c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020101fc0309080b25060201fc0303061f191f070103901e020101fc03090f1028060210100201202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c040020010201fc03111104020401020240020110010202af1c020930019b0600,371) else (0x1801011401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b0030c090304190c18090102cc010602bc0c041904060e070102b00c030504030c10190c0a01010e09181801070106050a0101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120043c019f0400,377)) else (if page<63 then (0x2d32ab01f8030421060301f807140d200f0601020e02016f31e04003020838020232fd01036f329002033010020233ab07090302300808030101f00f062204030c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c0300803040301a607005001010801020440020101fb0411071824060120010201f00c032001a50500,364) else (if page<64 then (0x81820030101f00e011e04014001023001020410020101fc0303152905021a02b00201090310250f09010e01013c010237199202053919910208360502301002020c0402011a02b002010b01070911140c030c010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e0226070233b20103019d32970c0201ac05002d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010621060201ff03020c102f06012d34ba02032d34b802031001030801032f34b1020502be010502b70801200402021e0202041c020201f8070315040301ff03020c0718060202c007100c20050101f00708062a05020c03050403150c031809012e30c1028a02091f0f11080133b301024001020810020102b00703020208320f01a90900,395) else (0x40438030110200202021e0202041c0202081820030132cd0103103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f061b040201f00f0306040301f00f05030401ff03020404035b32b301f001020c060502a901020b01070218080201f00f0505172006010c060a1103050201ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c01014001030208020201fe0105010833070808013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e0101100103040838030101fc030903152f06015001fc03212d050101f00f03061823060110010304202001ad0400,387)))) else (if page<67 then (if page<66 then (0x1fc03110b0620060102f520080e04013c01023e02040301040201bb0300018501056d01fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f90605130a1f060101f80711070c1d060101f80703022b050201f80714041811060101fb04031e170901b80700060240030101f80304030e31060108010302103003010801030220020210102003010304030b03270a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c07190707014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202063801b10400,398) else (0x1f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe0114141901be060004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc031216040201fc0303190c19060101fc03090310141101bc08002f850102432eac03900301020240030130010102f0010204010302202001bb0400,400)) else (if page<68 then (0x8020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed120603071806012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018040301c50500,304) else (if page<69 then (0x206020204040801d1040001f00f030204050201f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c010302020201cb040034d301032d34aa1003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120020e01c90400,333) else (0x1c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c030120080801d10400,309))))) else (if page<75 then (if page<72 then (if page<71 then (0x10020603011004020202020403015b34aa08030302a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f030134e601022d34bd02022d34bb02025b34b902032f34b1020402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801db0200,324) else (0x1f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040034db010134ad010133ff010133d601015b01022d2e02022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb020034e901015b34b00901ea040008020e03010804020202020c030108080801e90400,309)) else (if page<73 then (0x1e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f702910200,276) else (if page<74 then (0x1ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b70200,278) else (0x1910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af02d90200,278)))) else (if page<77 then (if page<76 then (0x196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d010101990101019502fb0200,278) else (0x6201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d0200,235)) else (if page<78 then (0x3701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016603c70200,216) else (if page<79 then (0x4133fd0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c03ed0200,234) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b01010236a302002b36a102002b35f902002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff0200,146)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5088 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5088, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1685,0x334423008003d81e40f107503841820bf05e02dc1500a004c82480fc0780390104062029,16,0x179c4f3467613c918a232749e20b6916ec1a545fa939a20b60cec1b313b6⟩,
⟨5088,0xdd589283f810007f02f007c03c01d80e00640290100074034005,6,0x5df03d6077c034c08e13df⟩,
⟨5089,0x1babca409283f810007f02f00fe03e01e00ec070037014808003e01d,12,0x15640ff40d581a300144f80259077a244c49189ef84c8⟩,
⟨1293,0x1babd9166884941fc08003f81e20e105e02e81600ae050026412409104302000fe04101f00f007002e01600a404001f,35,0x10e445105340f000f009f000d3000a06481fe82d80afc2b803d913e10990217438286d52792143413f0d5f278830106080e2a276c4f189e513cf243e489896813df⟩,
⟨5090,0x1babcd165204941fc08003f81d40d006082f01740b805902b81500a004c825812208a04401fc07c03c01d80e006e029012008003e014,16,0x19c03de89760e6d1a884bdc97a92f4177c33a074203d60a2a1de89f093df⟩,
⟨5091,0x11804001c20c905b82c0140099048821c0c0010,5,0x12ec25ee0ccc6558ed3⟩,
⟨5092,0x6eaf69da9ccd1652046010007903c41d40e106082fc1780b7054028013208703f81c80d404101b80c405201f,45,0xce0c622c10093012912ac4f8c9e68bf127923fc89e2026904de1cf49f10afc101e204c9d310541172416c80b090d0b9e1d1439c06810cfe48e49ef8c60193a31441fc10561c280cec1b313b60ec601a808e001d⟩,
⟨5093,0xdd5ed3b64423008003c41d40e106082fc1780b705802b0140099048821c10007f030817807803b,27,0x421c6c88e9217e2318c61d8ce810c04b7497492f6278835106a50fe6271c4e9845c9056202c385096492d027be318064e8c51⟩,
⟨2717,0x3757b4ed91668849423008003c81e20ea070830417e0bc05b82c0140099048821c10007f030817807803b,23,0x2c4c9e68b27153a222454b100516fa40c45c108a110de2fc47f913e5271c22e482d8e1425924b409ef8c9d⟩,
⟨2717,0x3757b7cd91668b29023008003c81e20ea070830417e0bc05b82a014009904381fc0e406a02080c405201f,31,0x31c9e202690e7a2a742bf0ae00f644f905b2101627944f3c48685cf0ea01d14340867f243e4f7c63003f820ac385019d8366276c1d8c035001d⟩,
⟨1293,0xdd5ec8b34423008003d81e40f107503841820bf05e02dc1500a004c82480f007202080c405201f,43,0x2a507f90aa90daa2b4c3828ab410ba22782b9886e153a2e706760c51193a143496813df26ec4e689d307631172415882d90161c544f189e513cf121a173c3a807450e701a0433f8e1406760d989db0695⟩,
⟨2717,0x6eab4dd9480fc04001ec0f207883a81c20b8058028013209204882180f0072,5,0x13c916be4f105b60c10⟩,
⟨2911,0x6f5f699ac606802c014c0a004b024411008702c012407803801b80c8052014,17,0x17618d225184ef0219043424b0587812907ac499491c801f02381aac031801d⟩,
⟨5092,0xcd109281780b7056828013209104381fc0fa07401f00f007603801b809003e014,11,0x307c6c2851509de146c25603d207a031443bd086f⟩,
⟨2911,0x1ba9da66c8334424a11804001f80e106802fc1780b705802b414009904382000fe05801e00ec070037014807c028010,30,0x49b0417084c15e450e92370ac004a43ff8b0f164e290c9f20bf016be25609f18afc0ef4203040988b9193a314419d93b6023800749e493cd⟩,
⟨5093,0x1bd704001fc0f007402f00f807803b01c00d804802000f8060028006,14,0x90592b502d01e3059f8439114422841fe878007820f5891312d0⟩,
⟨5094,0x358d9a208e03c41ca0d005e02c015a0a0044021c0c203c0160080028010,12,0xa2a03086c289aa18c40ca88028f7a06764ed8630001d⟩,
⟨5094,0x6b1b34423008e04001e40f107503401820bc05802b414009904b021c0c203c0160080028010,17,0xce825ec145497580c218c626a86cc9000205446849f3138e003a314419d93b6⟩,
⟨1293,0x6c8b34423008003d81e40f107503841820bf05e02dc1500a004c82480e405802080c405201f,58,0x5878b3f164e2284443086810de4b1c9650bf0243a486490f93e60afc2b803d90b5f1fe42d8c7f3073d16ec4f109e493cd173a2f385e88cec07f0314464e8a9d0a1a1a549cd10540ec622e482b105b202c38a89e313ca279e24342e787500e8a1ce033f8e1406760d989db055b⟩,
⟨1293,0x36459a211804001ec0f207883a81c20c105f82f016e0a8050026412405802080c405201f,29,0x13df179c0f58676011c07f0314464e801e182035989e213c9175a2ec43c18ba40a1a4e683b190561c541d1439c0e1406760d989db055b⟩,
⟨1685,0x6eaf6a1ac6cd165204941fc08003f81f80f307883a81a00c105e02e81700b005702a014009904b024410e08001f00f0076038014808003e014,23,0x2c3059f8b2711442284443057e15c01ec843792d025924f885f88bf527be412c628811c003c35989e213c9⟩,
⟨1293,0x1b22ce808c02000f607883a81c20c105e02dc1400990490160082031,44,0x1db42f2c5e706951ff20fe064e8b651fcc1cf46080b7627884f245e491e323cc4778286855b1c280cec1b3065427344e9882a07630ec422e482b105b202c154879907591c544ed89dc090d0b9e1d403a28738⟩,
⟨1371,0x1ba9d4e69b72ec24a11804001fc0f207883a81c20bc05682a012008003c81a80c205802080f8078038018807c032005,21,0xff217e043e440a057e12ac4ae896212ca17e802bc908120d24184848049073c06764e383b193c6⟩,
⟨1620,0x3757a9ccd107c02000fc07b03c81e20ea06802e016e0b005682a0140098048821c100079030816008203c01c00d8040005,25,0xcbe0f441e148d01324200a0f5897692e9205c018863e843b16aa013c05f83b308f82ee095e121217e24f7c0690458⟩,
⟨1685,0x369dac8d4de68846013108003d81e40f107503401700b705802b41500a004c024410e079030816008203c01c008003e005,28,0xf0a0f4820e8b25197c2c4c8d09005205c442099212e900c4318c02780bf0766044c907121a247848ec9c713ca01a411609e693c9⟩,
⟨2182,0x37afb4ed646a6f34423008003d81e40f107503401700b705802b41500a004c024410e079030816008203c01c008003e005,26,0x3c283d6083a2c9465f0b1323424014817110826484ba463180620226013c05f83b3243e48489c713ca01a411609e693c9⟩,
⟨2717,0xda76c8410007f03c81d00b00410128080032005,7,0x2d100f18b0d00c4047c0690bd4⟩,
⟨2911,0x10007f03c81d00dc06702f016007c038,5,0x12ca11404ad85a20831⟩,
⟨1371,0x1ac8cd1092846010007f03d81e40f107503841780ba05c02dc15a0a8050026010e08003c81c80b004101f00f0070031014008003e005,45,0x3d20ef04b1443f09a8200040a85990b0d16be2a742bf0b9717e02fd0443070b0e1c0c8434a8b64174019507f90e14071e156c57007b207704e389db0763172c199c9e313ca0dec034822c13cd17444f249e2067e⟩,
⟨1620,0xd646a6f3a00f1070834413c0980480160082005,6,0xa289a813b844808988a16⟩,
⟨1685,0x8c82000fe07d03901a807c03c01d80e006e02e016007c032005,12,0xc6e101845287ff01921de820d80d225944900906086f⟩,
⟨1620,0x1b22d4de74049423008003f81e20ea07082f015a0a804f0260120080035016008203e01e00e0062005,35,0x21802bf0ae00f641a545f80ff20ca82d905d012c425942fd09ef920d2418484804903700e780cec9c713b60ec615489e313ca279e11609dc06f623c62e885d693c9⟩,
⟨2182,0x1babd9169b734424a11804001fc0fc07883a81c20ba05802b4140098048822810e08002c010407c03c01c008003e005,40,0x1486286c4420a8b137422844d40b7d1704353c8170e0222104ba463181130afc2b8020e09560f640ecc08a03b925a04b2490f921217e22fd49ef938e27944f3c069045823c64f249e20e14⟩,
⟨3308,0x37539d007f03f0182072038016008203e01b80c405802800f8064020005,31,0x1f814b03df148614c81cf8579076a0b5816a82fd0e1c0c8491e921a24402fc05fa120f241a4830909041b01c80ebc9db13b8121a173c3a280d2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨5090,0x7e02000f907b03c41c20c9,3,0x45bc8851101⟩,
⟨1371,0x36459d0ca408c02000f607883a81c20c105e02dc14009802c0104062028,73,0x11b020e02c4c8dd80cd25d20e586318860022615f8962121a25942fc05fa1210241a483090900bf27c42b803d90cec16c82f385d008861fe438501c786540ab62e885d691e3279a03489e4801e18081bd89e206710cec199c33f138e27340ebc9db10540ec61d8845c905620b640582a90f320eb24f189e513cf172c24342e787500e8a1ce022c13b8⟩,
⟨1620,0x1ba9d90e68846011908003f81ec0f207883a81c20bc05b826010007202c00f807803b01c00dc05c02c012008003e005,25,0x11a123682e148318f20177c14545f803d1179c02f034a877a0770106c9cd13a6172c034822c120d27be21b85fa1212⟩,
⟨2182,0x6c8b34424a11804001fc0f607903c41d40e105e02e816e0b005702b0130080039016008203e01e00e005c02c014808003e005,39,0x46848da11aa20c62fc05e708600d4415f857007b20ca82d905fa086e17444f3442e93c90e0a4f1036a8fe6271c4e689e313ca279e0470965120c2588483495d121017404f7c9090107⟩,
⟨234,0x8142f012807f02dc15008003c81c80b003e01e00e006e024010007c032005,7,0x4f109e480f1174403a81dc00d2⟩,
⟨1620,0x6b1f34423008c84001fc0fc07b03c81e20ea07083401780b70500260100072030016007c03c01c00dc05c02c012008003e005,20,0x15a62aa455a0a95113c2dac5b3826a17e019505fa0ba2279a4dd8035121225944830962120d⟩,
⟨5094,0x43a1f808003e41ec0f407903c41d40b8,2,0x8dd9070⟩,
⟨1620,0x668849423008c84001fc0f607903c41d40e105e02e016e0ad054028013009104382000e406002c010407c03c01c00c405c02c012008003e005,35,0x1a545f80bf417a24f989748c631b0a2ef828a83d101781de839e8b7627884f2432a00ea08361ec8570139a01a41160909120c241a48d890792ba24203fc870a0763⟩,
⟨5095,0x1bd6d6388242fc17807f03f010007903901840b004101f00e005201f,9,0x89e160015f835786b417e820845d113cd⟩,
⟨5095,0x8c83f81f80a804001e40e406102c010407c038014807c032005,17,0x81e0d5e2c640788b7627884f249f3811c24244834965120c246c483c95d1210⟩,
⟨5096,0x6f5b6f9b22d6388c040a17c0a404a02000fe07e03d81e20ea07082c010007803901840b003e01e00e005c02c014807c010005,28,0xa4257458686ff12b0082c450886010c421bc5b2026a113c15f89f10bf017e82f385d113cd271c4e685cb006a02384f7c96512a3⟩,
⟨5097,0x1ba8d6308143f012808003d81e40f1075038415007803901840b003801b00b805202400f8064010006,18,0x209820b0c6a05c420e05780400259c355895816c64f885cf8bd1245a2dd89e213c9⟩,
⟨1620,0xd91668b29024a11804001fc0f607903c41d40e105e02e81700b705702a014009804001c80b004101f00f0070031014808003e005,51,0x136406683fd15fe10e43c6020b10d015f85f80bf427d21cf45bb13c427924fa09f3881315f819506020ff21abe22185d01262246c4b10958122025944f7c907920d24184848083811c00c0034800f939a0ec61160340867f1c280cec1b313b6⟩,
⟨2182,0x3755b2110e885040a1f808003d81e40f107502e010007f03901a80b004101e00ec0700370148058028007,15,0xf503028bbe15fe4f983ff8bce08141de834f81ad24804ae85b20ba0⟩,
⟨1620,0x6c8b34424a11804001fc0f607903c41d40e105e02e81700b705702a014009804902000e405802080f807803801880a404001f,54,0x8f493e617e02f3843006a20afc2b803d9088616c82e801f612ba258809a89650bf427be4c04908120d241848489e492ea25d207dc9e20ba31aac06800c4818e16d8304060f001e0014007432a138e27341d8c71513c627944f3c22c06810cfe0cec1b313b6⟩,
⟨1698,0x36459a2ca402600e605801e00e0052020,13,0x121007a8041c08e00d2003c35989e213c9175a1e0c5d20458⟩,
⟨1293,0xd91674046010007b03c41d40e106082f016e0a00490160082031,67,0x1484ae8b0c12aa1bfc1058bce114221a09f3857e15c01ec85b2886f0d2a4f78931123625464b285f80bf427be483c9061212020e04700300ff9003c3f9839e8b761acc4f109e48ba323c647988ef06540d4419fc340855b08b0143439c07450ea0173c48690540ec422e482b105b202c154879907591c544ed89dc0b96⟩,
⟨1371,0xd9165d84961c107083681820b7054028013a09904900e806202c,23,0x1af89e2036427920cec8a6867818a23b6076b0ce8193a34dc82a13c627944f3c6ad8c1526603ba497b1332⟩,
⟨203,0xdeb6ea769db21d3708a44282050fe04001fc0f105e02dc1600ad054027413608003c81c80b003e01e00e807002000f8064024005,11,0x2fc07788bb8177c3de80658b1301980e581dc00d2⟩,
⟨203,0x358fa6ece8092c46022910e84001fc0f607903c41d40e105e02dc1600ad054026012408003901a80b003e01e00e003e011,29,0xe29170e2f380658b6417404f7c908120c242402c01a3939a274c0ebc5cb087b2304145428e801e1ab63ba471513b608b04ee09e68ba2⟩,
⟨1620,0x19007883841600ad0500274122087,3,0x318c6c28e14⟩,
⟨64,0x1bd6dd4ed3b5e9ac710c08443f819c0bc04001e20e105e02b414009d04081fc0f205801c0050010005,16,0x80047c4950a32162620d48b091b11d242ef878a900817e02f005e913cd⟩,
⟨64,0xd7a6b1f4dd9d012588c045221d0ce04001fc0f607903c41d40e105e02dc1600ad054028013009203901a80b003e01e00e003e011,32,0x1c522e1c5e7004016c82e8095d0bf427be4844908120f2424032c058139a274c2e588c105150a3a034802e0458003c356c7748e2a276c4ee09e68ba2⟩,
⟨203,0x45219c078838419a0bc05802b414009d,5,0xe8b1aec40007350d93⟩,
⟨2182,0xd916b1c46021d08003c41d40e106d03301920b0056828010e060,13,0x1005219840b85680cc6221043e456a933b268e4dd89c711e3⟩,
⟨64,0x36459d012588c045221d0ce04001fc0f607883a81c20bc05b82b41500a004c02480b003e01880a003e011,37,0x400c14182c0180886175a478c9e482fd278818fc333867e278c4f289e7887b15f62a085491182182a1bd8069005c003c356c7748e2a276c0d1c22c00cb0a2a14749dc0763⟩,
⟨64,0x6c8b3a023008003d81e20ea07083041780b705002480b0031,58,0xa4802412ac01d044309a827924f1090686be020e047023a03640080032c1a3805c0676195006904580ab61bd86a2001e25da4c0460a85151ab64ccc99a133126602bec28e918210f63ba446788de0a1a41503b187621172415882d90160aa43cc83ac8e2a276c4ee09e513cf⟩,
⟨203,0x6eaf69db22d6389281fc08003c816007c03c01d80e006202000f8050022005,22,0x14822c056224a816c08e507822c9408f8b0d113815f857007b20aae23789e68bf5244c4af096813df⟩,
⟨1293,0x1babda76b235361f808003e41ec0e106082f01700ad050027413208704001fc07803b,20,0x135039a84df13011626222443792f523602ef85f88c9120de419476d13cd27924b249ef8e84⟩,
⟨1293,0x3645a9bcd109283f010007f03d81e00ea07083041780b805682a0140099048021c0d405801f00c403e005,38,0x259086c09a8286c52d80d507ee0fc83d900cb0aae2d602868515012e4af090f8bf527be2e2c5ae03780e780cec9db13c627944f3c2e787500e8a1ce046f13cd1742478c5d693c9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨5095,0x6f5f757b22d4d89984941fc08002f015a07f03c80f007602000f8074028005,18,0x8458bbe2002296c5f885340a6e2aa44d403c0018413209e788de2792487c95e0ae0⟩,
⟨5096,0x6f5f757b22d4de6884941fc080030417e0bc05b82b4140099048821c10007902c00f0076038010007c028005,24,0x1adc3bd498092fa25ea4bd060f8ce81d0814549f3811315c01ec82ab8bf51172416c79913cf27923274628921f⟩,
⟨5096,0x1bd7d916a6f34424a11804001e00ea06082fc1780b7056828013209104382000f206a02c00f0076038010007c028005,29,0x100315223fe850d8be414b02d105898b0d14842c9440f8a6011ca2d405b20ba017164fa095e13a0274c416c46f13cd23c62e885d693c9⟩,
⟨5097,0xda76b234db97612508c02000f2075038417e0bc05b82c015a0a004c824411408704001fc0f2071030016003e005,35,0xca87ff8f7a135046840a80cce128c05d86348e1113b8159093112ca25724ad83f4080c12ac1ec89f18ae011724f2846f06f6003e32741c78c5116a04f349e493c4⟩,
⟨5096,0x6c8b4db9a212508c02000f007503841820bf05e02dc1600ad050026412208a04382000f206a02c00f0076038010007c028005,35,0x5b0903122025944ad81e688e5164a047c586889b102615f857e13e916a02d905d00b8b17e84f7c9f413b61172416c9e788de003e4f348f18ba2175a4f249e204a9⟩,
⟨1855,0x1bd7dd5ed3f591a9b11804001ec0f207803a81c20a004c82000f007203501800b004902200ec062008,13,0x21c16aa1cfc8b78eda17382d705b2137627342e8493292c9⟩,
⟨1855,0x6f5f757ac8d4de68849423008003f81ec0f207803a81c20bc056828013208003c01c80d406002c012407c03c01d80e0062025010007c028005,21,0x3be099046c428a8bf10ac415845a28b13161a1cfc08f0062023e4e989e693c917ea1de83d90ae0⟩,
⟨5098,0xfc04001f20f607a0384170099,2,0x8378eda⟩,
⟨5099,0x6eac4941fc08003f81e80bc01f00f0076032010007c03a014,2,0x1df04c8⟩,
⟨1855,0x37afbabd91668849423008003f81ec0f007503841820bc05b82b41500a004c821c0f006002c00f8076031014007c028005,41,0x13011ade4bd47900ce81b0a3a1028a93eb0ca64fa85df03d60e7e1de84ab07b227c62b809d307630b9e1d403a2873811bc478c5d693c9193a0e3c628850d278819f833393c627944f3c82a139a⟩,
⟨5091,0x3591a9bcd105f01820bc050026412c09104402000fe07d03a018407803b,3,0x2a78442886f⟩,
⟨5100,0xfc03f41f20f60708304170099,2,0x8328eda⟩,
⟨5091,0x37afbabd646a6f34424a11804001ec0f207803a81c20c105e02e015a0a004c825812208804001fc0f007203501840bc03e01e00ec04a005,20,0x17c222847fd0b3e16262c345b20b9c16b04fb05f893e3023e18409cd13a6279a4f2496492d0⟩,
⟨1855,0x1bd7dd5ec8b34424a11804001fc0f607803a81c20c105e02dc15a0a8050026410e07802c00f8076031014007c028005,43,0x4c046b792f51e4033a074205150ca64fac9f50bbe0f084f949f18813022615f857e073f17ea4e982e787500e8a1ce046f001f23c62eb49e484a9193a314428693c40cfc199c9e313ca279e41509cd121f⟩,
⟨1855,0xdebec8b34424a11804001fc0f607803a81c20c105e02dc15a0a8050026410e07802c00f8076031014007c028005,37,0x77a07ac1e8808f8cbe26482c4c8d092f423602ef88260ceb27d43b685b20bce17401cfc3a2873811bc4f348f18bad27923274628850d278819f833393c627944f3c82a139a⟩,
⟨1855,0xd91668849423008003d81e00ea070830417e0bc05b82a01400990438160076031014007c028005,51,0x4f903d1011f197c4c9058991a125e82fc08d80bbe209833ac9f613ea1db42d905e70ba017e84f7c39f93e80ec6173c3a807450e70237833893cd23c62e885d693c9193a314428693c40cfc19d880b10560cce4f189e513cf20b622e482a139a⟩,
⟨5091,0x1b4ed9085e010007902c00e004a005,4,0x161a20c408f8610⟩,
⟨5096,0x6d3b539a6d0e405e01c2099048821c10007903a0160082038,14,0x6838ccc1c183b4c4ab097c16aa2cc84728831279a4f249e20c51⟩,
⟨5096,0xdd5ed3b539a6d12508c02000e105e02b413209104382000fe079037016007c038,19,0x2f844528ffa16882fc45898b0d17702c949f41347274c23789e693c927884af096813df⟩,
⟨5096,0x6c8849423008003f81ec0f007503841780b805b82b41500a004c824410e08002c00f807403801880a004001f,44,0x5b427703d10c38197c4bb099211a125ee4bd08d8104c19d64fa876d0b5827d04b409130bf527be1c2c17e8b8b16b818fc39c939a0ec6237833393c627944f3c37b13cd1742478c5d693c9278819f864e8c51⟩,
⟨1293,0x36459a212508c02000f607803a81c20c105f82f016e0a8050026410e05801880a003e005,34,0x77a8d6e26024be860f8d8525ea4bd028a8c3b01a60fe439f93e818a214349cd10541172416c79905cf0ea01ce046f06670cec4f189e513cf202c41589e2067e⟩,
⟨1855,0x1b22d6383c00b00410188064022005,5,0x13df24242e2c0490378⟩,
⟨270,0xdd5ec8b5379a212507f033819a08003f81c20bf05e02b414009e04c023010007902c00f0076038018808003e005,19,0x3c148460ef51d2435c46b78f200a2a4f9c08708de01a42fd457007b201c848489ef8458⟩,
⟨5095,0x4601b60bf03d81e40ea05c02dc10e08003f81e00e406a02f00f8076036019807c032017,13,0xb0025622ca43c611a1167e32f845108a1083a1e003c2841c⟩,
⟨270,0xdd5ec8b4db9a212508c02000fe07b03c01d40e105f82f01700b705682a014009e04c021c10006a02c00f0076038018808003e005,52,0x1e0a3bd48460d711e40043c28a906727d62ef81eb13e7021c4c0497d132425d44ba466b81130afc3830570006204a425583d9004f0766045007212d0243e48485fa93df27344e983b188b927944f3c8f18bad01a40cec39f845827924f1046f13b6⟩,
⟨271,0x1bd7dd4ed3b591a9bcd103f81c20bc05802b41500a004c024410007903401840b004101e00e0040005,23,0x35d08030f7a08f62c4c58692ea164a335c706025211ca044c05f804f2578487c90913ca279a4f240690458⟩,
⟨1147,0x1b4ed646a6f34424a07f03841780b705802b41500a004c024410e08003c81c80e206a02c00f807803b01c008003e005,37,0x2d824400c3826c92b602ec0f344728e0c04a410ec6660cbe164a047c05f804f07662cc8586881e113615f85fa010f15c01ec85a803b82794237800f93cd17444f240690458⟩,
⟨5095,0x23008003e41ec0f207503841920b8,6,0x88391a122de4198880939a⟩,
⟨5096,0x1ba9da76c8449423008c84001fc0f906082f01740ad04001d00e407103500f807803b01c00dc028005,10,0x5899006023e41dc1e887cf0ef44e809d3120d⟩,
⟨5101,0x369db210a403200b00500248094010005,4,0x4362c3408f011f⟩,
⟨5102,0x6ea769db2112508c023210007f03e41900c105e02e815a08003a01c80e206a02c012407c03c01d80e004001f00a0040010005,24,0x2c627bc16c08a109b21e001e893ed0afc258457007b227d0007c387120d17e84848965122023f24830931120f⟩,
⟨270,0x1b22d36e68849423008003d81e00ea070830417e0bc05b82b41500a004c021c0d405801d80c403e005,57,0xad3224844d44d409dc12b825784b08a16007c2a405aa917022c84564838106f177c4fb8030811412ac4f9c5e7047b16c82e805c5810e26ec4e681d790540ec622e482b105b1e644f489e513cf0b9e1d403a28738279a478c5d10bad01a40cec39f845827924f1046f13b6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨270,0xd91668b29024a11804001ec0f007503841820bf05e02dc1500a002c00c405001f,72,0xf0a10741eb0cbe26482d4859912e9021e228044e0cd716b015f808993e71c182b80031025212ac1ec802783b30228039096812bc243e48485fa93df0e162e2c5ae063f0e72043819d873f01a411602868ba117442eb48f193cd2792007860206f6278819c433b06670cfc4ed882a07631172415882d9016278c4f289e785cf0ea01d1439c08de⟩,
⟨271,0x1b4ed9089282fc17804001fc0f205801f00e005201f,9,0x89c0afc2c345700b250f641a9034f88de⟩,
⟨1147,0x6c8849423008003f81ec0f007503841820ba05c02b814009904582000e005801f00f007002e01600a403e005,45,0xad0140a2858554805200c622144378b1312ac2fc48d80bbe27ce4fb09f50eda16b0043c96812c9257849945ae0bf527be2e845c58bad23c621749e4870527881b5460f0b6d1acc357c630137627344f189e513cf⟩,
⟨1293,0x1b22d6389282fc17807803a810007f03c81c00d405801f00e005201f,6,0x5ae0ba1021e478c9e6883a⟩,
⟨5102,0x1a9a0e4038416e0b0050026412208703c81a4052010,9,0x12ec25ee0cd06558ed312b01aa85aa8c51⟩,
⟨5103,0x3757b2212507201fc0f0075038416e0a8050026412208704001e40b003e01e00e0062029010007c024006,30,0x20003a202d0481c5818b00168829705210b250f08298047287f427dc1cf49e213c90a1a15b041d076306cc1a5846f04a917ea4af096813df⟩,
⟨5104,0xdd5ec8b53623008003d81e00ea070830416e0b0050026412208704001fc0f007003500f8078038012008003e005,46,0x8b8a1b0860138016c82d605b015dc18709dc02ee1e8861c10eb197c4bb09920b1323424bdc97a0bf123602ef88260ceb22de2d709f613ea1db42e845ac0bad23c64f349e4939a20a84f3c00f8c9d18a2489896493df⟩,
⟨5105,0x9281820bf05e02dc15a0a004e8264122087,13,0xd6e1dea4c0497d12f525e8307c6740d851d083cc864e8c51⟩,
⟨5106,0xdd5e9b334594812507f02000c105f82f016e0a8050026410e07801880a403e005,31,0x4f943c20a9b27c01ec81e000d309904f8428a93f11fcc1cf445c9056202c173c3a807450e700cec1b308de276c007c08e04a917ea416c90f93df⟩,
⟨2177,0x3757b22cd1652049423008003d81e00ea070830417e0bc05b82a014009902c00c403e005,52,0x110204583be93ec14361ec85ce05790af82b805c608a3113c15cc5d691e3279a4fc09e493c427e44fbc96812c917ea4f7c9a3939a274c0ebc3b185cf06760d989db001f0238301023d86960cfe1a0408707380e8a1d4046f101620b6415845c9054⟩,
⟨5103,0x1bd7da602000f206802c01040700290100074034005,12,0x161e082c592805b14c0239414712bc2472487c08e00d3⟩,
⟨364,0x49408003f81e40e806802c00f807803b01c009004001f00e8060028006,15,0x2a6c3d9016c0ef40f001e8921a240c488096512b7256c239446f04c8⟩,
⟨364,0x1ba9da66a6849423008003f81c20bc05b82c015a0a004c824410e08003c816007c03c01d80e005202000f8074020005,22,0x801917c1ff42fb05f80b1617702c945df016c17e84fbc9f7134727404e9846f001f023812a426400d3⟩,
⟨364,0x1b22cd1652049423008003d81e00ea070830417e0bc05b82a014009902c00c403e005,62,0x930821a243627780600c3802964bb00318b1625ee2d544ac11b019d645bc9f393ea1db42e740b60b5b01a62e7c5ad051523ce2ecc9f88b5c16bc3f9839e8b7627884f245c593de1102314464e8c0408f64e6882a07631172415882d90160b9e1d403a287380d0219fc34b033b06cc043846f13b6⟩,
⟨1147,0x69b02320a804001e40b004101c00a4032005,11,0x20783578b1901e204709061236241e4ae89080b76⟩,
⟨2177,0x92841217e094049816e08003f81d007c03c01d80e005c029013809004001f00c8050010006,9,0x8a20afc082c57001710c621e000ef83d1⟩,
⟨5102,0xda669b041217e0a404a015008003f81e00ea06402c012407c03b01c00a4010005,11,0x21bc51488a5029418dc0a1020b161e0800355811c⟩,
⟨364,0xd91668b29024a11804001ec0f007503841820bf05e02dc1500a002c00c403e005,68,0x5ac058c4a0841b1444086810c8171148024b058c93ee22c845648378bbe11020800355895827ce2e7423d93d117e82d6c5c60b9f16b42d7810b073d16ec4f109e48b8b24c448d88fc9220259448b49ef920f241a4830909006001a41a88083845802d8047000f939a20a822e482d85cf0ea01d1439c068106cc1a5808708de⟩,
⟨270,0x6c8b34424a11804001ec0f007503841820bf05e02dc1500a0049016006201f,68,0x132e26a055489be110a222443790c116263fc05f8916023602ef89f613ea03ee06304ab13e716b0043c96812c9257848485ae0bf527be2e8442e8b8b175a478c38293c90daa4f106af8b6c1820307800f000a003a05b034b067f0d02043839c07450ea0237899d935327044e6882a08b920ac416c80b0e2a276c4f189e513cf⟩,
⟨364,0xd4e69b73a024b0e084601d40e105d02c014009802c00e003e005,12,0x1bd8255819d8061016007689db0ee92304034822c13b8⟩,
⟨2177,0x1b22d7a69b73fc1f80e084642000f607803a81c20da06082e81700ad054028013a09b04381a80b00310178064024005,33,0x15522e02f3802c8a1600c2318c4ab0d851bd82d901ca8ba0171649889ef920f241a4830909076327944f3c6ad933025da4cd09e691e317442eb49e493c4⟩,
⟨5102,0x1b22d3688c043a1b608c04001f20f607503841b40b805b824810e058010007c032005,18,0x65f041d2342075c8d8006120de25588b80e1c27ce4e689e513cf01a4478c9e493c4⟩,
⟨5103,0x6b234db9fe0e085201f00f207803a81c20da05d02b41500a004e826c10e07803901a80b00310178064024005,27,0x25d4586821c121e05244ee09a81c22383c50b006118c625586c28dec16c80e545ce0b580ec64f286ad92ed26684f349e493c4⟩,
⟨3449,0x6c8b4db9d012588c036c11808003e41ec0f007503841820bc05b82c015a0a0049016003e019,30,0x6bc8d851cd40cec749034722de41bc83293ee22e04e688c105150a3a301000f0d5b1dd238a89db13b826604c0499888cf121a41509e493c4⟩,
⟨364,0x6c8b3a023008003d81d40e106082f016e0a00490160062028,56,0x24ca4f7c9f78a7d1af211fc0b6088116cc2eb48f193cd27924f1031f86670cfc4e681d78a821524301000f0e2a278021749e313ca279e4c9846684580ab61bd86a2133020ac40586ad8ee92304145428e887b119e243482a0763021c01002a90f320eb21d889db13b8⟩,
⟨2177,0x1baad9169b72ec1c10a403c01d40e106d02e815a0a004e826c10e05801880a4010005,20,0x29226a010e0e0f142c318c4ab0d851bd80cec34c836717164f249e2076327944f3c9769334⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨64,0x36459d011804001ec0ea07083041780b705002480b0031,56,0x18c601505ad8d851bd82e8019d91e717660da45ae0b8b10b81a485bb088127bc49889ef920f2424076811f847402d8034822c055b0dec4bb46a21334266000786020515119e356c28e918210f62434774810e008041503b1876220ac40582a90f320eb238a89db13b8⟩,
⟨270,0xdd5eb235379a212503f81e20ea07003041780ba05b82b414009904381840b003e01d80c403e005,19,0x31c1fc0a160b7c0cec2bf1296243e0d445fa93df276c1d8c2e787500e8a23783d91195⟩,
⟨317,0x6f5f69db22d3687c02000fe078838016e0b005682000f205802080f807803801b808003e005,20,0xaec27702df10f6142c40b88040b5512ac04f43f407bd27944f3c9e68adb27924f1094b12bc⟩,
⟨364,0x1bd7da76c8b4da24a070032010005801e00e0064031010007c022005,18,0x50d81160af04fb42de87530b7c0e1002f095627944f3c9e68adb27924f109329296⟩,
⟨1371,0x7e02000f907b03c4192099,3,0x45bc8850ed4⟩,
⟨2177,0x1bd7dd56d3b645a6dcd1092846010007b03c41c00c105f82f016e0ad050026410e05801900c403e005,31,0x38404d400c70184034c28a93f1067605b02ad8bce027a487c9c7139a276c1d8c45c905b279e173c3a807450e7023783d91195279a2b6c9e493c4⟩,
⟨3449,0x6f5b69db22d63892846010007f03c41c00bc05d02c015a08003c81780b003e01e00ec070020,24,0x206228585c110080b7c2280430929425884b2895d12b7256c20ec4000b97271c1ec88ca91e315b62fd05d10bad⟩,
⟨5102,0x4600f907903c41d40e9,3,0x46848da11aa⟩,
⟨5103,0x3645ac70b082000fe07d03a01840bc05a01f00f0076037,10,0x50d87f1147a21a044292c425944a44948086f⟩,
⟨270,0xd9169b734424a11804001ec0f107503801820bf05e02dc15a0a004c821c0d405801d80c403e005,50,0x4ee095d227216f82e393ef23422a348d80bbe17e045bc838106327dc25582ad8bce1af215f85fa088116c82e800870781271c4e6882a07631172415882d93d227944f3c2e787500e8a1ce046f07b2232a4f348f18ba2175a2b6c9e493c4⟩,
⟨2177,0x6eac1fc0b704001b80c203e01b808003e00e,6,0x16d857e25a048985fa93df⟩,
⟨5104,0x6b235379a208e03c41820bc05b82c015a0a004c824410e06101e008003a005,5,0xe101350031c06100d3⟩,
⟨270,0x36459a212508c02000f607883a81c00c105f82f016e0a8050026410e05801880a003e005,39,0xb6c2bf122025942fd090c921f27e0145438582fd27e218fc39e010e276c1d8c45c905b0b9e1d403a288de0f64465433386f60cec4f189e513cf202c41585d10bad15b64f249e2067e⟩,
⟨270,0x36459d012508c02000f607883a81c00c105e02dc14008702c00c4050005,51,0x33b017890630b7c0b589f7057e179c4a489100bf427be483890612120770106c07200d208b004385cb139a277022e482d85521e64173c3a8073811bc1ec88ca86f60cec4f189e513cf202c41583ac93cd23c62e885d68adb27924f1033f0762⟩,
⟨5106,0xdd5ec8b58f9a2125058023c0e006082fc1780b7056828013208702c00ec06201f,20,0x84c0ff429a04c80a2a4fc42e1033b0afc0d445fa93b61172416c2e7875011bc1ec88ca8adb⟩,
⟨5106,0x6f5f645ac7cd109281e00e006082fc1780b7056828010e05801d80c403e005,26,0x1fe84260af014d01e000d3099014549f8833b06f02e2c9f913b611722b6c90f9226252c116007212120b9e23783d91195⟩,
⟨5107,0xd9103f81e00b705402000c204101f00e806e03101600a004001f,12,0x11021c2c17e8b8b0c7e1ce49e313ca279e4f249e2067e⟩,
⟨267,0xda76c8b58e0e004001fc0f207103501780b004101f00f007003701900c4040005,10,0x858b2525282c3495d12b711361fa05a813cd⟩,
⟨5108,0x20903a00f00700320100074034005,5,0x7b051c0f4490d00d3⟩,
⟨5109,0x6c8b58e20807002000fe07102f016007c03b01b80c404001d,6,0x29885a20b844b2c9488adb⟩,
⟨5110,0x1bd6d916b1c4941fc080038017808003f81c40b003e01e00ec070031010007c03a005,21,0x108c17e02aa45df086f17c20f009fa04ad24344fd406984c811bc1ec88ca8ba2175a1e042bf0adb⟩,
⟨270,0xd91674329024a11804001ec0ea07003041780b70500160062028,63,0x28f82e105a225244b289f4120e24180390069045827e214549fb0bce02160cec5b203780afc2e805c58bf427be4fc83c093f3021c2b6c5d10bad23c64f349e4801e18081bd89e206710cec199c33f13a6276c4ee03b108b920ac416c80b05521e641d649e313ca279e173c3a807450e7023783d91195⟩,
⟨5096,0x1babcd165204941fc0b004001fc0e005e02c0140099048822c10006102c00f807803b01c00a404001f,13,0xd5525d8285898185be0a2015f89f08bf50f6446546ad8d51⟩,
⟨5107,0xdebec8b34424a11804001fc0f607883a81c00c105e02e0140092043016007c03b01880a403e005,53,0xb7d2054052050b014b00a42cc85868622177c04a4093006320e025589f7055b179c04a85b20ba027d02eb48f193c927882b046020c10183c4e389cd13a60ec638a89e513cf0ea01d143d9119506760d989db086e2472499494b010724241ce02e788de⟩,
⟨5110,0x12503a81820bf05e02dc14009d04c8258122087,6,0x97b0d4a19d04fc46300c51⟩,
⟨5111,0xd6403c41d40ba05802b81580a0048823010e04c,8,0x1c20318c4d412e9278835107f30c60⟩,
⟨5112,0x6c8b58e11e07f03f01c007c039017407c037010007c03a01a,7,0xff4213057e17c814d056d8ba2⟩,
⟨5107,0x37afb22cd1092846010007b03c41d40e006082fc1780b705002480b003b01880a403e005,61,0x17721c4372880792e9134040c48150c63200038404d513f827ee42305530bbe155201e81680be107b40f581e0028e0964034c264051527ec31449f98107244c487c909135327104e389d310540ec622e482b105b202c4f3c2e787450e70203040407b2232a0cec1b308de276c007c08e0781⟩,
⟨5111,0x37adba9d90899c46010007f03d81e40f107503801820bc05d02dc100072030816008203e01e00ec070029010007c03a005,17,0x51610de2fc083193ee179c04089cd07b20f022d985b20ba027be21b82bf0bf4⟩,
⟨100,0x1b4ed90eb234db9a207883801820bc050026412c09104582000c205e02c00e006e0310148080038005,28,0xc44049810e1261246a052494909a80b7c25587080a161a2a01906aa8ce825d84bd898193020a201d8c9e513c41ab635446a90515⟩,
⟨100,0x6f5b6459a213388c02000fe07b03c41d40e006082f01740b7050025812408602c010407c03b01880a403e005,39,0x418c9f70bf0179c1a541dc00d2020e116003213f70afc2d905fa0ba017442eb48f193c927882b046020c10183c4e6871513cf0b9e1d403a287380f641a0433f833b06cc4ed843713df⟩,
⟨5111,0x6f5b645ac713388c02000fe07b03c41d40e006082f01740b7040016008203e01e00ec070029010007c03a005,6,0x9fb8adb17442eb48f193cd⟩,
⟨5092,0x6f5b6459a212508c02000fe07b03c41d40e006082f01740b7056828013209104382000c005801f00f0076038014807c03a005,26,0x9f20bbe17e041c083193ee179c04085fa0b6416cc2e8c5d00adf157a2b609cd105411bc1ec88ca811c10dc1e049ef80d3⟩,
⟨257,0x37adac612503f81c00a804e01f80e406101f00f0076038010007c03a005,16,0x14fe040425692be244048841fe84260af029505258bf40f6446543c084c8⟩,
⟨1370,0x369db2004001fc0f207202f016008203e01e00ec07003701900c4052024010007c034014,12,0x24400ff495b04260ab428745928a42079e1580400086e⟩,
⟨5113,0x37adba90fe04001e80f105681840ba01d,4,0x17e0401029b8aa9⟩,
⟨5114,0x38010006102f01700b00410100074034014,4,0x243c4a541e005c2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5115,0x358c23008003f81e20b005702b414c0a004b0244110087030817403a006,18,0xbb90e21b94403c97489a0206240a863190001b1038404d5052f15524d4c9c4138e⟩,
⟨5092,0x1bd6d91668849423008003d81e20ea070030417e0bc05b82c01500a004c824410e08002c00f0076038014808003e005,29,0xba6020212b02bf121927f40f009fd93e41fcc4f109e493f701a6132028a93f618a222e482b105b202c237840608080f64465400f8781⟩,
⟨5115,0xdd56c8846010007b03d01e20ea07002e00f0060,6,0x83813ee179c2b7c56c139a⟩,
⟨5116,0x6eab645ac711804001ec0f407883a8170078,6,0x83813ee179c478c9e6939a⟩,
⟨5117,0x375023008003d81e80f107502e00f0072,6,0x83813ee23cc2f445d1939a⟩,
⟨100,0x36459a212508c02000f607883a81c00c105f82f016e0a805002480b003b01880a403e005,55,0x26bc2830a3e0b7c170834a857e17e84ff49fd80ea177c4a4895d123607a24a181ff80bc241c4840907920d2418106c06901070d4411609f2006427be4fcc3c0886e20a81d8c45c905620b638a82e787500e8a1ce040407b2232a1a0433f833b06cc23789db011c⟩,
⟨234,0xdebeb235379a212503c41d40c105f82f016e0b0056828012c09104381840b003c01c00a4040005,6,0x28a93f027ec041c90f9212⟩,
⟨5092,0x20504001fc0bc03e01d00b805800a,3,0x227813512ca⟩,
⟨100,0x1b22cd1092846010007b03c41d40e006082fc1780b7054028012405801880a403e005,47,0x31c1fc0a16020e16f8906129024324f902bf0bf401d430106af8adb17442eb436a93c90e0a4f1042e873d00c81d8c45c905620b6405871513c627944f3c2e787500e8a1ce040407b2232a1a0433f833b06cc23789db006a⟩,
⟨199,0x36459a212507f02c010007f03c01c00bc0580280132092048821810007002c00f807803b01c00a404001f,9,0xb8b27924fa09e20ac11808304071513b6⟩,
⟨5088,0x6f5f6459a212507f02000f007503801820bf05e02dc1600a0049024410007002c00f0076038014808003e005,44,0x7fa10982bf0a1d15be2e305f20b5a173e479c8460b5c177c04585548aa617c24f781ed03d607860f0025913e001a6132028a93f6018e041c94b1226243e484845c905b11bc20203d9119502381e045af086e⟩,
⟨1370,0xdeb6def69db20d6366884941fc08003a81c00c105f82f016e0a004c821c0b003b01880a403e005,43,0x400484591e913542fc05ce852f153e2aa42ad13fa01a6132028a93f618a222e42e787500e8a1ce040407b2232a0cec1b308de276c04703c093df1fcc4f109e49056202c15f856f8bf4173e479c5d9905b⟩,
⟨1370,0x1b22cd1092846010007b03c01d40e006082fc1780b705002480b003b01880a403e005,59,0x25744ac016320ce16f816b11e917e04a488fc9220173a1a54907120c0770106c069010708b015682bf0adf17182fd06080b5a173e4f108f38bb327922d705c593de27be4f805af086e27344e9882a07631172416c2e787500e8a1ce03d911950d0219fc34b033b06cc23789db001f⟩,
⟨100,0xd91668849423008003d81d40e006082fc1780b7054028012405801880a403e005,56,0x200241dc4d40bf1135e2a786288b580b7c1708083857e0a1a4b4095e1296242430102b98bf527be357c5c58adb279a1b549e487052788217439e855a00c84e809d308b920ac416c80b0e2a278c4f289e785cf0ea01ce040407b2232a1a0433f869606760d9846f13b6⟩,
⟨1370,0x1bd7d916c874db9a2ca4092846010007f03d81e20ea07002f01700b0050026412208b04001a80c205801f00f0076038014808003e007,28,0x4000630353860512ac2c4c2ad91b0179c4ff034f8b6423ba4fa09cd13a627944f3c46f01ad0f6446548f193c9278848e494b12bc⟩,
⟨5096,0xcd1046013008b02c00a403e007,3,0x6240fb8458⟩,
⟨199,0x1bd7d91668849423008003f81ec0ea07002f01700b0050024812208b04302000e005801f00f0076038014808003e007,15,0x156806393e8252c48489d30e2a276c30786080b6c278c4f289e78ac1⟩,
⟨1370,0xd916b1c1c008003f81840b003e01d80e006e029010007c03a007,13,0x5340fe217080d592902484488091103fd0990068c3c0857e⟩,
⟨5107,0xd6469b73440f107003041780b0050026412c091045821810006102f016004c02000f807002c007,23,0x6000ca01b5252a27702df09561c24285868a82521aaa33a097612f626064c0828813ca1ab635449e20515⟩,
⟨100,0x36459d012508c02000f607503041780b705002480b0031,69,0x8a10dfe137c0ca07ff07fa0b580d592a324404900965120c27d04fcc2ad057e17162fd09ef80c70f0221745d10bad0e0a4f2436a93c41abe068c0d68ac118200078005001d00c80cec34b03660cfe1a0408708080f641ce03a287500b9e465446f10540ec61d8845c905620b640582a90f320eb238a89db13b8278c4f289e78040⟩,
⟨199,0x1bd7d7a6b234db97611807043300fe07b03c81c00da06082f016e0a004e826412408703901a80c2058010007c01c005,28,0xafa2ba02de05bd1e362aa44d40d6f00e80b400df038406763144129095619d032247420c9d27944c049988ba227924f109029296⟩,
⟨270,0xdebec8b4db9d012586683200e005d02c015a0a8050026010e05801c008003e005,31,0x26d84d405bc18ea28584ab0c27084601841290a1b06760ed0027810501604ed89e513cf097a3ba4549118215b64f249e21212252c034822c13b8⟩,
⟨948,0x11806d81ec0f207502e016e0ad052825810e036,5,0xcbe23421e887bd0f7d⟩,
⟨5096,0x6f5f6459fecbb08c04421b607f03d81d40e005e02e016e0ad054027412008702d016007403601880a004802000f806c032005,31,0x2ba45f88bf5171640048000d740768364c4d40035143610ec0ee01d7010e017019e033b075e1d8c9e313ca279e478c56d93c9278819f890900d2⟩,
⟨5107,0x1ac8d4d86402300b00500244118087030817c0b002000f806c032014,7,0x33501290c6903ae27702118576⟩,
⟨199,0xdebec8b3a024b118070436c19807b03a81c00c105e02dc14009202c00c4050020,69,0xc6518da1e887460d6f155210ec2de02d627e628586318d8527d0182808700d2027e116006390540ec622e482d84bd1504460854905150a3a15487990c04003c38a89db13b82780217497d130126624bb499a066705fa18fc37b0d442660415880b07591ab63ba49e313ca279e21ec8f18bad15b64f249e2067e0ec448489131296⟩,
⟨270,0x19d012586601820b704e821c0c2021,9,0xce818a2327419d845806c011c89db13b8⟩,
⟨3173,0x3755b22d7a69b72ec1c10cc03a81c00da06082dc14009d04c824811407f03501780b0020,28,0x24c2016494912900b7c0e1019d8ae718a209484ab0bc319d0322469b8c9d20a84f289e78c04003c38a85d68adb23ba478c9e493c4⟩,
⟨5096,0xdd56def539a6dcd108c044a16008003d81e40ea070036817009804902000fe06102f01680b003e0188080022005,10,0x4ab0e1e070829f42df00a4279a47749e493c4⟩,
⟨5115,0x6f5b6f7b22d6388c02000f607883a81b40b804081fc0c205a,9,0x11e917e04ff053e8ae915ce2e885d693df⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨828,0x37adb22cff668846022508003d81d40e006d02e015009804902400fe05e02d016007c03a01880a0040005,39,0x28f41f0014a17e028c84ab11e922c02ef870f129227f829f49f400a427f62e3019e033b075e4ed85410ba2175a2b6c5b313cd0cce4f189e513cf23ba4f7c8f193c9278819f80690458⟩,
⟨5096,0x1af4d6388c04421b607b03c81d40e005e02e016e0ad046021c10007f03901b80d406102c014008003e01880a004001f00c805002000e,26,0x4ff0b7d167835d03c603b4077a107021d832405ac228016d923d25584ae090712b024404b289499292252016f83b1857e⟩,
⟨199,0x36459d011804001ec0ea06082f016e0a00490160062028,72,0x17184fec57293e8142c318c6c2838f0678034822c0c650afc47745fa13df018e04385b30adb17442eb48f193cd27921c2c17e93c40c7e199c33f07621172416c0200a821524145428e85521e64301000f0e2a276c4ee099893c010ba21ec9e313ca279e4bd899308cd23044bb499a06f61a884cc0467890d20a81d8c82b10160eb2356c7748064⟩,
⟨828,0xdeb86701c00bc050027412808003081600a002000f806c022008,9,0x2d01ade06f855482f70b7a16f89029296⟩,
⟨3173,0xdebec8b58e1c107f03681b20b8050026412408704081840be05802480a404001f00d8044010005,7,0x1aa85e1803217ea0bdc5558384⟩,
⟨2205,0x6f5f6459760e086601fc0ea07003681820bc05b82b414009d04c824811405a02c00f8074031014808003e01b,52,0x113a2d904a10b0d17382f0c50d82170d501aa84db0149016626a06c98d6f155216f0632833c00a40e106458adb175a478c9e693c912ac4f1035f036406763484628825219d03a1069b8c9d20a84f289e78c04003c38a898093310dec499494b12d0⟩,
⟨2205,0x37afb22cd107043300fe07503801b40c105e02dc15a0a004e824811405a02c00f8074031014808003e01b,8,0x8e8041c22c089d003c38a89db1212⟩,
⟨3173,0x6601820b704e8264122087,3,0x33a06288c9d⟩,
⟨2205,0x1bd7d9167404961c10cc03f81d40e006082f01740b7056828012405801f00c405201f,29,0x1d808e80180069045818ca0cec1b4885c27884f2456d810e0842227490904bd10f62a488c105150a3a301000f0d5b1dd238a89db13b8⟩,
⟨5096,0x6f5b6459d012587043300fe070030416e0a004c82480b003e01880b005201f,39,0x4a409f205be15ce15f81c2010e17e82f0c56d8ba2175a4f244ab13c40d7c0d90690833b19d0319469b8c9d20a84f289e7887b230409dc25e85150a3a30106ad8ee91c544ed89dc13df⟩,
⟨5115,0xdeb6c8846020508003f81ec0ea070036817005a01f00e806202c014807c02200a,18,0x9f213fb0afc2fd059c8b8b15b62e889e693c9167a2da89e2026a0d7c0d901b393df⟩,
⟨5117,0x6eab64421d10287c032012808003a81c00ba050024411408703000e807003101600a4048008,19,0x2bfc35406a712b0080062f062817181af83490b7627882e809e48adf157a2b6056d8763⟩,
⟨5118,0xdeb6c8b58e2300b004001fc0f6075038016e06102c014004001f,18,0x83193ee17e02f385c60ae915ce2b942df057e17e847745d10bad23c64f349cd13df⟩,
⟨5119,0x1bd6d6303f81d40e005401840be01f,10,0x5d98b6414964f745fa05780afc2dd89e213c9⟩,
⟨918,0xdeb6c88460214104858025011e08003f81ec0ea07002dc15006102c014008003e01d00c4058029012008003e01c00c8050024008,21,0xa29163828f85a983d1072c13f420d8a9c05ac16f02df13ff04000bf431406be27884f249ff0474⟩,
⟨64,0x1b22ce808c02000f607503041780b705002480b0031,63,0x4381cb13fd142c318c6c2833b27f64a4891b1220241c4840907920d2418076823a006001a411609f413df113a047006386f625da351097b1334266000786020515119a233c6ad82770a3a4608549087b121a3ba425e806400804e381d790540ec61d8845c905620b640582a90f320eb238a89db13b8⟩,
⟨100,0x6eac4941fc08003f817803e01e00ec070037010007c03a005,10,0x1eb007b177c0a389f584c80ef4487c9ef80d3⟩,
⟨199,0x6c8c1d408003f81e40e206a02f016007c038,6,0x44e082e25784b409ef93d8⟩,
⟨918,0x19a2ca404601780b005002440b003801b808003e019,12,0x25d8335098182521aa435441f601f0003c0ee420d80e4⟩,
⟨2205,0x47007602000f807402800c,2,0x264028e⟩,
⟨5096,0x36460fe07502000f205802080e006e029,5,0x6a10f724af09ef93d8⟩,
⟨5099,0x6c8c4940fe07502000f205801f00e005201f,11,0x29805a206b40d5815b041d0bf525784f7c9ec08de⟩,
⟨5115,0xdd4e9b334424a11804001fc0f107503901c20bc05c02c015a0a004c824c12208003c816007c03c01d80dc05201f,29,0x51b17e02fd028812b825784c1034f8e7016c836647bd91561cc440a87f907f91c284e3846f0e5c1c6e38ac72a8e6617a846847300b76⟩,
⟨5115,0xd36668849423008003f81d40e407082f01700b0056828013209304882000f2072038016007c03c01d80dc05201f,13,0x13df25782e8034f8b8c16b84fec46f0ba11cc02e8c7330b76⟩,
⟨4094,0x12508c02000fe07c03d81e40f107503901c20da06a02f01700b705902c015c0ad050027813209604a024410c036,30,0x4ed89fb1f403e8857b0c080f44399c6b4132525ce4be09768e6d1ce03ff86cc8f7b200045588150ff21c284d349ac938e2764468457007b2⟩,
⟨5117,0x1b2107903c01d40e404001e40e40700350160070029,10,0x95e083627be2c943578ba016262e305ae0ba1⟩,
⟨4094,0x69b334424a11804001fc0f607883a81c80e105e02e016e0b005702b41500a004f024c12208003c81c80e005801f00f007601f,28,0x1ffc4fec5fe9026181035a066b92e725b64bb47380d991ef645588150ff21c284e3872e0c8c1cbc38ac7168e5517a84684730067e⟩,
⟨5115,0xdd589283f810007f02f011407901f00f007603801b80c805202000f807402400a,7,0x6ac0018800248c01905fa93df⟩,
⟨258,0x6def58c24a11804001fc0f107503801820bc05d02a012608003c81c80c205801f00f0076038010007c03a012,27,0xff40d1922027fe000c95b12bc02041a7c5b20e6227f613209d308de1aae39805d18e6616ec0a1033f13c427921e043d91195⟩,
⟨258,0xd91674049423007b03a81820bc05b82800b0031,62,0x207041b037811601130e3325ec4c086f1051502041ec83c08ac9232a3ff89fe833a0e9a0de87f306910cfc0a105bb13c216724f105a293c923422f505d18c041750398c7238bc51ccc39806ab8c8c00801ce03a287501218173c46f10540ec60ec49db13b80ec422e480b105620b615487990759⟩,
⟨2761,0x6c8b4da0fe07e03e01e00ea07082dc14009904382000f207003501680b0038,30,0x6270a44195631607698a1b12ac29705aa8826107620b05898bb8257846a05f88bf527be20dc5ae0b8b27944f3c9e68ba123c62eb49e493c4⟩,
⟨4094,0x2020e106d03041780b705802b414009d04d8264122087,13,0x11421ade309c976130125f44bdc97a92f418a236146328e84⟩,
⟨5120,0xd7a6b2353623007b038413209604381fc0be01f,9,0xea3199a3b6052709dc0af215dc55a13c9⟩,
⟨5121,0x1b22d36e7f846010107f03d81d40e106d03041780b705682a014009d04d826410e07903501680b003e01880bc03e005,43,0x2a901f205f6029e286c4248a5c161a2284450089c28004b4095e084c0c14210c1f98bf117ea4f7c5648b5c17160e547ff0c9d0ec64f3c1d88d5b15042fe485890af21601c2c9e68ba123c62eb49e493c4⟩,
⟨5122,0x1b22d63e7fb3a024b07802a013009002c00e006202f,14,0x9ef9212171602c01ca833b076200787150e37276c4ee06ad8ee9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5123,0x3645a6d12587201fc0fc07c03c01d40e106d024410e08003c81c00d405a02c007c032014,28,0x1a0e2b547060ccc12ac2d5412908261058076858992bc242446a09ef883716b82e2c9e513cf15f64f345d091e3175a4f249e2047f⟩,
⟨5124,0x3757b22d36892c3900fe07e03841b409104382000f205a02c007c032005,27,0x33246838ad51c1829384ab0a5c16aa0184129083b105807685dc12bc24242fc45fa93df27944f3c5410afb27924f1023f80d2⟩,
⟨5125,0x33459480bf04601780b0050024410007f03c81b80b003e01b807c036019,5,0x8a009a620001cb047f⟩,
⟨5126,0xda76c8446020907b03c81d40d005e02e016e0b0056828012208c04382000fe07903a01b80d005802200f8070036012007c036017,11,0x17e05be8b0d18c42d7c1da042308764c909748c63⟩,
⟨5121,0x36459d011803d81d40e106082f016e0a003c8160062028,83,0x17e05900b0d16be134c1d99406280a38304ab006200cc01840ed0bb824204b285f80bf425744adc95b12bc10582d405b20ba02808500c6c2940201a411fc22c140120a81d8c9a388b920b612f454911820a2a14742a90f3227802fe400f0c041c544ed89dc0d5b216242bc85800401c6e3ba432b06760e161c1433e901610ba21ec08110560eb24f189e513cf279a2e885d691e327924f1033f0762⟩,
⟨5122,0x37afb4ed9087201b00d0064822010e07d0388198088024,8,0x16aa17f46838b20164e33305868b32⟩,
⟨5125,0xdebed3b645a6d0e403841b40bc05802b4140091046021c0fa0710300064012005,20,0x1a0846a486b8c621ef42c4c58c940215aa38304ab006200cc018412913ca279e4f349e493c4⟩,
⟨5126,0x4cc24b07d03841a2091,4,0x223444b87078e11⟩,
⟨5127,0x1b22d4d88c02f80f607503401780b805b82c015a0a004e824410e08003e81d00b403c01b007c032017,25,0xcbe23421e887ff8e8c135035bc4db8aa911082df46310a1b0768107021d93cf23c64f2499212e926024ba86318d85⟩,
⟨5128,0xdebed3b645ac703f81f40ee07102d0124032005,9,0xa1b01fe29644a28977161a05509e69265⟩,
⟨5129,0x369db22d6389984961c80e203e81b00d006482f01600ad050024411808703f81dc0c805a,10,0x6438a441ffe286c6310a591ef42c3458993cd⟩,
⟨5121,0x1b22ce808c01ec0ea07083041780b70500160062028,93,0xd01125c3330a0111a116322ca4a048ad518a62558a0408a009a6075ca0394060f6411e4426060a10860768a0280d208b03ff86c292d0259248481ca8b6417e22fd49ef8b5817382e6ca008b6623c62eb49e693c90e164f1038286760cac19f833e90540ec60ec499d93470ec422e480b04bd1524145428e85521e644f0042e887b278c4f289e78bf9003c301071513b62770356c85790b015f641e085880401c6e3ba48c1010220ac4e8082d8759⟩,
⟨5120,0x1b22ce8092c4600fe07e03e01ec0f0075038416e0a004001e40b003e01880a403e011,30,0x44f140015920db005812d024242fd49ef8b8b27924f1035f036306c80d9c9e7887b15042a488c1001e180838a871b93b62770356c77486a6⟩,
⟨2761,0xd9104041fc0ea07083681820bc05d02dc1600ae0500274136099048821c0f207003501680b0038,7,0x3f985648ffe17f242c485790b0⟩,
⟨2761,0x36459a212587202020fe07503841b40c105e02e816e0ae054028012207903801a80b405801d00c405201f,32,0xa218a00788708257448d842e1210241e4830a0181da01a4018022c0ac90ec6145428e8bf9180842c485790b0023800787150e37276c356c77486a6⟩,
⟨2761,0x1b22cd1092c39010107f03a81c20da06082f01740b705702a014009103c81c00b405801d00c405201f,29,0x140408b02e2c7ff13c90daa4f103828b760e301bc856487630a2a147442e93c627944f3c5fc801e180838a871b93b61ab63ba485890af⟩,
⟨2761,0x1b22ce808c01ec0ea07083041780b705001e40b0031,54,0xed121001a4018095d045810583ff89e486d527881c1434906800d041ad4564833b28001a983b193470ec422e480b105b1524460828a851d0aa43cc842e887b20ac1d649e313ca279e2fe400f0c041c544ed89dc0d5b216242bc85800401c6e3ba40811401⟩,
⟨5120,0xd9103e01e007801d00c4052011,11,0x2e705c611e3175a4f349e493c40d7c0d8c1b20367⟩,
⟨4094,0x8083a81c20da06082f01740b705802b814009d04d8264122087,5,0x12f61a8c31947ff0d5b⟩,
⟨2761,0xd9167404600f607503841820bc05b82800b0031,37,0x1da01a4018023a04581ffc0ceca00121227be1cf85649401216042bc3b18762202c4158549118210f6145428e85521e641d64020001e180838a871b93b62770356c7748102⟩,
⟨5121,0xdd5892c1fc0fc07d0380100079030816003e011,13,0x9df13560e2c4d785c20b7c1ec82bf12960ff42fd49ef8354⟩,
⟨5123,0x369daf4d6388742f00f607883a01c00da06c032414c09e04b021c10007903a0160070037,8,0x1d2e293866607f0166420ec41893cd⟩,
⟨5123,0x6d3b5e9ac711088742f00f607883a01c00da06c032417e0bc05c02dc15a09e04b025010e08003c8160070037,9,0xf7a162639b45928bbe2806203040793cd⟩,
⟨5123,0xda76c8b4da2300bc03f81f80fa07b03c41c00da05f82f01700b7056828013c09904a024810e08003c81680b0038,28,0x218e46907138ccc1992331868390fc0f64500c70b12f525e8339062c095612f82d5441613ca279e4d1c54113cd23c64f249e20c9d⟩,
⟨5124,0x6ea73a017907f02dc13c08003c81b80c203e010006001c006,13,0xa5c02d0228016d82d70afc481891012ca17e84ad895e0552⟩,
⟨5125,0x6f5f69db2103c81840b0049010004401c005,6,0x18805e070825f09029265⟩,
⟨5129,0x1b4ed9089984600fa07903c41d40da06482e014009904b0250124087,15,0x431c8d20e27199833246630d071c2c442097a92f419c843f062c1347⟩,
⟨5124,0x1b4ed9169b73a023007f03f01f40f607883a81c00da05f82f01700b7056828013c09d04c824810e08003c81b80c205a02c004401c005,35,0xf7c0a50a3d2522286c1c38a5c17e02fd0530140512f82558a0487b20f9621301f994032808327474204a927944f3c45c801f279a2e885d691e327924f101aa0552⟩,
⟨173,0x6c8b3a023007b03c41d40c105e02dc14007902c00c4050011,55,0x2b4043847f08b050105b20ba0280241e085a90542740416c25e8a922304145428e85521e642fe4020001e180838a871b93b62770356c774867605fa1c2c382867d202c217482b0759175a478c56c8ac916cc4f349e493c40cfc19589e313ca279e1d8843d8102⟩,
⟨173,0x36459d011803d81d40c105e02dc14009003c8160062028,74,0x6b793011b264bd44d40ce4155226bc62c0e84087617082df095608b00b5c2bf1405010e4a589130bf527be2e2c5ae00ad06a80e5419d9054076222e482d84bd1524145428e85521e644f005fc8040003c30107150e37276c4ee06ad8ee90cac19d817e87050cfa405842e887b20ac1d649e313ca279e4f3456c8ac902042e848f18bad27924f1033f0762⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5124,0x1a9cd36e7404961fa0bc04041e40f1075030416e0b0056828013a09904881e40d4058,22,0x4ab07eb1c1a1ec86138c3125d84be897b92f418a231948c10c041c5438dc9db13b81ab63ba49e493c4⟩,
⟨5124,0xd9169b73a024b0fd04041e20ea070030416e0ad05002440f206a02c00c405001f,51,0x13f41e88a3d1484170850d84230ef0018808283b301c8076c069046508fe1160a0212942570483891f123c247648e81920b960ec64f289e784bd121a2a4843d85150a3a2fe400f0e2a1c6e4ed89dc0d5b1dd21bd85d691e315b24f249e2038f⟩,
⟨5125,0x364424b11803f81fa0f607803801b40c105e02dc1600ad054028013c09d04c824410e028,29,0xea31da443b8795067818e031a478e8f1b184e33506b792ec26024be897b92f525e831446328c9d1d084f189e513cf26bc4dc07748d85⟩,
⟨5130,0x6eaf591a9b11803f81fa0f607903a81c00bc05c02dc1600ad050024411808704001840b003801b007c032014,19,0xed0631132420024ba44d40c63135e285821d85c20b7c0ecc2bf129624242fd49ef8465⟩,
⟨5131,0x37afaf4d6382000f206802c0080032014,5,0x43407664af0909047f⟩,
⟨173,0x1b22ce808c01ec0ea06082f016e0a003c8160062028,75,0x1e141ec03cd09fa4adc41b011f164a2c3444d857e17e8502c5a80b6417402e2ca0503b801a4119423f8458280a2fcc8ca14041b0a02b456c91e317442eb49e693c90dec4f1033b06560cfc41503b193c627944f3c9d013b10ec422e480b105620b6243443d85150a3a1548799075915042a488c10bf9008000786020e2a1c6e4ed89dc0d5b1dd204085648bd4⟩,
⟨5123,0xdbe6c884600fe07e03e81ec0f107503801b40bf05e02e016e0ad0500278132094049021c10007903501680b003a01c00b805800a,5,0x1403256c2d9013506be⟩,
⟨5124,0x37afb22d3687201fc0fc07003681780b80500274132096049021c10007903081680b002900f806c022008,24,0x19902770683838b142c0cf070b130125ea339062c09560d542d5441612bc27944f3c3530e8423c64f249e20354⟩,
⟨5123,0xd91690049623007f03f01f40f607883a81c00da05f82f01700b7057028013c09d04c821c10007902d0160074031014807c022005,38,0x50d8a5c147a20ec54a92b625864f905dc057e17e02fd0a020b6b16ce500c5d0140115b2478c5d10bad27924f1035f036800ba0d8c1b21347117209dc25e8e371dd21a987420c9d⟩,
⟨5123,0xd9165d849623008083d81e20ea07003681820bf05e02dc14009d04c81e40b405801d00c405201f,50,0x7bd11a01ae83e408af914a2290452c6380c6d222e35bc6138cd418f4361497613011a884be897c12f725ea4bd06288c650676500c74210540ec64da880b0f3210ba4f189e513cf17f200786020e2a1c6e356c7749078216a41589d0105b⟩,
⟨597,0x6c8b3fc24b08c84041c00c105401680b003a01c00c4052011,16,0x4aa2b649e493c40d7c0d8c1b203b104ee12f4909120c2588483495d1210⟩,
⟨241,0x6c8b34424b11804041ec0f107503801b40c105f82f016e0a805001e40b405801d00c405201f,41,0xf127882c949e48836064e0ca012a883a257448f491b13df2420483c906121203b403480300458280642d448685150a3a4f0042e9056278c4f289e78bf9023800787150e37276c356c77486a6⟩,
⟨1390,0xd916b1c1fc0f007502000f206102c00f8074031014807c02200a,19,0x2ca458093fd04d815b844e057e25a04af05fa93df17160d8c1b203670d4c4f345d691e3⟩,
⟨1390,0x1b22d63e5d849623007f03f41ec0f007503801b40c105e02e816e0ae050027813a09904001e40b003e01d00c405201f,38,0x7518e16229a43b87950f1d1e3631c06348d6f184e33506c292ec2602351097d12f725ea4bd06288c65067615b856c91e30ec64d789b80277097a3a1064e8c041c5438dc6ad8ee9⟩,
⟨5123,0x11808841ec0f206f03681a80c9063026412c092,3,0x3a8c70b0e27⟩,
⟨1390,0xd9165d849623007f03f41ec0f007503801b40c105e02e816e0ae050027813a09904001e40b003e01d00c405201f,49,0x13df252c4f784fe057616b82b608f3940313bc43b87950a1618e031a478e8f1b1552309c66a0d6f25d84c0497d12f725ea4bd06c28c5118ca0cec1b4885c0d243f985bb13c4279215b864e8e840ec64d789b80c041c5438dc6ad8ee9⟩,
⟨173,0xd9167404600f607503041780b705001e40b0031,59,0x5c431a06380c502980100032810744ae891e9236245a0954908120f24180768069006008b015b88ca00f10d4c04700568bd427621d8845c901620b6243454911820a2a14742a90f322780217443d90560eb24f189e513cf17f2010000f801e1c5438dc9db13b81ab63ba40810ac9⟩,
⟨241,0xdd5ed3b645a6dce808c01fc0fa07883a81c00da05c02dc14009904a024810e08003e81b80c205801f007c02200e,16,0x28121ec84ab0881070e0d509e513cf279a478c9e493c417ea4a589ef8c9d⟩,
⟨241,0x1babda76c8b4db9d011803f81f40f107503801b40c105e02dc1600ad050027413609904001f40dc06102c00f803e00e,27,0x309c50b12ec25f427f097b92f4153c3144632833b01e232747421054279e30107150e37276c4ee06ad93c4252c4f7c2bf0bf5⟩,
⟨142,0x1b22d36e74049623008083f81e20ea07003041780ba05b82b414009e03c01b80d405801f00c405000e,47,0xe7891d041c147a0c9016b85c2011c119422c00f10afc4a589130b6417e22fd49ef8b9c179c41e085a10b5172c1d8c1d893a0121a2a488c105150a3a15485fc801e1c5438dc9db13b81ab63ba49e68bad23c62b649e493c4⟩,
⟨241,0x6c8b58f9fece804041fc0f007503801820a804f024011407803501840bc05a02c00f806202f,26,0x50d8a3d0872170816b8bf111404b4094b1226216e2fd49ef8b5817160d501ca833b07624ed89dc055217f20bf438593cd⟩,
⟨241,0x1b22ce808c01ec0ea06082f016e0a004c8160062028,97,0xf8f220e43b859909ca128a26084c70b6405ce0ba445011dd24cc49cc9650bf427be4a4094b09fc13b8404050b0c7018da31a45548c2719a835bc976130125f4465097c12f725ea4bd06c2940518a23194078857d193a3a103b1935e27104ec428a851d0aa42a08549118227802fe46020e2a276c4ee06ad93cd17442eb48f18ad927924f10047070b05fa1c1433e885d0cec405832b13c627944f3c43d867e0ec402b456480401c6e3ba4081105b1e64415845c8759⟩,
⟨917,0x3645ac7cff65d81e00e0054024011408002d016006202f00f806c032005,6,0x9ef8b8b010e0e5419d83b1⟩,
⟨1390,0x6eaf645ac7ce803f81f80e004f02000c205a02c00f803200e,13,0xa1b147a10702e102d70afc4a589130bf117ea4f7c2328552⟩,
⟨1405,0x37afaf4d6469b73440f907903a81c00b0050026012208704001c40c205801c007c036005,22,0x6840a0a142c44002df0cc912ac108c527006104a40ecc08281e127944f249e200d208ca11609091296⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5124,0x1b22d6385f02c00fe07e0380100071030817c0b405801e00c404001f,7,0x169450d8be40af015f85d10bad⟩,
⟨319,0x1bd7d9169b73a024b07f03f01f40f9075038016e0a80500260122080038816006201f,32,0x13be26ac4f189b20b7c5010421857d0f6404fc96492960ec64f3c25e8a821524460800f0c041c5438dc9db0d5b1dd2478c232845827702b649e493c4⟩,
⟨1405,0x4cc24b07d01c40c2051,4,0x13be26ac4f189b2⟩,
⟨5125,0x1b22d63e68841211804c01f40c205a02c00e003e005,10,0x1ef8a43147a286c033010503c203482328458⟩,
⟨319,0x1b22ce808c01f80f607503041780b70500160062028,81,0x112e1c1c26ac4d4087f280e2130421940505ae4838962122025244a4494805be0afa15f83d90bf017e804cc09f8b8b0adc41e08ca10540ec64e809d891820a2a14746020ba2175a119456c839508b003c4047070b05fa19d832b00ad20b622e49e493c40cfc1c1433e9016159200787150bf9008038dc9e0085d10f641589e313ca279e356c7748a92097a04082a90f320eb21d889db13b8⟩,
⟨142,0xd9167404600f607503041780b70500160062028,87,0x17f45898928133226a04ab0a1b15521d583aa89b212c2285820e05c20b7c0b5c426060a0afc4a589130b64281422045fa93df16b02e7039f10b7027e36141ca846501a41160078808e15b2478c5d693cd27921c2c17e93c40e0a19d832b067e0cfa41503b193530ec422e480b105b097a2a488c105150a3a154879913c010ba21ec82b0759278c4f289e78bf9008000786020e2a1c6e4ed89dc0d5b1dd2040856480ad⟩,
⟨241,0x3645af4d63e9b73a016007002e013209604382000fe07d030816003e011,19,0x254c6640a321350277062c0a3d07120e2c50b09560b8416f81c3835427944f3c2bf13c4⟩,
⟨241,0x1b22d7a6b1f4db9d00b003a81c00da06082f01740b705802b814009d04d826410007f03e81840b001f,24,0x142c309c4fe12ec1a884be854f12f725e83144632833b01e24f1082a13cf193a30107150e37276c4ee06ad857e⟩,
⟨319,0x3645ac7ce8092c1fc0fc07c03a81c00c105e02e816e0ae050026410007802c00c405201f,42,0x4fe0a161552309c6b792ec26024be897b92f525e836146288c6506760da442e0fe601e215f894b0bf117ea4f7c5e70ad9279a1d8c43d8a82152446086020e2a1c6e4ed86ad8ee91d08145428e93b8⟩,
⟨319,0x1b22ce808c01ec0f107503041780b705002640b0031,60,0x1ef446806ba0f9022be45288a4114b18e031b488b8c2719a831e86b792ec26024be897c12f725ea4bd06c28c5118ca0cec1b4885c1fcc4f109e4813f216842d43b1936a202c415882d918210f62fe40200c041c5438dc9db0d5b1dd22b24056808e1d08145428e81020aa43cc83ac93b8⟩,
⟨241,0x1babd916bd358fa6dce803f81f80ea07003681820bc05d02dc1600ae050027413609904001840b001f,5,0xf1252c2fc45fa93df⟩,
⟨917,0x1ba9d646a6f48197607f03801820bc05b82b814009d04c821c100071030816007c03a01880a403e00a,27,0x4f905fa1290252c27f02bb09dc18d22aa45050cd41ade4bb098092f725ea36146288c650daa0cec382868006ce1a083b18e84⟩,
⟨241,0x1b22d7a6b1f4db9d008083f81e00ea07003681820bc05d02dc15c0a004e826c132078030816007c03a01880a403e00a,23,0x42dc5ce00f117182e2c1ca93c40ec621749e313ca279e2fe46020e2a1c6e4ed89dc0d5b279a2e885d691e3⟩,
⟨241,0x3645ac7ce8092c2020fe07803a81c00c105e02e816e0ae05002640f005801f00c405201f,44,0x13f828585548c271ade4bb098092fa25ee4bd497a0d8518a231942bf129606762fd49ef8369171621703490fe601e22b643b1887b04ee12f45410a9223042fe46020e2a1c6e4ed86ad8ee91d08145428e93b8⟩,
⟨917,0x11803e41ec0de06b8318132096,2,0x7518ed9⟩,
⟨1390,0x6c882020fe07503801b40d606703040f007003701a80c005a028013c07c00e,14,0x4a108a005ce4b4093c89e717ea4f7c5280ab715b02af453c0bf9⟩,
⟨625,0x364424b11804041fc0fc07b03c01d40e006f03741b40d106703181820ba04c82580f007003701a80b405802780f803e00e,39,0x22803f8839e17e81ec85220b9f2234445c8f38bb313942d7013882e927bc499893992ca27be4a4094b09fc0aec15b81ca907823280ec49b513a0276209dc25e8bf916bc2aa450b112e⟩,
⟨241,0xd9167404600f607503041780b705002640b0031,66,0xa0191e621dc2d6078e8f1b216e09c44ef0f2a18e031a46138cd41ade4bb098092fa25ee4bd497a0d8518a2319419d870b05fa0da4384085c0d243f985bb13c4279203c409f8c9d1d081d8c9af13701172405882b105b1524460843d85150a3a15487990759008030107150e37276c4ee06ad8ee902042b24056808e⟩,
⟨131,0x6c8b3a024b08083f81e20e006082f01740ae05402800f005801880a403e019,59,0x28d074500820b8c4c047f304650afc4ba89e20adf15022fc05fa008327922f385e88327216842d45cb0763121a460828a851d17f23010906120d04aa4f0042e93c627944f3c43d8a9227be484891e927d241e4ae89081292241c076803000d2003c38a871b93b62770356c7748474⟩,
⟨307,0x37adb22d63e74049616008083f81f40f0070030415009803c016006201f,21,0x57d0b7c15f83d9046517e82e2c0998ad917442eb45fc801e1c5438dc9db0d5b1dd211609dc13df⟩,
⟨64,0x6c8b3a023007b03a81820bc05b82800b0031,74,0x20e039e05ae02089ff846517e02fd055b8b9f05fa479c5d9870816b82d7842e069216ec4f109e4813320f042dc39f008327bc4a4893e922027be0954907120f241a483090901da01a4018023a045801e202380568ac9003c2fe49e00e2a0080217471b8d5b10f646085490ee90204154882d8f3220ac405845c87590ec44e801d893c627944f3c9db13b8⟩,
⟨131,0xdbe6c87539a6dca406a02f00ea07402c014c099049021810007902c00e006e028,9,0x9561a401ef467c0b640ce22db060213c6⟩,
⟨142,0x1b7cd916b1f4db9760d406602f00fe07503841b40b7053028013208003c81680b004101f00f007003701880a004001f,18,0x39e055618ae31444ab0c411956020c5aa87f20ec64f189e513cf279a38a87318bd4⟩,
⟨131,0x1b7cd90ea734db9480d405e01e20ea058029813209204302000f205801d00e006e028,6,0x7f10b640cae020c5b613c6⟩,
⟨131,0x1bd7d916b1f4db9760d406601fc0fc07883a81c20da05b829814009904001e40b004101f00f007003701880a004001f,21,0x73c18ae314462080830ecc02383bc92bc0ec64f189e513cf279a2e885d68e2a1cc647743fd11e3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨142,0x1a6ecd1083033819007883841780ba050026813208b03f81f408203e01e00dc06201f,9,0x85d06f2146c19d85101aac35443b193b6⟩,
⟨131,0x6c8b58fa6dcd108c41fc0fc07883a81c20da05e02e816e0ae053028013409904001e40b004101f00f007003701880a004001f,50,0x6c985100a2a26a004b83810e780cec02c8c5718a209484ab0c41195600786018d49011c2a08451856d24c4486896512b825724adc95b08000f842fc05fa008323ba1fe89e313ca279e4be49771305263a2e885d691e31c54398c9db13c4⟩,
⟨142,0x6f5f4dd9a20ce06401e20e105e02e814009a04c822c08203e01b80c404001f,16,0x5a6063c0d180080990025c42e8379067614406ab0d510ec64ed890f9226⟩,
⟨173,0x3645ac707083681b2099,3,0x453476b0ed8⟩,
⟨241,0x1b21d37668835019c0c803c81e20ea07082f01740b8053029014009a04c824810c078039010407c03701880a004001f,10,0x5b093df1ec002383388b6c18081d8c71513b6⟩,
⟨131,0x3645ac7d36e6884620fc07883a81c20da06082fc1780b705002640b004101b80c405001f,51,0x21bc5f80bf40958486490f84c80ef4025c19d873c18a2111c00e80f10a2a3a107458ceb1cce020c406080820a84f189e513cf276c4be49771305263a173c3a807450e701d2480b105620b612a49e68e6317442eb48f18ef51e64243497f80ad⟩,
⟨241,0xdeb86601c20d805c028013208b03080f807803b010007c03a011,13,0x3f91cce0efc21d8a9a05a60b600c78008012e489890f84c8⟩,
⟨258,0x17d03d017007c03c01d808003a01a,6,0x1df83f2243a12b096392c3⟩,
⟨307,0x3753a6ecd1067033019007f03f01e20e106c02f01740b8050026813208b040018408203e01e00c404001f,21,0x121d09600efc3c203f7110a040829b886f17e02fd007884c810ba0de419d85101aac35443b193b6⟩,
⟨319,0x3645ac7cd109284620fe07e03d81e20e106d02f01740b805b8280134099040010407c03c01b00c404001f,21,0x7a21d1831646488c41193a300c0998ae00f644f189e513cf25f24bb899493051cc62e885d680ad⟩,
⟨131,0x3645ac7ce804001f80f607883a81c20da06082f016e0a004c8160062028,28,0x18ae304033f0ceb0106202009f93b825f2173c3a807450e92415882d85521cc63bd4799090d119e4bfc7a3133500801d8c82a00ad⟩,
⟨319,0x6b1f4dd9a20d406703200f207883a81c20bc05d02e014c0a40500268132092043010407c03701880a004001f,13,0xb6423ba3f889ef8f60011c19c45b60c040ec64f3471513b6⟩,
⟨597,0x1ac7d37668849423108003f41e40f107503841b00bf05e02e81700b70570280134099049018008203e01880a004001f,28,0x26ea4e945681087224044986c08d78201035246288c60027e3a107458e9219d6399c40608080f642b803b192f925dc4c1498e92e2⟩,
⟨625,0x3645ac706d026412a08003081780b005001e008003a01a,9,0x1295243c16ec1df853414ba453474303f9⟩,
⟨1389,0xda76c8b58e23107403681b00bf05c02dc1600a9050026410007903081780b004901f00f007002000f8074034011,15,0x20a058992b81eec48887b003fd1d6810ec733827107084be498e93cd⟩,
⟨1390,0x4620e806c02fc16e0b00548280132088,5,0xeb419d633e097c931d⟩,
⟨241,0xd916b1f34423108003f81fa0f607883a81c20da05f82f01740b805b828013409904302000c205802080f807803801880a004001f,56,0x218039d08ae10871eec38989d113371ce23aa475b1399272c47a47338b60179c09c42b6838412ac34802b70fe216c815f88ee8bf427be03c4264085d06f20cec28806711aac35445b60c1018081d8c9e313ca279e4be49771305279a2e885d691e31c54398c9db00ad⟩,
⟨131,0x1b22d63e7402000f607883a81c20da06082f016e0a004c8160062028,39,0x1e887460c591922310464e80f110262bf012a8083015a3bd49e313ca279e4ee097c932925fe173c3a807450e701d2448688cf202c415882d85521e643d1899a80400ec6415073191e3⟩,
⟨59,0x6b1f5399a20d4067033019007903c41d40e105f82f01740b805b828013209204302000b004101f00f007003701880a004001f,44,0x5a6063c0d1922000104ad801d8826164a2f384ab0b131db434801290b641cce33908ee8f761d164f7c09f877a011c203040413cd18202db033884c810ba0de419d8d560ec64f182880d511ab6301071513b6⟩,
⟨142,0x37afb22d63838411606102d00f807803b010007c03a011,12,0x7de286c1df857815340b600c78008012e489890f84c8⟩,
⟨241,0x6f5b753b7bd3766883381980c803f81f80f207883841780ba05c028013208b040018408203e01e00c404001f,20,0x110a04085dd853710de2fc076d0133099021741bc833b1aac1d8c9db05101aa2356c9ef8bf4⟩,
⟨307,0x6f5b753b4ed916c8446210007e83d81e40f107083701b00d406402f01700b705802b01520a004c82580e4036,25,0x1120205c42fc9c60f6826704e909d18b85235a46903d407a21d163a487460e67278c4f289e792f926522e587f10bf3⟩,
⟨307,0x6f5b69db22d6388c42000fd07b03c41c20dc06c035017e0bc05c02dc1600a004c822c10c08003081780b003e01d80d805c028010007c03a011,41,0x1b602fc063c30f053400102c642dd809716264a40917921a1eec488091112211ec00ff475a043b02660e104ab0d2004a415b898e8ba2175a478c6080e631abe13207f113cd0ce24f189e513cf⟩,
⟨319,0x4620f607402e016e0b0054829812c036,5,0xf7d1ec01e88994931d⟩,
⟨625,0x1b4ed916c844620fd074036417e0bc05c02dc1600ac054829c132036,12,0x1a3a39c467911b11eec46903d40f9d278c4f289e7931d⟩,
⟨59,0x3645ac7cd1092846210007f03d81e20ea070836c17e0bc05d02e016e0a004c821810005802080f807803801880a004001f,47,0x347809f8cf804e204cc8be0fe201e22d902bf11dd17e84f7c0470ae00f6400ec42e837906e00cec2880b660ce235586a88d5f1ab62db06020763278c4f289e792f925dc4c1498e93cd17442eb48f18e2a1cc64ed88ad8a91⟩,
⟨142,0xcd106602380d805c028013209604380ec04001f,9,0x33b012e314428a8ceb089a4ed8254801d⟩,
⟨241,0xce03841b60bc0500274134099,3,0x39a478f0e84⟩,
⟨307,0x19760c804701e20e1058028013208701d808003e01d,9,0xe1419ae3144168033b113a025c069801d⟩,
⟨625,0xd402e016e0b005682a4132087,2,0x7ba0cad⟩,
⟨1389,0x1bd7dd4eb232ec19007f03f01e20e105b82b41500a004c821c10004101f00f006e031014008003e01d,28,0xa6026a01490be41b100b4016d0cd713b81c2c17e8e141870314431f873c0266034c3b193c62794007437b13c40cfc487c91312d0⟩,
⟨1366,0x6f5f645ac7cd1067033019007e03c41d40e106d830417e0bc05b82b41500a004c821c0b004101b80c405001f,36,0x10de2fc45fa8bce096415583bd04ef1db41cf0078844d27e214542b69054278c4ed82e787500e8a1ce03a4890d20b612a49e68ba2175a2a444ab067e19564f289e792bc⟩,
⟨1389,0xd646a6f2ec24a0ce066022010007e83c41c20db06082fc1780b7056828013a099043812404001f,19,0x2748898935413b84e840e002d01e083c0478182521adc0cec0788ce81d084fc464e9008⟩,
⟨1366,0x6f5f645ac7cd1067033019008003c41d40e106d830417e0bc05b82b41500a004c821c0b004101b80c405001f,39,0x14b44d402921436362016802d919ae277017e8e141870314431f873c0266034c28a856d0aac489890f92050ec64f189db05cf0e8a1d244868a91003a1bd89e209560cfc32ac9e513cf⟩,
⟨1390,0xcbb06401e20e1058028013208703d00f807803b019008003e01d,4,0x96048742640133⟩,
⟨1390,0xdeb6ea76439a2125067033019007f03f01e20e106d82f01700b0050026410e08002c00f807803b01c00dc04001f,17,0x12b70f8412b45e704ef1db403c422685150adc21bc5f813b609524f7c5fa077a⟩,
⟨597,0xdd56b1f4dd9a212508c42000fd07903c41d40e106d82fc1780ba05c02dc15c0a004d026412408704001800b004902080f807603801880a004001f,23,0x4ae03de921b179c04cc76d051504aa03c49db12ee260a4f343d90ae016c8477433382711a92318098e8763⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨597,0x37adac8d63e68846210007b03c81e20ea070836c1820bc05b828013209204381c80c005801d80c405001f,53,0x7bd25702e0c90093970ada4e8c25c8f0409de0954804056e276c4bb897f93050b9e1d403a287380e923cc882d8b9617444f104ab067e19564be45b313cd0f642b8048688cf16c847749ef866704e235246301056202c3d1899a931d0ec641509e313ca⟩,
⟨597,0x1b22d63e7402000f607883a81c20c105e02dc1400990300160062028,77,0x52d07be290895b814914361ef44d40553179c36202bb8eda19ae0fe04ee0ceb0a2a385061c0c5127e218fc39e025516c847745fa13df0aac1ec857013b625dc4c149e68e6317442eb48f18a91003a327437b0667278c4f104ab067e04e235246301016263a32ac01d80830aa43cc882d9056121a1d2439c07450ea0173c7a308cf0ec64cd49dc105425f201009e513cf⟩,
⟨1366,0x6f5f591a9bcd109283381980c804001e20e106d830417e0bc05b82c015a0a004c821c0c205802480ec04001f,33,0x138d26b040b84e90b5513b802cc0e009a81b320b401c20f0104a439a86b7033b01e233a074213f10a2a2bc457b0133011c499490f920520a84ed800e8c9d⟩,
⟨1390,0x6d3b6439760c803c41c20a004c821c10007f02f016009203e01d80d806202c014008003e01d,29,0x6ff1674228002b843905e20bb4116016806420b601fe923d24c24a8c90312202594487090d9219099004cc3b184a9172c007c00e870e⟩,
⟨1366,0x6ea7591ac7d4de6883381980c804001e40f107503841b60c105f82f016e0ad050026410e06a030816009204101d80c405001f,40,0x104215b495d120424c64990059897c179c26a01c20eda1cd40cec2268e8427e214542b70b640afc47745fa13df0aac41503b193b60b9e1d4039c0749121a416c25493cd003a1bd84098afc⟩,
⟨59,0xd916b1f3a010007b03c41d40e106082f016e0a004c8160062028,53,0x7a21d1831b461d8cdd1c28314439e055610262bf012a89562788199c33f02711a9232ac64e8c600076020c8f18ba2175a4f189e513cf276c4ee097c92ee26524c1498e85cf0ea01d1439c0749121a233c80b105620b615487990f46266a01003b19054⟩,
⟨131,0x6a02f00f207503901700b705802b415208003c81d00e406a02c0124082038,7,0x3e187cb8b5515fa20c44728826⟩,
⟨59,0x6c8b3a010007b03c41d40e106082f016e0a004c8160062028,41,0xf971f0c46907f10b641cc44f7c95e0083177c25607388e301750391c5e28e601caa38ac6080c1e04e23dd07f3067e16ec4f109e4803b25f24c743a80738119e405882b0f46266a01003b19054⟩,
⟨597,0x1bd7d6465d83200f107083301900b0050026410e02e01600a404001f00e8050018005,11,0xa40a48063135025589e206be0266487c9e5011c⟩,
⟨307,0x1b7cd90e5d83200f107503841600a004c821c10007902c0104076037014808003e01d,6,0x95c069f24362d90099886e⟩,
⟨307,0x1b22d63e6884620f607883a81c20c105f82f016e0b0050026412208002c010407c02e01600a404001f,57,0x2402924b2c03189a8114625589e202650d7c04cc4000bce23ba2fd09ef82550f4431b476d0e8c1b100b4066e8ceb1876145408e006a18c60fe062893f11956327400f0c031c54478c5d10bad1cc64f3482a13ca279e4ed897c9329121a416c70a0d491aac4bb882b1016⟩,
⟨597,0xdebec8b6420fe075039012608003c81a80d0058024810407c03c01d80e004001d,16,0x14b82fd450c8ba007862d90521078407ee2c4c4728a60104c4af07300ba8⟩,
⟨5,0x1b22d4d674036c19c0cc04001fc0f607503841780b805b82b4140099048821810005802080f807803b01c00a404001f,36,0xa4fd00d6877a0f4418f0100123625724adc59288260c0a2c4c5b20e6227be095426406aa0a2a25606f10e30044c391c5e28e551c5a304060f13b627702dd814213c4⟩,
⟨59,0x36459d008003d81e20ea07083041780b705002640b0031,53,0x149004a26a890d80631b100b40060051512b0047063183f818a24fc4655801d000a1a449e213c9026635246ab0e1406760d9833f868100764ed89dc12f925dc4ca498285cf0ea01d1439c0749121a233c80b105620b615487990f46266a01003b19054⟩,
⟨307,0x3645ac7cd1092833819007f03c01780a004c822c08203e01880a004001f,29,0x7b215c0068c2bf02d305b0063c0040097244c487c5fa93df09902e2c1bb83780676359c28806711aa435446ad8763278c4f289e793b6⟩,
⟨613,0x6b235379760c804701c20b0050021c07803b010007c03a005,11,0x383c4d40c6305840b4019d83bf113a025c26400d3⟩,
⟨887,0xdebedfb643ac8d4de6883381980c803c01d40e106082fc1780b70568280132087035016009204101d80c403e005,24,0x12f802cc5ac0b5c07020de04d4033b1cd43a109f8851504ca3b680471265243e41503b193b60b9e1d144868c9d⟩,
⟨887,0x3645ac7d4de6883381980c803c01d40e106082fc1780b70568280132087035016009204101d80c403e005,39,0x2bfc44d8826257025e45e7121b243215dc76d026513b833ac28a8c3818a24fc419d837817162fd09ef83770ec64f3c9db05cf0ea01d1439c0749121a416c9e68ba21742478c5d68c9d⟩,
⟨887,0x3645ac7cd108c41e00ea070830417e0bc05b828013205802080c405001f,58,0x586882616882d6045005771db44b4095e09dc19d62fd49ef870b187031445ae0b8b0c7e1cf039c837712ac4f10333867e04e232ac64e86f6003c300c6a48133174238a88f18bad1cc64f3482a0763278c4f289e793b625f24bb8982931d0b9e1d4039c0749121a405882b105b⟩,
⟨131,0x6c8b3a023108003c01d40e106082f016e0a004c8160062028,45,0x13df17404af05c6008306f02ef819d09581ce237847180ba81c8e2f147300e551c5630406020c1e04e23dd07f3067e16ec35989e213c906ee4ed89dc12f9263a1d4039c08cf202c41582a90f321e8c4cd43b19054⟩,
⟨887,0x3645ac7cd109283381980c803c01d40e105e02e81700b0057028013209104302000fe07002c00f807002e01600a404001f,46,0x44e807a07f20020733819408760b601fe84c80aee217476d09a813b81c145ce0e0f1c22144036a850d278835546a88d5f1ab62db06080c04278c4f289e78bad23c62e309e68e2a1cc64ed890f922625784b409ef8b8b⟩,
⟨887,0x6c8b58f9a2125067033019007f03c01d40e105e02e81700b705802b814009904882000e005802080f807002e01600a404001f,17,0x56c0a1a2e7076d0ceb18a232741bb92d025782fd49ef8b8c1716478c5d693cd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5,0x1b22ce804001ec0ea07083041780b705002640b0031,65,0x6380400298057f86aa104c2e7495c123527be486c90c921f07b2030076d006301a633ac4ac011c0a2a31446558c9d003a4fc40028b5e1fcc1a445bb13c427920ddc19d83660cfe1a0434b008300764ed89dc12f925dc4ca498285cf0ea01d1439c0749121a233c80b105620b615487990f46266a01003b19054⟩,
⟨59,0x8c022c0b00380100064028011,2,0x11801e1⟩,
⟨131,0x8f047011603e01d80c404001f00e8064028011,7,0xb4c0d002b1001022742640097⟩,
⟨887,0x3753ac8cd109284620fe078838417e0bc05d02e016e0a004c024810c08002c010407c03801880a004001f,43,0x16ec1c4857e15c01ec840609a818163c685548e8b1ab8143c28a8083252448689100bf4241c48349061212007621741bc833b27880fb03388d561aa2356c6080c040ec64f189e512ee260a116071513b6⟩,
⟨1366,0x37afb22d63e68849419007883841600ad050021c0b004101c008003e019,15,0x14d007005150ca82b8020e033b0f640ecc04903b924244ed8069001d⟩,
⟨1389,0x1b4ed9086a01e20b805802b4152087,3,0x3f886598f74⟩,
⟨1390,0x3753b4ed9089281fc0b704001fc0f207202c010407c03c01d80e006202000f8064022005,24,0x5b00ac426c8024019824a8586881e113815f857007b227c60ee0069005c241a4b28910120c25744840049086e⟩,
⟨1478,0x8003f41f20f607903c41d40e105e02e015a09d,8,0x272e4f989d193a1211647a47901008⟩,
⟨1390,0xdeb6c8b58f9a212504001fc0f607883a81c20bc05c02dc15a08002c010407c03c01d80e006202000f8064022005,40,0x7fa136420e00cd0f182c3459f88a110c415f857007b20d2a21bc5f805c6179c15b828a8b64012e21b89e680d20dec2fd05d10bad23ba4f7c8f1837025944880958120c24344b109068092⟩,
⟨1390,0xdeb6c8b58f9a212506a02000fe07b03c41d40e105e02e016e0ad048021c10005802080f8078038018808003e019,25,0xb08167a2c7c6598f7404d41cf02b7120c01240dc019d8763278c4f289e793b6279a01a800e86f627b647749ef91e3⟩,
⟨1566,0x1c007603101600a004001f00e805002000c,5,0x123d24380c8444e870e⟩,
⟨1881,0x1ba9da76c87591a9bcd109281fc0b7056824411a08003f81e40e405801f00f0074038010007c032005,15,0x2c34066089c0ef04ae0965121d24364864089857e15c01ec81dc00d2⟩,
⟨2761,0x1b22d63ea6f34424a08e03f815a09e048823410007f01e00c405e02000f8074028005,15,0x154c2bc87b214362b80296811305240a445d10bad05a026a09e78d88⟩,
⟨1881,0x1b4ed916b1f34424a0d406402000fe07883841700b7056828013c098048821c10005802080f807803801880a004001f,40,0x271a30d063e910a22022558129011403c2483890d8ac9179c1d649e2063f0cfc15b49e313ca279e4f349ef8bf40aac2e885d6861e05a0318c70a05150ca81d8c1c786f601a4007422c0b96⟩,
⟨887,0x3645ac7cd1092846210007f03d81e20ea07082fc1780ba05c02dc15c0a004f026010005802080f807803801880a004001f,39,0x32cc5840656167a2c7c5b207590c3c3654168051518c6195070a038f0adc4f6c8ee93df0aac1bd80690d49003a31801bb91e317442eb473193cd0ec64f189e513cf25dc4c7422c0b96⟩,
⟨1366,0x35359a20d404601e20b805802a4148098049816004001f,7,0x33c81290fcf03e415e822c13c4⟩,
⟨1366,0xd4d674046210007883a81780b805b82c015a0a9050026010c08002c010404001f,25,0xf861f2e46905aa8b6411ca398895d13df242048482ab0bbe1ce2391c5e28e551c56304060f13b8263a2dd89e20f74⟩,
⟨1390,0x36f624a08c83e010007203501a00b004902080e0022005,7,0x2b803d900af0fc82e749ef9212⟩,
⟨887,0x36459d008003d81e20ea07083041780b70500160062028,55,0x2c205d88b43164815b85b293de27be48485b1833b03c246984ac0c5204a43f847ed0fcf16aa03483358cb30cd800742ab0f741fcc19f85bb13c427920ddc9db131d0b9e1d403a287380e922434467901620ac416c2a90f321e8c4cd4020076320a8116000293b8⟩,
⟨1366,0xcd106402300b0050026011605801c008003e014,9,0xcd40676094801d81f7276c11606a88d52⟩,
⟨1366,0xd916b1f34424a11883f81e00e105e0280130086040016008203e01c00c404001f,49,0x5bb136c2b8050d843a08380ff426f88a01142219c2bb89ef135027707078e11142c355413506c80e141b785c5929224404b285fa13df241c4830909055607d809f89e20b6c180630405d10bad1cc61d8c9e313ca279e4bb89828458⟩,
⟨1566,0xdebe9b03500b805802a414809304001e40e8058020808003e019,7,0x33c85aa825211ca07c895e1212⟩,
⟨1566,0x36459d012508c42000fe07803a81c20bc05d02e016e0ae050026010c08002c010407c03801880a004001f,33,0xfd10af43e1840f0f9716322d408d20b1316c82e3073113df0c3c2ef87388e47178a39547158f7418203f9833f0b7627884f242ab0c1e0ec64c7422c13b8⟩,
⟨1881,0xd402e016e0b005682a4110087,3,0x33c065c0f74⟩,
⟨2761,0x6f5f5919a212506a03200e105e02e016e0b00568280130091043816008203c01c00a004001f,21,0xc63022638309e200bf0cfc1d6457007b204a40e58027921f24244f287150c8c276c034800e8458⟩,
⟨3124,0xd402e016e0b005682a4122087,2,0x3ac8c52⟩,
⟨5105,0x6b234db9a212506402300e105e02c015a0a004c024410e07f02c010407c03c01d80e004001f,26,0x16c12200990486428a830e0226361466e8c630afc383057009560f64094808a0396009e4f2822c001d1c5432309db13c4⟩,
⟨2761,0x3645ac7cd1092835019007f03c01d40e105e02e016e0ad050026010e05802080f807803801880a004001f,46,0x4ba8b0d0434243c030814912ac26a04ee0e0c1c1e384450b0c631b0a145413292622434483c90693f116c84f1039c86670cfc30d08ee8b8b17e84f7c564833b0e7e478c5d10bad279a1d8c9e313ca279e4ed822c001d⟩,
⟨887,0x1b22ce804001ec0ea07083041780b70500160062028,59,0x46985ad8fd71fb62d682b711e717662d709ef13df16bc48481bc095803c20cec62d025216aa30d03ac8d381ee819f85bb13c427922b240690d49003a3230630061e06ee4ed8977131d0b9e1d403a287380e922434467901620ac416c2a90f321e8c4cd4020076320a8116000293b8⟩,
⟨1566,0x1b22ce808c42000fe07b03a81780ba05c02dc15c0a0048822810c08002c010407c038014808003e019,32,0xd5e2bfc40f0b452418305c0f907a2044c0ee01420b7607d24f1028a8ba3279237885d40e63178a39547168c031a924ee097c9329260a4c5c35c8c1e⟩,
⟨2761,0x36459d011884001fc0f607503841780ba05c02dc1600ae0500260122086040016008203e01c00a404001f,11,0x2ff466a0d541aa4354430f12ee25b811609dc06b9⟩,
⟨657,0x6f5b34420910286401fc0f107082b414008704001c808203e01e00c405202000f8050024008,28,0xaf24f905fa0ba227924f101cf069112500a48148889d00480b4028a8c630ca838503b186810cfe0cec1b313b600d4047000e921a⟩,
⟨192,0x6d3358d9760c805202380e1058028012208702c00ec05202000f8074028008,7,0x1506318c5305a0030044e801d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5,0xd9167402000f607503841820bc05b82800b0031,59,0x1507060c631b0a14540600b5b16b408583488b7627884f245c5829124c448689ef920f241a483090906a200c003480838e2a1a9200746460c6015920cec1b306960d720ddc22c00050aa4416c7991056202c1d2439c07450ea0173c7a308cf20a81d8c1d893b627704bb899a8040⟩,
⟨192,0x1b22d63e68849423107f03c01780a004c821808203e01880a004001f,5,0xc030266398c9771305⟩,
⟨657,0x36459a212508c41fc0fc07c03d81e00ea05f02f01700b7050026410c08002c010407c03801880a004001f,22,0x41b83781f2e0ce874d0de11750398072a8e2d1808304033f0b761acc4f109e480c0276c4be49948c1e⟩,
⟨887,0xd916b1c1f80f807803a810c0800380160070029,13,0x13fd23502e7041b8b6c23c62eb473193c627944f3c5c60c1e⟩,
⟨2761,0x6c8b3a00fc07c03c01d40b7050021810005802080e0062029,12,0x27fa2ea07238e6016b030405bb13c427920ddc34b0c1e⟩,
⟨657,0x1b22ce8092846210107f03f01f00f607803a81c20be05e02e016e0a004c82180b004101f00e0062020,14,0x8b98e951c6238dc6018d5a1d4c154814893b825f24c2c5648bf9⟩,
⟨1871,0x6c8b4d99d00db04041ec0ea070830416e0a00430160082031,26,0x5b211a41cc43e5c3fd074f1d341e945d40e471cc039547168c100cfc2dd882a10b2183c24305648738216042bc8588bf9⟩,
⟨657,0x1b22ce803d81d40e106082f016e0a00430160082031,42,0x5cd93df107248481d9843b16cc0fb06ac855216d8300c2ab11e3175a398c9e493c40e9e1160148890d0e921ce048605cf20a84f189e513cf27704c2c994930500802fe485910b1215e42c00028c1e⟩,
⟨657,0xd9167401ec0ea07083041780b705002180b0031,7,0x300c71b8d5b1dd223781488040⟩,
⟨1366,0xd916b1c36c10107b03a81c20c105f02dc12c08703801a80b0038,13,0x7a30ff632f85c58b58106e2fe485890af21604f345d691e3⟩,
⟨1871,0x11884041ec0e105f02e016e0b00500264122087,11,0x337463791401d1833ac61d8c5125f24bb89948c9d⟩,
⟨2761,0x1b22d6386d82020f607503841820b704b021c0e005802080f807001f,13,0x56c173815585c58b8c23c62eb49e690b2215e42c0486090d⟩,
⟨5105,0x11882e016e0b00548280132087,6,0x7458c3b195a315c97c931d⟩,
⟨1366,0x6c8b2ec23108083d81d40e106082dc1400990438160082031,19,0x4f242ab13c40cce19f81b313f106f00cec3a78c9d20a81d8c9e313ca279e4ca44860738⟩,
⟨1871,0x6ea76439a20db06a01fc0f607903a817c0bc05c02dc1600a9050024410e08003901a80b003e01c008003e019,16,0x27be2d8490903b8072c1e5c7be8cf819e0314865c0e2a19184ed8069001d⟩,
⟨1871,0xd916b1f3a00f607503841820bc05b82800d405802080c405001f,41,0x43b15920ecc39c8839026c194c3a790540ec64f189e513cf26524c745fc90b2216242c02e7890c0e8a1ce03a4890d01a44f345d10bad23c60cec39f90af003a11602ab0291000a01009db13b8⟩,
⟨1871,0x6c8b58f9d007b03a81c20c105e02dc14005802080c405001f,46,0x9ef8b9b24240ee01cb07971efa33c06290cb81672199c59e874f20a81d8c9e313ca279e4ca498e8bf9216442c07150c8c0b9e243039c074901a44f345d10bad23c60cec39f90af003a11602ab0291000a01009db13b8⟩,
⟨1619,0x3645ac7ce803d81d40e106082f016e0a002c0104062028,41,0x8390ca6199c0278c5204a433748a18da8193e319c2a9074f0ec64f189e513cf25dc4c2c5fc90b2216242c02e7890c0e8a1ce03a4890d23c60cec39f90af003a11602ab0291000a01009db13b8⟩,
⟨1619,0x1b22d63e7401ec0ea07083041780b70500160082031,16,0x27be48485c581070d2c194c857801d0b9e1ce02ab0291000a01009db13b8⟩,
⟨1871,0xd4d08c42020f807803a81820b705482480b00410188064022005,19,0x2d5470d083310782e745d98b5c27bc4f7c9090b5e01240de03b18bf90e7024345bb13c4⟩,
⟨2761,0xd6365d846210107b03a81c20c105b828010e05802080c4050019,38,0x9320028043401840a48958135438301680cdb19ba33506378b550c223df44ef0cf80cd630e0629033b0e9e32e033f10540ec64bb8994931d215e42c0646090c01a400749e213c9⟩,
⟨310,0xd9167401ec0ea07083041780b70500160082031,15,0x4d834886b915924f109e4865308b015589db13b80080001400e8291⟩,
⟨1366,0x6c8b34424b11884041d40e106d03041780ba05b82b814009d04c821c074031,24,0xd7c4f101b213c90cf002b476b0ed8067611347ff13f1095241503b193c627944f3c9db12f91dd21bd86a48c60⟩,
⟨1619,0x3645ac7ce8092c3500fe07e03e01e00b8056826010e08002c00e0062011,30,0x7c30b550df220b01b8833d0f802f385c592ba17e02fd09ef9210242402c03b183b1003a2a489e0085d210c21ec9e313ca279e4f345d10bad⟩,
⟨1622,0xd916b1f3a024b0d406401fc0fc07c03c01c20b805b82b414009d04c021c10005801c00c405001f,31,0x2f389ef8827242400f80ed006112ac383050b0c630cac19f86c28c340676194c3b183b1278c4f289e793b6152421ec0690458277000749e68bad⟩,
⟨140,0xd90e74049617e0be04601fc0f807903c010007f03e81d00e407102c00f807803100f8064022005,11,0x1d78450888908462f6c0eb808c00b80d0825e80d2⟩,
⟨140,0x36439d012586401fc0fc07c03c81e00e1056828013a08704001c80b003e01c80c403e019,28,0x9002f6c89714061c1e38446318d850676023096812c924242fc45fa93df17181ec85e70b9c08f211fc42608430ec64ed89dc001d⟩,
⟨140,0x6c8b58f9d00d406401fc0fc07c03c01c20b805b82b414009d04c021c10005802000f806201f,31,0x20d81940bb8179c4ae891e8bf027be4840907920c2424076811f86b90cac194c04611e317442eb49e693c627944f3c43d88de01a411609dc001d⟩,
⟨1619,0x24b07e03e01e00ea06d02000e006a03401680b003800f8064028008,15,0x2fc05cf8bb823ce20d841d0b5c14fa4f7895d13df242048480ed0b5e⟩,
⟨1622,0xd6365d84961b60d406701f80f807b03c01d40e106d02f01700b705682a414009d04382000b405801880bc03e019,27,0x39a874609aa0f4400bc23c860a0ca60dc41a1095816aa0cec62d0c5604a43e1861a075919701d8c069001d16ec4f109e482fd⟩,
⟨5,0x6c8b3a00f607503841820bc05b82800b0031,64,0x10740ca039f12ba247a4f7c908120f2418484832981da0d2411d01b2023f0cfc195835f0b7627884f2404600d208b0155837b05521a923ba879910161172421843d918215243ba446708de026c00746300291216042bc85890b217f2001482a0763278c4f289e793b627704bb899492ff260a4c7499a8040⟩,
⟨140,0xca04901d809004001f00e8044010005,6,0x12921b0296025c03900d3⟩,
⟨310,0x1ba9d90eb1f539a6dcbb09283500fe07b03c81e20ea07002e81700b7054829814009904b022c10006a030816008203e018808003e01d,33,0x5be0afc4a405fa1220244c0b4c0d1818f001002301c20956162634801290f760c2233b47b00fe216c84774264035110ba0de419d8d530ec64f183d91195⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨310,0x3645ac7cbb092835019007f03d81e20ea07002e81700b7057029814009904b022c10c08002c010407c038018808003e01d,41,0x55a00102fd0069929627f416f82978576135027702640e101c24285842e8d550e0a0cec36a83660cfe1a0433881360ec61ec88ca8c1e15822e885d691e316d84f189e513cf278830407318d5f⟩,
⟨192,0x6c8b58f9a212508c41fc0f607503801780ba05c02dc15c0a6050026412c086040016008203e01c00c404001f,24,0xb7c28582bf12961aaa2fd49ef833b17160d9834b00c0026c14406a88d5b1806398c3b193b625dc4c1498e8ac1⟩,
⟨310,0xd403c41ce0b805802b41520a6,2,0x7ed0f86⟩,
⟨597,0x3645b21d36668849419c0cc04001fc0ea07203801780b805682a014009904982000f2058024810407c03c01c00c404001f,36,0x606ac9fa1240164a4adc95b0b1310001fd05b20bf41cc409549fd84c80a2a3788355077a1b9a19f839e83b10f6446546b30284173e39805d40b6616ec4e8c7198bd4⟩,
⟨192,0x36459d008003d81d40c105e02dc1400990430160082031,55,0x39881a88b8c06ea0de019d01361bc209548ce135f12b038c86908bd419c238c47238bc51cc030107f30c101acc4f109e480c00aa420304040f3220ac40587a38f4620a81d8c9db13b825f24c1498e93350080173c3a807450e701d243d91195121a30785608005⟩,
⟨597,0xd916b1c2020f107503801820b704582180b0041018807c03a011,32,0x25701f0c911122605a6068c0c7800802802f38264035110ba0de49e313ca279e173c3a807450e701d243d91195121a307856090b621682e885d68d61⟩,
⟨597,0x1b22d63e74046210107883a81c00c105e02dc1400990430160082031,47,0x4a5095d05be0fd615d85e709dc0b7e25587090a161a2a33506aa833b04aa15482880d5a1aa435446ad93c416d8300c60811e31cc61d8c9e313ca279e4ed89dc12ee26164c142e787500f6446544868c1e1582243085b10b4⟩,
⟨597,0x36459d007b03c41d40c105e02dc1400990430160082031,76,0x25701f0c5e71292252c16fc2e18d1212b614bc816899f1ef636546e68f720a2a43047d08fa21f2e3c347248e3c266e46704ac138b26ce4d409a5136326c04d7c6908b9f1d3438cc7190ce11c622ea07238e601caa38b472f0e371cb82d986080b7627884f2412a90b4216a42d882a076327704be498593290080173c3a807380f6446544868c1e1582001448600c0⟩,
⟨307,0x3645b21d63e68833819008083c01d40c105e028013208b03501840b004101b80c403e011,32,0x16342c4c4420537177046a03f40bf1106e2d6096492bc217242e09ef813317162d701b303780b9e1d403a287380e9224345d091e3175a14406a88d5b⟩,
⟨307,0x1b22d63e74046210107803a81c00c105e02dc1400990430160082031,43,0x2d6034f90b8257816fc9ef8b8b16b81a583388a161ace355419d81330aa435686a90d511ab62e845b60c0323c62eb47318763278c4f289e793b627704bb898593050b9e1d403d91195121a3078560890c⟩,
⟨657,0xdbf65db29218807803a81c80c805b829c12008904301a8082031,7,0x46905ae0f9706f02ff019d0c1e⟩,
⟨192,0x1b22ce803d81d40c105e02dc1400990430160082031,53,0x214216e2c4c7310b5816b82e309fe877a0e9a19f839e8de1052234841290ba11d3433847188ba81c8e398072a8e2d180830405bb0d6627844f109e4813304aa24300601054276c4ee097c9329260a4b7002007500e8a1ce03d91195121a30785608005⟩,
⟨307,0x6c8b58f9d011884041f00c105f02f01600a004302000b004101c00dc040019,14,0x5e713df107248482368b6c1806478c73193c627944f3c4868c1e⟩,
⟨597,0x36fba6c08083c41d40c10498160082031,4,0xe9639885e410b4⟩,
⟨532,0x36459d007b03c41d40c105f02f016e0a00430160082031,47,0x1abc4198bce03780850113077a0cfc1cf47cb91a416262d9012a8e9a1c8e39547168c1005082dd89e213c9026642d085a92f926524c142e787500e8a1ce03d91195121a3078560800508b003009dc0f46266a01003b19054⟩,
⟨307,0xd916b1f3a023108083c01820be05e028010c05802080dc062019,27,0x9a83e7870a0dbc2e2c9ef920c242411b413f10b721702db0601813317442eb47318763278c4f289e785cf0ea01d1439c0749⟩,
⟨544,0x37afb22d90e9b334419c07803a81c80bc05b829c14009804981840b004101c00dc062020,22,0x5ae074e234837887cb8f92067619f811002230a2a06f028f1212276c11609e10b7605082e847300ba8⟩,
⟨307,0x1b22ce803d81d40c105f02f016e0a00430160082031,37,0xf9723481d345b20b8c1cc44f7c1100e9a1c8e39547168c1016ec4f089e213c9026608507a310540ec64ca498293350080173c39c07b2232a243460f0ac1000a116006013b8⟩,
⟨532,0xd916b1f3a023107f03801820bc050027810c05802080c4032016,30,0x19d8d5505e228582df02d70afc4a489100bf4241c483090903ba07d8300c5d10bad1cc61d8c9db13b825dc4c142e787500e9224345608552⟩,
⟨544,0x1b22d36674046210007f03d81d40bc05d02e016e0ae054028010c08002c010407c038018808003e019,8,0x67618781bd067e276c4ee09e10d66⟩,
⟨192,0xd9167401ec0ea06082f016e0a00430160082031,45,0xc0b1bc43dd028a822007d20ee05cf8ba8178a39805b30fe618202dd89e213c9042810742a9080c101e243082d8f3220ac405809984580180307882a076327704ca498280400b9e1d4039c07490f6446544868005⟩,
⟨307,0xd916b1f3a00f607883a81820be05e02dc1400990480160082031,45,0x5a10f9c2d905f88bf527be4f105ce0bce0cfc050043703660e780cec9e313ca279e4ed89dc05cf0ea01d1439c07490f644654486801d279a2eb48f18adb000a32749f880c0216c42d485a0f46266a01003b19054⟩,
⟨532,0x6b235379a208083441980ad04882340c205801e008003a005,6,0x2e192910a5e48684d40113⟩,
⟨307,0x6c8b58f9d007b03c41d40c105f02f016e0a004c8160082031,51,0x4a05bb0bf1179c1a4c0a0077a0cfc1cf49e202141b22337466d8cd418de3a3061d851518a2319409990b4216a42d89e793b825f24bb899492e20b9e1d403a287380e921ec88ca890d003a3d1899a93cd15b6001464e93f1018001003b19054⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨185,0x6c8b58f97608083c01d40e006082dc15009002c0104062005,29,0x7ce026e2fc45fa90b721702d6005c93df17161de8437036606f01cf019d83b1278c4f289e787500e8a1ce03a487b2232a24349e68adb⟩,
⟨185,0x3645ac7ce803d81d40c105f02f016e0a004c8160082031,54,0x85b8bf116b00a5034e121f27be2e2c3a6867e0e7a2dd89e113c4042836441680cdd19b633506378e8c01a630ec28a8c5118ca02e409993f1279e4ed89dc12f925dc4ca497105cf0e8a1ce03a487b2232a243400e80c01e8c4cd4020076320a84f3456d8005⟩,
⟨273,0x1b22d63e6882020f107503801820b704c016008203e01e00e0040005,7,0x3a408887b2232a243456d8458⟩,
⟨307,0xd916b1f3a01b60d406402020f607803801820be05b82a414008702c0104062019,47,0x501085b90b80ea616f85e70b8b25244b109ef87ba241c48349090a160766154866e843b195e31bc74d0b551efa33e06780c52197041503b185cf0ea01d1439c07b2232a24349e68ba2175a2b6c069033b0e7e00749db13b8⟩,
⟨532,0x1bd7d4e674033c19007002f81780b0054028012208704001840b004101c00dc040019,20,0xb7c285855a0cdd1b50319c21d8c530aa40ecc05f8396252c48487150c8c276c4ee0069001d⟩,
⟨185,0x1b22d63e7401ec0ea06082f81780b70500160082031,70,0x27784ad1b48319c965843b0aa41f6058683b3072c21bc08680c817e02fd085b90b8179c2d9009a877a0cce1ce438506de0d2c47745c593df042804cc19d873f0222034822c00b915b6478c5d10bad279a4f189e513cf25dc4c2c994931d0b9e1d403a287380e921ec88ca890d000a00747150c8c01804ed89dc0f46266a01003b19054⟩,
⟨269,0x3645a9ace804041e20ea07003441820be05e02dc1500a004c821c0b004d02080c402800c,18,0x14814900c61a4c4ac06941c1a42d464e811c0cfc007419d837a27844f109db13b8⟩,
⟨307,0x19d012506782380be050025811c03b010007402800c,5,0xda409de1548147089d⟩,
⟨269,0x1b22ce803d81d40c105f02f016e0a004c8160082031,55,0x16f42978adf17182d688f38b5c27bc4a449ef921a243e04cc0868a1613540b4066e8cdb19a831bc74600d3187614546288c6506761d341bd073d27e232749db13b825f24bb89859329000a173c3a8090d003a03007a3133500801d8c82a13c216ec4f109e480b9⟩,
⟨307,0x6f5b755b210bc04041e20c10400160070037,5,0xba30f8620e85e710b4⟩,
⟨309,0xd3608c41e20c905b82c0152092,2,0x70d0fcf⟩,
⟨309,0xd4d668846210107883801820b704c02480b00410188048022005,41,0xa3d07482fc05fa05bd0b7c2f441c2083c12b004d456f8bb102664a4895d0109241c484090612120ef402481bd03750ec6173c3a807450e701d243d91195121a4f089e20458172c42d885a90b4⟩,
⟨532,0x1a6c11884041ec0f105f02e016e0b00548280122087,12,0x19ba31bc8a40f7d19f019ac6290cb80d724bb8994931d⟩,
⟨308,0x1a9acd108c42020f607883801820be05b828013008702c0104062012,16,0x268044839e8214067604d482a0763276c173c39c090d191800745bb13c4⟩,
⟨309,0x1a9ace8099c46210107803a81820b7054828013008702c0104062011,47,0x2ad02a70868193e13bc3ff85520958032434a886f17e02fd05cf91e717662d709ef12ca021242dc85c120c24241de85af074f01240dd41b6837806e04c2c2e787500e8a1ce03a4890d0f6432305bb13c401a411609dc001d⟩,
⟨532,0x3755a4011888242e016009804041d40e907203801a20be056029811c08704001e00d4058026810407803b01c00dc0620280120080032010,26,0x24205c322ee28f85ce8a2916c62c844df91a613fc46cc5c10ba41b600f4419088770ef41c38371876301a400745aa8a16⟩,
⟨309,0x358d9d011884041ec0f007503801820be05b82a41400980438160082031,72,0xb7c2adc17d91e702c60bf45ae03d905aa1cec10a13de252448f495611f927be14e8419920e241e48349061212142c26a86c883b30aa4337466d8cd4087632bc6378e9a16aa18447be866f19f019ac6290c34067604d465c06b920a81d8c9db12ee26524c7497105cf0ea01d1439c07490f644654486801f27842dd89e213c901a411609dc001d⟩,
⟨185,0xd9167401ec0ea06082f81780b70500160082031,28,0x2621de8089074d0e7a04d409a010d16ec4f089e213c901723d1882a076307624ee099a80400b9e1ce03d91195121a001400e80c0⟩,
⟨269,0x1bd7da76c8b4db9a212506601c00c104c825810e08002c00f0076038018808003e011,10,0x674051518b0025c0b6121f003a1de83d91195⟩,
⟨274,0x3645ac7d36e6883300fe07503801820b7050026412c08704001fc0f205802080f807803b01c008003e011,28,0x1604227006612b82594487490e121b2432025c28a83f919d030ec62c095606a44f289e7801d175a21b83bd07b2232a24342bf0adb⟩,
⟨142,0x6f5b645ac7d36e6884620f907002f01700b20568280132096044821c10007f02c00f807803b01b808003e011,31,0x2fc09f791e9177c39c46ca8d6e229a2a3476c8ed71a3a1454047009724344a442df038412ac31609e913ca279e4be4982801d17442eb42bf0adb⟩,
⟨142,0x1b22d63e6884620fe07503801820bc05b82c815a0a004c825812008702c010406201f,46,0x94885be24340e1004b89560a2a3b506740ceb011c2f38089057e17e804345b211dd0cfc0d4443703660e780cec9e313ca279e4ed897c85cf0ea01d1439c07490f644654486801d27e21d8c82a13cd17442eb48f18adb⟩,
⟨269,0xdd4eb235379a20c803f81e20e006082f016e0b0056828013209104382000c205801e008003e01d,14,0x6c409a818c626bc50b05c20b7c15f89488bf42434487c9f8001d⟩,
⟨274,0x1bd7d916b1c4620fe07883801780b0056829007c03c01d80e006e024010007c03a014,14,0x8040d7827f00b4055303bf113a0f582591226243e2eb43bd04c8⟩,
⟨269,0x3645ac7ce803d81e20ea06082f016e0a004c8160082031,66,0x8778c5e27cc4e309cb936114ba4e909d193a10a684fe49fd057e17e8044808e04c80cfc1cf49e2010d1d0c3a2c74900d319d630ec28a8c5118ca023856d91e317442eb49e793b825f24bb82e787500e8a1ce03a4801d20b6243040788080f64465448680051a92415880b0c600aa43cc805c93f1018001003b19054⟩,
⟨305,0x1ac60c803c41600a0048821c03a00d,6,0x70809aa18c601e8168001d⟩,
⟨308,0x85040a17804001e40e406a02c00f007003701900a4028005,3,0x2bfc06606a1⟩,
⟨309,0x1baad916a6841a0ea070036413207803901800700370148050018005,13,0x14b156a0094094806312b03b505e70adf16ec4f1008e1235⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨269,0x1b22ce803d81e20ea06082f016e0a004c8160082031,64,0x73c109851f086c07fa4fe808093ff026a04d05d303d2257012b091013df243a486c90c921f113a04c426400d319d614546288c65067604703bd037a0cfc1cf45bb13c227884f2408683b1276c4ee097c92ee0b9e1d403a287380e92007482d88080f64465448680050aa43cc805c93f1018001003b19054⟩,
⟨309,0x1bd7d916b1f5379a20c803c01c00c105f82f016e0ad054028012208702c010406201f,22,0x2bf05be17ea28585c58c630e72044c9f91296243e1d8c9e313ca279e173c3a80745121a007482d8adb⟩,
⟨309,0x3645ac7d4de6883200f0070030417e0bc05b82b41500a0048822010e05802080c403e01d,34,0x1fe8426244014d094803bf243416f826413f514141ce42bf0b8b17e84f7c09a8763278c4f289e785cf0ea01d143a487b2232a243482d8ba2175a2b6c069801d⟩,
⟨142,0x3645ac7cd108c41e00ea070030417e0bc05b828013208702c010406201f,28,0x27be2e2c9f9074d0e7a4f089e201350a2a3144632808e25f24bb800e905b101e20203d91195121a352482b101618c04fc43b19054⟩,
⟨309,0x1bd7d916b1b34424a11884001e00ea07003501820bf05e02dc1600a4050026812208804382000e005801f00f0076038014808003e01d,40,0x14f03b9c2bb0ab413bc0b608880c69061c28d04d50d7819a8318c08b0aa900f40b405f093a5077e227425903c327c0489890f92ee1918352482b101618c01de83d911950238034c00e84c8⟩,
⟨142,0xd9167401ec0ea06082f016e0a004c8160082031,68,0x1af040046c40bf0135414dc29793fa0afc2b7c5c60bf417402e7c8f38b5c27bc4f7c09a84b907b23a1874584c801a630ec28a8c5118ca0cec08e0b5e0e9a0de833f073d16ec4f089e213c9011c04349f890540ec64ed89dc12f925fe00142e787500e8a1ce03a4890d003a416c4860d4920ac405863000c00080154879900b9⟩,
⟨269,0x37adb22d63e74040a16007f038013c08002c00f806202c0100058014006,20,0x61222840b184df05e209a817e85be113c0b5c1fe857e17e82b6c5d10bad0aa44b2891011f9⟩,
⟨309,0x34d81a808c83c41d40c105b82c015a0a9053021c1000580248104070011,21,0xb0817622d0c592056e16c646987f0866c026c243400e8b6516ec4f789ef92120d722d547c31054⟩,
⟨309,0x1a9acbb06a01d40e006082dc15a0a9053021c0b0041018807c032012,39,0x2b7c5b080840fc8479c5d98b5c026a0ffc3bd037812b02d54241033b18b43e1861a075920a81d8c3a807450e701d2420d925124204f789ef921201c800743d91195121a173c5bb13c4⟩,
⟨364,0x2050a404a00e406a02c014009203801b80a4010005,3,0x2bfc0290129⟩,
⟨142,0x6c8b3a00f607503041780b70500160082031,74,0x56f8b8c08d62d6866a021618a638344ac016c142c318c6c2851506761a8803000bc0e9a0de833f073d026a2dd89e113c4279204349491262246c48809ef920e241e483090900e40836034822c008e0dec15486a4880c20b63cc882b1016017201a800f8e2a003a323063000c00f64465448687490e701d143a805cf0ec60ec49db13b825dc4c740200005⟩,
⟨89,0xd916bd358e19c08083f81d40e006082f014009d04a01c00c205802480f804001f00d8044010005,21,0x59113c4984965129225202f382df10b40afc2e2c8ee8bf427be0cf01c20bf9279a2e885d691e3⟩,
⟨185,0x34d80ba05400e8062011,3,0xda433f085c⟩,
⟨89,0x36459d012588c42020fe07503801820bc05b828013a09902c00f806201f,40,0xb2043856c93c912ac4f1005c833d18b0094819d8ce818ca3a109f88c9d20a81d8c1d892f9260a12f454111821524300c9e0085d10f642189e313ca279e00787150e37276c4ee06ad8ee9⟩,
⟨135,0x6c8b58f9a208083f81d40e006082600c205a02c00f807403100f806c022005,18,0x85a0b8b179c095c052057e23ba2fd09ef808717f209dc9e68ba2175a478c2328458⟩,
⟨164,0x1ba9d646a6c4cc24b0c804041fc0f107003441820b00500274122087030816004001f,15,0x2f6c5f80bf4252c16f82bb111a17b027708970e1218f442d45fc8a16⟩,
⟨192,0x1bd7d646a6c3200e0058028012208c04382000c205800f806c032014,7,0x16f89f992962424119450b0c63⟩,
⟨164,0x1b22d63ea6f3a024b11884041fc0ea07003041780ad050027812205801f00d8062019,68,0x1af02df47bd09fe16262cf058c878c0838228016b8b64077a1c2c17e889e25584ae090713e425604880965129325244a402df057e171647745fa13df018002909e7887b17f209dc25e8a8215241bd8069001e1c544ed89dc13cd17442eb48f1846515b215483d90a1618c63614775118225fe42186018e371ab63ba43b192ee⟩,
⟨135,0x1b22d63e7404620ea07003041780b70500160080031,54,0x2df057e25242fd09071212020e11d033f13c40148285863181321b0a30d019d808708ca2b645d10bad25dc4c7425e8a9210f62fe46a49016180600787150e37276c356c22c00590aa43ba88c112ff210c3ba4799105b1172233846790540ec64cd446f13b8⟩,
⟨164,0x1bd7d9167404960e004c01a00b0049018807c02200e,25,0x14a144c00a453c041c0c140ae41c201d7016000c89090a92230403481a1005c003c38a871b93b61ab63ba422c13b8⟩,
⟨192,0xdd56c884961a807503a41c00b805802b415208703801a80c005800f8064028008,7,0x2d902b68ba003ba2b6055e8adf⟩,
⟨309,0x1ac6056827411a06802c01400920200088038010005,7,0x49840599201135406f86c982d0⟩,
⟨164,0x3645ac6ce8092c46210107503801780b805b82b413a09802c00c403e011,54,0x7ed8b9d234c11fc5ad80b0174002108f38bb316bc2d708d491be1af004d41c200c027bc4f7c052095816aa31687c30f740eb232e01b880b900b80d083b183b1263a2a488430c0301a4116000f0e2a1c6e4ed89dc0d5b1dd22dd817e86be27884f2443d86f6⟩,
⟨192,0x6eab64420509804041e40ea070030415007003501a40c004001d00c4052010,6,0x1940ab7157a4f189e513cf⟩,
⟨477,0xdeb6c8b58da3e102858026010107f03a81c00c105401a40b005002000e806c031010007c032010,12,0xb7c4ffc06004690ec62fe45bb06920cfc4f109e493df⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5,0x36459d007b03a81820bc05b82800b0031,67,0x30056c046503ba0800949123d246c4f7c907120f241848480ed0a1602381a4823a023f18c619f80990d8518680cec05206280d7c21705bb13c42792021c069045800b2007837b0c031c5415486a48eea1c6e356c82d8f32202c22e4843087b23043ba446788ce11bc02380029335263a4bfc9770040276c4ee082a0763⟩,
⟨64,0x6c8b58e2300d403f81d40bf05c02dc1600ad05482000e006a02c00f807803b01c00dc04001f,13,0xb9c1fc6155c5c60b5c17163f747c3080c279a2e848f18bad⟩,
⟨89,0x4601a80cc04001e40f1075038417e0b805b82c015a0a90500264128061,10,0x817100515e246847338f971d683e187ee938e⟩,
⟨135,0xdebec8b53797712508c035019c0cd06602000fe075038417e0bc05c02dc1600ad054828013c09904001c00c205801d8080022005,32,0x230a36647828ef517e235bc73489ba155216ec2bf0bf5171601641c489a81cd43a102898097252c487c9dc91e327924e982a813bc278c4f289e793b6⟩,
⟨135,0xd9103d81d40e106082f016e0a9050026410c05802080c4022005,69,0xb5f16802e5c59913fc1f2e3a487c300591fba2d902bf0b8b23ba2fd09ef808715c01ec802005501a94416c7990f46102c1b0c1ba036d06f00dc082a076327864ef05ba13cd17442eb48f185cf0ea01d1439c0749121a30009c70c0326384cd060112f426002ff897e8c01276c38a86020d65278c4f289e78e6327924f109df0005⟩,
⟨142,0x1bd7d916b1c1fc0f804001a00b4058027810407c037010007c02c00e,6,0x5fa85770fc60b5895e1226⟩,
⟨142,0x3645a9b0db06a033019008083f81f80f807b03a81d20e105f02e016e0b005782a414009904882000e206a02c010407c03b01c00dc04001f,30,0x40b857716c22fd09ef808e13b836e41870cdd1520450076b0ea90876339874d0e8b1efa33c07c913d2279e4f345d10bad23c64f2468a0b55⟩,
⟨142,0x1b22ce883d81d40e106082f81780b705802a4140099048821810005802080f807803b01c00dc04001f,58,0x3f192b827be486c90f828e05a0335c54804c822803b6074303f90a2633ac6720ce8100a33c07ba0fe5011c205885810b121643d189e913b927782dd09e68bad1c543010994133425d24bd05ff0b5519f434508f1931c180441506018d65278c4f289e78e6327924f109df0879⟩,
⟨142,0xd9167441ec0ea07083041780b705802a4140099048821810005802080f807803b01c00dc04001f,18,0x6780f7410183528047105418004c706010e6327924f109df0d65278c4f289e78d14⟩,
⟨164,0x19a4cbb866032010107082e01600a004c824411006101f00ec04001f,17,0x122005a64864264089d0a260b401870e8407f210ec66b8cdd19cc33ac57a0af7⟩,
⟨192,0xd9167441ec0ea07083041780b705802a4140099048821810005802080f807803b01c008003e005,83,0xa9493781490a5e48704c70961135022744ed89fb102a36201680c082116335c66e8c1b23522bc457b0af51db43b6074903f90a2640448d08ceb19c833a07cb8eb419e03dd06a5105b202c3d180520ae00f6402382c013b927784f345d693b2121a30007150c0426824d649c413a626684ba497a0bfe25c82ffc7ee89561f9a33e868a131c180441508f18c031aca4f1873193c927884ef89e513cf⟩,
⟨306,0xd916b1f2ee1b60cf06603200f607083041780b7058028013e099048822010c0800340160082020,35,0x1f8c95c13df2436487c14702d009de335c74a8a900f4a45008b98ed81d0c3a301fc8513216033ac6720ce8181e3cc8753105427a44ee49de13c627944f3c731890d⟩,
⟨135,0x6c881ec0ea07083041780b7054828013208602c0104062005,67,0x416c5fa8f46168842c45868bf1104c298040f92bc17383f8c9ef8b8c16b82e2c39d00c00aa004c84ab0fcd1fba2d5467d0d140620021c82a076307624edc9dc93bc16e84f345d091e3175a173c3a807450e701d24601932826384cd060112e925e82ff89838bff276c38a86020d65278c4f289e78e6327924f109df0005⟩,
⟨192,0xd916b1c4380e105e02e015a0a004e826412c091,7,0x2b46b70e671b0a3a1097a1300⟩,
⟨182,0x6c884ce0f607503841820bc05b828013208602c0104062005,62,0x8b793ee1db42f3805b0b8b00c8034c28980c010101ec85ba05cf0e9224345ff139a274c300c361867f0d024f0c1880366276e4ee41d8905b1a9430002a80f321e8c205834b0bad0d2019f004393cd0e8a1ce08f1933418041d8c82a13bc276c38a86020d65278c4f289e78e6327924f109df0005⟩,
⟨192,0x1bd7d646a6c4cc24a0c803841600a004880f807803b010007c03a005,15,0xc3816c0d681c1e2a6c16809a8077e227406104c801a62b8090f9226⟩,
⟨477,0x92833819a05f82f015a0a004f0274132091,5,0xef51adc35ac6c28e84⟩,
⟨135,0x36440f607503841820bc05b828013208602c0104062005,74,0x9650860243204081df853710de2fc07f90e1416c815f85c591dd17e84f7c06004c801a6144c0ee8ae0016c15406a5105b1e643d1818808160d200d9834b067c010e41503b183b1276e4ee49de0b74279a2e885d691e30b9e1d403a287380e922434600138e18064cd060112e926002ff897e8c01276c38a86020d65278c4f289e78e6327924f109df0005⟩,
⟨164,0xd9104041ec0ea07083041780b7050026410c05802080ec06201f,39,0x2b8005207b21a280238188067c06f01a5840b10540ec60ec49db93b927784f345d691e30b9e1d403a287380e9224347150c0425d24bd05ff0d65278c4f289e78e6327924f109df0005⟩,
⟨182,0xdebec8b58e0e103080f807803b010007c03a00e,11,0xfbc50d83bf0af62a6821c02d805a6132090f9226⟩,
⟨192,0x1bd7d916a6f2ee24a11806a033819808003f81d40e105f82f01700b705802b41520a004c82000e006102c00f807803b010007c02200e,24,0x1cd22aa427785bb05b015f85fa8389171626a002c8e6a1d08144c05b1296244c4ee49de13c627944f3c8f193c9⟩,
⟨89,0xd91674449410007f03d81d40e105f82f01700b70568280132086040016008203e01e00ec070031010007c022007,48,0x16be2d005cb8b3227f83e5c7490f8600b23f745b2057e171647745fa13df01802b803d900400cf8063c1b303780ec62dd09e68ba2175a478c7150c04271c300c98e0c0225e84c005ff0d65278c4f289e78e6327924f109df0879⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨192,0x37afb22d4d86401c20b0050024407c03c01d80e006e029010007c03a007,22,0x1680d68051c38441f789dc143606501870a5603560b4c1fe8400248c489890f93cf279213203bd01a3⟩,
⟨142,0xd9103d81d40e106082f016e0a004c82180b004101d80dc06201f,66,0x8b793ee1db42f383e112b80a362fc07f90e1417162fd09ef80c00d2c19f004713cd17442eb48f1939a18064ba428981dd0620016482d8003010e0a0c3a487380e8a1d402e793b7076216006a50f4601484cd0601076320a8300097e8c0126002ff84868e2a1808359473193c927884ef800293b927784f189e513cf⟩,
⟨192,0x6c8b4da2300d4066032010007f03a81c20bf05e02e016e0b005682a414009904882000c205802080f807803b01c008003e01d,44,0xb764a442bf052f24342fd04b089a8113a02d840a8d8805a00c388458cd719ba46a45788af51db43a481fc91a119d633904ab0f971d683f347ee8cf019f434507ba13ca279e4f345d10bad23c64f249e213a6⟩,
⟨182,0xdebec8b58e0e103080f807803b010007c03a007,12,0x7de286c1df85780af62a681fe8192016c489890f84c8⟩,
⟨89,0x6c881ec0ea07083041780b7050026410c05802080ec06201f,76,0x95a1e10965888510c0040829b886f17e03fc870a0b640afc2e2c8ee8bf427be02d834b067c01802b803d9008e0990144c0ee831000b2352882d8f46014841503b193b727724ef05ba0ba2175a478c2e787500e8a1ce03a4890d180038a8602138e18064c7099a0c0225d24bd09800bfe25fa300473193c927884ef800180871aca0a0c00293c627944f3c1d88580⟩,
⟨135,0x36459d107503841820bc05b828013208602c0104074031,54,0x82d8f4617ea42c45a20bf1161a207c530082625782e707f193df12ac2e305ae0b8b1f9a3f745aa8cfa1a280c4032b83740d201ce882a076307624edc9dc93bc16e84f345d091e3175a1d4039c0c0418064c7099a0c021cc64f249e213be1aca4f189e513cf⟩,
⟨89,0x1b2207b03a81c20c105e02dc1400990430160082031,48,0x16aa04c867d0d14062019f01bc0696102c303c753055000b2021c82a076307624edc9dc93bc279a2eb48f185cf0ea01d1439c0c0326504c7060112e925e82ff89838bff276c38a86020d65278c4f289e78e6327924f109df0005⟩,
⟨135,0x1b22d6384041fe0ea070030416e070035016008203e01e00ec070005,8,0x25e2d6085b10b921704f34371870e⟩,
⟨142,0x6c8b58e10107503801820b7035016008203b018807c022005,19,0x2e740a010b417160d440438bad16cc4f342e787500e8a1ce03a48adb0f6446544868378⟩,
⟨164,0x6f5f591a9bcbb89283380e005e0280132080030816007c03b010007c022007,21,0x5bd07122aa44d40e691cd03a1028984c809de0b4c94b122627724ef09e313ca03461ec88ca818f⟩,
⟨142,0xd916a6c2020ea07003041780b70500264114086035016008203b018807c02200a,38,0x43408000afc4b285ce8bf017e84ad885a10b5216c04cc5c593df0148000c04713cf07622e885d68b66279a173c3a807380e9238a8602130017fc398c56d93c90f6446544868378⟩,
⟨142,0xd9167441d40e006082f016e0a004c82180b004101d80c403e011,33,0x401a943d1c7a3008e0cf80d981bc10540ec60a0c5ba05cf0ea01d1439c07491806300098e13341804398c9e493c4277c35949e313ca279e1ec88ca890d⟩,
⟨164,0x1b22ce884001fc0f607503801820bf05e02dc16008604001c00b004101f00f0076038010007c03a005,36,0x177c0f589fe011c027a4fdc33e0b8b008041509c7131c180421e43c08d4a1800034c5b211dd00c84e986018d651cc61ec88ca890d23c64f249e213be16e84f189e513cf⟩,
⟨182,0xd402e01600ad0548298132091,3,0x33c07ba0d14⟩,
⟨164,0x6c882000f607503041780b7050026410c05802080ec06201f,66,0x1df83ef0a68286c2bc03fd0800489890f8bf40ab4068c00180a40d2c19f005b04c80a2607744060d4a1e8e3d1882a076305062e885d685cf0ea01d1439c0749180038a898e133418044c005ff12fd18022b6c3d91195121a16003c08310011c01649db93b927780ec46020d65278c4f289e78e6327924f109df0005⟩,
⟨192,0x1b2111806a01e40ea05c02dc15209904882000e4070035016008203701880b8058010,15,0x2e703f40fe317182d7095c0fdd16aa48f067d03211a281ae43b18ba1⟩,
⟨303,0xdebec8b58e10107f03c41d40e006082dc100078035010407c03c01d80e0052005,13,0xbf102502e7485a10b5175a2d989e68adb0f6446544868781⟩,
⟨303,0x6f5f645ac708083a81c00c105b82000e006a02c010407c03c01d80e0052005,16,0xf9c04dc5f890b717ea2d605c5812f0d384f3456d87b2232a24343c08087⟩,
⟨303,0x3645ac708083a81c00c105b82000e006a02c010407c03c01d80e0052005,9,0xb9d028042d05c593df025e2eb45b313cd⟩,
⟨306,0xd916b1c2020ff075030410c0800380160070029,4,0x6ee42d885c90b8⟩,
⟨311,0x36f7b22d4de5dc33816008083f81e20e006082f014009904882000f005801f00ec070037014808003e007,19,0x2a8074205c20a2615f82ad0bf117ea2e7485a10b527724ef09e313ca279e2eb456d93c9⟩,
⟨311,0x6f5f645a9bcbb86702020fe07503801820bc050026412208003801a80b004101f00f0076038014808003e007,26,0x5500e840b84144c5f8857e0ab442dc5fa8b58171604dc34e129627724ef09e313ca279e2d989e68adb27921ec88ca890d⟩,
⟨311,0x1b22ce884041d40e006082f016e0a004c82180e005802080ec06201f,59,0x170894a0aa01d084ae85f80513026642d42bf055a17162fd09ef81370264000c097867c018041501418b74279a2e885d691e30b9e1d403a287380e92300c715131c18044c005ff0adb0f64465448686e30e1c0c4004713b727724ef01d88c041aca4f189e513cf1cc64f249e213be⟩,
⟨532,0xdebec8b58e24a07e03a81d20e005482000e206a02c012407c03c01d80c4040005,15,0x16905f8894116c216f80a88754252c49949e68bad23c62d544b08adb⟩,
⟨544,0xdebec8b58e24a07f03a81d20e005482000d405802800c404001f,11,0x2fd42bf0b610b7c1d5094b13cd175a478c56d8b55⟩,
⟨597,0xdebec8b58e24a07e03a81d20e005482000e206a02c014007c03c01d80c404001f,12,0xb482fc42bc0b610b7c1d5094b13cd175a478c56d8b55⟩,
⟨597,0x1b22d6384041fe0ea07483801820a903881a80b005002080ec06201f,35,0x286c2bc05a50b7c1da894a12c425704ae895b87e816c82eec5b091dd17e04f7c12a90b921702e885d691e316cc4f342e787500e8a1d2456d87b2232a24343c08b55⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨142,0x36440f607503041780b7050026410c05802080ec06201f,55,0x4a5095d05be0fd02d902bf0b6123ba2fd09ef822004aa25844ab0fcd16aa33e868a067c0d2c04dc0520310011c41503b183b1276e4ee49de0b74279a2e885d691e30b9e1d406020c03263830087318d65278c4f289e78adb27924f109df00050f64465402c890d⟩,
⟨164,0x1b22ce883a81700b704c821810005802080e806e031,39,0x1fa095e0b9c1fc64f7c5c60b5c17163f745aa8cfa1a280c4032b83740d201ce83b183b1276e4ee49de0b74279a2e848f18bad1808300c98e0c021cc64f249e213be1aca4f189e513cf⟩,
⟨311,0x36fda9cd3688c035017808083fc1e40ea06082dc1600a904c82000e006a02c0104070037,14,0x6900cfa12ac2d543de87e816b82d6085b10b820a84f349e493c4⟩,
⟨544,0x1babdbf6a734da2300d405e02020f2075030416e0a904c81e40e006a02c010406e031,17,0xd2012ac33e84be0b5516b81fd03a59054279a4f249e20bf5026e1ce03a80763⟩,
⟨597,0x36422300d406602020f207502e016e0b0054828013209604401e00e006a,5,0xb5822ee3f746758cfa⟩,
⟨544,0x1bd7dd5ec8b4da2300d406602020ea070030416e0a9050026412c06a02c0104062011,39,0x2ca885b90b504362fc44940a3d144e16f42df038412ac3480129025504402fd482a13cd0b9e2b6c9329296026e4af01bc07b2232a243439c075017422eb48f193c927884f289e78763⟩,
⟨311,0x1bd7d9169b44601a80cc04041d40e006082dc1520a004c82580d405802080ec062011,32,0x161a1ed83d98b9d216842d45b20b8b23ba088009b92bc0ec64f289e78ba216cc4f345d091e3175a1d403a287380e922b6c9e493c40f6446544868378⟩,
⟨311,0x6c8b3a210107503801820b7050026412c08602c0104062011,47,0x218896212ca10004adc95b0b9d17e02fd009990b4216a42d85c593df026e19f01b3037817442eb45b313cd16e81d1439c074918064c7060112f417fc35949e313ca279e398c56d93c927884ef805207b2232a24343a81054⟩,
⟨544,0xdebeeaf6459d108083c41d40c104001fc0f006101f00f0076037,23,0x28f44428a1b164e1fc458388620f9c21bc5f887cc216842d45ba13c627944f3c9e693c927884ef896492d0⟩,
⟨597,0x37afbabd91674449410107f03a818208003c01c00c203e01e00ec06e032,30,0x50d8a3d09c02a6059387f1161a12c843107ce10de2fc485b8b5816b808805fa8b74278c4f289e793cd1742478c5d693c927884ef896492d0⟩,
⟨599,0x6f5f6459d108083f81d40c104001c00c205802080f807803b01c00dc064029,14,0x85a0bce1716095434e0b74278c4f289e793cd27924f109df090d⟩,
⟨192,0xd9167442020ea06082dc13208603801840b004101b80c8062010,49,0x86225884b2840012b7256c2e745f80133216842d45c58bf427be095c099067c01802e885d691e316cc4f345ba07450e701d24601931c18041b8c38700a40ea0415018813b727724ef01d88c041aca4f189e513cf1cc64f249e213be⟩,
⟨89,0xd9103d81d40c105e02dc1400990430160082031,61,0xe951a7a458c8b310ef22ee3a187e68ceb19c833a067d0d140cf81a580600310026e303c7990ea60aa002383c0887901481ec88ca8adb00b241503b183b1276e4ee49de11e30ea024349b20c032638300897a0bfe260e2ffc97e8c01276c38a86020d65278c4f289e78e6327924f109df0005⟩,
⟨142,0x46011405802080e004001f00c804802200a,5,0x1f0030a06800018092⟩,
⟨142,0x3645a9b12504001fc0ea07082f01700b705802b4152098048022810c08003801a80c205802080f807803b01c008003e00a,41,0x10f91fe42fec5f80cfa10c03f745b2057e1716477496212ca17e84f7c906920c2424023818803b1276e2e885d691e3271c300c98e0c0225ae2ff822b0e2a1808398c9e493b927784f189e513cf⟩,
⟨164,0x1a9cd3688c02fc17807903a816e0a9050024812208604001fc0f207203801780b003e01d80e0062028,10,0x6060f9712ac46844130b29064622703b1838f⟩,
⟨192,0x2300d404001e40f107503841700b705802b4152091,8,0x234240147cb902e1f0c38507ee938e⟩,
⟨142,0xd91674449410007f03d81d40e105f82f01700b7056828013008604001c00b004101f00f007603801880a004001f,44,0x1f2e46847c311b01fc63f005ac00a40afc2fd45ae0b8b01804ae0965123c24740c841c7808e15c01ec8020067c0ec60a0c5ba13cd1742478c5d68c032638300873193c927884ef86b293c627944f3c37b070e⟩,
⟨164,0x46011405801c00dc05202000f806402400a,5,0x189000607c0072041b⟩,
⟨306,0x6c8b58e10007f03d81d40e105c02c015a0a004c024411408604001c00d405801f00ec070037014808003e00a,35,0x36648170cd717fa38509f713e717162f389ef840e242402903bd041b07624f345d10bad23c64e3860192e925ae2ff822b0e2a1808398c9dc93bc278c4f289e786b9⟩,
⟨311,0x6f5f757b22d63892846010007f03a81c20bc05802b412208003c81c00d405e02c010407c03c01d80e005201f,11,0x2fc47f908141c2814348f1938e25784b249680bf5⟩,
⟨599,0x6f5f757b22d4d892846010007f03c41d40e105e02c015a09104001e00d406102f00f807803b,18,0x9f7102f17382e085b208a110c021bc5f88ff21c282eb48f193c9271c4b249680bf5⟩,
⟨657,0x23008a02c00e004001f00c8048014008,5,0x3034003480f801e1⟩,
⟨826,0x11402900c8048014009,3,0xc0c48060⟩,
⟨142,0x6c8b3a224a08003f81ec0ea07082fc1780b805b82b414009804302000e005802080f807803b01c00c404001f,46,0x5f80ff210c038505b2057e1716477496212ca17e84f7c906920c24240a4419d0ae00f6404c81880366011c1d8c1d893b705062dd05d10bad23c64e3860184561c5430106b28e6327924f109df13b927784f189e513cf⟩,
⟨142,0x364410007b03a81c20c105e02dc1400860380160082031,66,0x2480b3216b025587cb8fe31f9a33c067d025205224af09090bf527be2d705c580c01ee80c4032b83740d2002382a80d4a20b63cc87a310540ec60ec49db828316e84f345d091e3175a173c3a807450e701d244868c0318004c7099a0c02276c115802c8e2a1808359473193c927884ef800293b927784f189e513cf⟩,
⟨142,0x1b2207b03a81c20c105e02dc1400860380160082031,44,0x12ac30304130f9725782c4c188065727be46a01ba0b5806ee2d705c58837102c42c085790b1011c1d8c1d893b727724ef05ba13cd1cc62e848f18bad27924f109df07500e8a1ce06020d65000a4f189e513cf⟩,
⟨2,0x3539a6d11806a01e40ea05c02dc1600a900c8048014009,7,0x8030818a12ac3f3467d0252⟩,
⟨192,0x6ea76421a808c83f81e40ea05f82e016e0b005682a4100072035016007c03b01c00dc03e019,8,0x16c23e18207077a1018106c9ef9212⟩,
⟨306,0x1b4ed90846410007f03c81c40d405e02c010407c038,7,0x227040f0b502594483095d1210⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨850,0xd63e6eb346230112070035010007b03c81d40c105e02dc1600a9050022810007203881a80b004101f00ec07002000c8048014008,27,0x46847cb91b01f0c3f005b08bce026415f857007b201802d908ee8bf427be484814885501a94416c7990f4620a84f345d1090d⟩,
⟨1293,0x6b1c49411908083e01e40c104001a80b0038,5,0xbce27be20e490913cd⟩,
⟨142,0xd9103d81d40e106082f016e0a00430160082031,69,0xd851ade3f9457c8f9215c01e8c3d901a10006144c21d80d207d20fe40f801e10a1a2430858035200040c40361867c0e740de038506de0d2c023882a076307624f0c9db828316e82eb48f185cf0ea01ce03a4890d18063000994131c266830089800bfe276c115802c8e2a1808359473193c927884ef800293b927784f189e513cf⟩,
⟨64,0x36459d111806a02000fe07b03a81c00bf05c02dc1600ad04001c00b003e01e00ec070037010007c032016,38,0x80009a8205c26bc50b05c227dc4ff82bf0b9d17164a485fa13df081c483890900a40cf801003c083b1050635945d10bad23c62d989e68b74278c4f289e7938e15b64f249e213be⟩,
⟨64,0x1b2208003d81d40c105e02dc1400860380160082031,54,0x5c58fdd11023e1838582fd0cae1af43480040083a1bd82a8080c101e35287990f471e8c41503b191e30b9e1d403a287380e92300c600132826384cd060113b608ac01647150c041aca398c9dc93bc278c4f289e78adb27924f109df00050f644654047090d⟩,
⟨1366,0x6c8b58e24a08c840418208003801a80b0038,6,0x5c590b427be143490911e3⟩,
⟨1441,0x23008a02c00e006e02000c8048014008,5,0x3034203480f801e1⟩,
⟨1566,0xd4e67444601a807903a81700b70580064024009,7,0x19f0001033a277c0a0c6b293c6⟩,
⟨64,0xd9103d81d40c105e02dc1400860380160082031,35,0x15580200b740ea0168430f131c1804300c8f1876320a81ec88ca808e121a115802c8e2a1808398c9e493c4277c4ee49de07380b9e35941418005278c4f289e783b1⟩,
⟨64,0x6c881ec0ea06082f016e0a00430160082031,49,0x7cf216e42e028683520cf81ce834b00400b4218783d91195011c115802c93b626684c707150c001804300c60210540ec60ec49dc93bc050635945ba13c627944f3c7318ba2175a478c9e493c4277c00142e787500e8a1ce03a4890d⟩,
⟨89,0x1bd6d916b1c49423008003f81f00f607a03a81c20bc05d02e015a0a004c821c100070035016009203c01d80e006e014,26,0x366929e2588047c5f812b7079e3fe43de8800172e2d905c58b8323ba2fd09ef8ba2175a478c5b313cd003a4e6837b077a⟩,
⟨142,0x1babdbf6c844942300bc04001fc0f407503841780ad04001e40e006a02c0124070037,4,0x16b83fe43de87fa⟩,
⟨850,0x37afbabd90892846021d08003f81f00f407903a81c20d905e02c015a0a904001c80e006a02c012407803801b80c8028005,18,0x868902e1ed6401458980ce17e22d907fc8fdc17382d600470ba126764e387ba12bc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<80 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x8200fc01f003d007800e801c808c007000dc01b0035006800cc0190031026a00c0017802e005a00b0015802a005200a00138026004a009001180220042008000f801e003a007000d801a0032006000b8016002a0050009801200220040007800e001a0030005800a0012002000380060008000c0008000 else 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca018c031006100c0017c02f005d00b8016c02d005800ae015802a805400a601480b6005127da0140027804e009a0130025804a009201200238046008a01100218042) else (if page<3 then 0x268031806280c40186030806080bf017c02f405e00bb017402e005b80b5016802cc05900b1016015b805780ae015802ac05500a90150029c05300a50146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0234045808a011202200430085019602106760082 else (if page<4 then 0x27e00994080806427e8502008000ff01fc03f407e047b01f603e807c80f801ee03d807a80f401e603c807800ef01dc03b407600eb01d203a007380e601ca2a7434a80e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc06a4032806480c8 else 0x29205200a38146028a05100a1814202820500043813e027804ec09d0139027004c0097012d025804ac097812a025204a00938126024a049009181220242048008f811e27c6047408e011b0234046408c0117022c045408a01130222044010a010c021404240858108020e03a89f48106020a04f40820103))) else (if page<7 then (if page<6 then 0x310061c0c301850308060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d605a80b4816802ce05989f2816502c8058c0b1016102c004340af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a else 0x38a07100e181c2038207000df81be037a06f00dd85a1052206e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035615680d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c50189) else (if page<8 then 0x408080c1010201040007fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dc03b6076832981d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd067807300e581ca039207200e381c6 else (if page<9 then 0x48609081208240047e08f811e823c047608e811c82380c3c08dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c001033a0444088410f821e043a087010d821a0432086010b8216042a084c10902110420083c107020d0418082c10502090410081c1030205 else 0x5080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027004de09b8136826c04d609a813493e404d0099c133026404c60988130826004be097812e825c04b6096812c93fb0148096012b025404a609481288250049e0938126824c049609281248248048e09181228244)))) else (if page<15 then (if page<12 then (if page<11 then 0x58604c416102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149089d05200a3c147028d05180a2c145028905100a1c1430285 else 0x6040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e088105b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c4) else (if page<13 then 0x6840d041a0033f067c00ec041833d06760ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c141820303 else (if page<14 then 0x7020e001bf837e06fa0df01bd837a06f20de005c837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca50001b2036306c40d841b0035f06bc0d741ae035b06b40d641ac140106ae0d581aa835406a60d441a8034f069c0d341a6034b06940d241a40347068c0d141a20343 else 0x2240f041e013fa077e0ef81de940b07780eec1dd03b907700edc1db03b507660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386070a0e101c18382))) else (if page<17 then (if page<16 then 0x8000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c02c83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c2 else 0x88010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c2010401) else (if page<18 then 0x8fe11f823e847c08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4060046808ce1198232846408c611881cb046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441 else (if page<19 then 0x97a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa02044fe025484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e12182428484090612082408480 else 0x9fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a027384e609ca139027184e209c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then 0xa7814ec29d053927f214e029b85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a029385260a4a149029185220a42148028f851e0a3a147028d851a0a32146028b851627c2145428a05130a241444288050f0a1c1430285850a0a12142028385060a0a141028185020a02140027f84fe else 0xafc15f02bd857a0af215e02bb85760aea15d02b985720ae215c02b7856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c27d6043c09b85590ab0155ca0205550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d) else (if page<23 then 0xb7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a35e42d605ab0b5416a42d405a70b4c16942d205a30b4416802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf93ff else (if page<24 then 0xbfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee021c17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8a17102e185c20b8217002df85be else 0xc7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fca0105fe))) else (if page<27 then (if page<26 then 0xd0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32a86520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e else 0xd841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a941bb93fd0d481a8c35086a00d3e1a7834e93e80d361a6834c86980d2e1a5834906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c3410681) else (if page<28 then 0xe061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836606cb0d941b2436406c70d8c1b1436206c3 else (if page<29 then 0xe881d0c3a107410e801cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c183828704 else 0xf081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c12a87660eca1d903b187620ec21d803af875e0eba1d703ad875a000a1d603ab87560eaa1d4c3a907510ea01d383a6874c00801d2c3a507490e901d1c3a30745)))) else (if page<35 then (if page<32 then (if page<31 then 0xf881f0c3e107c10f801efc3df07bd0f7802383dd87b90f701edc3da87b40f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e8409f87a00f3e1e783ce879c0f361e683cc87980f2e1e583ca879407681e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c30785 else 0x1006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf04401f383e693ef0f961f283e487c80f8e1f1809987c5) else (if page<33 then 0x108020fc41f083d107820ec41d050d107220e02ab0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b103420640638b5f0264206040b0814102620484088810101e2038406880c101620284048808100e20184028804 else (if page<34 then 0x10fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886004ae217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841 else 0x1184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a1112222044388851108220c4410880))) else (if page<37 then (if page<36 then 0x1204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447808ef11dc23b447608eb11d423a447408e711cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c3 else 0x128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933126424c4498092f125c24b4496092b125424a44940927124c2494492092312442484490091f123c247448e091b1234246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c24144820903) else (if page<38 then 0x130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943 else (if page<39 then 0x138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983 else 0x1404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3)))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then 0x148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c2834506057d141628245040a07140c28145020a03 else 0x15042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43) else (if page<43 then 0x158422185608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a83 else (if page<44 then 0x16082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285640ac7158c2b145620ac3 else 0x168c2d145a20b4316842d0459f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b05))) else (if page<47 then (if page<46 then 0x170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47 else 0x17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88) else (if page<48 then 0x1810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17984ff05e58bca else (if page<49 then 0x1890311c6230c450eb231106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30cc6190c31186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c09 else 0x190a32106418c82190230d06400c7f18fc31f463e0c7b18f431e432a0c7818ee31d863a8c7418ca31cc9fb0c7218e231c06378c6e18da31b06358c6a18d231a06338c6618c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c49)))) else (if page<55 then (if page<52 then (if page<51 then 0x198433042b68cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b81388cad195832ac6550ca927e232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86 else 0x1a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d633a86748ce819ce33986728ce419c633886700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3) else (if page<53 then 0x1a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d111a20343c6870d0d1a18342c6850d091a10341c6830d05 else (if page<54 then 0x1b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d46 else 0x1b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d88))) else (if page<57 then (if page<56 then 0x1c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f600b61bd637a86f48de81bce07746f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcc1b9637286e48dc8 else 0x1c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b14031c2a501870a0e131c2438447080e0f1c1c38347060e0b1c1438247040e07) else (if page<58 then 0x1d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207230e45 else (if page<59 then 0x1d8603c47610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e95072a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e86 else 0x1dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b680568ed91db03b5c76b055b1daa3b507698ed21da23b407678ece27d44fb07668ecc1d963b287648ec81d8e3b187628ec4))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then 0x1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c442e30f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f00 else 0x1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f) else (if page<63 then 0x1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f86026c3e147c20f831f043e047c00f7f else (if page<64 then 0x1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe else 0x207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff))) else (if page<67 then (if page<66 then 0x20f841ec83d107920f041dc83b107520e841cc839107127cc41c0837906e20da41b0835906a20d241a083393e720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f else 0x217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d) else (if page<68 then 0x21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd else (if page<69 then 0x227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c8891111221e4438886910c221644288849108220e4418882910427c4440c8811101220043fc87f10fd else 0x22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d)))) else (if page<75 then (if page<72 then (if page<71 then 0x27dc46ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d else 0x23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc) else (if page<73 then 0x247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc else (if page<74 then 0x24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c else 0x25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c))) else (if page<77 then (if page<76 then 0x25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc else 0x26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc) else (if page<78 then 0x26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c else (if page<79 then 0x27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c else 0x27be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 36, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5092) : wantedMask i=outRhs i := by
  by_cases hh40 : i<2560
  · by_cases hh20 : i<1280
    · by_cases hh10 : i<640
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
        · by_cases hh7 : i<448
          · by_cases hh6 : i<384
            · have h := outPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := outPg384 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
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
      · by_cases hh15 : i<960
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
            · by_cases hh14 : i<896
              · have h := outPg832 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := outPg896 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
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
            · by_cases hh19 : i<1216
              · have h := outPg1152 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := outPg1216 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
    · by_cases hh30 : i<1920
      · by_cases hh25 : i<1600
        · by_cases hh22 : i<1408
          · by_cases hh21 : i<1344
            · have h := outPg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := outPg1344 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
          · by_cases hh23 : i<1472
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
        · by_cases hh27 : i<1728
          · by_cases hh26 : i<1664
            · have h := outPg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := outPg1664 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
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
      · by_cases hh35 : i<2240
        · by_cases hh32 : i<2048
          · by_cases hh31 : i<1984
            · have h := outPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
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
            · by_cases hh39 : i<2496
              · have h := outPg2432 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := outPg2496 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
  · by_cases hh60 : i<3840
    · by_cases hh50 : i<3200
      · by_cases hh45 : i<2880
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
            · by_cases hh49 : i<3136
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
      · by_cases hh55 : i<3520
        · by_cases hh52 : i<3328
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
    · by_cases hh70 : i<4480
      · by_cases hh65 : i<4160
        · by_cases hh62 : i<3968
          · by_cases hh61 : i<3904
            · have h := outPg3840 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · have h := outPg3904 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
          · by_cases hh63 : i<4032
            · have h := outPg3968 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · by_cases hh64 : i<4096
              · have h := outPg4032 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg4096 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
        · by_cases hh67 : i<4288
          · by_cases hh66 : i<4224
            · have h := outPg4160 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := outPg4224 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
          · by_cases hh68 : i<4352
            · have h := outPg4288 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · by_cases hh69 : i<4416
              · have h := outPg4352 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := outPg4416 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
      · by_cases hh75 : i<4800
        · by_cases hh72 : i<4608
          · by_cases hh71 : i<4544
            · have h := outPg4480 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · have h := outPg4544 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
          · by_cases hh73 : i<4672
            · have h := outPg4608 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
            · by_cases hh74 : i<4736
              · have h := outPg4672 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg4736 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases hh77 : i<4928
          · by_cases hh76 : i<4864
            · have h := outPg4800 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · have h := outPg4864 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5088, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279) j)) : ∀ i<5092, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
