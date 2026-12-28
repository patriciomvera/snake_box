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
    let pair : Nat × Nat := if page<80 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x2f339177330214300f0a1f1f11010e150f03019d0c340c030d03090c090201a708020e020807370a090230e001fc4f20510f0729080332dc01c0160a10010e070301af220705020a020110090403c5200703041c0e170401020c07031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c3508043782082910040418031d07090309070203cd08180808080408080236ef01093801a802093499101025100807290f09045b33a10401a404070425040c030306070236ee043503091806032f8d02b449082f29081014090303bc08111404070d070301af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c0201008040332dc507f070a10010608090401c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080103c5010503b038040311050101952b3906180d060101c020100f040201c0201c0309050136b84402210705011001d70a0e10080706080101c020100807050231e847300f01050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050233dc0201800a040234c45a265604037808020331e801800604040201c02018070302040700,532) else (0x1c020100304019f2127090f0309070133e5040801c8040238010220010333b1040c04080601290f0a3f1b200d021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f0703260a0905031506040c0807031203050708010601012f853f02fc260918191016050a01061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c0548070201cf140d0804042d33d901e003071b028301ce12100107074109023192740c2f1819280702018632fe67100937392f08032d5b2d32d357200937390f0a0401e30d080720050301bd2001b60812080711010e210b0201af143c031e05022d33d90180700807241d080232860408340417210703318a018040200404318a0180411f18050302fe31c8043e2e060a19110709180c0230dd59304f050408030d02160b02713402082603070208070c0b03070802022a04060903090a032eab028b30027e4f090810090414090818040315070204872f8503d61d033c06032d33fb01b7301805042d33fb01b33d080710070304a80f07090705032d34887136082e020208070c04110d0235db7c03240428190c03050a00,534)) else (if page<3 then (0xf018d01f8070708121c04010509150d026e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f01f0019b152b02030513040c0d0236da21040335050401bb14111c040432a55940241b05041803090a0233845020470917091f080332f004af0807090705070230b50395330203040120030902328a5a03030117010207090301db100e01020304020f09010e010133ac095d190302020a0710070b0204019722260e0c063660010303070b06091a020103010e0908060d1a012f30871b028301804e121001460a0201e001100a040401e01008030438060233d43003040c1406032d01f92fd601b0301c0606780b300b022f8502b301804020050332b102b121780e08021008060199070f09090f080927090231b8372020690126070201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050236e605300f0913060201c3041910040360019007080c0431010f0f0a02318a7b085d01180603318a01806003065d2c018730b43702b0020d070925020a03101d4202010301171604349e085c1804020420080532dc01af180f0a10010e080232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070301e11b020532d001db100306338c601f030617030d1101020c0c0204b52ebc1c03a90188050335aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf6721070603318a01e1170106050301e535b1020533b10280240304338d03d8310703190104080902710180070712060602378a04251004035d2c5b30fd02cc7e07211a0201030711010b03110201a708020707020f37010c0a0103d931d2023b4f0218170307060504090609100201a910706001020d0f0903350c040b050f00,702) else (if page<4 then (0x2d01f931862b30050507030d07080a26251c0311022d02a52fe6743b3110194b011b0b04029030fc02cc1e380c1e0c1123020103180e0432e14e01fc02427e02010301170102180e01039538040612030315080101892c5b34c8020606171109033001cf12120c30060201e0130c032d0502160a08781f28060232d45806620f0f2107022f8502b301b70920050432d37128072117090f080302eb33ab0a43330a0509080301c137020407091711040433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e03231601041008025729040f05030d070202d001072d02a5318a01cf0821060332d520304f1f01210704019f30111804035a01f92f8503ea0921060401e302a42f8502d80192200907055b33c61007290a3e18091703020401170f0336de2419040612060333ac303817070d0d070302ff30f9310197380906030a430a290a07020503060a032d35a10106051c171c05070a02019901020b082c0201030109020d0d0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c1424040302d2318a2501aa0821060401e535910917040720401f07020b0c0901170304140d012f9002f8041f14240f1a130901318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0236e31309030839060201852f34bd026401020c3302010301230e0236da0107038c180206039b1429040605032c018a31d71a13029d020604020809081d0c0304290e0206120f0d0401051e1c0201b35d33d5020a0204260c022c01021d1f03020401061d1502019c0b08042a05075b33ae1b027c0e0110230204010902180f051100,681) else (0x40440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080132a420018040010f0f050c090231ef40412504035b33c610070a1f0a3e2109075b33c602150a1f0a470612170302010333100101895b33c60512290a3e090f0917050d042d01885b33c902123337071809170302040132110136da0c090324090603038c0903090329060410038c0913090319070401b55b34c7031404040b150504062d0d0101f730cf01801031372b070132f003a641071424060301b7091f030414040b0d0818060232f003e70718181106035b33c6170a1f0a3710061217030201030f100201892d31ba03a6410721170a090301c11e11010e050201b55b33c9060e333703050e0920030201030105091302338d03ca0f09010e29072409012d33f901df11010e060301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022001022d33a901f80721201307020801020420020136da1104031829060233e5040874182506020c03840802050602151e130a0236da28020636f210020636fa081904060e1f07013191792618110504318a0180400f082106022d01f931866f1c042c251c09025b02a531a110070a1f0a1f4017030204180f0231850185241802021c0401170a0201b55b30fd02ce12010937290f07120f0b02010a110301b55b33e760010b030c0d1c0a0601b55b33e760010e0c0d0319040b0504892ebb02e902451f1810181703020103060f042c5b33e760010608070c061703020401050111120230a102bb01802f1819100702318a018040200404028f2d01f92ed802d9072902030507030d0a050a26091c040f091b170101865b01f72eac1a02b00e080922030507030d07080703070106081108391a02318a0180410e08220602318a0180370a1f18060301892c01b530fd01f0020d112907032d0721170302040117011a160133d16116380402318a0180410e082418050800,757)))) else (if page<7 then (if page<6 then (0xe010238010318010308080202060202012f33fb42027c3008072109021001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201bb25020401c0201807040201c0201e030301c038020401e018060111050136d701070416200201030212040107040e100130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070201b45b01f72fcb01a5621e421e281a0d050c0a0c100202b1396c0a410203100a040a0101c0201008070306013796020f070504050205090301b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c184805012d2d2e2d3284141101f8070304081217096f100236da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0440050400,516) else (0x19f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e05060201c0201f030401c030020501e0100f0302040601318a0180053b20011716080201952b013707100f0702018e32200117070604018e3220180106070808020a764019120f050a050202080c0010100202180802021e01030e0103060240030136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e01030e0103060220030101c038060105090a1808015b33e760011e091a0303010e090102160f0102b201c0030c111f060201807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c0101082f01802908100106080331e6094e3222220408080201e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002070400,431)) else (if page<8 then (0xf03020430050534a83501aa11040501c126020601a708062309080705080201c0300f030401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b12020103010e0f04192603020408060502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339170601328a183f030707110703318a018060011701021508015001a807120f0f110f10090232f004aa0508070907070232d401853b38040402b301c02018010611070101c0201807030e060101c11e1907140d060131b80180370c1d240602318a01804020180c06022ed802b201803828190603318a0180570901180b07022f33a5353248050331b841401046050401b718082804031e625f1906010519080302c3010b10570a0f40270a0e080536960a0f2f0f11181008050b0b0334a9780a021c172107042d33af01bb25040501c02018030436d60841080705060543380401100306052f12063803020407080301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e022019060e0301d90719040205060201c0201f030401c038020501e01807030401d7091b0403020c0701018a45181e04011307060945181903020401070c0a060b02d2433802021103040705020a0d0101e0011806053306022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090202d030e61f1010416010030c0a0234bb01bc241c0309141f09083001040a090f0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670f0504080c00,627) else (if page<9 then (0x804020202021c0301103002022020020204a2010320100202380103180810030140010308020e03014004020202020c030101cb2fa1018801b608320107019707090b01420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e02060501400103200402020202040301308a01e0180d6a05034a201f03022e30ce019005035116031c09026a100f03022f30bd018801b6083201070701900a046110070804024a3802037a08070109050061480c0305071d1807420f0b032d32d357101069030d0f410a0101e0100807033e060101e01002050180610f0807050301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f782806013d582b38040301af1435030335ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e0601329702a80402019720060201b1102f03042f050309101709070435ad7e12070920060f080301af122f010e05030e724f2906010509080301c02711030401c0300807051c080700,429) else (0x34e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010122010133c601801d030110010101fc030909040108010101c020100f060501040101020b020003211904030c24070103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136a0241a142e05043e5722091f1206040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952c28120410060232f003d463030536c42b380709070602029034b4322302010306090903040f0d01318a0180053b0f11180c0a090132e14e01fc024232113b0201030105090901020b1202018e3220010e090106080335af722909170918030407080b01318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e090400,464))))) else (if page<15 then (if page<12 then (if page<11 then (0x818020132b6019f41100f0a6a070210300202201010030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060b01020907022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0601048931e1045c410c06025b651b101405032d358d5b045c0505019f1c41030401c11a21030401c0201c03040301e11b0102040302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c0800,445) else (0x1001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e02021010020230010310010302010332ac01c03f0a0710010e020f0a00018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060135ad4737120d23060560673701111020070560673701111f060601c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c060230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803014001021001020420020102a432a3180d0400,374)) else (if page<13 then (0x2010332d401853b38010606020401030e52051b172a170304080a0130a1426101e709311e041c350a02018d3320180705030201914d030a1101020405030b017032d63737091f0111080031e6018002012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d012eea1b01bb0196193128070338019711071805073801a807090f19100f0901770b0101a001901f090f19100f08045001901f090f1913020a0a27500c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060102d431b870070e332f21080131907f20211f20090107200a01318a1c03110c03090416025c0b0201c0300f03021c060130e901d501882f0709290609090301885b31c2018d482f050b30194e02180602070819120133811076130402019e2f85038a107712060201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea40090180050232810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040231802017097106021008000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032008380f0400,558) else (if page<14 then (0x40438030132f91b3708213037070132c51b02ce7c1020050b3009012e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f37030334ab0104019d3390070920050101ff060a201105024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d01033392027b0303400103100103019d3397020434aa08783e09080602020602020404020233f801ee020107040318080136f018110e010915070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a070106090f0a0132e002cd02021a60071809390a0232dc7d32180f0a06030180403f0a071106020180403f030f1006024001032002020235ad1e29371f091a03040611010e0d0103db2f8502af5b045c44070201c00f300302041b07020180403f090b1006024001032004020232ce020189371e07061101020c0b0130b6027c043e021d031805144f0117060910012f8602ac7d043c1236070201e007090f032d06022f8504aa02034001032008020232ac0180403f05021a0703018d33170a170708110800,483) else (0x1b55b319602b30d11240c030966020103011304010209140136e33903140907060101c01b0205601f0302041721070401c0201c030432e14e01fc020a387e020109120303060e012d31c2018d60019807070107120a0401e32d34c7071110380703019f221f0117050301895b33cb1c600f191a020103010611070f0202b2381f692712060301c021020535ab473707071a1a060806402817050401170106050a01318a0180370a1f180a070201be1d021c010207070201c0201803040707080210170a17070302140c00368f010135e1010132e3010101800101600101480101440101420101200101080101040101021302000391010603860d11020b050203a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010308040c04113307012f2d01b22f31a501d60110481207010204071103061703020103261801067e7a010611070304011b04030d02039803041f0406039807051a02041c0125090132d4516e0304038c071801400502039318011030050233ae21060c0264180e231e07120c0034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d129030320010310010331e601e01f033e033d0f080902020638110400,501)))) else (if page<17 then (if page<16 then (0x36fc010801be0108241d020109120109080101c0201e010504060132d42501b221040360019807120f201807080201c020180304031607000180010131b81a1603071007080a720a01600101080102044002012801012401011e010110010103e01637090401380802014001030402060301308601e01c157205023c0102380802020404020140020203014201b607122906012101150a0001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d0701018830b0018037090f080924090101b45b30fd1a02b0020602020a092502020b0d0712071006120f0d010301231c0136e437020432fc7d03340414060202d73e3802020212070201872d34e248030203300f090336e3010603a5010603a00106039c0106039901060395010603903802050703021c040607061b03060705020107121c04060e0a0236960a3e050c270a0e0803070801101d040609080302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d0201091203070232e14e01fc020a14247e02011b010209140f00,495) else (0x31db047c030201c0201f030204060131d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb0180601f0908032d090a01200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350405012108014001883601051c1e060418600b0501804038030535901b7e070708120706019907120f1a0601051c090101804038030501a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070104b23287431d020a04020c0a0a0101a320020501c1021d030432e102c901881e1a031e070361241d02011b0109160900,416)) else (if page<18 then (0x400102082002012d32cf01f80711012f070201f803041107291f07012d01b733c609060c0223410720180302050f02021e020134a21709200180101807013298710b04012057070201c31c20030e17060101872d31bc03a648381807021010020133ac019f02022f8503ea400302083802022f85048a020320200202201808030131b85a020c101533170804318a018d330f080a060301f631b2018d020826230708032c33fd02402006092001170a0202be2e32cb437a16070701018832f9018f1b0c082b0701070304290e08121a0303011815020180403509010513070232d401851a18380a0602081801c003034001032002020232d4254a680a05046001980703152906055a30b05c0c100f3920011701060c010a08781f23050201b334c41f201b261f071c09022eef03bb4f2003050601400103200402022f34af05320520041803090202010301c020011701020419080030a201a21001c0012e01910701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b0133942807030718472808012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b4790604013288047c04180500,580) else (if page<19 then (0x4b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040102831e1e02011b0307025b33a920021c640a151f07170102031a0f00018001012e2d33e701870402028e2f32f5306f050230f501ff0303090a37232d090234f901032d34ce020334817a2003022d34e6020334810192020334997a02032f34b43203031808020235b20509100180050334c6126e0303358f3207030334b11337034605045d33e7671906014007012f2f2d33e10264070807123f0b0120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c206018001100502020e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524120190500,421) else (0x38d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d2021c220205170d75090231d9401003033299080873040231d03f050507100a060a680a022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc0309182105024001032f8602f21a1e0703050a2c200a0204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b0600,392)))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then (0x1fe010504081006012eef03b3372020031e07000180010133af01fc0d375b05032d33ad01fc0c0344060433af01fc0c0f384c06031c0440030120010304023e03015b34e6040739050134af01ff12160402200103040838030120010304100202020e020208083003014001020420020102010236d70321011d02011e080135bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a0713080110100201202004030133b301f807030e0829371f033e0b022f02a5328a05161c250418090201b501b633d4053209200117030a0104ac010201c03f14680402038d023f020104180702338d03ca251d0e050301c03f030608110602400103200202026003031903061a02011b0a0304e32dfe4e01fc02423d41020103010e0901021d11003286010231dd01022d31db0180030131a218270306080703060105040203750f0130861001a12f1c060604740901308601e01c06010d0602308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603903c03030e101c0700,524) else (0x1e0240030120010302043c030101f8318a5030053b390701200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a23060232e102cc01850e2a031f07010204020235b2024037031c23070335f7661f1a03031c07014001030208020234e8437e0f040635ab027c040b0a0623080301fe010608221107070201fe0102160623030408025d2d31f102b00e08040534101d01410d0636d70102162902010301180a0101091b1d020109130801018934a4021c4d2e2a0a12090140010302100202080810030131d902cc146a0705062d31d701cc0601f80106211a060a032c01895b30fd1a02b0021409250c031c110709060c0617030201030f0a1a0120200202021e02030101895b33c97e07211a02010301170c025b32cb1c62021c600f100205021c0b110f02019d31910180403f0908070301c31c200a0710060235ab601e22072006020f011f0b0032b201023287010217328501800301338201bd062417037f070130b201c01d0a1706047808012fb3029f1e2207170d75080130b201bd062421087007010283111e0f010905096a090130b201bd0624170613070230b201c3242604032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322307190a0101c03e01050418060101c03e01050c050201c03f050408101e0700,600)) else (if page<23 then (0x180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0903050710020180601f0307080607020180601f0c080429070135901d019b030204080f21090133e701f00f0908303001091503061a1e0e012d01f92efe6e2674260c1a12060107100f09012625130231aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d03080201b55b33e760031c08100b02011b0c0132ac018047083505032f02a532860405161c2508030180403f030204060201882c5b30fd1a02b0020d1124020a032d071b061a020103150232ac01c7083003020202180901018040013e04040180411e20050506025801f82f850285720e0a06012f17090c0302bf338b21101109050917350401170d0135f760031c060b12020109120b011c0180600309031005041c0a031c018060030c100903190b0a0201b55b33e760030c19021802010a0c02019d2f3286040503173b0709035b32c91e018060010e1904160304060d0235f760030c10061d02010901110c0130e701a52024291320401f09080f110d020180403f030e050235aa01082d34e93f0818217f070430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030501c7041c18030606030180403f05040401807f020601c03f0302040503028a6060450308060210043d15130e340205090332ac0180403f09050432e15201ff050c313942080535aa08380180040633b301ff2120013610070701c10e30050401071008010180403f0504090f0701019d31910180403f05040c0c090130851c02d85b5718060201c10e300504010e070235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a0620030608070306200c002ed70390019c03010180010132810808720401029033c8140a384702401f0900,716) else (if page<24 then (0x36e3010603a4010603a00106039d0106039901060395010603900804032120060136d70309080403101918090136fe041904060e0601028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c030080703022407000180010131e40718050c2d06022f8501b301d70a1a16264008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132860104329c020457040231f81c010307111009460902404002022f8503ea020332880c2f0303328018081708090126080320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709180f0a262009080f210e001b01eb0180600f10063b080101b5328d01800f401107203909012d31ab0190600f0306083030031c090d0232e8750b3010030c0a080632e8760a26020802050306030c0703071f030612025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060203db30b201a01e221e060c0e1f090b030180601f03060830200800,469) else (0x1c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d0703040394090c03180425070101892d32d901f0080741010a0c0b220c0234e04d019004032120240800,349)))) else (if page<27 then (if page<26 then (0x40010310040429040033c4010232d40102019d01032d32a9020232930102338343020201b430a302f5022c05027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f69080133c61d630301018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c4210717050433942001070c04071108033288380401050203190c015f0b0133c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f4c130e0133ab070977040231e6436e030233c6160c4c040234c43822262612060132cf30100183040230a102e307182d0b03600802339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f04023291186814040232ff0105713290020532d13010018304037132a97a0303338110091763050333c6010532a96e0c0204280600,473) else (0x7131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001012f34bd026b10050234dd018202032f34bd02730403080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080134b96a070708040e2f080135e3010310010308200202021e0202041c200301400102081002015b33cb04080664061018090334af020606640707020612200b022d33a901f807051c0604018730fd1a02b0020d10250f2d0205071a17090f110101f807120f210502018834a5146a07070c2508032d33a901f80721050434b96a07070812170a080202010234a5146a07211709010e090101803d122907050907015b32b101f015018205030838020233fd010333eb4002033010020233fb37020334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d5b0230e001ef083018380671130520110e0236d70106038d01065001a807123005035001af1206200a060301852f34bd022d370741080436a03707142d01070708014330e570503807051b1424120b0201af14240a080502400103100206290400,482)) else (if page<28 then (0x32d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c0601338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e02010c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002012e33d301840602066a030308082e0f0d010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e050134ab0104019d339002080b050133842b06070705115d0a09013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d022c0500,434) else (if page<29 then (0x4004020202020c03012f33a7019602640102030902330b0201b532ee020406020606640806310c0331f201d42801020c0c24050b0a0135b208061032301e20080233c467020301f831ce184f040333fb0104019d32e0020433c63730070905010180010340080803012d34a0090e0920070c02340608290a0e0202eb019c32af080655070702018834a21709204838090106310b003299170d6304012d2d2e31d902d10e340e28510a0101f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a070806042f33b301866a090501031e090201f00f03021c0502019101020b0109060301f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f2009080230e201a404183f0504018041023c0404048931e1045c20030607020180403f03020408070132e15201ff21200136103a09022d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18592e0800,519) else (0x4201014001010a010101a5010240010204080201060101404002027801033808020204010201c1370721200104070103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d03040236d703041e0405038c030919040536da1e04030536d822021d0201090701452d99067a0605012c018902d12f8702c90314294108080f230d052e35ab027c040835aa4041071e1d060559015a33c64048090f081b02010405320f00018001012fa002ba3505050e096f080133b51a40030110023e03011004020202023c0301100802020206020204043803015b01b530a402c90318020320070c023320280f0102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a0203802fda01c71709200a0f1011460b02404002023392023b030333983702031030020234ac0c290505171a2e080335aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96a01060305070103280d0b010180040c310400,428))))) else (if page<35 then (if page<32 then (if page<31 then (0x35aa01072d34b17710304806042d34b17a027c050533af01847802040e303c07090401f801020421050334a21007294116060431f302b0020c0e0a1e020337070f12200e022d33a901f803062f33a901920264072107042d5d31d71a01b878020a0a09250f2d070906120f11130234a20f0e23410721070434a5146a07130e17070334b96a070f120f0809080201805f100c04035c33c6170a1f4110171b09052d5934d202116b0708161a030201030137100004b1010133b601023388010232cb01024332c902024332c701800301019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e30030701c80f2c060107070310600a0131b601c03828015f060131b601cf290625050230cf02b32c030401cf290724040233842b060e0505032a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201a33e01070710060301cb380601170712070201b7182906012106037a01c0040832010a080f0f0a0201c038072808050201c038072e0205022e213e0801b603070215190604020201090107080805090151180171329b4b35040101f806011130050101f8060121040201f807020401fe011110200501010d180613050401070a1004520d02070f0227030204010707220b030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c043608000180330200,596) else (0x200107070907080302550a010711101705050710010d0c4f0c0101b72d33e810560503060240030108010302103003012d01b431f70187086919062a0901018834a20f01304227070235aa202048040335ad027c030433bb01f0020d2120032d07210a022d35a302062f34bd026401060819080234b3066a070f05033484018e0140161a050a12090201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201ff050c070a050201f80711100120060101e2349e36110b1f060101ff050d0f0f1206012d33a50601f8010608131d09022d33a901f8030634a21729410711060433d801857a0809050434b96a070f040501990707080210060301885b32cf018078180e0217090234ad01807e1514050335ad01930a0a1605023485018006731e0c14070201ff0809110e080a070103db31d0060c0d410d540802400103083802025b2d31d902c9177404082b09023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080135aa103048040536d70102041e050434a00f010729490611061d02050c0104010201fe01020c0a2903070234b96a01020b0133070435901b027c0e01072c08042c018902d131d0100729410107170b0501b55b34c70102160623080436d701061e1d05045b32e601e10102091303041c0201040d0140010208010278060203012d2e2d34a22020410741090235ad027c07113006022d34b96a01060807042e09022c018933a9771030060534a20f01072941282001370a00,576)) else (if page<33 then (0x1f80703020c30060132fe20044d07142d070101b22f31a550018710481207071305290d015b32d101f807050c070722090130d002b1183907410721080201f80703021c050201f807061b040230fd02b1180906314116080330fd02b11809063141070f09032f35a30703050706035b30fd02b118404110070434a50406020604660e0206120b0201f80705030401ff03020c040301ff060b030302b1184041070f060433ab018e6a070703050210090201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05025b32cf7a027c07110e08035a34c90711010d0220080101f807050c111f060101f807030e131d060101f807140418050201990707080111060301f807140d0f1106015b2d33e0450183030507032d33ab01ff03020330070234a20f0e03204128070334a70c066a0721060301b533a97c0183040535ab027e05040501fb04111004030199070f02020e0603018834a7126a07070e0c17090201ff0503091105030199070f0207090116080201ff1404180809060101a001fa0206010302080404080414080e0134b96a010608070c0704010605060709061a08022d34880199010608070c061703060c0133cb040e094e130606021125040c0134a00f0809204f021817050a03720204780f41300102041b06170302010338120003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c700301029c07050c30010707056d0a0140010308010302200202041c02021010600301048731ef400e5c370600,591) else (if page<34 then (0x1fc03090310050301fc0318041411060136d701020702191d023c0900348301012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe0102071820060201fe011110031d030701040202012c012e32ff0180106c08060d0434101d010f3411022d31ab747c0f0a063130010218290d022f33ff018406720311111f09025b32c90201fc01020715080401882c5b30fd1a01b2027c02020a0135023a010607112314032c018731ab72027c0f10313001021c0d052c0189018730d11a02b0020d0709250c031c11080e09032014035b30fd02c917092051171b02013b0c00338901022d338702022d338501800301019d329002080b1161070101807c020141050132c62031030101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b08016c02053a08000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e200301404002023808020101800206030104390200018834bb031c11080710061307073a0d0135af7c07030e30380700,516) else (0x32ec490e1011050231d20201be02201f070a48090130a202d30803061801030b0a470b0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f80711031c12780901019d31d8112b060e0511080204872eea03c50e0402338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af09052111220701028d173085028b33210601041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe01140d2005010601f80106120504010608090109061a080101fe0111150219060101fe01020f130c11070135af7c010c120818033e0900019c309201c03e010182060101800101308601c736144e050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906012d5b5b2d31ab01f0010e070203152030071825110101fc03030618050201fc0309030401ff0306081020060101fc01020918011f070101fc0304081014113c0800,508)))) else (if page<37 then (if page<36 then (0x21e0202041c02020818020210106003010e01cf2101050405050401460b012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d1704020389030b0602040a070201fc0311030401ff040d07091b060101fc030c0c0a1a06012f2d32fc01857307060433d8018573010611060301f807050c04032f33ab01f8070a05021017090134ad01800184010b100716080101ff03150c14050135af018912140c050101f708061b070806010b030c040b081810123f0403410d00048a0101338301022d33810202019d329102022f2ff4038b018004012eac038b057b040101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e070802018a019a161019070a1502590a0130f301f9261907050501991629050202180f510901019c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d00901070703061848400b00,513) else (0x200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e010504460800018001012d31f102bc0324293b24080110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d709100108050301d70a0f08010605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c02020808700301402060410400,309)) else (if page<38 then (0x180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012d35a81003022f34bd0273040308080202038c07080120050110010308021e030110010308041c030101f708060a040201f807030f06180601308a01d92c1a2005021010020231d101fb0735095706032f34b4320303180802022eea1c01b27c73222c0208025b34d002045b34ce1f03035b34e6070110050120010308020e030101e2349e361c0d050120010308040c03010818020232b601f00f0504012607031b03d1190303101002021001030808080301200103100206030120010310040202020204030130891b5101f94050200503490a0033d2010233a701022f33a5018003012e32f306122a6f06012e32f3063c1e510601050304030e1f030e40090132f91b213f040232f91b322e04020e22351b30050101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220470300,424) else (if page<39 then (0x8384003012e52020201ad4f032e04010c042003011001030408180301600103101002021c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c040301200103100202020180600304180a0701024d0a00181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802120f0c032d0304084509012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c02024b0400,418) else (0x1800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440404d0400,335))))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then (0x42002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d010503880403111005015b34c81e020b0501359c01022d34f102023499018502022f33ce180801830502349e01042f33f302042f33f1027e04022f319702b10d010205020702070f43300e0201e134e40f030235c601035b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021b02d1018903035b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c510400,389) else (0x2d349b02022d34990180030135ee5639030101d001fc020401807c02012105012f35831e621e0501358f20190301022d3589187405022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a05030818080301018001032002060301018001032004020202020403015b33e7671f04025b34ce1807015906002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c045806000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b050135b20e573207010356080035cd01860201018001010820550300,393)) else (if page<43 then (0x505073106112807015b319713029d0f0709070e0319030d19270f0134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090134e806045a1c0504018834b80a6e080402046009000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c03090314080302a4010b2d01f931e1051c070305090b0a03041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012f33f1027904012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d01805a0400,435) else (if page<44 then (0x3a6010403a20104039f0104039b010403970104039301042f34b9780304080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030120031f0204063207012a01b607090f05061f090f260b012d2d338401f80712302412200a0102021c030135ab027b080402020602020404180301020e0202040c02020808100301048931e1043d0403028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d4130180040101e01f030204087007015b33e607011069060101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f06030835060201e01f03060833060301e00f1009010832023b09015d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326071128600f00,441) else (0x1b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05015b2d32ab01ff101117094704070b0101e433e25229040203ac31d90e720e05022f35aa020434b971040b046606000180010132aa2001c01c030a130318090108010233da01fc06021c2040070802041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010201015b32b301f0153b37100301650a005935c1020134e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b0084043050231d90180120302028f348502032f34b90140310e0402640900,407)))) else (if page<47 then (if page<46 then (0x1e331aa2501f80a04081260090232eb0e1220490806012d018832a501fc0c020d0920400a0b0201b732eb404904032f01b431cf01f80a040809291807120f06027010000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801400504018932a901f80a0408122f3106080b01358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067208050234b108012057050334b10801710602066a08000180010108020e03010804020202020c03012d35aa02032d35a802032f34bd026b04030808080301100206030110040202020204030101e433d70b521a0f0602038c070107016906006f2ee50202592ee30180680400,421) else (0x338701f80d12482106013585010431d90e57030230f912073c15050231d049170d1b050134ff0d12291807050d080201885b328601e701211807070b0f780c000180010132c401b11e01c017181011010e0a0202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603015b2d31f702c331251a0702040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301025b01022d34d4020133fc01010180010103dd2ed803914604015d34b420030108010104010102730200018735af020101e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a03022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f21040609010188018730fd1a02b0020c013502410403720e000180010102020c030132ad181b02ff4b080602020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1020201885b33d70180040134b3067a03015b34b901403905013282019101a60931100e010b16700b00,452)) else (if page<48 then (0x1c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001012c35aa0841170d1201810800308101800180030001807f020035ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d0244050201fc03090f092f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e0801029c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a090135d8010435ab027e027c05000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a0600018001012d5b3286029d1633170d12080a0102020479040035b00102358701022d35850202018934a90180030134ab067a030134ab0e72030101885b319702b00a02030732090233b201f80d1b040332ab01f80d09122040780800,448) else (if page<49 then (0x2bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05090301f00107030421060208020e0208071907031e0a0201c0310e051c05022202af11010f3f06035b32af01b7072317060402c9310e09040401b338060111060707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e010090638050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05055538019e010712060738019f09100f05063801ab0d0b041906052eea1b516a018f10301110090433ab04060e040519010809100f03070d0803041907090f0803028809100f191306041103110408070306030c0a03018d0401a229040d1004080402ca3f0703071001030b0903308d02d70a201005050a01b60a20030d050a080302e120070907080907020f0504010f08071b08080806080d0212200601060b0603011e19071305045602eb0e010910060411190e07030601090804029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df100e01050406070202bb2019080706030a01860900,556) else (0x2aa0e330707011e070232c503020c102f060301c0013703042eea1b01bb0196193106042fd81b4f01fc01020903090c200c070d0301f00107030418060202ac03300f0915060202bc09100f191006036001900f09182006056001900f091f19030d08030f05041f1907090f080201c31a0a17010e0602019f241d0305043401ac0c04040719100904019f1031030d030c07022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301d70a1a04040302ca46030711030308080202e02902030517030408041a1e010501030507022d01e332be070718022f17010a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e020803010e2306070b0502018d01a63003070907030c03070b0101c0201003041c140c0309040f07030289083007080505070104010101cb1e1a06011707070809022d6001900e0107210f0a100f07030d013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f2807210101870900,489))))) else (if page<55 then (if page<52 then (if page<51 then (0x2d32fb01df030501c31c11080705022d32f901b73908030422080120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e2306022d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060102ba1509011127060201b001c3320304010c12200a18060201c0350901050c0718080101c007191e010513070101f00107030410060201f0010707050b060209130903110c18070301b718020501c00f12170403339417020503050602f9010702ed0107070404121e0201070205090709025c01c2271a060117010609020a07070507040602041724030112060130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a0907020609060b1e0106030f090101b201bf1029040401c0200205019f221f0305019f241d030507050a2111180705080202a937040c0c0703020d09010c010101c80718012105050185019f0718041e18070401cf18111217070707020185019f071822180705020b0a011b01830401ca22040807040401ec04050303380a01870900,484) else (0x1e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070131f002be18020807110703061b0f030e0f060202a501075001a807111028060307140d20080503018801b608023001070721090101a708120807031f1f080101c0380204060b10030503110d280404061b0f19040407060b300805042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c0601182703020408070504180a013209080304030a0410090101a201b20e310e030d070301c038020407061b20180504029c3f030e1007060301d72404030302e9411f0301030e070101c020180705050201c0201f030401e0180703020c06010201de020e0f05310702030d0f0d040807160b0901019101ac142803050f070201e71803022b0806022c040803040903030603090b0101c0010601020b01091820070501c31d100f040302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f05140717080201880b00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102aa110601210f30070101cf10190601052b070102af05090121172801870800,508)) else (if page<53 then (0x2b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070107062a110807060301cd022e02080205031c090101b001c0201e0111060101051923040c020c0105040c0c0102bd011e1904040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b329070920070601070c02ab08010526040a0406180c0202ca0711101703011d01090a032d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705012001031002060301400103200402020202040189040002b00f0504010f080741090102b201060401d10b100f050301cf1103100c05030198070812040501e0100807040301e70c0804040301b1040c040803033e01880900,418) else (if page<54 then (0x30100202300103100103040c04030101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020101fc0201700401600101400101300101240101220101019f1e2a030301bd03271814050101bb05201f12050110010101e0071701060e060101e01e01090b050101c0201f09090501080101019f1031030401c020020401af1819100f06060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e0107021b040f0a260b0102b329040f04022101fc01020903070e200e240b0102ba2902080b050202c7010502c2010502bf010502ba300c0222018a0600,415) else (0x2008380301400102100102022002010818020120200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e030401bd0a160a170109070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c020220200202201c04018d0400,324)))) else (if page<57 then (if page<56 then (0x301020030101f0030c091b1d1f070140010310021e030101f00f0306073406024001031004020201f0030c091f19031c08014001031008020202060202040418030102b10d020820191707012e31c1400302103002022f85038a02032020020220010310101003010f05040720030204180f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101f0080304030d060232af0103400103200802020206020204010301ae0201db030f0d020104090202ed030309010303070201c02019060208060102b32c011d010c060201cf2d020401e00f0d030a050201ef010531eb2d0f090706020191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f0302041806012c02be32f91b3711060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102d82008070603019007001e01030e0240030120010310010302043c018f0400,426) else (0x19f1e231f04024001a01e221e050302b32903040911060301030b1023040b0f080302df0d0809010c06010f090304111206080c070a02019f1c020503120a25040402a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a070108010101c00f110f100502019f1841030311030429040402ad01064001a01828040401c020020401b7181118040302a00f290a0204100808031f110807050407060801040101221a02010306120703030a0102019302002d31b7020102a407110701470601040308040c0444070102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e11112609012501f80703150722052109012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0101f903090208040c0429100b0b0102af180110300706010f02ab041404060b032d030401920c001b02cc020c2005021b02d119030310010301f00f0302031040070120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a203005012020020232fd102001910400,474)) else (if page<58 then (0x380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060160019c03091f19060501bb14110f0d0309070101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e301025b34b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a9112b082405012001010103030503092a0403081c0b0102c72d0f1b040101020c090329040f0802029e1533030303040f020130060302c7022b060e160601040e430302029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029d01020c070201301709020a380205070a0607020c360204080c040d01930900,412) else (if page<59 then (0x200404030101bb061f1c0303010199080001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101050c0d23050501c0201e010504060102b7031807112d060202cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0401950300,378) else (0x1fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc030903350c0309070a0201fc030a5204033c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180802025b33e6070140050120010308023e030120010308043c030101f80703052805023499010320010308100202020e0202040c020234c601050b3005014001020820020101f80703021329060201fb04031520091f0701021e02011010020131ef40020208380202202002022018020233ab1010080401400103200206030140040401990400,337)))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then (0x200103020838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c0504080f21070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc03120a4405011c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020101fc0309080b25060201fc0303061f191f070103901e020101fc03090f102806021001020304030401070925040b100b01202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c040020010201fc03111104020401020240020110010202af1c020930019b0600,378) else (0x1401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b0030c090304190c18090102cc010602bc0c041904060e070102b00c030504030c10190c0a01010e09181801070106050a0101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c019f0400,377)) else (if page<63 then (0x20e02016f31e04003020838020232fd01036f329002033010020233ab07090302300808030101f00f062204030c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c030020501b70a2f0803040301a608005001010801020440020101fb0411071824060120010201f00c032004011801a50200,354) else (if page<64 then (0x4001023001020410020101fc0303152905021a02b00201090310250f09010e01013c010237199202053919910208360502301002020c0402011a02b002010b01070911140c030c010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e0226070233b20103019d32970c0201ac05002d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010621060201ff03020c102f06012d34ba02032d34b802031001030801032f34b1020502be010502b70801200402021e0202041c020201f8070315040301ff03020c0718060202c007100c20050101f00708062a05020c03050403150c031809012e30c1028a02091f0f11080133b301024001020810020102b007030202083207022d32ab01f8030421060301f807140d200f01a90700,401) else (0x10200202021e0202041c0202081820030132cd0103103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f061b040201f00f0306040301f00f05030401ff03020404035b32b301f001020c060502a901020b01070218080201f00f0505172006010c060a1103050201ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c01014001030208020201fe0105010833070808013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e0101100103040838030101fc030903152f06015001fc03212d050101f00f0306182306011001030420020208182001ad0400,386)))) else (if page<67 then (if page<66 then (0x3e02040301040201bb0300018501056d01fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f90605130a1f060101f80711070c1d060101f80703022b050202b00703040809060301f80714041811060101fb04031e170901b80700060240030101f80304030e31060108010302103003010801030220020210102003010304030b03270a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c07190707014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c0301100802020206020204043801b10400,404) else (0x8020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe0114141901be060004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc031216040201fc0303190c19060101fc03090310141101bc08002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c0401bb0300,406)) else (if page<68 then (0x2ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed120603071806012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310020201c50400,304) else (if page<69 then (0x1f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002020c010302020201cb040034d301032d34aa1003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c030101f8070305101806012d33ce20030210100202180810030120010308020e030120010308040c01c90400,330) else (0x1c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d00700,317))))) else (if page<75 then (if page<72 then (if page<71 then (0x2b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f030134e601022d34bd02022d34bb02025b34b902032f34b1020402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e0201db0300,320) else (0x1fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040034db010134ad010133ff010133d601015b01022d2e02022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb020034e901015b34b00901ea040008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08070101e90600,313)) else (if page<73 then (0x1d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282028f0200,278) else (if page<74 then (0x1b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db02b10200,278) else (0x19f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d10200,278)))) else (if page<77 then (if page<76 then (0x18601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de02f90200,280) else (0x6b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d01010189039b0200,239)) else (if page<78 then (0x4301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c70200,214) else (if page<79 then (0x4301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004703e90200,230) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b01010236a302002b36a102002b35f902002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d1020001b333bb0200,166)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5092 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5092, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨985,0x6c8b58e24a11808742000fe07b03d01d40e106c82f01740b805802b41520a004c821c100070035016009203c01d80e006e014,15,0x1ee05ae0b7b23c2030c96003d90eea2e8c8f38b5e27a2006c9cf0eda⟩,
⟨5092,0x1bd7d916a6c3c0100078838416e0a004001fc0e806e030017c0b405802480f806e02000f805001c005,14,0x55283e3159e050089a0a1813b215ec16b13d3279a48a896a0ab0⟩,
⟨195,0x6f5f757b22d4d892846021d0c804001fc0f807a03a81c20d905e02dc1600ad054828013c08704001c00dc06a03001680b004901f00f0070037010005002000e,28,0x18ee383419b93ba0aa64f9044e8fde0ef01dfc5a880c30f6c2fb09e013ca279c4f4c9e88b9823ce2e8c9e6801b26f44e4896012d4⟩,
⟨195,0x1bd7d916a6c49423008003f81ec0ea07083641780b805b82c015a0a9050027813208704001c00dc06a02c012407c03c01c008002000e,34,0x3dc0b5c16f6478406192c01746479c5af13d1273c4bbc6510eda151a3b549eb13cd1dae0fe0746079f19682bdc6488e8618624bf09900c4e192e4ca098e0ca9⟩,
⟨1974,0x6c8b5362150f005f823c100078838416e0a004001fc0e806e030017c0b405802480f806e02000f805001c005,12,0x154a2b3c1f08140226828604ec857b05ac4f4c9e68ab0⟩,
⟨195,0xd9108c02000f607503841820bc05b82a41400990380160082031,87,0x31dc70683372774154c3db089d24484b3895f12ba0f702e3c7ef0b5c0ff82e0c5bd91e117d64f8c061870705f41ae81b903d915ee1e7c6488e8c1d0c0fe061892fc2650254c546932026383b4476a8ed719521bc86508d4420b83ccc82b90171e8e4cd89778ca2189c325c82a875d27ac4f006af0b991746479c5af13d1279a4f209e10b6c0ea64f289e713d30ba01d2c3a007340e88242800d8cb40e8e4de89c9139e⟩,
⟨985,0x23010e86a01fe0f207503a017c0b805b82c0152087,4,0x189a323c67a8caf⟩,
⟨985,0x6c8b58e23008003fc1ec0ea06082f016e0b0054828010e08003801a80b0041,27,0x3df867587a40f1a1f949600b931fca4f8c5c20b5517063f7c5a703d9263c4ca099b13341e8e417082a93d11730479c5d18cb4⟩,
⟨1974,0x2300db06a01ec0f207503a017c0b805b82c0152087,6,0x74a8c4d1efc33d46578cb4⟩,
⟨5092,0x36fdb2111805e01e40ea07482a410007f03801a80b0037,6,0x7f28b5116aa1fc07ef8b4e⟩,
⟨5093,0x46010007b03c81d40e806082f81780b705802a4140087,7,0x1ed898f1328266c4cd07a39055⟩,
⟨5094,0xdebeeaf645ac707f027813008003c816007c03c01d80e006e020,17,0xa18076e28fc1fb04571074154c3fe07c90ab44f009e513ce27a648589600bec⟩,
⟨155,0xdebeeaf645a6d12508c036c10007f03d81e20ea07082f01700b705802b41520a004c025810e08003c01c00d405801f00f007603801b80a004001f,53,0x65f015c0dfc4320565134a46905f40e6412a646cc8320e7320d03f085c98b5c01360cdc638844008aa03f006e13bd27804f289e713d300364e489cf13aa10f2203c90b1269259a4c1498e92f126403e209f20bec25802e605d191e727a24f349e40cb4⟩,
⟨155,0xdebeeaf645a6d12508c036c10007f03d81e20ea07082f01700b705682a414009e04c025810e08003801a80b004101f00f007603801b80c4050020,20,0x21f83fd04a9810a0222154c04d875d27804f289e713d323ce006c4078775242c4f989e693c8⟩,
⟨155,0x6f5f757b2211804001ec0ea07083041780b705001c00b004101d80dc062028,64,0x1cc62a9427880ce110812d0063086f161c2fa08d98bb420c839cc7e10b5116aa026c9f31305263a3e2069c0fe710083ccc80b93e527c82fb082a93bd278035789e88b9823ce2e8c2e807400e681d10485001b19684e781ec87470e964f349e413c216d81d74061867b0ea64f289e713d310f21dd496012cd⟩,
⟨266,0x369db22d3689284601a90bc04001fc0f107503a01c20bc05d02e01640b00568290140098045021c1000790300160070037,25,0xe671cf64554561915e200c364455f102f1fe8351c87e09530f702f2c9e713d327a2479c9e693c827244c7098e9320⟩,
⟨155,0x37afb2211804001ec0ea07083041780b705001c00b004101d80dc062028,83,0x44d04ec902f0374364419b8d6718e2115403a805e019c03701ea0553023a0444587095323662ed0739917322082f085ca0b5802144bc49829320263a3e207ba8d381fce202c4020f33202e4f947ef8b5c1706478404d92c0242c482482a93bd278035785d191e716bc4f442e807400e68242800d8cb427244e781ec87470e964f349e413c216d81d74061867b0ea64f289e713d310f21dd457b880f⟩,
⟨266,0x1bd6dbded3b645a6d12508c035210007f03a81d00e105e02e01640ad052028013c098045021c10007903801800b004101f00f007603801b80c4050020,58,0x50c0425019a10241e68166023a2cf858711a410ca11002b200fe0aa6115422b808e063c485092092a2259048789221231257c4af495d92ba171e1ff00850bcb0eba4ef49e013ca279c4f4c9e891e7003a006c9d506df0e1421e43ba8beb17322e8c5c193e3279a4f209789320⟩,
⟨155,0x1b2211804001ec0ea07083041780b705001c00b004101d80dc062028,77,0xf1f1cc6033827883d0095c4b249638864023a21bc58711a417ce46cc5da10641ce645cc5e10b9416b00428982931d1f103dd469c0fe710162010799901727ca3f7c5ae0b8323c22fac9f1809b15ee1dd44079055277a4f006af0b991746479c5af13d10ba01d0039a07441214006c65a1392273c0f643a3874b279a4f209e10b6c0eba030c33d875327944f389e98879⟩,
⟨266,0x4001ec0c105f02f016e0b0054828010e036,11,0x33ac7bf078d0f264c78994133626683d1c82a8cb4⟩,
⟨2149,0x6dfb6422300bc03c81d40e905482000fe07903801a80b0041,8,0x16102cf45900b5514ba23887ef8b4e⟩,
⟨2755,0x4942300d484001fc0fd07903c41d40e105f82f01600ad052028013c061,18,0x7820ef51cc635e48918aed1c1a35b47460ff420123fec9d512fe26384b88982931d⟩,
⟨2064,0x6f5f75624a11806a42000fe07903c41d40e105f82f01600ad052028013c08003c81840b004101f00f0076038,12,0x152e22104080bae10de2fa0561939225804b3496a0bec⟩,
⟨5095,0x1bd7da76c8b4da26612508c01ec0e8053021c10007f03c81780b004101f00f0076038,25,0x11414301dec433889e16f43e486648a5812a62c8040b8b2c161022689e713d315b64b5008d92c027a24f349e4001b⟩,
⟨2064,0x37afbabd9169b44cc24a11804001fc0f6075038417e0bc05c02c015a0a9053028013c09804382000f2070035016008203e01e00ec070020,30,0x3203e3147e07e00668553144815fc54b93e716aa20407c4086527804f289e713d327a22e608f38ba3279a4f2000d8adb1eea48589600bec⟩,
⟨5096,0x36fdb2111803c81d40e905481e00e006a,4,0x1fca2d445aa8fdf⟩,
⟨5097,0x46017c08003e41ec0f207883a81d00e105c02c015208003e81e80c203c,9,0xb75205e221c5760bb422e43f089c9139e⟩,
⟨5098,0x1bd7dd5ec8b53624a11806a42000fe07b03c41d40e807082fc1780b805802b41520a004f02000f006a03080f807803b,19,0x29004420a24152e21805ae0b9327d221bc5f40ac31746479c9e693921eea4b3496a0bec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2064,0x6f5f757b22d36899849423008003f81ec0ea07082fc1780b805b82c015c0ad054828013c098045021c100070035016008203e01e00ec070020,41,0x89e0afe2de82a98f92193a21bc08891a419222fa04a991b3209a41908340fc216a24fa87c40d3827d020405f613c027944f389e993d11730479c5d193cd2790006c65a139e10f22b6c90b12d4⟩,
⟨5098,0xdd56ea76f7b4ed6469b446021d0be05e02000fe07e03c81e20ea07402e816008a04001f80f206102c0104078038,15,0x21f84d28b081a8e20b84a98bb112f22f6c40e93ce27a24f349e40bcb⟩,
⟨5095,0x1bd7dd56def69db22d36899849423010e84001fc0fc07b03c41d40e807082c014c09e04c022810e08003c816008203e01e00ec070020,26,0x3203e3147e07e00668553144815fc54b93e727d44f009e513ce27a62e645d191e7279a4f2000d887915b6485896012cd⟩,
⟨349,0x37afb22d36892846010007f03d81d40e105f82f01700b705802b815a0a9050027813008a04382000e006a02c010407c03c01d80e006c020,67,0x5742bc00ce17b627640688d6710fc154c08e913c087436444d28111161c4690648902f200635244a991b31d182ed08268aec22e644105e10b9416b04f9c9828ac3263a4c7069c0cbd1fbe2d705c191e110204b3490b13bd27804f289e713d317322e8c8f38b5e27a24f349e4001d003632d09c9139e10f22b6c3d78f75⟩,
⟨2064,0xdeb6d3b539a6d11808742f010007e03c81e20ea07082e81600a9045021c10007903a0160082038,21,0x10ce21ac310867e8d4721f831446648b2412a62cb05840979105c20789e893cd27904cfc9a58fdf⟩,
⟨5095,0x6f5b69db22d36892846021d08003f81f80f107503841780b0054822810e08003c81840b004101f00f0076038,16,0x10c24b2096712bb257420405c793ce27a6479c43c8beb17322e8c9e693c8⟩,
⟨155,0xd9108c02000f607503841820bc05b82800e005802080ec062028,65,0x9e713b2227889e12ce16f44690963900323664fa45760bc217282d609f3886f17ce2b0c98e0cbd1fbe2d705c191e117d64f8c0ae8f751fce3ccc80b810a15b61ebc04d887920aa35785cc8ba323ce2d789e885d00e801cd03a2090a27244e781ec87470e964f349e413c216d81d74061867b0ea64f289e713d3⟩,
⟨349,0x6c8b58e23008003d81d40c105f02f016e0b0054828010e08003801a80b0041,14,0x96007e527c62d545c193e81fbe2d3808513e527a22e608f38ba3⟩,
⟨5095,0x6c8b58e17e0bc04d816e08003f81e40dc05801f00e006e026,10,0x50c0a86086e28fc44e8405114420e83ba07fc⟩,
⟨5097,0x6b235361900bf04782300e105b82c01520a004c021c10007f037016007c037010007c02000e,12,0x189230b819b89d908aa0b5806e13bd27804f289e7001b⟩,
⟨5099,0x7c032010007883a01c20b00568280122087,2,0x63b8e0d⟩,
⟨5095,0x6c8b4da2300bf05e026c11e08c04001ec0ea07082e016e0b005682a414009e04c021c10007f03801b80d405802080f8070037013008002000e,27,0x2d4483413eb12a60cdc08893ba0aa64fa49f392f126403e209f213c027944f389e993d11730479c5d193cd2790006c65a1392⟩,
⟨5100,0x1babcdd09284601b60d484001fc0f607903c41d40e807082fc1780b805b82c015a0a6052028013c09804381e40c205801e00e0040010,22,0x1ea078000c210701d781dc0194154c22a93ba175c0cdc5f413eb15864ef400d9392242c4f8c9789320⟩,
⟨5101,0x37afb4ed4e69b44601b60c803f81ec0f007403841700b705802b81520a004f026010e08003c81d00b004101e00e0040010,31,0x1e001ea041c075e03282a9845527740cdc61710111f2431446648953165825e441708e2277a4f009e50cb42718485808d92c027a24f349e4001b⟩,
⟨2149,0xdd5ec8b4da24a11804001fc0f6075038417e0bc05d02e016e0b005702b41520a004f026011408704001e40e006a030816008203e01e00e0040010,29,0x89a161028905900a3f27da2d549f612f126403e2069c086527804f289e713d327a22e608f38ba3279a4f2065a0f7517d84b0096a13e3⟩,
⟨5100,0x6eaf645ac712508c036c1a908003f81ec0f107503a01c20bf05e02e016e0b005682981480a004f026010e08003701840b003e01e00e0040010,33,0xa18022a2a203c0089e00c210702bf841b075e0770065055308aa4ee819b8be827d62b0c9de93c027944f389e991e700364e485f6121625a84f8c9789320⟩,
⟨2149,0x1babd9169b449423008003f81ec0ea07082fc1780ba05c02dc1600ae05682a414009e04c022810e08003801b80d405802080f8078038013008002000e,39,0x15fc1690553087404446488953209a41a07e10b5127d83e2069c13e810ca2b6c3d793e725a84b00925122a242c2fb09f193c027944f389e993d11730479c5d193cd2790006c65a0f75⟩,
⟨5095,0x1bd7dd56d3b645a6d11806d82000f607883a81d00e105c02dc1600ad0530160078038010007c032005,23,0x2c388030b20205e0f505e110fc0f0041344a9841c00c201801d781dc242c4f389e993d1279a4f209c900ca⟩,
⟨982,0x10481d007803a01c00d8048014,3,0x1e001e783d6⟩,
⟨2064,0xdeb6d3b539a6d12508c035210007f03c81e20ea07082fc1780ba05b82c015a0a9050027811408704001e40e405802080f807803a01c008003e019,18,0x1eb12bb10202b0c56d80de0f5e2e3c1d993d11eea4c70065001b17d62e649e693c8⟩,
⟨155,0x6c8846010007b03a81c20c105e02dc14007002c0104062028,94,0x26382ba09e20b3c0111217244823a09089210163a047459f00d10282018058711a408382f9c5468953236641348321167220845705e10b9416b020409f380ca0aa611549dd033727d64bc49900d38197a3f7c5ae0b8323c22194315070705f41b0c42e03720136030c82a93d6277a4f006af0b991746479c5af13d10ba01d0039a07441214006c65a1392273c0f6479986f21fce405c82b815d0cf61d1c3a593cd27904f085b607530eba4f289e713d3⟩,
⟨195,0x3757b22d6387f02000fe06082f016e0b0054829013c08704001e40c205802080f807803b01c00dc064020,23,0x138444f83ba17680fd851205161074237c64f85530ff84f982ad13c027944f389e9890a17d84b0096a13e3⟩,
⟨1731,0xdd5e6904941fc0f806402000fe07a03c41d00e005e02dc15a0a004e021c10006102c00f807803b018808003e014,14,0x5098c770b800cdc28a057f069c0f003ae87af23302fb094d13e3⟩,
⟨255,0xdd5ec8846010007f03d81e20ea07403801820bc05d02dc15c0a9050027813209602c0104076031,57,0xa5a0a6c43c804b0d47066e269407f80ba0a2c4ee82a986c31ce63a0074603f81862327c6508c4e277a4f008f385d00e961d003a2090a00364da09c9139e27543dd456b13cd27904f0891193e31a70357898e12f125f84c807c40fe70ea64f289e713d320aa32d03a3875d⟩,
⟨846,0xdd5eb204941fc08003f81d40e005e02e81700b705702a4140098045021c10006102c00f807803b01c00c404001f,21,0x5c6066e1154220057f069c037007e075d277a4f009e513ce003632d03d7919817d8485894d13e3⟩,
⟨255,0x6eaf64423008003f81ec0f107503a01c00c105e02e816e0ae054828013c09602c0104076031,42,0x19b8c5500b6254c22b804d02224ee82a9834e01fe4f006af11e70ba01d2c3a007340e88242800d939227542b589e693c8278448589f1931c25e24c807c40fe70ea64f289e713d320aa32d03a3875d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨255,0x1babd9108c02000f607503801820bc05b82a414007002c0104076031,60,0x143013883f684b402280474431086f161c2fa08d98bb420c83f085a88b5501fe030c3be10550ba01d0039a074400364e789d50f331eea3f9c80b905715ac20100ae92cd25a84f9096013e317d80f643a3875d0f5e4660485074b17302e8c8f393d1279a4f209e10b6c0ea64f289e713d3⟩,
⟨255,0xdd5ec8846010007b03a81c00c105e02dc1520a00380160082031,60,0x13ce27642e00c5f1426334462d011018920cdc9dd055305b01c1c17d06ba06e403fc97893201f104f90960129a24462fb09f1905527804f445cc11e7174617403a00744003632d01ec8f330de43f9c80b905702ba1d1c3a58b6c0eba4f289e713d315ac4f349e413c20ea61ebc8cc090a⟩,
⟨1478,0x1bd7dd56def69db22d36892846021d08003f81ec0f407883a81d00bc05d02e01600ad04502000fc06102c0104078038,17,0x100423004244802900927d42f089e98b991746479c9e693c827484ea896012cd⟩,
⟨1731,0x66016e0a90500264128087,2,0x6188c4e⟩,
⟨258,0x37afb4ed9169b43e010007f03c41c00b705802b413c09804001e40e805802080f807803801b80c8040005,14,0x65045707a8154c08d810227804f289e713d327a24f349e412c0⟩,
⟨1478,0x37afbaadbded3b645a6d12508c02000fe07b03c41d40e005e02e81700b705802b41520a004f022810e08003f016008203e01e00e0064020,42,0x6b68d8b200203384d280c610fc2c385ed91b320c82e5008106c31d182ed02e313bd27804f289e713d317322e8c00d9392273c3dd456b07af23303f7c8f3931c263a4bf09900cbd27a24f349e412cd⟩,
⟨2064,0x1bd7dd56c8b58e24a11804001fc0f607a03c41d40bc05c02dc15a080030816008203e01e00e006e005,9,0x100423004244802900902662f089d213aa⟩,
⟨258,0x1bd7dd56def69db22d36892846010007f03d81e20ea07002f01740b805b82c015a0a90500278114087040016008203e01e00e0064020,35,0x26946a489ac142617102e00a240228047458711b3172804083618e8c176820402e3129a27a62e8c00d939215ac1ebc8cc0fdf23ce4c7097e1320197a4f449e693c8⟩,
⟨1478,0x6f5b755b4ed916b1c49423008003f81ec0f107503801820bc05d02dc1600ad054828013c09904382000b003e01e00ec070020,38,0x29d851607c2154c95f011c144815fc41d03cd0b5c1ff05c78bc21d180fe03618c9f27804f289e713d323ce006c9d50f7515ac1ebc8cc12fc264032f49e890550ef82fac5cc8ba3⟩,
⟨1454,0x1bd6da76c8b58e24a11804001fc0f107002f01740b0056827813008003c816007c03c01d80e0040005,26,0x30804d24280f3c0668553257c4aec512057f107416b83fe0b8f27804f289e713d323ce2b583d791980ef82fac5cc8ba3⟩,
⟨2149,0x4001fc0fa072035016007c03c01d80e006e02c010007c032005,3,0x37406e070a⟩,
⟨2755,0x3591a9b10407c02000f1074038016008003f81f40f406102f016007c020,5,0xb7a113c17209679295⟩,
⟨5092,0x3591a9b12507c033810007883a01c00bc058028013009404001fc0fa07203501940c205801f00f0076038016008003e005,19,0x39884d284f110fc12bc9640ac30880219428c057f277a4f009e513ce0f5e46603be086f⟩,
⟨1454,0x6c8846010007b03a81820bc05b82800e005802080ec062028,74,0x18f123f011c031406080ca08ae154c9f20b3e161c46905f391b31ce641905e10b940b5c17185f581020ef81c289e00b9917462d782e807400e681d1000d9392273c0f6479986f215ac20103d79198121434e07ef8cb41abc4c1498e8cbd16b847848f393d11fce405c82b815d0e8e1d2c5b60b8301fe026c33d93ca279c4f4c9e693c827841d4c3ae9055⟩,
⟨258,0x37afbaadbded3b645a6d12508c02000fe07b03c41d40e005e02e81700b705802b41520a004f022810e08002c010407c03c01c008002000e,38,0x4ec8e0b0af031dc16903370aa6115405e83af0d8610bc1f88e8c17680408408122a242c4ef49e013ca279c4f4c00d939215ac1ebc8cc0fdf23ce4bc497e1320197a4f449e693c8⟩,
⟨1478,0x37adbaada76c8b58e24a11804001fc0f607503801780ba05c0254100070037016007c03a01c0080020005,29,0x85601002f605428a241144227494c128125824b3895f12bd25764ae841d07fc171e2f0874603f823ce2b583d7919817062fac5cc8ba3⟩,
⟨2064,0x1b22d6389281c008003f81e40e8070037016007c03a01c0080020005,21,0x856010003345ec0a851448228844e929825024b0496712be257a4aec95d083a0ff82b583d79198⟩,
⟨5092,0x5b82000fe074037017807c03c01c00dc064024010007c02800e,5,0x2d724484b4c1e703d3⟩,
⟨5095,0x2dc10007f037017807c037019808003e00e,6,0x91492d305a422742178778⟩,
⟨1366,0x6c8b58e24a0cd03f81d00bf05e02e016e0ad054828013c09804a021c10007f03a018407c03c01c00dc06202f012008003e010,25,0xef519b6312454703371430115406700cd01944f909f385560afe1d749de93c027944f389e98b991746006c17d0707⟩,
⟨155,0x364423008003d81d40c105e02dc14007002c0104062028,85,0x1299242a16fc0888a1312a62a7463b8c55066e4ee82a98556023a2c385f391b320c82e504080bb40d86399c2e30beb02041c1c17d06ba06e416b897e12f1260a4bf8990131d263832f47ef8b5c1706478407f880b0f5e466056b009b1eea1bc87f38f3320ae405c0ae83d9273c4e4882a875d278035785cc8ba323ce2d789e893cd27904f085b605d00e961d0039a07441214006c3a3867b0ea64f289e713d3⟩,
⟨255,0x364217807903c41d40e905482000fe0720350160092038,11,0x2c0c59e882314ba2e4c5ae0fe31fc82d745cc0b4e⟩,
⟨131,0x3757b22ce889281fc0ea07482a413c09804802000e005802080f80780380188080010005,37,0x3f6010623885c98fe517082d5407f8372066e11540d9855302224b0090b0bec27c60eb49de93c004fc35785a7095316a44f445b613ca1730479c5d193cd27904f089e713d3⟩,
⟨131,0x1b2208003d81d40c105e02dc14007002c0104062028,41,0xfe416b82e0c8f08083049c31e861d8f881fce41707999057202e3d1c65193392642026c65a067b20aa1d745b613ca279c4f4c9e891e7279a4f209e107530ba01d2c3a007340e88242800d8747⟩,
⟨155,0x337422910e86602300ff07b03c417c0b805b82c015e0a00438160040010,18,0x22a8c3101b83a182a9878e18ca311c63093ba1b460cdc8120c7f19704ef400d9328⟩,
⟨255,0x36fbb22d3687042f00f607082f81700b70500264114087040016006e029,20,0xfdc1a9c5c98a8d1db43b5476b895318ac32989eb13ce27a639745d191e7279a4f2097d1336⟩,
⟨258,0x6f5f6fbb22d3687041ec0f107082f81700b705802b414009e045021c10005801e00ec070037014808002000a,22,0x2200c7101fc0cdc22a82530aa6041c07f83ad277a4f009e513ce27a64f2000d921624464b009789338⟩,
⟨349,0x1ac8d4d89284601c108e04001e40f107503a01b20c906082e81600a004c825811408703080f0040010,21,0xba0a280fe04d2833719c832306a38c55189e4ef49e013ca279c006c9c9133425f44cd89789338⟩,
⟨985,0x46021d08003fc1f20f607903c41d40be05c02dc12c087,7,0x32548d2104d236641cc9cf1328⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1366,0x6f5f6fbac8d36899c4942300e084001fe0f607903c41d40c105d02dc1600a004c824811408704001c80c203c01c00a4040010,15,0x574886095302542e4c1ec8c56192e41549e713c80036488c82e1334⟩,
⟨258,0x6f5f6fbb22d3689284601c108003fc1ec0f107503041740b705802b414009e045021c10005801e00ec070037014808002000a,41,0xc9c1d740f648b1917220e646fc5c9812a12a6315419b845504a6154c083855615ac04084079055075a4ef49e013ca279c4f4c72e8ba323ce4f349e4001b26d04e489cf121620b84cd09789338⟩,
⟨1454,0xd4e67444601a808c03c81d40b805b82c00b00380100064024005,3,0x7700650233⟩,
⟨1366,0x6f5f6fbb22d3689284601c108003fc1ec0f107503041740b7058028013208a04382000b003c01c00a4040010,14,0x56b055601fe4f4c72e8ba323ce4f349e412c0101e1e4482e1055⟩,
⟨1478,0xda76c8b4da1fe0cc04a02000ff07b03c41c20d905f02dc14009904380e006e029,14,0x8dd0b2c2136049c8c089531db232989e713d327a24f349e4001b⟩,
⟨2064,0x37afb4ed6469b44942300e084001fe0f207883a81d00d906082e81600a004c8258114087030816007803801b80a4040010,19,0x40c050991ba00a42cb0584012700c4254c0ae93ce27a24f349e4001b2724488c91e9269⟩,
⟨1366,0xdebec8b4da24a11807042000ff07b03c41d40c105d02dc1600ad050026411408704001a80b003c01c00a4040010,37,0x1001134a40ac4ac0a1300a42cb0584012700c4254c886081015ac17185ae05560f22315864b9055279c4f4c9e88e5d23ce4f349e4001b27244ec091e926920b84cd097d1336⟩,
⟨258,0x6f5f6fbb22d3689284601c108003fc1ec0f107503041740b705802b4140091045021c10005801e00ec070037014808002000a,24,0x2542b585c98c7107b231c064c810220aa2e8c00d905c12a6315499a11e7279a4f209c912f126704f389e9880f⟩,
⟨258,0x6f5f645a6d12508c038210007f83d81e20ea06082e816e0b0056828012208a04382000d405801e00ec070037014808002000a,26,0x6c88c5a2056284c0290b2c16102d70081012727a248f4934806212a6315499a11e7279a4f209c912f126704f389e9801b⟩,
⟨258,0x1bd7d9167444942300e084001fe0f607883a81820ba05b82c0140087040016007803b01c00a4040010,38,0x7068cda23301e383c687af02040cdc22a85561fce026c9de93c004fc35785b613ca20b84cdc994133425f44bc499c05ae263c4cd890b001b23ce4f349e413c2279c4f4c1d69055⟩,
⟨985,0x37afb7dda76c8b4da2300e084001ec0be05c02dc140099045021c10005802080e0062029,53,0x111313a846d862389a513b2250c8390c3112b0284c10a0213209a3a1802901411d2a2cb058406240c7c049c092006212a632147690b9315ac1a6c07f879118ac325c9e713d327a239745d191e7279a4f2000d935d273c48f493492c026504cd097d1336⟩,
⟨1366,0xdebed3b591a6d11804001fe0f907b03c81d40e105f02e00b003801b80c4052005,21,0x109b227a44e84ec821402822cb05840624024e0490031095320d04f389e893cd27904ec091e9269⟩,
⟨2064,0xda76a734da23009404001f20f607903a81cc0b801c00dc052005,10,0x4a99069024e46cc59611a427a24f349e4139e⟩,
⟨5092,0x21d07f839c17c0b00578298122087,3,0x368c8110c5e⟩,
⟨5095,0x3591a9b0c805201600ad050024410e0650308160092029,8,0x1b00269462d095814260148031001b⟩,
⟨1366,0x3757b7dda76c8846010007f83d81d40c105e02dc14005802080dc062029,81,0x5c4153803382bd0be807a8154c50c11ed1d182ed063a0a8e20d238644a993e71fce4f9008a0b0e197446ac4080ad60aac2e4c34d877527a239745d187400d1e0464360067e0d004f1c9cf123d24d24a68960130a26684c1499a92f12670041c19b845507b21d2c6af05ae263c4cd87a3905c242c4f8c00d87470e6817408f393cd27904f083a983ad0eba41549de93c027944f389e98364⟩,
⟨985,0x6eaf64423008003fc1ec0ea06082f016e0a00380160082031,73,0x979042801885a8813f12a641c44d28e0515d8276466c0cda185c413456d91980f1c1e343c987af0aac0cdc22a83d917082d5408105ae25e24c789941338266c4cd07a3905c20aa1d741d693bd278035785b613d11730479c5d193cd27904f082e8074b0e801cd0485001b0e8e0d9034786c00cfc1d4c3400083278e4f289e713d3273c485893493e3⟩,
⟨1366,0xdebedf7539a6d13389283f01c108003d81e40f107503641700b3050026410e0800390184070029,11,0x4a85c9895320e632308268e8600364cd097d1336⟩,
⟨1366,0x1babdbeec8b3a224a11807042000fe07b03c41d40be05e02e81700b7050026410e08002c010407c03c01d80e006e029,48,0x113e2f5853f87bc0ff81fd83e48a2f14482e4c3ee9073200c3a007460fe7234830c465c0cba18a03a542ab0ad601fe315864b8d5e27944f389e98e5d1746479c9e693c827844e789d512c025a84f8c5f6132826684be899b080f⟩,
⟨3030,0xbc02000fe07902c012406e029,2,0x35387f0⟩,
⟨5098,0x8c02000fc07903c41d40e807203841820be05e02e81700b00500244114087,11,0x3fb86a48dec27d638349c3139226684bc499c0f47⟩,
⟨1366,0x1babdbeec8b3a223008003f81ec0f1075030417c0bc05d02dc1600a004382000b004101f00f007603801b80a4030010,42,0x6608eba234845749f511b3209a45c88321073237e2e4c5eb095318aa0cdc22a8556277a4f006af13ca279c4f4c5d191e7279a4f209e1090a26d04e489cf12c027c62fb0994133425e24ce07a39055⟩,
⟨5098,0x37afb4ed9169b439c1b60cc03d81e20e106c82f81700b7050026410e05801c00dc062029,32,0x13ac44f089c0c4712862764618821304283a180a082181d2a2cb058406240c7c049c092006212a63b6465313ce27a64f449e693c8003648f49348c97⟩,
⟨5099,0xdebed3b591a9b0f804001fa0f105801840b004901c00dc052005,14,0x89709a520562560509805216582c20093806227a24f3491e9269⟩,
⟨5100,0xd646a6c4942300e084702000f207883a81b20c906082e81600a004c825811408703080f0040010,3,0x5748861334⟩,
⟨5098,0x6eaf69db22d3689284601c108003d81e20ea06082f81740b7050026411408704001fc0b003e01e00ec07003701880a4040010,32,0x10c42fa031b13eb0248254c9f60ad627d4315864b90550eba4f389e993d11cba479c9e693c800364d749c91223247a4b3496a13e326504cd097d1336⟩,
⟨1366,0x3757b2211804001fc0f607883a81820be05e02dc14005802080dc062029,69,0xda31fce317c89e0d9113b231688158214142605040290b2c1610189031f0127024801884a98c55066e11549f50b5c0aac4ef49e00d5e16d84f443a587400e8824281b2068f0d8019f834013c727944e4891e926917d84cd097893380b5c4c7899b0f47242c4f8c00d87470e6817408f393cd27904f083a993ce27a60eb43ae9055⟩,
⟨1366,0x1babd9108c02000fe07b03c41d40c105f02f016e0a002c0104062029,39,0x383466d033708aa46603c7078d0f221ebc2ab05ae25e24c789941338266c4cd07a390550eba0eb49de93c027944f389e991e7279a4f209e107530ba01cd0485001b0e8e0d9090b13e3⟩,
⟨5098,0x23008003e41ec0f207883a81c2099,4,0x22e43b688df939e⟩,
⟨5100,0xdd5edf7539a6d11804001fc0f607903c41d40e105802b4132080039016006e029,10,0x4a990fc17ac1fd45c993ea27244b009f18bec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨5102,0x3757b22d6388c02000f907b03c41d40b805b826410007f03080f807803b01c00dc048005,18,0x3f68a1d022a218876c115d17d045c88391064237e4f588f3939e259a4b509f18775⟩,
⟨2037,0x3757b7dd9169b446010007f03d81e20ea05c02dc1600ad04c82000b004101f00f007603801b80a4040005,21,0xa130b801fd45120b930fba4fb856b13ec279c4f4c5d191e7279a4f2008c939225344b009f18bec⟩,
⟨536,0xdd5ed3b591a9b12508c02000fe07903c41d40e105e02b410005802480f007603801b80c4052005,19,0x2fa07fa086404302cb05840624024e0490031075d27a24f349c9123d24d24b349f18bec⟩,
⟨536,0x6eaf69db22d36892846010007f03c41d40e105e02e816e0ad0500264114087040016007803b01c00dc062029,22,0x6a38abe221845f897c0acc159a43f06530ed112a6086057b875d279c4f4c8f393cd2790006c9bd080f⟩,
⟨2750,0x33741f00b004001fa0f107403801920b0056827810007f0308160040010,9,0x57f0aa617009dd0a13066e40bc6fc1009⟩,
⟨536,0xdd5ec8b4da24a11804001fc0f607883a81780ba05c02dc15a0a004f026411408704001a80b004101f00f007603801b80c4052020,32,0x234844288840abe12a64fac5f4012627dc2b5810c069b16b81fd43ae93c027944f389e993d123ce4f349e403640232006c9c9129a25804f8c5f60775⟩,
⟨2037,0x6eac49423008003e41ec0f207883a81780b805b82c015a0a004e823010007f01f00f0076032,18,0x9840d701ac82dd42788887096821bc7460f8617682fa08391064237e4e7896693e3⟩,
⟨1382,0xdd5ed3b591a9b12508c02000fe07903c41d40e105e02c015a09d048820007c03c01d80e006e01f,13,0x86417d02c387fa11ab1c1a15989e893cd27244b349f18bec⟩,
⟨536,0xdd5ec8b4da24a11804001fc0f607883a81780ba05c02dc15a0a004f022810e080035016008203e01e00ec07003701880a404000a,45,0xf8618b240148048a13154a2fa02e005c4024c15fc56b056616b82e4c3fa8d7d066e110022a80fc04a6154c9f3010704301dd43ae83ad277a4f009e513ce27a62e8c8f393cd2790006c1b213aa242c4a689f18bec⟩,
⟨1382,0x6eac49423008003f81e20e105e02b41000790340160082038,7,0x3fec5da0be811c4207096013e3⟩,
⟨2037,0x3757a9cd36892846010007f03c81e20ea07082f01600ad04c821c10007902c0104070029,14,0x8d21006199240bc68110fc189e3b444a986a7169c15989a59392⟩,
⟨2148,0x6d3b591a9b0a403c41c20d102c0124052005,11,0x85409f8b08134a01488918a1327a24f344bd0062⟩,
⟨2144,0x1b4ed916a6c3e017e0be04001e20e105802000fe07d03080f807803b,7,0x29004420a24152e218043793cd⟩,
⟨4091,0x3757b4ed9169b449423008003f81e20ea07082f01600ad04001840b003e01e00ec052005,17,0x95310c843f07fa0be810c04f389e991e7279a4f209c91269259a4b509f18bec⟩,
⟨2037,0xdd5edf7539a6d12508c02000fe07b03c81e20ea07082f01600ad04c821c10007202c0104070029,3,0x2e4c3fa93ea⟩,
⟨1373,0x3757b22d63892846010007f03c41d40e105e02b413008a04001e40e006a02f016008203e01e00ec070031014808003e00a,16,0x8aa06cc19b82440aba15983ae83ad277a4f009e513ce27a60d9090b13e3⟩,
⟨536,0x6eaf64423008003d81e20ea06082f016e0a00380160082031,59,0x770065023a08aa254c19b906810be2e4c2ae857f0aa6041c3fa8b5c1ff62b6c8cc07af04303f9c79990170aac41543ae93bd278009f86af0b6c1746479c9e693c8278417403a587400e681d10485001b0e8e0d9034786c00cfc1d4c3400083278e4f289e713d3242c4f8c5f603d9⟩,
⟨255,0x37afb7dd9169b446010007c83d81d40e4070834019e0c105f02f01740b7058029814008a04382000b004401b80a4030010,37,0xd2e20e435f482680ce1d2a009c62682cc185c316862f833708aa4bc499400ff266e4ce099a0f47277a4f009e50119273c4b00031095320d0479c9e693c820aa4f389e9801b⟩,
⟨1366,0x1bab11804001f20f607083401820b8050026410007f03b018007c03b,10,0x4340ab017d02b347650eda26f44e7896a13e3⟩,
⟨255,0x6eaf6fbb4ed9169b446010007c83d81d40e106082f01740b7058028011408704001fc0b003e01e00ec070037014808002000a,51,0x138444f83fc127c28601ff8553020e155879980ff13b2284c10982140c6c10a802901b402821a90092006212a641a057b83ad27804f2890b122a24d24b504078cba02282c388d58810247a479c9e713d320aa4f449e693c80eea4f8c08c801b⟩,
⟨255,0x6eaf645a6d11804001ec0f007503041780ba05b82c014008a04382000fe070035016008203e01e00ec070037014808002000a,42,0x84791ed17b02fa044f88620fda28603b18aa50b88289056b00ff02282c388d5881016a21a6c3ba9055279c4f4c485011900364ea891e929a25804b3496a13e316aa2e608f38ba317084f449e693c8⟩,
⟨1366,0x1b22d6385f82f00f007502000fe07903801a80c205802080f8070029,12,0x113428905840a3f16481a7c35013d116aa2e608f38ba3⟩,
⟨1373,0x23008003e41ec0f207503841700b7050026410e036,13,0x79f265032e897c11a4191646cc746104d1d963b6864b939e⟩,
⟨1382,0xd4e674446011808003e41ec0f207503841820be05e02dc1600a004381840b003801b0080024010,23,0x336857603371e8c115482685ae0f1c1e343c992f1263c4ca099c133626683d1c9de93c02794006c2ae9055⟩,
⟨2037,0x6d3b6421f80a404001f20f6070834417006102c0124052005,7,0x46cc587107100a42bb05098062⟩,
⟨2064,0x6eac1fc080033817807c038014809c048008,2,0x31c8204⟩,
⟨2037,0x3757b4ed646a6c46010007f03e41ec0f407082e012208704001840bc05802480f8070029,26,0x4eb0c5f13b208508db10ee02822cb0584081003f62bc45a7107120e404649ae923d00c41fd493493e3273c006c9e893cd⟩,
⟨255,0x3757b2211804001ec0ea06082f016e0a00380160082031,72,0x14042210029086f161c2fa08d991ed17681fd419b8455036615fc2a98f330acc041c2ae806212a641a05a8855615b646603d780ff16aa08605f603d925a84b349601269242c4f8c82a875d075a4ef49e0027e1abc2db09e88b9823ce2e8c9e693c8278417403a587400e681d10485001b0e8e0d9034786c00cfc1d4c3400083278e4f289e713d3⟩,
⟨536,0x1b4ed9169b43fc1c109404001fe0f6078838417c0b805b828013208a04380e006e029,7,0x31582e30e5d279a4f2097d1336⟩,
⟨536,0x369db22ce8892846017908003fc1ec0f107503841820bc05d02dc1600a0043816007603801b80a4040010,45,0x28c0aa60b302200c70019c31686388e0d066e115408382181fce16b804d92f1263c4be899b9338266c4cd07a3905c20aa0eb49de93c01abc4f289e713d323ce4f349e413c200364ec090f12bb24744af490a12be⟩,
⟨536,0x6d3b6459d111804001ec0f107503841820bc05d02dc1600a004382000f205802080f007603801b80a4040010,35,0x254c43210fc20562dd42fe06ac16582c2010180cc00bc0f3c5c7821824cc48e895e92bb02501a6c9e713d327a22e8c8f393cd27904f08485011900364e484078775⟩,
⟨985,0x11407402c00f007003701900900400190090028010005,4,0x24280f480da00ca⟩,
⟨536,0x3755b22ce888c02000f607503841820bc05d02dc1600a004382000e005802080f007603801b80a4040010,52,0x4282764300113c16ea40c08158e0d066e11541ec81410d48018858711a412a646cc8f68bb420d046fc5e10b9416f6086082a83ad277a4f0013f0d5e17322e8c5af13d10232006c9c9139e17062d708f091e7279a4f209e10b6c27944f389e98775⟩,
⟨1373,0x6d3b64220910287c029012808003c416007903901a80b004901c00dc052005,13,0xb750bf40504590102b16582c20509812700a21a9c0310119⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨155,0x1ac8ce8892846011c08c04001fe0f607903c41d40e006483041780ba05b82c014009204381840b003c01c0080024010,29,0x15d18ac325c22a833718ec44307f385ae01364bc498f12fa266e4ce099b13341e90417082a93bd278035789e513ce27904f0800d9392⟩,
⟨155,0xda76c8b3a223008003d81e20ea07003041780ba05b82c014008704001e40b004101f00f007003701900a4040010,46,0x6590cba16f42cb044e82031448017806687fc079e2fac5c7809b12a6157490a12662474487896712be257a4aec95d01280d360eb45b613ca279c4f4c9e88e5d17322e8c8f3890a0232006c9c9080f15ac4f349e413c2⟩,
⟨349,0x12507f83f410007f83f01ec0f107383041740b7,7,0x2f305ec1182213c426c8dd105c⟩,
⟨1373,0x4001ec0c105f02f016e0b20580298140096,5,0x132a266c3a547a39055⟩,
⟨1382,0xdeb87c02000f107382c00e806502c0124052005,10,0x8158a1316ea01482ff9269023201883520141⟩,
⟨1478,0x1c008003f81f40e807203281840b005002480f00700320148080024005,9,0x5c007424a5c098126624d049900290062⟩,
⟨1373,0x1ac8ce887e03e010007f03f01f20f6078839c1c00c105e02e816e0b2058028013208704001d00e4065030816007803801900a4040012,23,0x40044d2902b12b0284c2e30beb17ce15987f390170aba254c76a0c9727944f385cc93cd27904f0800d8cba⟩,
⟨1478,0x3591a9b11804001fc0fc07b03c41d00e707003641a80b0053026010e08003a01c80ca06102c012407803801900a4040012,16,0x13b244f04ad0f920b8c33305f58be71d7415984bd0b99279a006c9b41392⟩,
⟨2037,0x1bd7d916a6c46010007883a81d00e006482e81600ad050026011408704001d00ca05a02c013c0780380190090040010,25,0xd47134a4bb44d60c760b80171019b89e308aa2860065011407a84a689de93c027944f389e991e700364e4856b13cd⟩,
⟨155,0x3755b22ce888c02000f607503041780ba05b82c014008704001c00b004101f00f007603801b80a4040010,66,0x8158b751426221c2e012c80f902b0c4f3886f17d62f9c3fa89d91fce44f08108a8e196438704a985c60aba057465d0b0e234845c88b191b323da2ed082691bf17842e5004d8ad604301dd482a83ad1abc39745cc8ba316bc4f44485011900364e489cf13a427602e0c5ae11e123ce4f349e413c216d84f289e713d3⟩,
⟨536,0x4001ec0c105f02f016e0b0050026410e036,3,0x1e447a39055⟩,
⟨1373,0x369db22d4d892846017908003f81e20ea07082f01740b005682000fe079030816009203e01e00ec052005,14,0x7fa086410c2499896412ce257a4aec95d12c027a62e8c8f393cd⟩,
⟨1478,0x6d3b645a6d12508c02000fe07883a81c20bc05d02c015a09904382000fe079030816009203e01e00ec070029,10,0x59e883d14ba157435393ce27a64f2000d934b⟩,
⟨536,0x369db22ce888c02000f607883a81820bc05d02dc1600a004c821c10007902c010407c03c01d80e006c029,33,0x1010198a33248180d0222184be062790fc194c3b444a985c60d3c3f9c82e101704304f289e713d31746479c9e693c827844d2c9c6139223302b6c3d7890a⟩,
⟨1478,0x6f5b69dac8d4d87f02000f407903c41ca0e106882f00f207203801840b004902080e0052005,10,0x95f081c24ce2df44320aed27a22e649e686a7⟩,
⟨473,0xdeb6d3b591a9b11806402000f407903c41d40e607082f01600a004c023811008003c81c80e006102c01240820380148080020005,24,0x14ba4af831d121403b203980650455066e33682e30b2c23484ef49e013ca279c4f449e686b602324ea803106a7⟩,
⟨1478,0x92845221d0ff07f03f410007f83d81e80f1075039c1c20c105e02e816e0b0047022810e061,8,0x15e6351484d8da22374057465d105c⟩,
⟨258,0x1b4ed91674446010007f83d81e20ea06082f01740b7058028013008704001e40e005802080f007603801b00a4040010,42,0x7f39024200c40c0817910c21f8254c0ec91a40b8c41343c7078d0f264bc49940102266e4ce099a0f4720b841546af13ca279c4f4c5d191e7279a4f209e1001b27244e909d513b023302b6c3d7890a⟩,
⟨473,0x6d3b591a9b11806402000f407903c41d40e607082f01600a004c023811008003c81c80e006102c01240820380148080020005,11,0x297410312c0247a076459613d1279a046403106a7⟩,
⟨473,0x369db22ce888c02000f607883a81820be05e02e816e0b0050021c100079038016009204101f00f007603801b00a4040010,36,0xaba1a784118fe7161c368865d11ab03b241343c7078d0f264bc4994133726704cd07a3905527944f389e993d11746479c9e693c82784006c8cc0adb0f5e24280810218⟩,
⟨473,0x1b4ed91674446010007b03c41d40c105e02e816e0b0050021c100079038016009204101f00f007603801b00a4040010,25,0xb3d16102974411855d0d3c3f9c80b81d90d4e4f289e713d327a22e8c9e693c82784006c8cc0adb0f5e24280810218⟩,
⟨1373,0x6d3b5399d112508c02000fe07b03c81e20ea064830417c0bc05d02dc1600a004c021c0f207202c00f00700360120080024010,28,0x79e2e3c90892160b5c032822a83370f0031543c992f1263c4ca099c133626683d1c82a93bd278035789e513cd27904f0800d9392⟩,
⟨1478,0xf804001e20e506803241600ad,3,0x40bc8841006⟩,
⟨258,0xda76c8b3a223008003d81e20ea06082f01740b7058028010e08003c81c00b004101f00f007603801b00a4040010,37,0x5fa02884aec4d2869f20022dd43560b2020562c388d205c61fce405c2ae90fc12a607640810218075a4f289e713d327a22e8c8f393cd27904f0808c801b272446603d7890a⟩,
⟨155,0x1b2211804001ec0ea06082f016e0a00380160082031,69,0x86025924b3c5f38beb0bf617e85ba8566028240ac0ae86a415d82c388d2095322e446cc8f68bb420d046fc5e10b9402042b6c8cc07af01362d705c191e101fe4ec09d2139e272441543ae8b991746479c5af13d1279a4f209e10b6c0ba01d2c3a007340e8824281b2068f0232006c3a386c00cfc1d4c3400083278e4f289e713d3⟩,
⟨255,0x3757b22d3689283300f1075030417e0bc05b82c015a0a004382000f205801f00f007603801b80a4040010,23,0x41856b0337194c4ee84a9855317ac4f982ad13c027944f389e993cd2790006c7998bec20b84b009f18804⟩,
⟨258,0x6eaf37424a0cc04001fc0f907b03841780b8050027813209604380f807803b01c00dc040010,16,0x1f84e982a9939a2774145076583371cfc3a306240c8b19ce3b689de801b⟩,
⟨262,0x1ac8d4d86402380f107082c015a0a004c021c07803b010007c030010,10,0x2200c7101fc0cdc22a93bd27804f289e7001b⟩,
⟨473,0xdd5eb2353624a0cc06402000fe07c83d81e20e105e02e01600ad050027812c08a043816007c03c01d80e006e029010004802000a,12,0x4a604182a9810702044f009e513ce0036485891193e3⟩,
⟨536,0xdeb88c42000f907b03d01e20e505e02e01640b00568090010005,12,0x1256009c7b402cc07f04e686b88e6b20e440187bd91ad⟩,
⟨536,0x37afb50d916a6c46210007c83d81e80f107503981c00bc05c02c81600ad04c82000fe06602c012407803801900a4040005,37,0x1113134640045529150218826942e209d91db03b584ac0a131448085083880520d4804500a0939926ac4cf8582119f234608609e993d123ce0464934929a15ac4f344bd0062⟩,
⟨1373,0x6eaf645ac70cc03e41ea0b8050026410e08003f818407c03c01d80e006e024,17,0x7ed10c428740668be819140f508b191ed1d182ed09eb001b259a4b509f18775⟩,
⟨1694,0x37afb22d63838010007f02c01400780380190090040005,6,0x898a240b7e170094d0ad6⟩,
⟨1992,0x4001f20f607883b01ce0d006782c014c087,6,0x7c6938d199644f081591b7⟩,
⟨536,0x6eaf6a1b22d4d88c42000f907b03c41d40e607002f01700b205802b414009904382000fe05802480f807803b01c00dc052020,11,0x8602ae811925fa1dd456b13cd024e48f49f1801b⟩,
⟨536,0x1babda86c8b53623108003e41ec0f107503801780b805902c015a0a6050022810e08003f816009203e01e00ec070037014808002000a,29,0xd8018b40cdc22a82180f9040044ec89a512b425600da0062075a4ef49e013ca279c4f4c979121615ac284c34f077527c6046400d93cd⟩,
⟨1373,0x6601f20c905b8280132087,2,0x6528ed2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨473,0x6eaf6a1b22d36892846210007f03e41ec0f107502f01700b705902c015a0a6050027812c08a04382000b003e01e00ec070037014808002000a,35,0x36004d28c5a13580cdc2e204550afe094c2a981070aba254c10c0a130d3c2b580ec83ad277a4f009e513ce27a64f349e4011900364bf49790bec242c4a689f18775⟩,
⟨536,0xdd583c41da0ad0340194088024,6,0x5910be80bfe40245ba93e3⟩,
⟨2037,0x3757b22d6389283f810007f03d01d80e105e027812008003b015008e03e01e00ec070037014808002c010,24,0x17d021a078b093e0a28286028b83ff0aa64ee81868337075a4eec9de93c027944f389e98e5d17d84b509f18775⟩,
⟨2109,0xc8038419e0b00500264122087,2,0x6170c48⟩,
⟨1303,0x6eaf645ac712508843381980c804001fc0f807603901c20cf05e02e01600a004f026410e08003b015008e03e01e00ec070037014808002c010,25,0xebe1e08455428a0ed91daa145c64585531d184ee83fa830d066e20f41d693bb277a4f009e513ce27a639745f613a6⟩,
⟨1303,0x3757b4ed916a6c49419c0cc06402000fe07c03c41c20bc05c02dc15a0a004f022810e08002c012407c03c01d80e006e031014808002000a,39,0x154c08301070a2e4e38815821813b2084c10a011402822c905960b080c6c10a831201b4024e049043200620eba0eb49e013ca279c4f4c9e893cd0232006c90b1223247a49a49f18775⟩,
⟨1303,0x1babda76c8b4da24a0ce066032010007f03e01e20e105e02e016e0ad0500278114087040016007c03c01d80e006e031014808002000a,18,0x8302530aa6041c65309530a2e1d741d693c027944f389e993c80036485891193e3⟩,
⟨2037,0xdebed3b645a9b12504001fa0f1076038016e0b004001fc0b004901f00f007003701900a4040005,22,0x8c40bd8154a227c2e20a24274c04509c70b080c6c4fac093812427a64f4408c923d25344b5056b13cd⟩,
⟨2143,0x8003f41e80f1072836c1a00c905e02c015a07c,7,0x46008480be3274c4e382e31009⟩,
⟨2143,0x6f5f69db22d63892833010007e83c41c00c905e02dc1600ad050026410e08003f81f00b003c01c00c8048020,24,0x154a40142e213a614484e3808a102b161c469c42f91501d183b407678c8c194a4f4494d0ad614261a7800d9009⟩,
⟨255,0xdd5ec8846210007b03c41d40c105e02dc14005802080dc062029,76,0x134a360062d09ac066e171022a857f04a6154c083885f12a61fd48048be81426049834f0ad60a2e2d705c981d901fe202040588040eea0eb49de93c004fc35785ae8b9823ce2e8c9e693c827842db02e8074b0e801cd03a2090a06c81a3c08c801b0e8e4bf497913091e663f9c80b86c00cfc1d4c34013c727944f389e98bec20b83d1c99c875d20aa485894d13e3⟩,
⟨294,0x2f012804001fc0f207203501840b004902080e006c02e0148090010006,8,0x246c2bfc0b40b3d03f629743538817⟩,
⟨473,0x1b4ed9084a016e0a70438124070029,8,0xd4a2cb00fd8cba0c7c0464031001b⟩,
⟨1303,0x1babda76c841e20ed0568124052005,6,0x10c06a402822c388030119⟩,
⟨2037,0x6eac1fc080033817809203e01c00a4048008,5,0x1fb10201a9491e93e3⟩,
⟨473,0x6eaf69dac8d4d88c41fc0f607603841780b805b82c015a0a004f026410e080030816009203e01c00d8052010,39,0x399028a09a501962560013805202822c203fa82cc1ae215fc2a993ba066e31206188e861efc1e7c64b93bd27804f289e7011925fa4cb49848bec24d2018800d81d9247a4f8c9e893cd⟩,
⟨2143,0x6f5f591a9b0c803c41c20b0056828013c098045021c0b003c01d80e00520200090040014008,10,0x8301b30aa6041c9e013ca279c006c90b1223⟩,
⟨2145,0x23107b03601700b7050026410e036,8,0xf3e3a186280c8b19ce4bf49968c97⟩,
⟨294,0x1babd646a6c4620fe07b03c81e20ea07082f01700b705802b414009e045021c10007203501840b004902080f807803b01c00d805c029010004802000a,19,0x76428b8b5c17263b68430885f024c01889e893cd003a046400d92f217d848f496013e3⟩,
⟨255,0x6eaf64423108003d81e20ea06082f016e0a002c0104062029,53,0x1060438154c42f8107194c254c0930adb23301ebc07f83ad278009f86af0b6c1746479c9e693c8278417403a587400e681d10485001b0e8e0d9034792fd25e43ccc82e0fe7202e3d1c99c875d20aa1b0033f07530d004f1c9e513ce27a6485891193e3⟩,
⟨258,0x3757ac8d4d892833019008003f81f20f607083401780b805802b414009e04b021c0b003e01e00ec0700370148080030010,17,0xd7d0880316807f03370aa611540838102277a4f009e513ce0036485891193e3⟩,
⟨294,0xdd5ec8b53624a0cc06402000fe07b03c01d40bf05e02e016e0b0056828013c08a04382000e006a02c012408203e01e00ec070037014808002000a,45,0x3fc0aa613849dd089f066e28909f38ad60204284c0290114161018d82150b510368049c092069b10081dd41d693c027944f389e993d102322fb090b122a247a49a496012d427c62d545cc11e717464f34031001b⟩,
⟨473,0x4620f907b03841700b7050026410e036,2,0x76d0861⟩,
⟨294,0x3757b22d4d892846210007f03d81e00ea05f82f01700b705802b414009e045021c100070035016009204101f00f0076038014808002000a,39,0x4f9c19b8b0808aa1fd40d9857f0aa6041c0ec8b510aac2b6c8cc07af024c01881d693bd27804f289e713d327a2046400d92fd25e42fb090b126925804b509f18b551730479c5d193cd⟩,
⟨258,0x6eaf591a9b125066032010007f03e41ec0e106482f01700b0056828013c096048821c0b003e01e00ec0700370148080030010,2,0x810e05⟩,
⟨258,0xdd5ec8b53624a0cc06402000fe07b03c01d40c905f82f01700b705802b414009e045021c100070035016008203e01e00ec070037014808002000a,39,0x26946c009ac18b41710509857f0d3c2b58081033708aa094c2a981070aba2d4434d88040eea0eb49de93c027944f389e993d10232006c5f6121625344b009f18b551730479c5d193cd⟩,
⟨1303,0x1ac8d4d86402380e106482c015a0a004c021c07803b010007c030010,12,0x1afa31682200e0501fc0cdc22a93bd27804f289e7001b⟩,
⟨255,0x1babd9104001ec0ea06082f016e0a00380160082031,53,0x1dc0438032828b8553020e32988cc07af0204254c09300ff244648589f183ad278009f86af0b6c27904f082e8074b0e801cd03a2090a00361d1c1b2068f25fa4bc8799905c1fce405c7a3933901361d7482a86c00cfc1d4c3400083278e4f289e713d3⟩,
⟨258,0x3753b4ed90899c1fc0c104001e40e0058024810407c03801b80b8052005,23,0x227449f06fb02d8085010981411610049c3fe126624744a9c92e92ce17d64af495d06a702501a6c00e8062⟩,
⟨294,0xda76b235360f107083440b00490148074028005,9,0x2200f004fc93209a510c8448c08c8062⟩,
⟨294,0x6eab6f7b4ed646a6c33010007b03c81e20ea07082e01600ad050026412c08703c01c80e006002c0124052010,33,0x117e1e1440048048acd159840bc0930514066e39f874003f818904de49c8136a237c322c673939d27384e689cc8eda16f64ef49e013ca279c4f3400d8b94⟩,
⟨1366,0x369dac8d4d83c41c20d104c02280b004901c00dc0520200090040014005,12,0x368485422a9268066e219070693bd27804f289e70062⟩,
⟨2755,0x37adba9cdd65dc2000f907b03c81e20ea07082f01700ad04f026011408003f81c80d405801f00f007603801b80b80580200090028010005,13,0xb4099414507888be7083421940da00ca0aa611549dd13bd⟩,
⟨262,0x1baad646a6c4ce1980c804001fc0f607903c41d40e105e02e01600ad050027812c08a04382000f007203801a80b004901f00f007603801b80b8058029010004802000a,36,0xaa6041808381b4244048440120022027e26946c002cc019c31686388337158615585f5885f024c2bdc9de93c027944f385cc811916b84784031001b17282d789e893cd⟩,
⟨294,0x37afb4ed646a6c2000f907b03c415a0a604381840b004901c00dc062029,21,0x10010f9026944ec895814260850029014116582c203120127024849a491e875d27a24f34031001b⟩,
⟨1366,0x2c207203501600a004901c00dc052005,6,0x28926524724a5894a0062⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2755,0x6c8b5360f1070034410007f035016009203801b80a4040005,13,0x9a5223e16e44ec8a2413ce17002ab0a1327a62e8c56b13cd⟩,
⟨2939,0x1c008003901a80c205e02c014009203801b80a4040005,2,0x2e00556⟩,
⟨1992,0xda76b2353610007c83d81e20d005c02c015a0a604381840a2049,15,0x4e409ce102f20e446b48d991a70f9040044d289d912b025689e893cd⟩,
⟨258,0x364410007b03a81820bc05b82800e0058024810406e031,75,0xf6422b8c6b066e14589dd0a3b0a6c154c5120a520afe16fc5bd85560f902b0c5f5812615ac04185ca0102101020103ba880f075a4f0013f0d5e17322e8c5af13d10ba01d2c3a007340e880d90347811925fa4bc8799905c1fce405c7a3933901361d7482a86c00cfc1a009e38b8316b8478407f91e7279a4f209e10b6c0ea64f289e713d300c4020c00d8747⟩,
⟨262,0x1bd7da76c84100079030816009204101c00a4048008,7,0x8185840a5d102e4b0091e86a7⟩,
⟨294,0xda76c8449414904001fc0f205801f00e005201f,5,0x55e257c4b389339263⟩,
⟨2755,0x6d3b645ac70a401a00b40580280124010005,5,0x1401430085802b93d1⟩,
⟨918,0xdeb6eab6f7b4ed4e69b449410007903c41d80e106e034019a0ca05e02c013208704001fc0f207203801840bc058024811408203e01e00ec070012,18,0x8d70b7d205e0e589c893a926904d589aa0b0e217c050449593d117324f349e4001b⟩,
⟨2959,0x2000fe079034019c0b004701c00a4048008,6,0x91e12bf03f6297431b8b3d⟩,
⟨918,0x6eab6f7b4ed9169b449410007083781b80db06802f01600ad04c821c10007f03c81c00c2058024810407c03c01d80e005201f,34,0x9ac138d13b040ac89e0b2c171e250c1098396222640044d289d912b0256856181260afe0eb49e713d31746479c5c186a7020c018808c801b27a24f349e40a8e⟩,
⟨918,0xdd56def69db22d36892846210007b02f01700b705802b414009e04c821c10007f03c81c00b004902080f807803b01c00d8052010,28,0xf3e318c7430cda1862312019b93ba0aa60e585760af115e03b644308c9727804f289e713d3279a4f2097e92f2265a466056d87af⟩,
⟨2145,0xda76c8429008003f81e40b005002480e0052005,7,0x2e3c584014700b0046403106a7⟩,
⟨2959,0x4001fc0f206a034016009204101c0080032005,5,0x490257c206c90a00e6⟩,
⟨2145,0xda76b235361900a403c41c20b0056828012208704001fc0f206102c0124070029,9,0xd8018b426944ac086110c84f449e6801b⟩,
⟨262,0xdd56d3b645a6d12508c42000fe07b02f01700b705802b414009e04382000f2070035016009204101f00f007603801b00a4040010,30,0x93055310c20cdc22b8455171e0e585f581060d4e4ef49e013ca279c4f4c5cc8ba316bc4f4408c92f217064f349e400620036466056d87af⟩,
⟨294,0x6d3b591a9b07883841a2098030816009204101c00a4020005,14,0x5c00ca242a1154934033710c838349de93c027944f3835b097a⟩,
⟨918,0x10007c83d81e20e506802e01600ad,7,0x4e409ce102f20e440188d691b3⟩,
⟨258,0x1b2208003d81d40c105e02dc14007002c0124082031,66,0xfd8168247848c49341263042c1f20352014119742cf858711a7072c04980ec8b94020c2b6c8cc07af020401885d18b5e27a217403a587400e681d10485001d06c81a3c08c801b0e8e3ccc82e0fe7202e3d1c99c809b0eba4154360067e0d00020c9e38b8316b8478407f91e7279a4f209e10b6c0ea64f289e713d3⟩,
⟨262,0x1ac8d4d866032011c08c03841920b705802b414009e045021c0b003c01d80e006e029010004802000a,9,0x2530a2e154c0838ca627804f289e7001b⟩,
⟨294,0x1b4ed9089284322150cc05f82b8136094047022c0e006482dc14009904382000fe07c03c81c80c205801f00f007603801b80a4040012,11,0x2c801e98b0807f002c46460ca50952046400d8775⟩,
⟨177,0x369db22d4d86603200fe064830416e0b0056828013c08a04382000f207002c010407c03c01d80e006e02e014808002000a,48,0x5a8138418306fb0162170044f889d04a615fc2a98107024c218856b01060ff8485094c123a2590487894512a72414489092212ce17d64afc95f12bd25764ae8094069b101e0eb49e013ca279c4f4c9e88b9917464f34485001b⟩,
⟨262,0x6f5f591a9b0c803c41c20c905802b414009e04c022810e05801e00ec070029010004802000a,11,0x145c2a9821c020e217c911921627804f289e7001b⟩,
⟨294,0xda76c8449411d04001fc0f205801f00e005201f,5,0x55e25784b3890f921d⟩,
⟨296,0xda76b2353624a0c803841920b0056828013008a04382000fe07902c00f807803b01c00a404001f0090040014008,10,0x2af12be259c485090801b30a2e04989e893cd⟩,
⟨296,0x369dac8d4d89283200e106803241600ad050027813008a04382000fe079030816007c03c01d80e00520200090040014008,13,0x110243c31689088337009a4ee82a9812827804f289e7001b⟩,
⟨177,0x369db22d4d86603200fe07883241820b705802b414009e045021c100079038016008203e01e00ec07002e014808002000a,24,0xa2e04982a98457043804a05f5810621f8329856d91980f5e02c41d693c027944f389e993d117322e8c9e6890a⟩,
⟨262,0x6d3b64210007f03e41ec0f207883a81c20c905d02e01600ad0500278114087,24,0x1e5245788ad0f4c219c433c8138d4819884de49c8134926764dbc8d3939d27384e689cc83962208441c87e110e⟩,
⟨294,0x37afb22d6388c41fc0f107003241780b0056828013c098045021c0b003e01e00ec070037014808002000a,22,0x1df8440019c36346be8c5a1c0c0cdc22a82530aa6041c90b03ad277a4f009e513ce27a6046400d92f2⟩,
⟨296,0x19a412503c41c00d1064830413008003081780b0031010007c020005,9,0x3b50194484822a9296066e17007030a13⟩,
⟨949,0x1ac8d4d86401a00b0056828013008703281840780240100060020008,14,0xa20046134a11006c00d7d18b40cdc22a93bd27804f289e7001b⟩,
⟨949,0x6f5b591a9b0c804001f20f607883801a00c905c02c015a0a004f026011408704001fc0e406a03281840b003e01e00ec070037016009004001f0090040014008,20,0x27204e7055f1069252c2f9c5da121210ca0f640d983b527804f289e70b99279a006c887077c⟩,
⟨296,0x6f5b69dac8d4d86402000f907b03c41c00c906082e015a0a004f026011408703f81c80d406102c0104076031014807c02400a,36,0x77814c426509a5088036006be8c5a066e115402f021c076a2c381cb01280afe1d749de93c027944f389e893cd0ba01d2c3a007340e8819f81b2011900361ebc8cc090a⟩,
⟨131,0xd9104001ec0ea06082f016e0a00380160082031,68,0x220487862d0e0624220cdc08393ba0aa604a05f581260f5e466056b01060aba2e50058895302042d705c191e101fe3f9c82e0f33202e3d1c99c92f225fa026c360068f06c819f8340008320aa1d741d693c7278009f86af0b991746479c5af13d1279a4f209e10b6c0ea64f289e713d30ba01d2c3a007340e88242800d8747⟩,
⟨155,0x1babdbf6c842020ea07083040e006a02c0124082038,10,0x4bc881c16a22d545f410b3216442d096013e3⟩,
⟨177,0xdd5ed3c2020f207503040e40700350160070037,6,0x5c987bf216e2d545ae0b98⟩,
⟨255,0x7b03c81d40e805f02e016e0b00548280132087,5,0xc3519ea31386518cb4⟩,
⟨258,0x6b235362300b004601e40f107503a01c00b805b82c01520a004c021c10007f03e81840b004901b808003e010,20,0x263c4bbc67a8c73189211004d283370a72256022a85c40b8003702bf93bd27804f289e7001b⟩,
⟨262,0x6c8b58e16008083801a208003f81f40b0020,6,0x5120a3a0b8017145098ad6⟩,
⟨294,0xc803401600a9050024411c087,2,0x66d0c49⟩,
⟨296,0x46011405802480e006e02000c8048014005,2,0x3001b4⟩,
⟨258,0x6eaf69db22ce884602020f607883a81c00c105b82a414008702c0124082031,53,0xc5d0aa6049808112f126424c806798c49066e1154083010f01fe0dc83e58be817d83f9085c10b920aa1d749de93c023ce1d003a2090919684a6856b07b825804f8c3a593d1279a4f209e101280f5e4660485001b0e6817406af027e27944f389e983ad⟩,
⟨949,0x6eaf6459d112504041fc0ea070030410007803800f807803b,9,0x7610ef84f8c56b13cd27904f083d79198⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨155,0xdd5ec8b3a210107b03a81820b7054828010e07002c0124082031,64,0xb8025682bf89d90aa6317c62e812625e24c806798c49066e0dc81da84550222041807f8be817d83f9485d10bb16a2040809407b801621ebc8cc0ad6013641543ae83ad277a4f0013f0d5e27a22e608f38ba30ba01d003a2001b121220d448507340e964f349e413c216d84f289e713d319684a6896013e3⟩,
⟨258,0x6eaf645ac70db04041ec0ea070830416e0a604001c00d405802080f0070005,30,0x97878015b6296458707a40f5e20e88d587f710382eb841a0b5116aa2fa05f610b3216442d085a905527a22e608f38ba31214242496013e3⟩,
⟨303,0xd646a6c32016008c03c41c00b0050026010e08003f81f40c205801b808003e010,16,0x18e611004d283370a7226b022a85c40b8003702bf93bd27804f289e7001b⟩,
⟨959,0xc803401600a9050027c122087,2,0x62e8126⟩,
⟨949,0xdd5ec8b3a210107b03c41d40c105b82a41400870380160082031,68,0x1430045420f0061075e06d00650455066e0efc3c00cab0aa604bc083037217d00ed45f6010f0fa01efc85c10b9075a4ef49e0027e1abc17403a2083525344f8c07f890920aa4bc49900ad60f5e46600811328263833cc628875d16a4254c04d93d11730479c5d18cb400361cd03a0074b279a4f209e10b6c27944f389e9890a⟩,
⟨309,0x3757b7dd9167442020ea070030416e080038016008203e01e00ec070005,30,0x584089a1640289041d07dd0ff82f2c5f60761026a1df09e892c025a84f8c56b00b10f5e466048511e717464f349e413c216d84f289e713d3⟩,
⟨308,0x3757b22d6384041fe0f0075030416e07003501840b004101e00e006e005,5,0x13416a242f085d93d1⟩,
⟨1374,0x6df769db22d6385f82f008003f81e40c205802080f8070037,10,0x584089a1640289041d07dd0ff82f2c9e891e7⟩,
⟨1691,0xd646a6c32016008c03801a00b0050026010e08003f81f40c205801b808003e010,17,0xd7e18b411004d283370a7226b022a85c40b8003702bf93bd27804f289e7001b⟩,
⟨1462,0x1ac8d4de6884481b60c804701ec0ea06802f81700b7058028011008703080f0040010,3,0xcdc2db13ba⟩,
⟨155,0x6eaf6459d108083d81d40c105b82a41400870380160082031,80,0x1430045420f0061075e06d00650a8e08aa386019b8780209a0efc65585530b6c1a6c0830be821742d442af0bec02680dc809a8b84076a02c43d7919815ac04089789328263c4c8098e00ff1a6633cc5a90c5112a6026c96a12c02534488c9f190550eba0eb49de93c004fc35789e88e5d1730479c5d185d00e801d1000d8909106a242839a074b279a4f209e10b6c27944f389e98cb4⟩,
⟨155,0x36459d108083d81d40c105b82a41400870380160082031,59,0x154c1df812f25e24c80679810618924a6019b92be08aa2f9c3e08beb01c604cc1b9010f0f5e04d807f919815ac2f147f210b2216e42e085c8b5c1706478404d8cb420aa1d749de93c027a22e645d191e70ba01d003a2001b121220d448507340e964f349e413c216d84f289e713d3⟩,
⟨131,0x6c881ec0ea06082f016e0a00380160082031,23,0x4a4408868f0cf6026c0418b6c27944f389e993d11746479c9e693c827841d4c3a587400e681d1000d8747⟩,
⟨155,0xd4e674423010007f83c81d40c105e02e816e0b0054828010e05801c0080024010,24,0x23484f907bb8d3e19d631e8624833708aa16b8651131e26724cd899a0f4720b841549de93c01abc4f2800d8cb4⟩,
⟨177,0x3645ac70bc02000f207102d0160092037,2,0x3f70977⟩,
⟨227,0x3757ac8d4d89283f819008003f81c20bc05b82c014009c04c821c10007101f00f007603801b808003e010,21,0x3fc0864138444e889e0af227b04ec883d066e145007e13bd27804f289e7001b24544b509f18bec⟩,
⟨227,0x1babd9169b449410007f03a81c20c105e02e816e0b0054828013208a04382000e206a02c00f807803b01c00dc040010,62,0x50e89e40228047444f0b0813d81f544ec84e1107a0ee819b85162774154c0718b5c172602c474603f80d864bf04a98a8d2640327c7688ed71db43b5461d8f751942351079990171e8e4cd897793aa19443138651905527ac4f009e513ce27a64f445d191e7279a4f2000d92c025a84f8c5f60775⟩,
⟨258,0x35399d108c04001ec0f2075030417c0bc05d02dc1600a9050026010e05801c0080024010,24,0x1a5c31787bb8d3e19d631e8624833708aa16b89f2931e26724cdc99b13341e8e41549de93c01abc4f2800d8cb4⟩,
⟨271,0x19bacbb846013c09802c00dc040005,5,0xdc0aa611549dd13bd⟩,
⟨297,0x1babd646a6c4941fc0c804001fc0e105e02dc1600ad054828013009104382000dc05801f00f007603801b808003e010,18,0x6688d7d061611009f480dc01f84ef49e013ca279c006c90b122a25a84f8c5f60c49⟩,
⟨227,0x3757b22ce884001ec0ea07083041780ba05b82c01520a004382000e205802080f807803b01c00dc040010,57,0xe7b1afa399c62d11001768381419803d400c2254c065004d0222115c2a9812913d8276461712f1274c4c84990131d18f4312419b810f1eea3f9c4058f33202e04080718af70eea203c82a93c01abc2db09e5090a00362fb004d921627c6479c9e693c827844f389e983ad⟩,
⟨297,0x1ec0b805b82c015a0a9050026410e036,9,0xc9126503a1898e06c319521e4864b87af⟩,
⟨303,0x37afb22d4de5dc4cc0f607082f01700b705802b41520a004f026010e08003f81c40c205801e00ec070020,41,0xa18022626d42de89af134a39903c00e8619224c149940514263a4c701460ceb083610e8030805a049c15fc1d781dc0194154c22a93ba277a4f009e513ce27a64f3400d8cb4242c488c94d0f75⟩,
⟨227,0x1babd9167442000f607503841820bc05d02dc1600a9050021c10007102c010407c03c01d80e0040010,52,0x18c033446488d91209a46208478be8154a21bc5ec05bd113c279c4f609d9185c281c97893a626504c8098e931c18f4312419b812f02523f9c799901715b604283d780e317d8026c96a129a242c4f8c82a83ad27944f389e991e7279a4f209e1090a⟩,
⟨307,0x19bacbb883041209e04e01fc0c005a01f00f007603801b8080028005,15,0x263c51d807801f60eec28e828c0994154c28a13ba277a1dd4945121e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨261,0xdd56d3b645a6d12504001d40e106082f01740b705802a4140099045021c10007102c00f807803b01c00dc040010,65,0x28900b4138456188a212b627b028b09d90aa620f4082833702661ff0933121e259c2fac1fc12bc257a4aec95d12c00d8602c45a492fc12a62f145469320193e3b4476b8eda1daa32a47ba8ca11a88417079990171e8e4cd89778ca2194641549eb13c027944f389e993d117322e8c8f393cd2790006c57b880f⟩,
⟨307,0x1baad4e67442000ff07b03c81d40c105e02e816e0b0054828010e080039016008203801b8080024010,15,0x1f845ac8b4e27ca4ce47a3809b20b841545b613ca27a24f349e413c2⟩,
⟨308,0x3755a9cce884001fc0f607903a81820be05e02e816e0b0054828013008704001c80b003801b8080024010,19,0x1fc05ac8b4e257c2fac9f29214242c4ce40810f4720aa2db09e513d117324f349e413c2⟩,
⟨254,0x1baad6469b72ec24a0fc06d83381900bc047023010007b03c81d40e105e02dc1600ad054828013009604382000e406a02c00f007603801b808003e010,27,0x35a0739914117282d645ac0c5a0f7035f44a984400a2e03f806e13bd27804f289e70b5e27a2006c65a0b5c23c24f349e40337⟩,
⟨254,0x1bd7dd56b234da24a08003d81e40ea07082f01700b705802b41520a004f026012c08704001c80e206a02c010407803b01c00dc040010,36,0xfca2d245231068083c254c1d780ca0222115c2a980fe27384bc4982932826424c7c990131d263831e819b810f2580488c90b13c027944f389e8801b16b847849e693c8⟩,
⟨309,0x6d3b64208003f81e40e205802780f806e01f,5,0x12bc25a01fc02b40b49⟩,
⟨310,0x37adbaad4e69b435210007b03c81d40e105c02dc15208003f81e00e407103500f0076005,29,0x12c90bf6050408e8b1b110c25c84378b0e17ce254c8d98bb420c844107e10b9416b22d605cc8b5e27a22d708f093cd27904c849ce131f⟩,
⟨309,0x37adbaad9169b423010007b03a81c20b805b82c015a0a9050027813008704001fc0e206a02c00f807803b01c00dc040010,40,0x143028fc4f303cb113a01841db80ca259c013422b92ba0aa61fc009a87fc169204d84f609d9185c4bc49900c7a18920cdc08793c027944f389e993d11746006c5ae11e123ce4f349e40775⟩,
⟨949,0xdeb6eab539a6dcbb84642000fe07b03c81d40e105f82e016e0b005682a413c09804001c80e206a02c00f807803b01c00dc040005,15,0x4d823483b30194154c22a93ba277a4f009e513d117d62e649e693c8⟩,
⟨254,0x1b22ce884001ec0ea07083041780ba05b82c01520a004382000e205802080f807803b01c00dc040010,35,0x1f845a4813618f40cdc1da813517d603f87f388041e66405c09a0133020a41541d68d5e27a22e645d1890a00362d708f080e323ce4f349e413c216d84f289e713d3⟩,
⟨261,0x37afbaadbded3b645a6dcbb89982000fe07b03a81c20bc05c02dc1600ae05682a414009e04c021c100071030816008203c01d80e0040010,47,0x2f8c7908b0e103a2c805d88bb416924fb45e292f1274c4ca028a0fcf20d04c84990131d26380a304a98c3b00b4018012701dc0194154c097845527744ef49e013ca279c4f4c9e88b991746479c9e693c800362e3890b1223⟩,
⟨303,0x6ea769db2112507f03f417808003f81c20bc05682000fc0790388160082038,11,0x40108bf8ffc17c62c385900bb411c4207440e0b49⟩,
⟨303,0x1bd7dd56a734da24a11807f03f41f808003f81ec0f207503841780b805b82b415208003f01c80e206a02c0104070005,20,0x2942c385ed8953236641908820fc216b02e505ac812f17322d789e88b5c23c24f349e412c0⟩,
⟨309,0x6f5f69db22d6382000fe07903b81740b405801e00e0064005,6,0x50c011314b2046c9e892c0⟩,
⟨261,0x1bd7dd56c8b4da26612504001fc0f607503841780b805b82c015c0ad054828013c09804382000e206a02c010407c03c01d80e0040010,48,0x18c03244093104d15d83f085ac0b94026a1dec2de8867113c22744f609e7025e27645038c2e27384bc49d3139f26504c8498f9320263a4c7063d0c49066e041496a129a279c4f4c5d18b5e27a2006c5ae11e123ce4f349e40adb⟩,
⟨303,0x369da9cd36e5dc1ec0ea05d02e016e0b005702a414c09e04c022810007f03c81c80e206a030816008203e01e00e0040005,26,0x1e58780164010700308d3816100ebc0ee0fd31132204c4a9857f171e03282a9845527744ef49e013ca16924f449e693c8⟩,
⟨303,0xda76c8b4da0f607503841740b805b82c015c0ad054828013c098045021c10007f03c81c40d406102c010407c03c01d80e0040010,35,0x3341e78a180ef62964433889e113a4b3895d92ba11c404745900b08113227b04f389d9185c4bc49900c7a18920cdc0978b49279c4f4c9e88ba3279a4f2000d8cb4⟩,
⟨227,0xd9167442000f607503841820bc05d02dc1600a9050021c10007102c010407c03c01d80e0040010,34,0x7c4013616b204bc5f5810502523f9c82e0f33202e2b6c08507af01fc2d708f080e320aa35785b613ca279c4f4c9e88b991746479c9e693c82784242800d8cb4⟩,
⟨254,0x1a9cce884602000f607903a81820be05e02e816e0b0054828010e05801c0080024010,5,0xca2266c04087a39055⟩,
⟨195,0xdd5ec8b3a210007f03f41ec0ea06082f016e0b005682a414009e04c821c10007103201840b005502080f807803b01c00dc064020,32,0x1ff82f6058707d516b82c083ee8fc21d181b0c97e00c326404ea86548ca320aa2db09e513ce27a64f448f393cd27904f0848512c025a84f8c5f60f75⟩,
⟨155,0xdd5ec882000f607503041780b70500160082031,65,0x613017a1a782a98a07069c4bc49d31320263a31e819b810f01863f9c799901701fc2fa008585a6019a168c5f6009b25a84b3494d121627c641541d693c01abc479c00d8ad6279a4f209e1077c0f5e466007186c00db41c189e3867b0d241cd89e513ce27a60dd804187470e881cd03a0074b0ba01d4c3ae890a⟩,
⟨195,0x1b4ed9085e01000790388160082037,2,0x3f28b49⟩,
⟨254,0xdebec882000f607503041780b70500160082031,81,0xa9c019c169c19b83d417b6043c08e810c0d862c3897e1305236647b47460bb426404c747e10d321f102e505ac80c31eea3f9c799901701fc4b34960129a242c41549de93c01abc39745cc8b5e27a2006c65a0ad60ef804cc3d7919801c61cd83a2074012141b0036d0706278e19ec349037601061d1c39a074b0ba02e8c1d6875d16b8478404d91e7279a4f209e10b6c0ea64f289e713d3⟩,
⟨258,0x1baad4e67442000fe07b03c81d40c105f02f01740b705802a414008704001c80b003801b8080024010,5,0xca2266c04d07a39055⟩,
⟨261,0x3755b22d3684001ec0ea070030416e0ad054828013c09904381fc0e206a02c0104064031,48,0xb7e281c29b03370a2c4ee82a9929814a415fc95f010901862f147e10e8c0d864bf099012ef193e32a46510ca320aa1d749e013ca279c4f4c9e885d00e961d0039a074400360dd856b07af233024285ae11e123ce4f349e40f75⟩,
⟨222,0x1b4ed916b1c1c009e04c02000fe07903881a80b004101f00f007003701900c4040005,16,0x1bc0f2c22b8a3f019a154c512057f02124f009e513ce27a64f445d18ad6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨155,0x6c882000f607503041780b70500160082031,72,0x19a168c94c03d0259c4b2c96492c7110c04744378b0e17ce46cc8f68bb41f8434c85ca0b5901bc04147ba8fe71e66405c0810beb01fc2d7009991e101361ebc3be119801c641543ae83ad1abc39745cc8ba323ce2d789e893cd27904f085b605d00e961d0039a07441214006c3a383760e6c19ec34906c00db41d4c3830083278e4f289e713d3⟩,
⟨227,0xdd5e7442020e106082000e206402c00f8076037,10,0x58107ce0fee4b509f190b317d842d45f410b4⟩,
⟨254,0x1ec0d805c02dc1600a9050026410e036,4,0x19ce1e486270c97⟩,
⟨258,0x6f5c10007d03d01e40e205802080f0070031,6,0x3aa888710382eb896012cd⟩,
⟨227,0x3757b22ce884041c20c10388160082031,33,0xa401108289054b889e16702c080810adb0f5e038c443086f17d02fb085990b4216a4f349e413c20e961d0039a074412141cd89e513ce27a64b3496a13e3⟩,
⟨258,0xbc02000fa07902c015c070037,3,0x20e83f60bae⟩,
⟨261,0xdebec8b4da24a07e03d81d40e005f02e016e0a9050026410e08003881a80b003e01e00ec062020,12,0x12a604347e780ff19461d749e713d323ce4f349e4001b⟩,
⟨266,0x37afb4ed9169b44941a807e03a81c00a9053022010e08003881a80b003e01e00ec062020,11,0x254c0868cb119e61d749e713d327a24f349e4001b⟩,
⟨268,0x1babd916b1c1f80e004001c40b003e01e00ec0700370188080032005,2,0x1db00ca⟩,
⟨261,0x3757b22d3689282020ff07b03a81c00c105f02dc1520a004382000e206a02c00f807803b01c00c4040010,45,0xda018ba32642a9857a1560170050392f126144c8098e010a18920cdc22b8455021804145ae0b93020416945f410bc217641543ae93bd27804f289e713d31746479c00d8cb425344b009f18ad6279a4f203d79198⟩,
⟨266,0x1ec0be05c02dc1600a90520280132087,4,0x195030d46270cb4⟩,
⟨268,0x6d3b645a6d0d405201700b0054829814808703881840b4058,14,0x561895e169c09384a98caf19d632c49e713d327a24f349e4001b⟩,
⟨269,0xcf037819e0be05b828013e087,3,0x31886d00c99⟩,
⟨227,0x3757b22ce884041ec0ea06082dc1400870388160082031,70,0x2df8a3b140e02f419b8553021e0434978930a26404c70086010a13b2279c2bf8ab00fa83ddc5840b0e16b81f7485d0be8021616980668a390b462fb008287af0ef8466056b00e325a84b34960129a24d248589f190550eba4f005b613d123ce4f349e413c20ba01d2c3a007340e88242800d83760e6c32d033d869227944f389e98909⟩,
⟨261,0x1b4ed9085e010007f03c81a00b0041,5,0xb0816402cf44710a5d⟩,
⟨303,0x3755ba9dbded3b642101079038418207102c0104076031,25,0xb3d11442c203ac0886110e21bc5d892c8259c2f9c95d92ba2580041440e8b49178a42cc85a10b50e961d0039a0744⟩,
⟨307,0x1bd7da76a734da1a807402e01600a9053021c0fa071,10,0x587014a1eee254c6578cb127a24f349e4001b⟩,
⟨308,0x8c01600ae03801b8080032005,3,0x10781d780ca⟩,
⟨307,0x37afb4ed9169b41fc0fc07403801700a9053028013008704001f40e205801f00f007603801b80c4040010,34,0x1df8e0713b2154c4d289e30ab226dc2e005bf140e0cdc22b845502684bc499001330b4a16883ae93bd27804f289e713d300362b589e693c80ef8485894d12cd⟩,
⟨255,0x37afbaad9169b42020f6075030416e0a9050021c0e206a02c0104076031,68,0xb7e28ec50380bd066e154c087810d25e24c284ec93202638279c558010c0ad21f507bb8b08161c042c0668a390b462f6c09990ba217603fc5ca0b5901864b50960129a24d2485882a875d27804f289e713d30ba01d2c3a007340e88006c1bb0cb412122b583be07af233004bc5ae11e116bc479c5cc8ba327a24f349e4090a⟩,
⟨267,0xdeb6eab69db22d3684041fe0f606082f016e0a9050021c0e206a02c0104076031,72,0x18ca3a1866c0a9c18924bc49829328066e4c8098e931c08aa1100086010a0a723ddc4d281340b4e2c384400a182530499809892c80eca04c095e12bf257c4af495d8bb101862d245f38bc5107042f085d90550eba4ef49e013ca279c4f4c2e8074b0e801cd03a2001b06ec32d04848ad60ef81ebc8cc012f16bc479c5cc8ba327a24f349e4090a⟩,
⟨266,0xf605f02e016e0b00548280132087,9,0x12fc26581b0c74a8e851efc042864b8cb4⟩,
⟨222,0x1b4ed9169b41c00be05c02dc1520a004c021c10007f03c81c40d405802080f807803801b80c8062020,27,0x43098f061426180f3c0869266147e03344ec92bd25762a1451209e71560037806181090eba4f4c9e8801b19682b589e693c8⟩,
⟨265,0x6d3b539a6d0d404601d00b0054829813008a0438160070037010004802000a,14,0x22a8337025031244a98cf319624ef49e013ca27a24f349e4001b⟩,
⟨268,0xd9169b72ee2300db04601f20f6074030416e0a604c022810e07d030816007803801b80c804000a,30,0x1e9813d1474290050c0a8e1c3041344a9806100c832ac09a012803680328087845520aa0eb49de93c027944f389e98e5d23ce4f349e4001b⟩,
⟨307,0x6c8b58e17f07002000fe07d03a01600a003c01c00c8040005,8,0xb80289094c013025a64b489678ad6⟩,
⟨307,0x6d3b645ac707002000fe07d03a01c40b005001f00f007603801b80c4040005,14,0x2d180cd25300f4096592c9110c047458407ce02664f443be086f⟩,
⟨131,0x36440f607503041780b70500160082031,70,0x94c12d20b801f385120b0814802c880998a07066e0430978932826424c8098e010917ce1f3085d0b9416b203780850beb021603fc3d7877c23302b580978b5c23c2038c484809b196819ec39b03760d24020c00d874712141d1039a07400e96174082a875d075a09f86af0b991746479c5af13d1279a4f209e10b6c0ea64f289e713d3⟩,
⟨155,0xda76c842f008003c816006e029,6,0x41986ac16402c2034e8699⟩,
⟨222,0x337409b04c00ec036018,3,0x10f026804d7⟩,
⟨227,0xc803c41c20b0050024411c088,2,0x7068cda⟩,
⟨255,0x3375977125846013c09802c00e0010005,6,0xeb00ca0aa611549dd13bd⟩,
⟨265,0x7f82000ff07b036c17c09b,3,0x42747828f03⟩,
⟨267,0x36c19807b03d417c0b805b8280132087,6,0x6280c311d2a3a308268c97⟩,
⟨268,0xd9165dc4960db,15,0x147c2a984c927744ef49e013ca279c4f4c8af0a8e22d213bc77484bf⟩,
⟨307,0x4ce1fa07e03ec1b409b,3,0x2f3077f0bd9⟩,
⟨309,0xf804001e20e807283341920b0,3,0x40bc87b912c⟩,
⟨310,0x1bab0fe04001e20e505e01840ba04d,6,0x84711b023682fa04db8aa5⟩,
⟨846,0xdb03d81760b805b826c10e036,3,0x1e4c8230efd⟩,
⟨949,0x7f02000fd07883941b809d,4,0x211c3c608d811b4⟩,
⟨950,0x7c03d81840be05a02a00e803e012,6,0x961839c10aa15e82bf8b9d⟩,
⟨954,0x1b80d005e028013a0940488238118088,4,0x260a4bb86b40cd2⟩,
⟨1129,0x1bd7d4d032015004d00a0030010005,6,0x138119027e19f44aa93c8⟩,
⟨1225,0x3e41c20dc06c03401820bc05802800c0040,6,0x99c937a11982b3083a90b3⟩,
⟨1303,0x6c8c1f0078,3,0x47305e20bc3⟩,
⟨1369,0x69b84960a80488224050018,8,0x1890195822b887b277819ec7190ee9⟩,
⟨1374,0x6eac1fc08003c81a006e015,7,0x20fc3fe12c017d84f8c1f903f6⟩,
⟨1443,0xdd583f80f406e02b80f806e01f,6,0x44e07ed0af64b505f613e3⟩,
⟨1445,0x10007c83a01aa0b8050026412c094,6,0x9ce92fc20dc39848b18ed6⟩,
⟨1454,0x26612505000fe05101f00f0070030,6,0x2f2059311da2b6c8cc08db⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1462,0x8003e41d00d50500264128087,7,0x4e7497e106e1912458c76b0ecd⟩,
⟨1691,0x6681c20da05d0284136099,3,0x3ba87600ec2⟩,
⟨1694,0x1a6ece882e816c036,3,0x1ea03d493c1⟩,
⟨1728,0x8a41ec0ee074039c112087,3,0x3e406280c54⟩,
⟨1863,0x45218807b03b81d00e706402a0120089,2,0x5f986c0⟩,
⟨1889,0x2300fc06601f20f407903a01b40c90500264124088,8,0x1c443adc740106d19ce33887668e1c⟩,
⟨1992,0x4601c80cc03c81d00da06c03401920b80500264124088,6,0x7110eb41d0034086738ce2⟩,
⟨1995,0x8c01e40da06c8324132092,3,0x38887680ecf⟩,
⟨7,0x37ae26612581e40ce03801b80c0052016,7,0x1c0cb01230ff41ac4312923d⟩,
⟨406,0x1b23d3683a819007903501a40cc029,8,0x279c2e944a98af90d4e1ab09ec91c9⟩,
⟨2067,0x125870037c0fe06082f01740b605802b813a099,6,0x4658f241d7e3c3c766090a⟩,
⟨2143,0x3753b7b07f03e01b408003401680aa03701800a4048008,10,0x41307fc14f44af45f593e3247448f41000699⟩,
⟨2145,0x19d107c01a4092029,4,0x16041a9035286a7⟩,
⟨2148,0xcf037817c0b7050027c11c087,2,0x6d00c99⟩,
⟨2149,0xcd207802000f9070836c1a00c104d818002a005,7,0x3387880eda159e2b207810f03⟩,
⟨2701,0x7f02000fd07d03941b80c1,3,0x46d08479093⟩,
⟨2750,0x8f01780ae04101b808003e01a,3,0xff0212856b⟩,
⟨2959,0x57027810406e03000f8044018008,9,0x1206244e06dc16902ea0aec0d3c212856b⟩,
⟨3011,0x6c8b58e0f3,2,0x8f291e6⟩,
⟨3012,0x6d4358e0f3,2,0x8d911aa⟩,
⟨2681,0x6c88126073,2,0x5438a79⟩,
⟨3043,0x6dfb6460f3,2,0x8e611c8⟩,
⟨2136,0x674411606b,2,0x4370858⟩,
⟨2,0x9002800c004,2,0x30002⟩,
⟨2436,0xa5016809c04b,2,0x4c58984⟩,
⟨2431,0xa5016809804b,2,0x4c5897f⟩,
⟨2430,0xa5013809804b,2,0x4c5897e⟩,
⟨2429,0xe5036819c0cb,2,0x4c5897d⟩,
⟨1899,0x11402e816c0b3,2,0x3c0076b⟩,
⟨1900,0x11602e816c0b3,2,0x3c0076c⟩,
⟨2427,0xe503381980cb,2,0x4c5897b⟩,
⟨2428,0xe503681980cb,2,0x4c5897c⟩,
⟨1904,0x10800e806c033,2,0x3c00770⟩,
⟨1905,0x10a00e806c033,2,0x3c00771⟩,
⟨2633,0xdd4036c0e4056,2,0x8c38a49⟩,
⟨2634,0xda86b1c1cc073,2,0x52b8a4a⟩,
⟨1902,0x10280e806c033,2,0x3c0076e⟩,
⟨1903,0x10480e806c033,2,0x3c0076f⟩,
⟨1896,0x10e82e816c0b3,2,0x3c00768⟩,
⟨1897,0x11082e816c0b3,2,0x3c00769⟩,
⟨1898,0x11282e816c0b3,2,0x3c0076a⟩,
⟨2913,0xdd565d810c06b,2,0x5b10b61⟩,
⟨1901,0x11882e816c0b3,2,0x3c0076d⟩,
⟨1906,0x10c80e806c033,2,0x3c00772⟩,
⟨2748,0x79838010c060,2,0x8e60abc⟩,
⟨3125,0xce80384142091,2,0x9de0df2⟩,
⟨2263,0xd3768fc180040,2,0x46d88d7⟩,
⟨2262,0xcbb8300176040,2,0x46d88d6⟩,
⟨2817,0xd3781a80cc064,2,0x9e58b01⟩,
⟨2947,0xdd56b1c1e0070,2,0x9ee0b83⟩,
⟨2631,0x1ba806002a00e4056,2,0x5cc8a47⟩,
⟨2404,0x1ba805401c80ac049,2,0x5cc8964⟩,
⟨2632,0x1ba807002a00e4056,2,0x5cc8a48⟩,
⟨1608,0x1a4006082c40d6028,2,0x3770648⟩,
⟨2676,0x1b5007003680e6060,2,0x5438a74⟩,
⟨2679,0x1baadbe03680e6066,2,0x5438a77⟩,
⟨3158,0x1b2307903a81cc0e4,2,0x8e491a5⟩,
⟨3190,0x1fc07e83e41d60c1,2,0x85d10b6⟩,
⟨14,0x1baa03900b8016004,2,0x13a000e⟩,
⟨2856,0x1ac7072824c0d4066,2,0x72f0b28⟩,
⟨3570,0x1b2006d0364192099,2,0x7678ece⟩,
⟨3664,0x22407d82fc16e093,2,0x8e68e50⟩,
⟨307,0x2670fd03f01f609b,2,0x7828133⟩,
⟨3383,0x49419a06d02e813809b,2,0x6aa0d37⟩,
⟨2024,0x37500a803901840ac037,2,0x5cc87e8⟩,
⟨2630,0x3755ac707c01e00d4056,2,0x5d20a46⟩,
⟨300,0x2500710248104052005,2,0x353012c⟩,
⟨1118,0x337424b0480104042019,2,0x232045e⟩,
⟨1711,0x36fdb2307801e40d2029,2,0x35886af⟩,
⟨230,0x2300790248080032005,2,0x23f80e6⟩,
⟨1342,0x337424b04c0184082021,2,0x2ae053e⟩,
⟨3,0x36480e0030002800c004,2,0xd8003⟩,
⟨1726,0x34dd9a3125827805c02c,2,0x9de06be⟩,
⟨295,0x25006702480dc052005,2,0x34c8127⟩,
⟨348,0xcc03601980b404e006,2,0x1d2815c⟩,
⟨3049,0x3f40fe07d82e80fe07d,2,0x5f50be9⟩,
⟨2076,0x2f007d03c81a00b0041,2,0x422081c⟩,
⟨3677,0x36460f907903a81d20c9,2,0x8e4910d⟩,
⟨11,0x32f00900248064014009,2,0x30000b⟩,
⟨2809,0x36460ea03901a80cc064,2,0x8e48af9⟩,
⟨3790,0x3f00fd07c83d81b00c1,2,0x83a9066⟩,
⟨3857,0x1fa0f1075838419a0b0,2,0x891902a⟩,
⟨2071,0x2f00790328184092041,2,0x4220817⟩,
⟨881,0x2e00710358184082011,2,0x1bb0371⟩,
⟨4048,0x36460f207503a41920a9,2,0x8e48fd0⟩,
⟨4032,0x3f010007c83941b00a9,2,0x7e20fc0⟩,
⟨3633,0x3300d806482a4132093,2,0x7640e31⟩,
⟨4084,0x3f810007e83e81ca0ad,2,0x7ff8ffc⟩,
⟨2386,0x35340f9079838416e048,2,0x9e40952⟩,
⟨3532,0x37ada6c0798360142090,2,0x9f18dcc⟩,
⟨4091,0x3dc10107783a41be0c7,2,0x87710ed⟩,
⟨4040,0x3e00f907883ac1820a9,2,0x85b8fc8⟩,
⟨3545,0x3380ad0500274126091,2,0x7890dd9⟩,
⟨2277,0x2f807d03881940b6041,2,0x47a08e5⟩,
⟨1945,0x34d821d05f02dc126036,2,0x8e90799⟩,
⟨2197,0x34d81be07f030017e03d,2,0x9e10895⟩,
⟨2385,0x35340f907982dc132048,2,0x9e40951⟩,
⟨3641,0x3380fd070828013a093,2,0x78c0e39⟩,
⟨2769,0x3645ac706d0364192060,2,0x56b0ad1⟩,
⟨3004,0x32ec0fd07582a0126078,2,0x8d78bbc⟩,
⟨4092,0x3f00f907b03c41c20c9,2,0x8cc9107⟩,
⟨2583,0x92c1d60d606a01680ac054,2,0x8e98a17⟩,
⟨3244,0x3fc1e60e106082dc13e087,2,0x85a8cac⟩,
⟨1251,0x69bb2ee0c004e026c08001b,2,0x46b04e3⟩,
⟨718,0x4400a0041016807402200e,2,0x1a482ce⟩,
⟨3318,0x4001f20e506c02c0152088,2,0x7e20cf6⟩,
⟨2603,0x1f00f007503501a40cc054,2,0x5da0a2b⟩,
⟨3138,0x7201ce0d80680324152087,2,0x6288c42⟩,
⟨802,0x69bb3a024b06082c4050010,2,0x43d8322⟩,
⟨2611,0x6b2420207a03c01ac0b2055,2,0x51a0a33⟩,
⟨4138,0x7c01fe0f907883b01ce0b0,2,0x8db9033⟩,
⟨533,0x5200ce0580280124088008,2,0x4bd0215⟩,
⟨849,0x50018008002080bc03e011,2,0x2b08351⟩,
⟨1709,0x6b1c1e00ea03c81a80d2029,2,0x35886ad⟩,
⟨402,0x46006e0290100064028007,2,0x23d0192⟩,
⟨398,0x46006e02000c8050022007,2,0x23d018e⟩,
⟨3240,0x6a016e0b00548290132087,2,0x7df8ca8⟩,
⟨3188,0x6781b60c105b827c122087,2,0x6f50c74⟩,
⟨4042,0x7e01f20f607a03841920a9,2,0x7e90fca⟩,
⟨3381,0x8941ce0c905802a412408a,2,0x7e68d35⟩,
⟨1177,0x6c9358e0e003c81680b2019,2,0x24f0499⟩,
⟨620,0x1f80f605a02080f405c00a,2,0x433026c⟩,
⟨3120,0x7201d00d80678324122087,2,0x6250c30⟩,
⟨951,0x4600f205701b8080032014,2,0x23f83b7⟩,
⟨1602,0x69081820b104880b8058028,2,0x6fb0642⟩,
⟨4147,0x7f01fa0f4078838419a0bc,2,0x8cd108a⟩,
⟨4135,0x7c02000f1073833c1920b0,2,0x87c9027⟩,
⟨1389,0x6f5c1c007a02d810407601f,2,0x2b7856d⟩,
⟨4179,0x7e01f20e506b83241700b7,2,0x8849053⟩,
⟨160,0x6f5c0e206c01e00b4022005,2,0x8d00a0⟩,
⟨668,0x8240fa07101800b404800c,2,0x371829c⟩,
⟨1181,0x6ea81f00f307501680b2019,2,0x8c1849d⟩,
⟨522,0x4a012606801b80c0052008,2,0x107020a⟩,
⟨526,0x69bb3a20b6056810407e03a,2,0x7f9884e⟩,
⟨1538,0x8440fa0680328134092024,2,0x5910602⟩,
⟨2126,0x7781f60df06b033817e09e,2,0x8c10f27⟩,
⟨3126,0x8c41d00b70548280132087,2,0x6270c36⟩,
⟨3234,0x89416e0b00548280132087,2,0x7df8ca2⟩,
⟨1567,0x6f5c0ec071033813c092026,2,0x4ba061f⟩,
⟨3292,0x7201c20c90630310132091,2,0x6878cdc⟩,
⟨186,0x4700c204d01e008003a005,2,0x6580ba⟩,
⟨417,0x92823005502480e0032007,2,0x24281a1⟩,
⟨2316,0x5200e206702c013c092044,2,0x4ad890c⟩,
⟨2012,0x5e00f207102b8124082037,2,0x4bb87dc⟩,
⟨2073,0x5e00f207403881a00ae041,2,0x4220819⟩,
⟨919,0x1d40d406602d015808a012,2,0x5cd8397⟩,
⟨1943,0x69b01d00bd05b82a4126036,2,0x7c00797⟩,
⟨3631,0x3e41d00e50708280132093,2,0x7668e2f⟩,
⟨1367,0x5000fa06102080dc06001f,2,0x2ae0557⟩,
⟨3543,0x67401ca0b80548264126091,2,0x6f18dd7⟩,
⟨3299,0x9981fa09d04d026412c088,2,0x78c0ce3⟩,
⟨509,0x4a00ce04101800a4048008,2,0x35101fd⟩,
⟨2218,0x6f5f3a00a104981c80c203f,2,0x45808aa⟩,
⟨2175,0x5f00fa074038818409a03c,2,0x56f887f⟩,
⟨66,0x99c07e0300148080032005,2,0x2f8042⟩,
⟨137,0x668823003700f8064022005,2,0x19f8089⟩,
⟨3321,0x3e41e60d80648318152088,2,0x7e20cf9⟩,
⟨830,0x69b023009302c007c032011,2,0x19f833e⟩,
⟨1113,0x4600b0037010007c03a019,2,0x23d0459⟩,
⟨464,0x46008201d00c8058028008,2,0x23f01d0⟩,
⟨601,0x4a012606701f80b4052019,2,0x13a0259⟩,
⟨3879,0x3f41f20f607583a01820b7,2,0x85d105e⟩,
⟨1392,0x6eac4940fe03c81ac07c01f,2,0x46d8570⟩,
⟨1979,0x5e00fe07d03c8160070037,2,0x5e487bb⟩,
⟨832,0x46011605802080dc032011,2,0x1a10340⟩,
⟨2036,0x6d4364607f03c81c40b0037,2,0x5c587f4⟩,
⟨1308,0x6f5c10005b01f00c003e01d,2,0x28f851c⟩,
⟨1148,0x5e010007d03c81a00c2019,2,0x23f847c⟩,
⟨200,0x6f5c0e806102c015409a005,2,0x6680c8⟩,
⟨3209,0x6601f20d50500264128087,2,0x7668c89⟩,
⟨3210,0x6601f20d70500264128087,2,0x7668c8a⟩,
⟨837,0x5200d00610248118032011,2,0x2450345⟩,
⟨1987,0x6eac1fc0fc04001e40d0037,2,0x3e387c3⟩,
⟨3861,0x7f02000fd07d035417809d,2,0x8b20f15⟩,
⟨1908,0x5e016e08003c816006e033,2,0x3bc8774⟩,
⟨2883,0x6b1c1e00e504981e40d4069,2,0x72f0b43⟩,
⟨3619,0x3e41ea0ea07303681ac092,2,0x8f10e23⟩,
⟨82,0x5200ca0580280124052005,2,0x310052⟩,
⟨174,0x5200d00580268124022005,2,0x1bf80ae⟩,
⟨52,0x6f5c0aa04d0120044010005,2,0x668034⟩,
⟨3332,0x7201f20e506a832418c088,2,0x8848d04⟩,
⟨3640,0x4001fa0eb070828013a093,2,0x78c0e38⟩,
⟨3859,0x7f02000fd072835415a09d,2,0x8da0f13⟩,
⟨3055,0x6f5b7540f805b8280126081,2,0x5f80bef⟩,
⟨3684,0x6701c20cd056828013a094,2,0x7890e64⟩,
⟨280,0x6f5c0fa0680328134048005,2,0x4dd8118⟩,
⟨3008,0x6c8c3f01000798360170078,2,0x8e60bc0⟩,
⟨1983,0x6eac2020f106081e40b0037,2,0x3e387bf⟩,
⟨515,0x4a00f206701b80a4048008,2,0x3e38203⟩,
⟨276,0x6f5c0ca05501e00e0064005,2,0x8e8114⟩,
⟨2176,0x5f00fa079038818409a03c,2,0x5c50880⟩,
⟨3862,0x7f02000fd07a03b01c209d,2,0x78c0f16⟩,
⟨3787,0x7e02000f907b03d01c2099,2,0x7668ecb⟩,
⟨3786,0x7e01fa0f907b0384182099,2,0x7660eca⟩,
⟨866,0x3e01e007801d00c4052011,2,0x28b8362⟩,
⟨3774,0x6701c20db05e0274134099,2,0x7600ebe⟩,
⟨3241,0x6a016e0b005682a4132087,2,0x7df8ca9⟩,
⟨3131,0x6a016e0b005682a4110087,2,0x7df8c3b⟩,
⟨3194,0x6a016e0b005682a4122087,2,0x7df8c7a⟩,
⟨3235,0x8c416e0b00548280132087,2,0x7df8ca3⟩,
⟨3975,0x6a01e20e705c02b41520a6,2,0x7d68f87⟩,
⟨3556,0x6a01700ad0548298132091,2,0x6fa0de4⟩,
⟨2109,0x6401c20cf0580264122087,2,0x6f1083d⟩,
⟨258,0x5e010007d03c81600ae037,2,0x3e38102⟩,
⟨308,0x4600b005701b8080032005,2,0x23d0134⟩,
⟨309,0x7c02000f107283341920b0,2,0x8840135⟩,
⟨3302,0x8003e41e60d8050026412c088,2,0x7668ce6⟩,
⟨3214,0x8003fc1e60de05b82a413e087,2,0x64c8c8e⟩,
⟨3040,0x7e83d01d60de06d827413407c,2,0x78c0be0⟩,
⟨1291,0x7e83d01d60db060827c13a04d,2,0x29e850b⟩,
⟨1647,0x12507241f20e506c02e0152088,2,0x35b066f⟩,
⟨3176,0x6c02f813e09a04c8258122087,2,0x6f00c68⟩,
⟨239,0xdeb82dc0b003701800a4032005,2,0x23d00ef⟩,
⟨3110,0x7883601920b00548280122087,2,0x6288c26⟩,
⟨3135,0x11283a01b00d006482c0152087,2,0x6288c3f⟩,
⟨863,0xd9004a007403701800b0052011,2,0x34c835f⟩,
⟨3978,0x10e03e41ec0e806c02c01520a6,2,0x7e20f8a⟩,
⟨1144,0xd2004a016e0ac053821c060019,2,0x65a0478⟩,
⟨1149,0xd7a6b1c2f008003c81a00ce019,2,0x23f847d⟩,
⟨1420,0xa001fc0e204101e00dc060020,2,0x3e3058c⟩,
⟨2081,0xda86c8c2f007903b01d00e2041,2,0x4220821⟩,
⟨183,0xdeb899c0700300148080032005,2,0x6500b7⟩,
⟨4022,0x8003d01e20e506683241600a9,2,0x8960fb6⟩,
⟨298,0xdeb899c1000790308124052005,2,0x351812a⟩,
⟨3549,0x10e02bc1580a904f8270132091,2,0x6f00ddd⟩,
⟨494,0xdeb899c07a0300148080032008,2,0x42101ee⟩,
⟨1466,0xb0038010006102b813c092020,2,0x4f185ba⟩,
⟨1482,0x13305801c008003881840b6020,2,0x8cc05ca⟩,
⟨3098,0x74039c1920b0054825811c087,2,0x6288c1a⟩,
⟨4180,0xda86c8c3f010007c83a01b00b7,2,0x82b1054⟩,
⟨226,0xdeb81e40aa03c0190080032005,2,0x23f80e2⟩,
⟨3576,0xf804001fa0f1074032415a091,2,0x6fd0df8⟩,
⟨4033,0xda86c8c3f010007e83e41b00a9,2,0x7e20fc1⟩,
⟨292,0xda76c8425004901b80a404c005,2,0x34c8124⟩,
⟨961,0xdeb816c07c03b019008003a014,2,0x29603c1⟩,
⟨3977,0x8003e41d00d805e82c01520a6,2,0x83a0f89⟩,
⟨1416,0xa001fc0e204101e00dc052020,2,0x3510588⟩,
⟨138,0xdebe9b04ce0a80208064022005,2,0x1a1008a⟩,
⟨51,0x2e011008202400e8044010005,2,0x658033⟩,
⟨45,0x26812404802000a004401c005,2,0x2e802d⟩,
⟨68,0xda86c8c25007102080a4032005,2,0x2f8044⟩,
⟨238,0xd3604a008203701780a4032005,2,0x38500ee⟩,
⟨187,0xdeb81f40b805802a808003a005,2,0x1f700bb⟩,
⟨3101,0x11883401600a90500264122087,2,0x6270c1d⟩,
⟨1128,0x9b02d80ec04101b80c803e019,2,0x23d0468⟩,
⟨1040,0x9b02d810207602080f406e016,2,0x3e30410⟩,
⟨677,0x12505300c205b027813408800c,2,0x4d502a5⟩,
⟨3487,0xcf03841ae0c105b828013e08e,2,0x7558d9f⟩,
⟨2816,0xd9183a81d20a903c01a80cc064,2,0x8e48b00⟩,
⟨3072,0x10e03841820a804c824c120086,2,0x7628c00⟩,
⟨3073,0x10e82f815c0a004f8258120086,2,0x6060c01⟩,
⟨2991,0xda86c8c4580e905c024c0f2075,2,0x9ee0baf⟩,
⟨69,0xdebe74049607502a8064010005,2,0x51b0045⟩,
⟨4118,0xff04001fe0fa07c83c416e0af,2,0x80c1016⟩,
⟨3243,0xdb03d81820b7059029813e087,2,0x82a8cab⟩,
⟨3111,0xd36030417a0b70548280122087,2,0x6248c27⟩,
⟨1424,0xd36050018008002080dc060020,2,0x3e30590⟩,
⟨1309,0x10601fc0fa03e01d80dc03e01d,2,0x296051d⟩,
⟨1384,0xbf01fc0f207102780f806e01f,2,0x5c58568⟩,
⟨3625,0x7403241600a90520280132093,2,0x7640e29⟩,
⟨486,0xcd1046013004101b807c028008,2,0x3e301e6⟩,
⟨1430,0xa001e40ea05902080f8060020,2,0x4258596⟩,
⟨2078,0xdeb6c842f00fc03c81a00b0041,2,0x422081e⟩,
⟨4038,0xd3668f83fa0f307883241740a9,2,0x7e88fc6⟩,
⟨437,0x94024c0d006701800a403200a,2,0x10f01b5⟩,
⟨1439,0xdd584041f20e102080e0060020,2,0x859859f⟩,
⟨3311,0x8003e41e60e805802a414c088,2,0x7e20cef⟩,
⟨3385,0x8003e41e60c905802a414c08a,2,0x7e20d39⟩,
⟨1123,0xd3604601e60a902080dc03e019,2,0x2320463⟩,
⟨1832,0x8881fc0fa07203881a00a0030,2,0x5c68728⟩,
⟨1323,0xdeb82000fa05b01f00f007601d,2,0x29c052b⟩,
⟨44,0xdeb81a40ca0300168030010005,2,0x305002c⟩,
⟨2738,0x7503901c008603501980c8060,2,0x8e48ab2⟩,
⟨4034,0x11804001f20f607a03c81d40a9,2,0x7e20fc2⟩,
⟨1841,0xdebe9b014209904980f806e031,2,0x9e10731⟩,
⟨2040,0xd9184041e40f106081fc0b0037,2,0x9ee07f8⟩,
⟨1976,0xda76c842f008003c8160092037,2,0x3e387b8⟩,
⟨1993,0xdeb82000fe07902d80f0076037,2,0x3e787c9⟩,
⟨2001,0xdeb81fc0fa07902d80f8078037,2,0x5e487d1⟩,
⟨1998,0xbf02000fe07d038819c076037,2,0x3e787ce⟩,
⟨245,0xce8092c23006102c00a4032005,2,0x23a80f5⟩,
⟨146,0xd36047008203100f8074022005,2,0x1ab8092⟩,
⟨2084,0x8c82000f207203501a4092038,2,0x4b70824⟩,
⟨3658,0x8003f41f20e807382dc152093,2,0x8dc8e4a⟩,
⟨3203,0xe083c81b40c905b8280132087,2,0x6430c83⟩,
⟨2075,0x8c82000f206a03401980b0041,2,0x422081b⟩,
⟨1668,0xdeb82dc10007903280dc060029,2,0x34c8684⟩,
⟨3199,0x11483fc1e20b705802bc122087,2,0x80c0c7f⟩,
⟨1938,0xcc83d816e0b0054826410e036,2,0x7df8792⟩,
⟨844,0xa002000e204101f00e003a011,2,0x296834c⟩,
⟨2201,0x4001fc0f207103381780b003e,2,0x59a8899⟩,
⟨2088,0xd6482000f206803381680b0038,2,0x9e98828⟩,
⟨2737,0xdd503a81c007203501980c8060,2,0x9ee0ab1⟩,
⟨1937,0xe083d817c0b7050026410e036,2,0x7648791⟩,
⟨2079,0xd9183f01e00ea04001e40b0041,2,0x422081f⟩,
⟨2198,0xdd583f00fe073030816408203e,2,0x4768896⟩,
⟨419,0x9b01d807c03701900a403e007,2,0x34c81a3⟩,
⟨972,0x4001e40e605801e00e0048014,2,0x3bf03cc⟩,
⟨2077,0xdd483f81f807e03c81a00b0041,2,0x422081d⟩,
⟨2275,0xda805e01e607f03c81a00b0041,2,0x47b88e3⟩,
⟨3185,0xc803c41c20ad0500274122087,2,0x6fd0c71⟩,
⟨283,0xda76c842f008003c816004a005,2,0x306811b⟩,
⟨1195,0xbe81e80b803e01d808003a01a,2,0x29604ab⟩,
⟨3261,0xda76c843500f105c02b4152087,2,0x7d68cbd⟩,
⟨4190,0x10e83fc1ce0be05802bc122087,2,0x65c93e4⟩,
⟨4198,0x11803e41ec0f207883a81c2099,2,0x8cc93ea⟩,
⟨195,0xda76c842f00790388160082037,2,0x47980c3⟩,
⟨261,0xda76c842f007f03c81a00b0041,2,0x47b8105⟩,
⟨266,0x7b02f816e0b00548280132087,2,0x7df810a⟩,
⟨950,0x3e01ec0c205f02a00e803e012,2,0x54303b6⟩,
⟨1445,0x8003e41d00d5050026412c094,2,0x76685a5⟩,
⟨406,0xd91e9b41d40c803c81a80d2029,2,0x3588196⟩,
⟨1358,0x1e106f033415e0a004f8258122088,2,0x2c1054e⟩,
⟨1626,0xf907283601ac0c1054826410e041,2,0x35b065a⟩,
⟨1528,0x1bd704001f40d80680328154078024,2,0x51e85f8⟩,
⟨235,0x11905401a80ce04401680a4032005,2,0x36a00eb⟩,
⟨2410,0x19d013306602380a9043816c0b2049,2,0x547896a⟩,
⟨1525,0x20405b81e40e807102080dc052024,2,0x35905f5⟩,
⟨2762,0xf907283841b60d00648304140060,2,0x83a8aca⟩,
⟨110,0x1a6c05401a00b805802a8124018005,2,0x520806e⟩,
⟨3208,0x10007c83d01d40c90500264128087,2,0x7668c88⟩,
⟨2378,0xe807083701ae0cf0648310140060,2,0x4bd094a⟩,
⟨2384,0xd506803341920c605c026412c088,2,0x4bd0950⟩,
⟨3726,0x24b08003601820be05c0274132096,2,0x75f8e8e⟩,
⟨2606,0xf406e035419a0c9050026412c088,2,0x5208a2e⟩,
⟨2605,0xf406e035419a0c905c026412c087,2,0x5208a2d⟩,
⟨64,0x1bd707e02000fa05902a80b4010005,2,0x1fa0040⟩,
⟨1034,0x12904001e40ec06801f00dc04c016,2,0x3e3840a⟩,
⟨2753,0xe106f035419a0c90630280110060,2,0x87b0ac1⟩,
⟨1710,0x1ac9d6383c01cc0e403501a40cc029,2,0x8f406ae⟩,
⟨1422,0x1bab08083e418204101e00dc060020,2,0x3e3058e⟩,
⟨3109,0xf107403601920b00548280122087,2,0x6248c25⟩,
⟨3909,0xfd07c83a01b00c105f02f01600a0,2,0x83a8f45⟩,
⟨2058,0x21c07c83a01ca0d805b82c0152037,2,0x7df880a⟩,
⟨3731,0x21d075039817c0b7054829814a096,2,0x7bf8e93⟩,
⟨2082,0x1ba9da76c842820fc03c81d80e2041,2,0x4220822⟩,
⟨1418,0x1a6ece8850018008001e00e0058020,2,0x46c058a⟩,
⟨833,0x1a6c0a0030010004101e00e8032011,2,0x23a0341⟩,
⟨3189,0x10007883b01d00c90548280122087,2,0x6fb8c75⟩,
⟨2835,0x1b7ed9187c02000eb05801e40d2065,2,0x58a0b13⟩,
⟨3213,0xde06c033c1920be050027c132087,2,0x64b0c8d⟩,
⟨67,0x1b50d9184a00ea03801800a4032005,2,0x2f8043⟩,
⟨3215,0x21d07f83a817c0b7054829412c087,2,0x7bf8c8f⟩,
⟨1453,0x1a6c0a001e40e204101f00f0074020,2,0x42205ad⟩,
⟨1368,0x1a6ece8850018008001c00c004001f,2,0x46c0558⟩,
⟨2390,0x1a6f133092c3f410106081c40a2049,2,0x4ac8956⟩,
⟨1025,0x1bab12504040f205b01f008003e016,2,0x46d8401⟩,
⟨377,0x12808c00dc0600290100064010007,2,0x23d0179⟩,
⟨214,0x1af4cd104601e60490208074032005,2,0x22e00d6⟩,
⟨1036,0x11904001e40ce05801f00dc064016,2,0x3e3840c⟩,
⟨3107,0x1f907883a01b00c90580274122087,2,0x6250c23⟩,
⟨3184,0x24a10e83041740b704f8270122087,2,0x6f50c70⟩,
⟨893,0x1bab133092c1fa0810388144082011,2,0x1c4037d⟩,
⟨180,0x11901f00b804001f00e806802c005,2,0x6580b4⟩,
⟨3139,0x1a907403941b40d80680324110087,2,0x8d90c43⟩,
⟨1645,0x1a6c0e083c81920b80580298110028,2,0x8e9066d⟩,
⟨3335,0x23008003c41d80e706c0340192088,2,0x8850d07⟩,
⟨610,0x128075024c0e204901b80c005200a,2,0x3530262⟩,
⟨3239,0xfd07083601aa0c405c0280132087,2,0x8b20ca7⟩,
⟨916,0x21804001f40f205a02c015006e012,2,0x3e38394⟩,
⟨2463,0xfd07583701a00cd04e826412204c,2,0x6ef899f⟩,
⟨4140,0x22907f83f41e40f107503a01a00b0,2,0x8f0102c⟩,
⟨915,0x21804001e40e805a02c015006e012,2,0x3e38393⟩,
⟨106,0x6a02200e806202900a0044018005,2,0x1b0006a⟩,
⟨2473,0x16007001f40f206102b814009e04d,2,0x57089a9⟩,
⟨4039,0x10007a03c41d80e506803101820a9,2,0x7ec0fc7⟩,
⟨293,0x1bd712502000e206702c80c0052005,2,0x3580125⟩,
⟨2276,0x1b50d7a05e01e608003c81a00b0041,2,0x8f508e4⟩,
⟨78,0x19a204e026012005c02c0104010005,2,0x2ef804e⟩,
⟨3660,0x10007f83f41e20e505e02e0152093,2,0x7ec0e4c⟩,
⟨2228,0x1a6ece883e41d00bd05b82a412603f,2,0x7c008b4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1734,0x1a6c07402f416e0b0054824c06c02c,2,0x7c006c6⟩,
⟨1821,0x19d012505001420990400184070030,2,0x46d871d⟩,
⟨497,0x19a204c0200082037018007c03a008,2,0x2b581f1⟩,
⟨153,0x1a6c088018409203a018007c022005,2,0x1a80099⟩,
⟨743,0x1a6c0a00200082037018007c02200f,2,0x1a782e7⟩,
⟨1383,0x17e04001fc0fa06703080ec06e01f,2,0x3e78567⟩,
⟨3322,0x1b2011803681b00d006482e0152088,2,0x8f50cfa⟩,
⟨508,0x11903901a80c804101800a4048008,2,0x35101fc⟩,
⟨2229,0x1bab12507e02000f9072832416e03f,2,0x88488b5⟩,
⟨3294,0xe506c03241780b805802a4126088,2,0x7e60cde⟩,
⟨225,0x1a6c06002400b004101d00b4032005,2,0x23a00e1⟩,
⟨1018,0x17808c02000f206702c0080032016,2,0x23f83fa⟩,
⟨3305,0xf306082c015a0a90530270130088,2,0x7e18ce9⟩,
⟨2849,0x1bd60fe04001f40f806e02f00ea065,2,0x5910b21⟩,
⟨42,0x20d02881240700240100064018005,2,0x30002a⟩,
⟨2080,0x1b2308083c81c80e10608160082038,2,0x5f80820⟩,
⟨2035,0x1b52d9183981c807f03c81c40b0037,2,0x5c587f3⟩,
⟨1984,0x1b2308083c81e20ea0608160070037,2,0x5f807c0⟩,
⟨1978,0x1b2308083c41d40c10350160070037,2,0x5f807ba⟩,
⟨2020,0x1b2308083a81820790340160082037,2,0x5f807e4⟩,
⟨229,0x1ac9ce8092c0c205801b8080032005,2,0x9e980e5⟩,
⟨1971,0x1b2307502000f206a02c0124082037,2,0x3e387b3⟩,
⟨1972,0x1b2307f03a81000790330160082037,2,0x3e307b4⟩,
⟨3205,0x1c107c83c81b40d905c0280132087,2,0x6430c85⟩,
⟨2107,0x1a9a12504642020c806081e40b0038,2,0x5f8083b⟩,
⟨3942,0x23007e83c41d00e507083201780a4,2,0x8cd0f66⟩,
⟨3607,0x21d0fc04001f20f607083681700b3,2,0x7278e17⟩,
⟨2273,0x1b52d9185e010007903781a00b0041,2,0x5b008e1⟩,
⟨49,0x1bd703401600a0049010004401c005,2,0x2e8031⟩,
⟨2096,0x24a08c840418207903501a00b0038,2,0x5f80830⟩,
⟨2072,0x11903c81a80d006102c015c082038,2,0x4758818⟩,
⟨3317,0x2300d403c81d40e805b82c0152088,2,0x7df8cf5⟩,
⟨998,0x17809b02000f206701f00dc02c015,2,0x1f903e6⟩,
⟨305,0x20903e81c40d006501e00e0064005,2,0x5910131⟩,
⟨1981,0x1bd6dd485e01fc0fc04001e40b0037,2,0x3e387bd⟩,
⟨1982,0x1bd6dd485e02020f106081e40b0037,2,0x3e387be⟩,
⟨1695,0x1b4ed9085e010007903a0160082029,2,0x422069f⟩,
⟨79,0x1b4ed908520190058028012404a005,2,0x30804f⟩,
⟨1688,0x1b2307f03a810007902c010406e029,2,0x3510698⟩,
⟨952,0x1bd7d7a6b1c1000790340080032014,2,0x25203b8⟩,
⟨1949,0x23107b03a016e0b0054829812c036,2,0x7df879d⟩,
⟨56,0x6502480ec04001f00e8044010005,2,0x8e8038⟩,
⟨436,0x118045016006e02000c8048014008,2,0x23d01b4⟩,
⟨473,0x23107c83d81c20b7050026410e036,2,0x76681d9⟩,
⟨1366,0x16103901a80b005002480dc052005,2,0x34c8556⟩,
⟨177,0x1b22d6385e01000790388168092037,2,0x4b400b1⟩,
⟨297,0xf605b82c015a0a9050026410e036,2,0x7df8129⟩,
⟨254,0xf606c02dc1600a9050026410e036,2,0x76400fe⟩,
⟨267,0x1b60cc03d81ea0be05b8280132087,2,0x83c810b⟩,
⟨1863,0x22907b03b81d00e706402a0120089,2,0x96f0747⟩,
⟨7,0x1bd7133092c0f206701b80c0052016,2,0x34c8007⟩,
⟨2747,0x4cc24b0f004001c20dc06c028011a07a,2,0x57b0abb⟩,
⟨2766,0x1fa0fa07c83b01c20de06e0340140060,2,0x8f68ace⟩,
⟨482,0x26c11805b015c07c0370190064028008,2,0x23d01e2⟩,
⟨111,0x358c0f406c03541920bc050004401a005,2,0x38006f⟩,
⟨3039,0x43810007e83ac1b00bc05c026412c088,2,0x5f50bdf⟩,
⟨517,0xf207403881a00b004101c00a4048008,2,0x35b0205⟩,
⟨514,0x26c12805b019c07c03701900a4048008,2,0x34c8202⟩,
⟨1948,0x3820f907502f816e0b0054829812c036,2,0x7e2079c⟩,
⟨1791,0x34800e805b82c01520a004c825010e02e,2,0x7df86ff⟩,
⟨184,0x353811806402a00c205802080e0032005,2,0x6500b8⟩,
⟨2377,0x1d00e106f035419a0c905002200c0048,2,0x87b0949⟩,
⟨1293,0x35eda9d0ce03e41ea0a004e82440fa05d,2,0x29e850d⟩,
⟨3108,0x1ca0d806683241600a90500244110087,2,0x7018c24⟩,
⟨3220,0x2000f9074039c1b00be05b82c812c087,2,0x82b0c94⟩,
⟨3433,0x1ea0e805e02c01520a6050027413408c,2,0x83c8d69⟩,
⟨475,0x37ae08103c80c00520240100064028008,2,0x23f81db⟩,
⟨3232,0x3820ff06c02f81700b7050027c132087,2,0x99a0ca0⟩,
⟨458,0x2e011003c81c40d00610178080022008,2,0x1b781ca⟩,
⟨457,0x2e011004001c40d00490178080022008,2,0x1b781c9⟩,
⟨2022,0x36a1b230bf05e00fe0790388178082037,2,0x5c587e6⟩,
⟨3734,0x3f01b608003e41ec0d805f02dc14c096,2,0x82b0e96⟩,
⟨853,0x32ec140094020008203701780a4040011,2,0x3400355⟩,
⟨3623,0x1f40d805f02f01760b80590280132093,2,0x7140e27⟩,
⟨134,0x37ae24a03900e806e01e00e8064022005,2,0x46d8086⟩,
⟨2162,0x348019005b82c014e0a004e824410e03b,2,0x6318872⟩,
⟨1640,0x34d80d805b82c01480a004c822010e028,2,0x7648668⟩,
⟨3279,0x3900e706c03241880b00548248114088,2,0x7e68ccf⟩,
⟨404,0x23c11801f00ec07002000f8074032007,2,0xcb8194⟩,
⟨3076,0x36a1b2306482dc1600a90500248122086,2,0x7df8c04⟩,
⟨2242,0x34d824b08003401780b0054824411c040,2,0x9e108c2⟩,
⟨4218,0x4941fc0fd03f81fa0f907603041780ba,2,0x85d107a⟩,
⟨2245,0x44810007503681820ba058026c132040,2,0x98008c5⟩,
⟨2241,0x43a1c008003bc1820b80580280114040,2,0x8e588c1⟩,
⟨3191,0x3e019008003c41d00d00568280122087,2,0x6fd0c77⟩,
⟨3910,0x2000f907b03d01b00c105f02f01600a0,2,0x83a8f46⟩,
⟨3939,0x46010007a03c41d80e506c83241600a4,2,0x8840f63⟩,
⟨1758,0x33762240db04001ec0b0053010006c02d,2,0x99b06de⟩,
⟨54,0x34d811002080fc04001f00d8044010005,2,0x2b78036⟩,
⟨2240,0x347c19106082e016e0a90530280110040,2,0x7de08c0⟩,
⟨1816,0x375624a0fc03e41b00b704081c406e030,2,0x82b0718⟩,
⟨1497,0x33a00d005c02c01320910438184082021,2,0x62405d9⟩,
⟨213,0x37afaf203081600820370100074032005,2,0x23d00d5⟩,
⟨4028,0x36fdb230f804001fe0fd07883a01a00b0,2,0x81a102d⟩,
⟨946,0x18008002c0104078037010007c032014,2,0x23d03b2⟩,
⟨182,0x347c20903a010407e03c01b805c028005,2,0x3e300b6⟩,
⟨62,0x23207c03800c005a02000e8050010005,2,0x292003e⟩,
⟨130,0x23207203501a00c205a02c0124022005,2,0x598082⟩,
⟨2095,0x364617807502000f207203781a00b0038,2,0x5b0082f⟩,
⟨61,0x23207203501a00b40580280124010005,2,0x59803d⟩,
⟨3644,0x1fe0fc078838417c0ba057828013e093,2,0x8cd8e3c⟩,
⟨3938,0x2000ff07883a01a00b705802bc1520a4,2,0x7df8f62⟩,
⟨1122,0x2f011804001e40ec06101b808003e019,2,0x23f8462⟩,
⟨808,0x33a0140060828410006102080dc060010,2,0x3e30328⟩,
⟨1313,0x35edac7cd1026012607d03080e004001d,2,0x2970521⟩,
⟨501,0x10006702080f80780300148090040008,2,0x35101f5⟩,
⟨495,0x2f012804001e40ce05802480a4032008,2,0x23f81ef⟩,
⟨3306,0x2000e806082f81780b00548290140088,2,0x7e18cea⟩,
⟨400,0x230110070818407003000f8064022007,2,0x19f8190⟩,
⟨2008,0x36a1b2312504041d407603901a807e037,2,0x9ee07d8⟩,
⟨60,0x34d820c06082840a004101d0044010005,2,0x902803c⟩,
⟨1834,0x36a5b230b803a810007703881b80a0030,2,0x5ce072a⟩,
⟨3564,0x1e20ec07403841820be05e02e0140091,2,0x8590dec⟩,
⟨1115,0x35edac704981840b803c01c008003a019,2,0x254845b⟩,
⟨103,0x33a024b10602400d406102480c0040005,2,0x340067⟩,
⟨1438,0x37adba90a004041f20e102080e0060020,2,0x859859e⟩,
⟨1347,0x37afa6ece8099c1500a1049818407c01e,2,0x3d78543⟩,
⟨828,0x1f00ea04c024c0f006101b8074032011,2,0x1a1833c⟩,
⟨1501,0x33a00d805e02ec1700b1048021c082021,2,0x2f885dd⟩,
⟨2074,0x3757b2307e03a810007903901900b0041,2,0x422081a⟩,
⟨3236,0x34d80d806082fc16e0b00548280132087,2,0x82b8ca4⟩,
⟨1975,0x36a1b210bc03981c808003c8160092037,2,0x3e387b7⟩,
⟨1190,0x34da1f807c83d81e60e005482180b2019,2,0x8e604a6⟩,
⟨1838,0x36fdb51d9189281f20eb05b82a4102030,2,0x9ee072e⟩,
⟨1973,0x3646101079039018208003c8160082037,2,0x42207b5⟩,
⟨1840,0x3757b2308083a81c20c103c810406e031,2,0x3e38730⟩,
⟨2016,0x3755ac70bc03e010006802d0160082037,2,0x9ee07e0⟩,
⟨1986,0x36a1b2307501fc0f20710350198070037,2,0x5c587c2⟩,
⟨1851,0x34dc17c05401fc0fa0710328104078031,2,0x47a873b⟩,
⟨3233,0x1d40d805d02dc1600ae0548280132087,2,0x7df8ca1⟩,
⟨231,0x34da11807c03200f205a02c8080032005,2,0x23f80e7⟩,
⟨3202,0x43a19807c83c81b40a004c8250124087,2,0x7668c82⟩,
⟨169,0x23208003c81a80c204902080e0022005,2,0x4b580a9⟩,
⟨48,0x29011003401600a0049010004401c005,2,0x2e8030⟩,
⟨2054,0x43810007c83d01d00b705802a4148037,2,0x7df8806⟩,
⟨2047,0x1b00b705802a41400990488238118037,2,0x76407ff⟩,
⟨2789,0x37adba9dbe07e01f20e705b824c102061,2,0x5f80ae5⟩,
⟨3204,0x43a19807c83c81b40d60500264124087,2,0x7668c84⟩,
⟨1887,0x375610106082000f205b01e00ec06e032,2,0x3e7875f⟩,
⟨1692,0x36460fe07502000f2072033010406e029,2,0x9ee069c⟩,
⟨3018,0x3757b7ed9188741d40b7050024c102079,2,0x5f80bca⟩,
⟨1988,0x3757b7eda86c8c2020e106082000f2037,2,0x3e387c4⟩,
⟨84,0x3699ac60a403841a209102c00a4010005,2,0x7028054⟩,
⟨474,0x16e07401e00dc04e0240100064028008,2,0x23d01da⟩,
⟨1062,0x33a024b0b002000c20580280134040017,2,0x57b0426⟩,
⟨3650,0x43a10007f83f41e20e807382dc140093,2,0x8dc8e42⟩,
⟨3685,0x3f819c08003f41e80d5056828013a094,2,0x7ff8e65⟩,
⟨897,0x358c1e008003841bc0a004e8144092011,2,0x1c10381⟩,
⟨969,0xf207203501a40b203c01900a4048014,2,0x35183c9⟩,
⟨304,0x43220903e81840b005501e00e0064005,2,0x5200130⟩,
⟨3114,0x39019007883a01b00c90580280122087,2,0x6250c2a⟩,
⟨3113,0x390190072836019a0c90580280122087,2,0x6250c29⟩,
⟨1997,0x36460ea03f81f40e407101f00f0076037,2,0x5c687cd⟩,
⟨1381,0x37ae08003f81f40ce03c01d80e006e01f,2,0x3e78565⟩,
⟨244,0x34d811905402000f205802080e0032005,2,0x33e80f4⟩,
⟨956,0x1c008003081780b80580208074034014,2,0x29183bc⟩,
⟨3010,0x3755ac711804001ec0f407883a8170078,2,0x9ee0bc2⟩,
⟨2069,0x36460ea03f81e40e206a02f016007c038,2,0x5c58815⟩,
⟨1375,0x364624a07f03a810007902c00f805201f,2,0x351855f⟩,
⟨1985,0x37adbaad9085e02020f10608160070037,2,0x5f807c1⟩,
⟨3550,0x49419c0cd02fc1780ad04f0274132091,2,0x6ef8dde⟩,
⟨595,0x23008a02c00dc05202000f806402400a,2,0x23d0253⟩,
⟨2104,0x358e24a08c84041f00f206081a80b0038,2,0x5f80838⟩,
⟨2101,0x3645ac712504642020c103801a80b0038,2,0x5f80835⟩,
⟨2755,0x369dac70a401a00b40580280124010005,2,0x9ed0ac3⟩,
⟨262,0x3645ac70b004041c00d103f81f40b0020,2,0x5f80106⟩,
⟨296,0x23008a02c012406e02000c8048014005,2,0x23d0128⟩,
⟨817,0x7203200e807083601920b0050024410e010,2,0x6250331⟩,
⟨434,0x46822009a02d010405e02000d8044018008,2,0x13901b2⟩,
⟨1093,0x67404cc19808e0360170088043816c082018,2,0x5478445⟩,
⟨2299,0x6783200c104f826812c091046022010e041,2,0x6f508fb⟩,
⟨818,0x7203200f907403841920b00500244110087,2,0x1c68332⟩,
⟨2999,0x6eac4ce1b60cc03601820a904c821c0f2077,2,0x6270bb7⟩,
⟨55,0x99849612902800c005e02000e0044010005,2,0x1c68037⟩,
⟨158,0x5c022007903881940c20300178080022005,2,0x56f009e⟩,
⟨1353,0x67404941a905b82c014009c048822010e01e,2,0x8578549⟩,
⟨3907,0x6d436460fd07c83601820be05e02c01520a0,2,0x7e18f43⟩,
⟨1412,0x500250071033818408203e01800a404c020,2,0x3510584⟩,
⟨3175,0x6d3b643a3e08003e41b40d80548248122087,2,0x8f58c67⟩,
⟨1815,0x6d436461780b801fc0f2071028010406e030,2,0x47a8717⟩,
⟨3908,0x3f41f20f207503a41820be05e02c01520a0,2,0x7e18f44⟩,
⟨53,0x6f5f6a1b23cff67441520a50248050022005,2,0x2e8035⟩,
⟨1355,0x674049423108002dc1600a004e024410e01e,2,0x857854b⟩,
⟨3371,0x8741d40c105f02c413e09d04b024411c08a,2,0x6f50d2b⟩,
⟨1268,0x67402000c105e02dc160096048021803c01c,2,0x27d04f4⟩,
⟨3291,0x3a01780b805682a414009d04d0250122088,2,0x6fa0cdb⟩,
⟨3132,0x7b83900fe07783a01b00d006482b8152087,2,0x6288c3c⟩,
⟨3310,0x6d3b64210007c83601700b705802a414c088,2,0x7f28cee⟩,
⟨3248,0x6d436460f6077039c1920b805802a414c087,2,0x7ea0cb0⟩,
⟨3183,0x9281820ba05b82a414c0a004f8270122087,2,0x6fb0c6f⟩,
⟨2761,0x8b42000f407083601aa0cd06082f013a060,2,0x9840ac9⟩,
⟨3105,0x87432018c075030417a0b00500244110087,2,0x78b8c21⟩,
⟨448,0x7202200e806c032411e0870100044018008,2,0x62381c0⟩,
⟨3163,0x8743200ea05d02dc1600a70500274122087,2,0x6318c5b⟩,
⟨3130,0x3c81d40e806d03601a00c905802a414c087,2,0x6288c3a⟩,
⟨415,0x6d4364613609400f806e03201800a4032007,2,0x23d019f⟩,
⟨338,0x4600cc05601f80e004e01b00c805c028008,2,0xce0152⟩,
⟨181,0x668813003b01c00dc04001f00e8058028005,2,0x3e780b5⟩,
⟨3104,0x9282000ba05b82c014009f04e0244110087,2,0x8578c20⟩,
⟨228,0x6f5f5e99d012583cc0c204101b8080032005,2,0x23f00e4⟩,
⟨3289,0x3fc1fa0f207883a01a00b0050024411c088,2,0x8f00cd9⟩,
⟨278,0x84440a08103c81dc0d806a02a80dc048005,2,0x5ce0116⟩,
⟨2857,0x6d436461f807c83a41b00c105c01c40da066,2,0x9ee0b29⟩,
⟨1131,0x6bcb58c0c9063821c0ce06102c00dc040019,2,0x23d046b⟩,
⟨185,0x68f82320c0040017008203c01c008003a005,2,0x6580b9⟩,
⟨3443,0x8741bc0da06882f81740ad04d825812208d,2,0x6bb0d73⟩,
⟨31,0x4740b204801e00c005a02000a0044010005,2,0x38801f⟩,
⟨3662,0x4001fe0fc07c83d01e20e805f02dc15e093,2,0x80c8e4e⟩,
⟨1425,0x3e41d20e504982000e403e01e00dc060020,2,0x7ec8591⟩,
⟨456,0x6b1b2ec11007883841a20300100074022008,2,0x70681c8⟩,
⟨2237,0x68f84380c906082f817009f04e024410e040,2,0x6f508bd⟩,
⟨1857,0x6c8c1d407f03c81d80e206a034819807c031,2,0x5a38741⟩,
⟨2103,0x6b1c49411908083c818208003c81a80b0038,2,0x5e58837⟩,
⟨594,0x6eac1f808a030816008203800e806402400a,2,0x22e0252⟩,
⟨1669,0x6f5f6a5b23073039016e08003c80dc060029,2,0x34c8685⟩,
⟨1888,0x6f5f7520fe07e02000f205b01e00ec06e032,2,0x3e78760⟩,
⟨1448,0x6f5c1c008003e81840b605001f00f0076020,2,0x3be05a8⟩,
⟨726,0x5f823c0b704001fc0dc04f01b808003e00e,2,0x2b602d6⟩,
⟨727,0x5f823c0b704001fc0dc05e01b808003e00e,2,0x2b602d7⟩,
⟨481,0x8101820b7034010406e0290120064028008,2,0x35b01e1⟩,
⟨971,0x2000f207403881a80b003c01c00c8048014,2,0x1e603cb⟩,
⟨805,0x69b840a13003c81c80d204001d00c4052010,2,0x35b0325⟩,
⟨3397,0x8743f80ff07e83d01e20ea06e02f015c08a,2,0x8f00d45⟩,
⟨3399,0x8c043a10007903c41d40cd06482e816008a,2,0x8860d47⟩,
⟨3825,0x8a43f810007e83d01e20b0056829013a09b,2,0x78c0ef1⟩,
⟨816,0x8c032010007083601920b0050024410e060,2,0x1c68330⟩,
⟨3602,0x7e42000fd07a03c81cc0da06b02b413a092,2,0x8040e12⟩,
⟨1176,0x6d4b647af4d6383981c808003c81c40d4019,2,0x2520498⟩,
⟨1996,0x6ea42320fe07e02000e407101f00f0076037,2,0x43707cc⟩,
⟨3096,0x3a01ae0be05802a414c0a004f8238110087,2,0x64d0c18⟩,
⟨2146,0x6c8b58e17e0be01fc0fa07603080f807803b,2,0x5720862⟩,
⟨1994,0x6f5f645ac704001fc0fa06703080f0076037,2,0x3e787ca⟩,
⟨2715,0x6b1b3440c105e026412c09104401f40c205d,2,0x6f08a9b⟩,
⟨3001,0x6eab58e1c106d03641700a004c824810e078,2,0x9ee0bb9⟩,
⟨1446,0x5f02c00e003e81c40c205802a80f0062020,2,0x56f85a6⟩,
⟨2142,0x6c8b58e24a08083a81c207002c80f807803b,2,0x857885e⟩,
⟨1246,0x67401b00be050026412c091043816c07601b,2,0x43d84de⟩,
⟨1935,0x8c036c0f607903a816e0ad052825810e036,2,0x7bf878f⟩,
⟨250,0x6f5f69dac703f81f40ee07102d0124032005,2,0x9ed00fa⟩,
⟨852,0x6eac4960fe07e03e8100079030816003e011,2,0x57b0354⟩,
⟨825,0x47823808b01f00ec06201f00e8064028011,2,0x19e8339⟩,
⟨1697,0x6b1c1f80f807803a810c0800380160070029,2,0x5c106a1⟩,
⟨349,0x9283fc1fa08003fc1f80f107383041740b7,2,0x831815d⟩,
⟨2149,0x66903c00f9070836c1a00c104d818002a005,2,0x8598865⟩,
⟨2754,0xf006682000e106d036019e0cd05d0280136060,2,0x6aa0ac2⟩,
⟨807,0xcbb03b01a00cd05e02c015a0a40500220058010,2,0x6ac0327⟩,
⟨480,0x9404601820b7034010406e0290120064028008,2,0x35b01e0⟩,
⟨2268,0x7383901b00d406483041520990438120088041,2,0x8de08dc⟩,
⟨815,0xf006402000e106c032416009d04d824410e060,2,0x1c6832f⟩,
⟨1742,0x8003f41e20e506e02f01740b0057023011402c,2,0x8da06ce⟩,
⟨240,0xd9084a01f00f207501c80e206a01800a4032005,2,0x23a80f0⟩,
⟨795,0xd3609281740b7058028013808701700a003c010,2,0x857831b⟩,
⟨3732,0x8083e41e40ea07482f81700b705902a414c096,2,0x7ec8e94⟩,
⟨3730,0x10e83d81e20e807383801b00d7063029813c096,2,0x8b48e92⟩,
⟨40,0xd7a6b1c1f0078035015809202400a0030010005,2,0x5d10028⟩,
⟨3216,0xfc84001f20ea074036017c0b705802a412c087,2,0x7df8c90⟩,
⟨9,0xcd104a02300c1050810406e02900c802800e004,2,0x2f88009⟩,
⟨444,0xd3605002200c002080f007002f0100044018008,2,0x38501bc⟩,
⟨58,0x8c81a809004101d00c005c02d00e8044010005,2,0x370803a⟩,
⟨74,0xcbb046418009002080e006002d0100078010005,2,0x370804a⟩,
⟨3106,0x7083341780b805802a414c0a004e8244110087,2,0x7040c22⟩,
⟨3373,0x12504001f20e806c02f817a0a004f825811c08a,2,0x8578d2d⟩,
⟨463,0xa082dc0e405a01e00dc04802000c8050024008,2,0x23d01cf⟩,
⟨32,0xd36044018004101d00c004001f00c8044018005,2,0x2d8020⟩,
⟨1037,0xdd484641fc08003c81c80d405801f00dc064016,2,0x3e3840d⟩,
⟨178,0xd36030016e05a02080f807803a0148064024005,2,0x34800b2⟩,
⟨1980,0xdd587f02f010007f03e81d80bc04001e40b0037,2,0x3e387bc⟩,
⟨1458,0xdebec8b58e0e004001f40b204901f00f0076020,2,0x56b05b2⟩,
⟨1442,0xdeb83800fa071030816c07c03c01d80c8062020,2,0x56f85a2⟩,
⟨1304,0x7002000fa07a03081780b003e01d808003e01d,2,0x2960518⟩,
⟨1853,0xda96c8c2f80e607201fc0fa07a03881bc078031,2,0x5bb073d⟩,
⟨2941,0xdeb6c843f810007a03c81ca0dc05e01f00e4070,2,0x5cd0b7d⟩,
⟨2065,0xd9084041e40ea07083040e407002c0104076038,2,0x4330811⟩,
⟨1447,0xbe05801c007d03a01c40c205c02c00f0062020,2,0x56f85a7⟩,
⟨2714,0xd646a6f3440c105e026412c09104401f40c205d,2,0x6f08a9a⟩,
⟨3115,0x10e87203200f207883a81b00c90580280122087,2,0x6250c2b⟩,
⟨2000,0xd9084041e40f107503040f006102d80f8078037,2,0x54387d0⟩,
⟨72,0x3c81c80d406803300f00640290130074010005,2,0x3518048⟩,
⟨1696,0xd9083c81e00ea07202000f207203801a80b0029,2,0x35186a0⟩,
⟨81,0x102852025007203501600a004901b80a4010005,2,0x34c8051⟩,
⟨47,0xd6302b413a08d03401600a0049010004401c005,2,0x2e802f⟩,
⟨1889,0x11806601f20f407903a01b40c90500264124088,2,0x9cf0761⟩,
⟨83,0x1b50d91eb23536148078834412205802480a4010005,2,0x4bd0053⟩,
⟨537,0x1a90a404001e80f107603941600a90338160092008,2,0x4bd0219⟩,
⟨820,0x19d013f09984961fa0c804041fc0e106082c0110010,2,0x7aa8334⟩,
⟨1421,0x1bab0fc03e41b00b805b82040e204101e00e006e020,2,0x3a4058d⟩,
⟨459,0x1ac8d4d87202200f1074036019208f0438080022008,2,0x62381cb⟩,
⟨1925,0x10007c83a81d00c105f02f016e0b0054821c080036,2,0x7e18785⟩,
⟨212,0xe006002000c205a02c01340820370100074032005,2,0x3e300d4⟩,
⟨1483,0x19d00cc05001b00c105c024410e06102080e0060021,2,0x2f885cb⟩,
⟨598,0x1bd7d63824c0c203e01e00ec070032014808003a019,2,0x13b0256⟩,
⟨2113,0x1babd9183941920b805802a413209304001e40e4038,2,0x7e60841⟩,
⟨73,0x11903a01c80d404402080e80700300148074010005,2,0x35b0049⟩,
⟨1760,0x1b7dda785f01f00f207803a810007d03d01c807802d,2,0x37706e0⟩,
⟨1370,0x1babd916b1c1fc08003c816007803b01c00dc04001f,2,0x3e7855a⟩,
⟨1969,0x1b23d6384041d40e006081c00b203e01e00ec070037,2,0x5f807b1⟩,
⟨947,0x1ba907f02dc100079039016007c037010007c032014,2,0x23f83b3⟩,
⟨145,0x1a6c07002000c205e02c010407c03100f8074022005,2,0x28d0091⟩,
⟨3157,0x21d0f806402000f207883a81920ba0580280122087,2,0x62b8c55⟩,
⟨953,0x1af4d6388142f011804001e40e206a02c0080032014,2,0x5d103b9⟩,
⟨479,0x1bd706082dc0f206a02c81040620290120064028008,2,0x35b01df⟩,
⟨170,0x1b7b12504641f008003901a80d005802480e0022005,2,0x46d80aa⟩,
⟨541,0x1a9cd3688c03500f207502dc1600a900c8048014009,2,0x7df821d⟩,
⟨985,0x8a03a016007803701900900400190090028010005,2,0x23d03d9⟩,
⟨2939,0xe004001c80d406102f01600a004901b80a4040005,2,0x34c8b7b⟩,
⟨303,0x1baadd4edef69db21080838418207102c0104076031,2,0x8f5812f⟩,
⟨1992,0x2300e406601e40e806d03601a00c905c0280132088,2,0x71607c8⟩,
⟨2070,0x43017803f01f00ec07503801a00c806002c0150080038,2,0x5cd8816⟩,
⟨2752,0x4cc24b0f007201f40e807083781b80c90630280132088,2,0x57b0ac0⟩,
⟨122,0x353a0ec07403701b00d00650324140091043812005a00d,2,0xd807a⟩,
⟨65,0x369db2108c82a00d403c01d00e006002900e8064010005,2,0x5d48041⟩,
⟨3100,0x2000f1076039c1b00d006482b814c09e04b0240110087,2,0x8850c1c⟩,
⟨1625,0x34d824a08003041780b7058028013e09c04d021c076028,2,0x7560659⟩,
⟨1926,0x2000ff07903681a80c105e02dc1600a604b0248080036,2,0x82a8786⟩,
⟨427,0x37562660ff04001f40ee034019c07003701900c0052007,2,0x9f181ab⟩,
⟨1450,0x35e5a9acd108742300a604c023811008702c010406e020,2,0x3e305aa⟩,
⟨188,0x347d9d01258830238081036010407e0370120080028005,2,0x44480bc⟩,
⟨960,0x375624a0fe04001fc0f407002f007c03b010007c03a014,2,0x29603c0⟩,
⟨917,0x2fc17807d02000fe07903401840bc05a01f00e806e012,2,0x3f80395⟩,
⟨1852,0x3643a6c07f03f01f00f207803901000780390104078031,2,0x8e9073c⟩,
⟨1886,0x36f7b22d90eb1c2020c103c81c00c205901e00ec06e032,2,0x3e7875e⟩,
⟨128,0x4121600a803800fe07d03801840b00550100050020005,2,0x5720080⟩,
⟨1194,0x3645ac708f03f81f80e003e017407c037010007c03a01a,2,0x5d184aa⟩,
⟨252,0x375624a0fe04001fc0bc01f00ec070037010007c03a005,2,0x29600fc⟩,
⟨191,0x4282050bc02000f206a02c00f007003701900a4028005,2,0x41c80bf⟩,
⟨1299,0x66882000e806082f81600a9053028013e09a04b025012201c,2,0x7e18513⟩,
⟨1674,0x6b2758e2670bc05c028012807803a80f20660308104060029,2,0x9e7868a⟩,
⟨3195,0x68f84cc24b0fe03fc1fa0f407883a01b80bc05802a4122087,2,0x8f00c7b⟩,
⟨462,0x30016e07202d010407c03c01b80c004802000c8050024008,2,0x23d01ce⟩,
⟨1842,0x6d3b64210107c03a81c20c105d02b8158078035010406e031,2,0x5d48732⟩,
⟨1977,0x6c8c46010007f03c81c80da05e02e816e08003c81a80b0037,2,0x3e387b9⟩,
⟨1968,0x6f5b753b5007f03f01d608003c81c40b604101f00f0076037,2,0x3e307b0⟩,
⟨199,0x6f5f6a5b23073039010007f03e81c407803b01c00dc028005,2,0x3e780c7⟩,
⟨1876,0x6dfb647a6e12504041cc0e407083041740ae05601e40b2031,2,0x85a8754⟩,
⟨2588,0x6bdb58e23007f83c81e20ef07403841be0d806482180ac054,2,0x8e58a1c⟩,
⟨221,0x46410007f03e81c807c03c01d80e006e02e016007c032005,2,0x43700dd⟩,
⟨418,0x6c8b58e0e004001fc0c205801d80e006e029010007c03a007,2,0x3e781a2⟩,
⟨1147,0xdd5edfb58e10107903981c80c104001e40b204101f00f006e019,2,0x5e5847b⟩,
⟨192,0xd916b1c2320fe07e02000e206101f00f007003701700b0028005,2,0x5d180c0⟩,
⟨2144,0xda76c8b5361f00bf05f02000f107082c00fe07d03080f807803b,2,0x5720860⟩,
⟨1467,0x1ac8d4de6883981ca0b003b01c00da062024410006102a8140092020,2,0x4b105bb⟩,
⟨63,0x1b50d9086402320e6072034014009104381a00920370148050010005,2,0x34c803f⟩,
⟨2181,0x1babdbf6c8f591a9b0f804001fe0f107403941a00b004001e40c203c,2,0x8188885⟩,
⟨331,0x1bd6dd4edf369db2110e88243f010007c83d81d40d806082e0092005,2,0x8f5814b⟩,
⟨253,0x1bd6d6303f81c00a804e01f80e406101f00f0076038010007c03a005,2,0x28f80fd⟩,
⟨502,0x37520fe07e038016e08003401840b605001f00f00760370148090040008,2,0x34c81f6⟩,
⟨804,0x3755b22d6388142f013008083c41820a802d016008003a01c00c4052010,2,0x85c0324⟩,
⟨1826,0x6f5f6a1b23d646a6c4941fe0fc07801f20e907083601700a00388180092030,2,0x9ee0722⟩,
⟨596,0x6eac3f810007f02f011407901f00f007603801b80c805202000f807402400a,2,0x28f8254⟩,
⟨194,0x37afb24d6383c81e00e607203801740ae05602000fe07d030010407c03c01b80c4028005,2,0x3e300c2⟩,
⟨1932,0x12588743f81be0db04001fa0f607a037c18c0c005e02e016e0ae056829813c096048822010e036,2,0x7fd078c⟩,
⟨2590,0x3649ac906b03500ac054,2,0x9eb8a1e⟩,
⟨2679,0xdd56df01b4073,2,0x59e0a77⟩,
⟨14,0xdd501c805c00b,2,0x34000e⟩,
⟨2979,0x1fa07d82e80fe07d,2,0x5f68be9⟩,
⟨1945,0x1a6c10e82f8126036,2,0x3d70799⟩,
⟨2611,0x359210103c01ac0b2055,2,0x5b18a33⟩,
⟨3049,0x3f00f9072835c1920b7,2,0x82b1053⟩,
⟨1181,0x37540f807981680b2019,2,0x8e6049d⟩,
⟨1943,0x34d80e805e82a4126036,2,0x3d70797⟩,
⟨3543,0x33a00e50548264126091,2,0x7640dd7⟩,
⟨1113,0x23005801b807c03a019,2,0x22d0459⟩,
⟨464,0x23004100e806402c008,2,0x1f401d0⟩,
⟨1979,0x2f007f03e81e40b0037,2,0x3e387bb⟩,
⟨1148,0x2f007d03c81a00c2019,2,0x570847c⟩,
⟨3209,0x3300f906a8280132087,2,0x7400c89⟩,
⟨3861,0x3f810007e83e81aa09d,2,0x78c0f15⟩,
⟨3055,0x37ac0f805b8280126081,2,0x9f18bef⟩,
⟨280,0x37ae07d034019409a005,2,0x8e8118⟩,
⟨3194,0x3500b705682a4122087,2,0x6fa0c7a⟩,
⟨3556,0x3500ad0548298132091,2,0x7640de4⟩,
⟨3040,0x3f41e80eb06f036c13a09a,2,0x5f50be0⟩,
⟨1647,0x9283920f90728360152088,2,0x7e2066f⟩,
⟨3176,0x36017c09f04d0264122087,2,0x64b0c68⟩,
⟨3110,0x3c41b00c90548280122087,2,0x6fb8c26⟩,
⟨183,0x6f5c4ce0300148080032005,2,0x23a80b7⟩,
⟨3549,0x87015e0a904f8270132091,2,0x7f98ddd⟩,
⟨3098,0x39c1920b0054825811c087,2,0x7e68c1a⟩,
⟨187,0x6f5c0fa05802a808003a005,2,0x29a00bb⟩,
⟨3487,0x6781c20d706082dc13e08e,2,0x7970d9f⟩,
⟨3072,0x8701c20c10540264126090,2,0x6430c00⟩,
⟨4118,0x7f81fe0fa07c83c416e0af,2,0x8ef9016⟩,
⟨1309,0x8300fe07d01d80dc03e01d,2,0x3e7851d⟩,
⟨1384,0x5f80fe079038813c06e01f,2,0x2b60568⟩,
⟨1323,0x6f5c10007d02d80f807601d,2,0x296052b⟩,
⟨1998,0x5f80fe07d038819c076037,2,0x5c687ce⟩,
⟨3658,0x4001fa0f907382dc152093,2,0x7ee8e4a⟩,
⟨3199,0x8a41fe0f105b82bc122087,2,0x6fe8c7f⟩,
⟨2201,0x1fc0f207103381780b003e,2,0x5c58899⟩,
⟨3185,0x6401e20e10568274122087,2,0x6f48c71⟩,
⟨1445,0x4001f20e806a8280132096,2,0x74005a5⟩,
⟨235,0x8c82a00ce04401680a4032005,2,0x37700eb⟩,
⟨3726,0x12584001b00c105f0274132096,2,0x7660e8e⟩,
⟨64,0xdeb82000fa05902a80b4010005,2,0x5f50040⟩,
⟨3109,0x7883601920b00548280122087,2,0x7e88c25⟩,
⟨3909,0x7e83e41d00d806082f81600a0,2,0x8498f45⟩,
⟨2058,0x10e03e41ca0d805b82c0152037,2,0x7ec880a⟩,
⟨3189,0x8003c41d80c90548280122087,2,0x7e88c75⟩,
⟨67,0xda86c8c25007501800a4032005,2,0x23a8043⟩,
⟨377,0x94046006e0300148080032007,2,0xc00179⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3184,0x12508741740b704f8270122087,2,0x8578c70⟩,
⟨3239,0x7e83841aa0c405c0280132087,2,0x76a8ca7⟩,
⟨2463,0x7e83ac1a00cd04e826412204c,2,0x78e099f⟩,
⟨2473,0xb003800fa079030815c09e04d,2,0x4d509a9⟩,
⟨3660,0x7f83f41e20e505e02e0152093,2,0x8f00e4c⟩,
⟨1734,0xd3603a017a0b0054824c06c02c,2,0x3d706c6⟩,
⟨1383,0xbf01fc0fa06703080ec06e01f,2,0x5720567⟩,
⟨225,0xd36030012005802080b4032005,2,0x36f80e1⟩,
⟨3305,0x79830415a0a90530270130088,2,0x7d60ce9⟩,
⟨229,0xd64e74049606102c00dc032005,2,0x23980e5⟩,
⟨3205,0xe083e41e40da06c8280132087,2,0x7668c85⟩,
⟨2107,0xd4d092823210106401e40b0038,2,0x857883b⟩,
⟨3607,0x10e87e02000f907b03841b40b3,2,0x8240e17⟩,
⟨2096,0x125046420207903501a00b0038,2,0x8578830⟩,
⟨2072,0x8c81e40d4068030815c082038,2,0x5278818⟩,
⟨79,0xda76c84290058028012404a005,2,0x4bd004f⟩,
⟨56,0x32812407602000f8074022005,2,0x2e8038⟩,
⟨517,0x7903a01c40b004101c00a4048008,2,0x3590205⟩,
⟨184,0x1a9c08c032015006102c0104032005,2,0x23f00b8⟩,
⟨2377,0xe807083781aa0cd0648280110060,2,0x4bd0949⟩,
⟨3108,0xe506c03341920b00548280122087,2,0x6248c24⟩,
⟨3433,0xf507402c01520a6050027413408c,2,0x84b0d69⟩,
⟨3232,0x1c107f83601700b7050027c132087,2,0x79a0ca0⟩,
⟨3623,0xfa06c02f81780bb05c0280132093,2,0x7278e27⟩,
⟨404,0x11e08c00f807603800f8074032007,2,0x22d0194⟩,
⟨2242,0x1a6c08003401780b0054824411c040,2,0x46d88c2⟩,
⟨4141,0x24a0fe07e81fc0fd07c83b01820ba,2,0x849907a⟩,
⟨54,0x1a6c088010407e01f00d8044010005,2,0x2ad8036⟩,
⟨1371,0x1a3e0c8830416e0a90530280110040,2,0x7e188c0⟩,
⟨213,0x1bd7d7901840b004101b8074032005,2,0x23800d5⟩,
⟨2240,0x1b7ed9187c01fe0fd07883a01a00b0,2,0x8f00fbc⟩,
⟨946,0xc0040016008203c01b807c032014,2,0x23203b2⟩,
⟨62,0x11903e01c006002d0100074010005,2,0x65803e⟩,
⟨2095,0x1b230bc03a810007903781a00b0038,2,0x418882f⟩,
⟨3644,0xff07e03c41c20be057828013e093,2,0x80c8e3c⟩,
⟨3938,0x10007f83c41d00d005b82bc1520a4,2,0x7d90f62⟩,
⟨1122,0x17808c02000f207603080dc03e019,2,0x2328462⟩,
⟨495,0x17809402000f206702c0124052019,2,0x11d01ef⟩,
⟨1834,0x1b230b803a810007703881b80a0030,2,0x8e4872a⟩,
⟨3564,0xf107603a01c20c105f02f0170091,2,0x6f78dec⟩,
⟨1115,0x1af6d63824c0c205c01e00e003a019,2,0x22e845b⟩,
⟨828,0xf8075024c0f006101b8074032011,2,0x254833c⟩,
⟨2074,0x1b2307e03a810007903901900b0041,2,0x9ee081a⟩,
⟨1190,0x1a6d0fc03e41e60e005482180b2019,2,0x8f184a6⟩,
⟨1973,0x1b2308083c81c80c103c8160082037,2,0x5f807b5⟩,
⟨1840,0x1b2308083a81c20c103c810406e031,2,0x9ee0730⟩,
⟨1986,0x1b50d9183a80fe07903881a80cc037,2,0x3e387c2⟩,
⟨1851,0x1a6e0be02a00fe07d0388194082031,2,0x445873b⟩,
⟨231,0x1a6d08c03200f205a02c8080032005,2,0x5e580e7⟩,
⟨3202,0x21d0cc03e41e40da0500264128087,2,0x6430c82⟩,
⟨169,0x11904001e40d40610248104022005,2,0x42200a9⟩,
⟨3204,0x21d0cc03e41e40da06b0280132087,2,0x6430c84⟩,
⟨1887,0x1bab080830410007902d80f0076037,2,0x3ba875f⟩,
⟨3018,0x1b7ed9188741d40b7050024c102079,2,0x9ee0bca⟩,
⟨1988,0x1b7eda86c8c2020e106082000f2037,2,0x9ee07c4⟩,
⟨3650,0x21d07f83f41e20e807382dc140093,2,0x8f00e42⟩,
⟨3685,0x1fc0ce04001fa0f406a82b414009d,2,0x7420e65⟩,
⟨1997,0x1b2307501fc0fa07203880f0076037,2,0x3e787cd⟩,
⟨244,0x1a6c08c82a010007902c0104032005,2,0x23f00f4⟩,
⟨1985,0x1bd6d9085e02020f10608160070037,2,0x9f187c1⟩,
⟨3550,0x24a0ce066817e0ad04f0274132091,2,0x7890dde⟩,
⟨2104,0x1ac712504642020f807901a80b0038,2,0x8578838⟩,
⟨2101,0x1b22d63892823210103801a80b0038,2,0x8578835⟩,
⟨296,0x11804501600920370100064024005,2,0x340128⟩,
⟨817,0x39019007403841b00c90580280122087,2,0x1c68331⟩,
⟨818,0x39019007c83a01c20c90580280122087,2,0x6250332⟩,
⟨158,0x2e011003c81c40ca0610178080022005,2,0x1b7809e⟩,
⟨3907,0x36a1b2307e83e41b00c105f02c01520a0,2,0x8498f43⟩,
⟨1412,0x280128038819c0c204101f00a404c020,2,0x3490584⟩,
⟨3175,0x369db21d1f04001f20da06c02a4122087,2,0x6430c67⟩,
⟨3908,0x1fa0f907903a81d20c105f02c01520a0,2,0x8498f44⟩,
⟨3291,0x1d00b805682a414009d04d0250122088,2,0x7890cdb⟩,
⟨3310,0x369db2108003e41b00b705802a414c088,2,0x7e20cee⟩,
⟨3248,0x36a1b2307b03b81ce0c905c02c0152087,2,0x65a8cb0⟩,
⟨3183,0x4940c105d02dc1520a004f8270122087,2,0x65a0c6f⟩,
⟨2761,0x45a10007a03841b00d5066830413a060,2,0x78b8ac9⟩,
⟨181,0x334409801d80e006e02000f807402c005,2,0x6580b5⟩,
⟨228,0x37afaf4ce8092c1e606102080dc032005,2,0x23980e4⟩,
⟨2857,0x36a1b230fc03e41d20d806081c40da066,2,0x83a8b29⟩,
⟨1131,0x35e40c9063821c0ce06102c00dc040019,2,0x9e8046b⟩,
⟨185,0x347c11906002000b804101c008003a005,2,0x29680b9⟩,
⟨3443,0x43a0de06d034417c0ad04d825812208d,2,0x7fd0d73⟩,
⟨3662,0x1fe0fc07c83d01e20e805f02dc15e093,2,0x8ef8e4e⟩,
⟨1857,0x36460ea03f81e40ec07103501a407c031,2,0x59a8741⟩,
⟨2103,0x358e24a08c84041e408003c81a80b0038,2,0x8578837⟩,
⟨594,0x37560fc04501840b004100e806402400a,2,0x23f0252⟩,
⟨1888,0x37afba907f03f010007902d80f0076037,2,0x3ba8760⟩,
⟨1996,0x375211907f03f010007203880f0076037,2,0x3e787cc⟩,
⟨1994,0x37afb22d6381fc0fa06703080f0076037,2,0x57207ca⟩,
⟨3001,0x3755ac70e083681b20b8050026410e078,2,0x72f0bb9⟩,
⟨1246,0x33a00d805f026412c091043816c07601b,2,0x6f184de⟩,
⟨1935,0x4601b607b03c816e0ad052825810e036,2,0x804078f⟩,
⟨825,0x23c11c04580f807603100f8074032011,2,0x1f40339⟩,
⟨349,0x4941fe0fd03fc1f80f107383041740b7,2,0x85c815d⟩,
⟨807,0x65d81d80d006682f01600ad0520280110010,2,0x3790327⟩,
⟨2268,0x39c1c80d806a03241820a904c821c088041,2,0x4bd08dc⟩,
⟨3732,0x4041f20f207503a417c0b705902a414c096,2,0x7e20e94⟩,
⟨9,0x668825011806082840820370148064014007,2,0xe8009⟩,
⟨444,0x69b028011006000f007002f0100044018008,2,0x38681bc⟩,
⟨58,0x4640d404802080c005c02d00e8044010005,2,0x36f803a⟩,
⟨3106,0x38419a0bc05c02c01520a604e8244110087,2,0x6f48c22⟩,
⟨32,0x69b02200c002080e804001f00c8044018005,2,0x1b98020⟩,
⟨178,0x69b01800b702d010407c03c01d00a4032005,2,0x5980b2⟩,
⟨1442,0x6f5c1c007d03881840b603e01e00ec062020,2,0x3be05a2⟩,
⟨1304,0x38010007d03d01840bc05801f00ec03e01d,2,0x28d0518⟩,
⟨2941,0x6f5b6421fc08003d01ca0dc05e01f00e4070,2,0x8d90b7d⟩,
⟨81,0x81429012803901a80b005002480dc052005,2,0x310051⟩,
⟨83,0xda86c8f591a9b0a403c41a209102c0124052005,2,0x310053⟩,
⟨820,0xce809f84cc24b0fd06402020e106082c0110010,2,0x85a8334⟩,
⟨1421,0xdd587e01f20d805b82040e204101e00e006e020,2,0x82b058d⟩,
⟨212,0x70030010006102d016009a04101b8074032005,2,0x23800d4⟩,
⟨1483,0xce806602800d806082e01220870308104060021,2,0x2e905cb⟩,
⟨598,0xdebeb1c12606101f00ec070032014808003a019,2,0x2960256⟩,
⟨1324,0xd9183941920b805802a413209304001e40e4038,2,0x9ee0841⟩,
⟨73,0x8c81d00e406a02201040740300148074010005,2,0x3510049⟩,
⟨1760,0xdbeed3c2f80f807903c01d408003e81e80e402d,2,0x37186e0⟩,
⟨1370,0xdd5ec8b58e0fe04001e40b003c01d80dc04001f,2,0x3e3855a⟩,
⟨1969,0xd91eb1c2020ea07003040e005901e00ec070037,2,0x3e787b1⟩,
⟨953,0xd7a6b1c40a17808c02000f20710350080032014,2,0x25203b9⟩,
⟨985,0x4501d00b003c01b80c804802000c8048010005,2,0x3403d9⟩,
⟨1992,0x11806601e40e806d03601a00c905c0280132088,2,0x9a587c8⟩,
⟨2070,0x21803f01f00ec07503801a00c806002c0150080038,2,0x95f8816⟩,
⟨122,0x1a9d07603a01b80d806803281920a0048821c05a00d,2,0x4bd007a⟩,
⟨65,0x1b4ed90846415006a01e00e80700300148074032005,2,0x2f8041⟩,
⟨1625,0x1a6c08003041780b7058028013e09c04d021c076028,2,0x7748659⟩,
⟨427,0x1bab13307f82000fa07701a00ce03701900c0052007,2,0x34c81ab⟩,
⟨188,0x1a3ece8092c418081036010407e0370120080028005,2,0x90f80bc⟩,
⟨960,0x1bab0fe04001fc0f407002f007c03b010007c03a014,2,0x28f83c0⟩,
⟨917,0x17e0bc03e80fe07903401840bc05a01f00e806e012,2,0x5710395⟩,
⟨1886,0x1b7bd916b1c2020c103c81c00c205901e00ec06e032,2,0x9e8875e⟩,
⟨128,0x2090b005401c007f03e81c00c205802a8080020005,2,0x668080⟩,
⟨252,0x1bab12507f02000fe05e00ec070037010007c03a005,2,0x3e780fc⟩,
⟨191,0x21410282000f206a02c00f007003701900a4028005,2,0x95f00bf⟩,
⟨1299,0x3344100074030417c0a9053028013e09a04b025012201c,2,0x6fb0513⟩,
⟨2113,0x347c26612587f01fe0fd07a03c41d00dc05e02a4122087,2,0x6fb8c7b⟩,
⟨1842,0x369db2108083a81c20c105d02b8158078035010406e031,2,0x8598732⟩,
⟨1968,0x3753b5007f03f01d608003c81c40b604101f00f0076037,2,0x3b007b0⟩,
⟨199,0x37afb52d9183981c807f03e81c407803b01c00dc028005,2,0x5c680c7⟩,
⟨1876,0x36fdb23d3709282020e607203841740ae05601e40b2031,2,0x8578754⟩,
⟨221,0x23208003f81f40e403c01d80e006e02e016007c032005,2,0x3e780dd⟩,
⟨418,0x3645ac707002000fe05801d80e006e029010007c03a007,2,0x56b01a2⟩,
⟨1147,0x6eaf6fdac708083c81cc0e406081e40b204101f00f006e019,2,0x5f8047b⟩,
⟨2144,0x6d3b5361f00bf05f02000f107082c00fe07d03080f807803b,2,0x9ed0860⟩,
⟨63,0xda86c8432011907303901a00a0048821c0d004901b80a4028008,2,0xd803f⟩,
⟨2181,0xdbf6c8f591a9b0f804001fe0f107403941a00b004001e40c203c,2,0x9ee0885⟩,
⟨331,0xdeb6ea76f9b4ed9088744121f808003e41ec0ea06c0304092005,2,0x83a814b⟩,
⟨253,0xdeb6b181fc0e005401f80e406101f00f0076038010007c03a005,2,0x29e80fd⟩,
⟨502,0x1ba907f03f01c00b704001a00c205b02800f00760370148090040008,2,0x3e781f6⟩,
⟨804,0x1baad6388142f013008083c41820a802d016008003a01c00c4052010,2,0x9ee0324⟩,
⟨596,0x37561fc08003f817808a03c80f807803b01c00dc064029010007c03a012,2,0x13b0254⟩,
⟨3195,0x4480e507083541820bc05d02e01620a004e826412c08a,16,0x21a435e87370d2f1b1e4be497c0d681cc23c7476a91af1d0045849719306⟩,
⟨4028,0xa401c40b00490230110022008,2,0x1088383⟩,
⟨4168,0x9401e409204101800a4048008,2,0x10086a7⟩,
⟨4179,0x3755a6c07c01a4092029,8,0x174e2e505e28b5b0d4e1aa08e90b6e⟩,
⟨4218,0x36419a20a4047023010006c831c14a0a00340124082011,29,0xacf071c44e09bb8e2225fa4be876a8ce013b62b6822b83800704284c047014721d429cc7bf8e851cc04f448f5001b1286315064e8c15⟩,
⟨4234,0x1af4cd108941c20d806b03341880a505002580b2049,11,0x39bc8928a1f090a121822b8e6125f43dfc7c30e85⟩,
⟨70,0x6102681100820240100074010005,2,0x23052d⟩,
⟨4278,0x36400f8054014009a049023009002800c,15,0x848829926427c60088234897a00c419f49e413cd27a204fc00d8c15⟩,
⟨4333,0xd0050024811808803801800a4048008,4,0x24ce48ec1090200⟩,
⟨4359,0xd9004740c804101800a4048008,10,0xfe923915f4487c90e8ba716dc4f209e693d1⟩,
⟨4365,0xd3603041620a50438184082021,23,0x4be06700d2b1890317464b0516066e155422b852306ba15702380f7f1d0a47486af93ba27784f082f88903⟩,
⟨4517,0x1af40cc038414a0a004c82580ac054,6,0x50f8ed51dae39847bf8e85⟩,
⟨4522,0xd9069b03380a50500274134064024810406002900e0050010005,18,0xfe8aff24700098011013f134e0b3073105101f003a1430a0b6e27784f089e88ba7⟩,
⟨4365,0x3641a6c10e02c414a096032016c0920410148084010005,29,0x5551dd811908d50fe81bf80cdc1a1045c0194177c22b91a526084be09dd13bc0eba3de89ea85f11472294456d110d215e2a3c9e10c15⟩,
⟨4517,0x364021d07f03941c20ce06082f81740b7058029412208e,18,0x6d18cb8226034f86f60f7b1f083e148d58f7f1f00315c60a91d227904f349e89387⟩,
⟨4552,0x364021d0528104042019,58,0x8a30f4718b44ce09781308260e35ac6c68fe81b4646ec74a8cba233e469478e8eec1c3a3cf07a10d9c1b3e36806958f3318e8326462e90520aaa0cdc56d8ada0bbe11901a1047008e23df87bf8f801cc047a862b8c1523a44ee89de13c20be24c2899404a908e84f209e693d1⟩,
⟨4582,0x1b200cf03901c20c105f029414009f04b0244118040,35,0x430c7378e082288450862d12f11c3e4cf079f0de526704cd86d008cb1efe3e187c00e851cc047a88e90ee9230a380042d887b2112236c9e113c8279a4f4462e8c15⟩,
⟨4583,0xd9006401c20da058028012208e046016807002400c8058018008,16,0x44484409f81d3134e12704aa8e081a2a334462d13cd27a2032800d8c15⟩,
⟨5079,0x6c803c01cc0e503b01bc0dc06d03541a00a0046018007002400c8058018008,16,0x4404fc908899c12aa074c86b110014e62b2c9e693d10194006c60a8ada⟩,
⟨4583,0xd90099843a0fe076039c1bc0d506082a014a0a0048823811806002000dc03200c,58,0x85b0957125e255466191b61b54332c89889dc223a25f04d3912522ea435c9eb8e0e20f642d085988cc26f04ce09a4135325e04bc497792ee23ce107850d0a411efe3e0030a134c26b04e7c0651185151e2b68700085b10f6422446d93c208ea017c33e93c8279a4f4400d8c15⟩,
⟨110,0x6c833f824b07c032015005c02a809003200c,17,0x13e320a601b403701400938255400d8c15095219f48c28a8f27844f209e693d1⟩,
⟨4106,0x36400e106802b414a09f0488180042019,59,0x3e8c681016e220431280370ccc146238748f387ae20a40ae02670a7e1d4e3be479990b5216613ec54791851dd212fc46a08cc11b64ce09a4119f23904bc497792ed1ac23dfc7c006141cc047a800e801b23a44f082f884740b04317460a8d8d1eea3de880513c8279a4f447bd8f7c⟩,
⟨5079,0x6c804960da0640140088029012008403c019,22,0x57d021500a4499001080220570127027d8a8f097e2e9c9e10b6e2790032802f801b182a25549e693d1⟩,
⟨5092,0x364024a070834415a0a504f8180042019,24,0x228a3d1c6b40f3326684c1082911c80bbe2b6c46d8f7f1f003a149de13c20be212a423a13c8279a4f446c68f7a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨4106,0x1b2007082b414a09f0488180042019,20,0x27ae46149f2013f12aa269c7028e081426402830a001b182a4f082c1067d1eea4f209e693d1⟩,
⟨5079,0xce80184042019,3,0x236c2398470⟩,
⟨5092,0x6c804380e1068830416e0ac052828013e09d04881240820300148070028008,38,0x4a18170216c4c3068502cc10c835a08a3114521663d1c6fe0cb81fd03bb08d50b241ede1ad87bf8f801d0a18509e413cd003a006c982133419323ccc62e8c151426269c70413d1⟩,
⟨5092,0x364021c07083441900c105b82b014a0a004f82741220410180070028008,31,0x43b80b810f4261833cc4320cb418923ddc8a310b30cfa19c433913e41c1a3e0000e801b278c4f2098e133426f632647998c5d182a25549e693d1⟩,
⟨5094,0xd9006401a00c1050024411c028,8,0x24c19f43390c15278c4f209e693d1⟩,
⟨5092,0xd9008701c20c806082dc1580a5050027c13a09102080c0038019,38,0x100905324704f8c0110469027e269c6bf02cc216635847a38dfc1fd03bb08d50b241ede1ad89f313e400c025547bf8f800c284f209e693d10194006c976930426683ccc62e8c15⟩,
⟨4552,0x6c804940e1052827c042019,50,0x78f8e1e22043c749858cff1cc636707c10f841dd83dbc7f40df61bf833687028c4a27c8402862e8f3319324d1898212ed066e41488e405d00bbe0d0822e0adb11b63e007428e60182a47a89dd13bc0be212a423a13d727844f209e693d1⟩,
⟨4106,0x36400e1052827c042019,44,0x1bd844c07c20f8523563cf07a10f711b4636806248c50189a4e1c9850cd6266c4cd04658fe81e5e402862e8e00066e216c78783441214422443d91c81efe3e0060a93ba277817c423a13d727844f209e693d1⟩,
⟨4552,0x1b200e083841b40ba05802b01500a5050026c12205e02d00b4032016,32,0x824286831b814003f603ac10306a524742be8909921003a62c9024e09551ee2379499b0614174e47485b700ca08ea017c33e93c8279a4f4400d8c15⟩,
⟨5095,0x1b2006d03200c805a01b80a4032016,18,0x93923a15f4484c90801d3093825545d38b6e27904f349e880ca08ea017c00d8c15⟩,
⟨5097,0x364021d07083681b20c9,5,0xe1d2204440073011ea⟩,
⟨5098,0x1b20d1f08741ca0e106d03401600a5050026c12205a01b80a4032016,10,0x661934b27d2307c62513e71f043e105920c15⟩,
⟨4552,0x364021d07083041580a8052828013a05e020006402c010,54,0x14814403a6269c9f3849c1afc0b306250d6106664bc47b993ea1c1c1eb8829107b202e42d085a88d41198472002f84750cfa3dfc7c00b6e0194006c7749185151e380036893c310b621ec38b0c5e1fd0422446d8c15066e4ee89de13c227904f349e8939f⟩,
⟨5098,0x6c801900ac0330134080028012007c032010,39,0x25c819085fd052e212c42106e703ac2bfc91f8029004600940130022027e018024e0955174e2db80651185151e1c587f4007b0da24f0c42d887b2112236c9e113c8279a4f4400d8c15⟩,
⟨4552,0x364021d07083041580a505002740bc04000f806402c010,37,0xcfa183e4fa470293ea167c269c8cf8c221f2c31247bb86b623903dfc7c00614182a47a88e90e251cc03ba48c28e0010b621ec19b93ba27783fa084488db27844f209e693d1⟩,
⟨5099,0xc803841920b0050024411c087,3,0x33687028c4a⟩,
⟨5100,0xd9008701b40d006403041600ac052828012208e02d00dc032016,7,0x2c907b793e7024c4f9860a92ed⟩,
⟨4552,0x1b2007083041580a505002740bc04000f806402c010,54,0x6798d0a0cfa2d386b40051007a451450993ec24cc48e8909921003a6018024e095527d611e83d70f9d202e2350466133426384c1097691c818bc3fa07bf8f801d0a2e9c5b700ca003630548c28a8f1c00216c43d908911b60cdc9dd13bc27844f209e693d1⟩,
⟨5100,0x8701c20c1058029414009d048823010e040,10,0x8a288cc1ad0316899a130425da3dfc7c00e85⟩,
⟨5101,0x36400da06401980b402f0148090032016,21,0x62a03f608003520afa2474484c90801d3093825545d38b6e27904f349e880ca08ea017c00d8c15⟩,
⟨1114,0xd900294042019,60,0x219e35a07320cfc260a4d2c99f92ee183e30789f48e05189433249f68b3e233e4bf89f6067d0d763dec7ba8d8d0de44720700085b09aa2a3c844887b230a3ba425f8516066e236c20c845a067e11902aa900a15b44f5c23a0f801d0a185060a91ea23a44ee89de13c227904f349e885f1⟩,
⟨3115,0x364024b07383681920a8052824404201f,67,0x384078f0f2b232e427c46588cc0e1a442c8dc055c19fc2b688678c601c0a38106368c2b19a233748f511d2189e34c07300c5725fa4dbc99d92f026924bec9d992fa19923de835d86f210f635a06c68f7323564bf07750ee925fc4be02c11089260a4be46458df20be23a1422b845a27784f089e413cd27a230547bf8f80⟩,
⟨3115,0x1b20125839c1b40c9054029404201f,51,0x433c67e0e64228a2b68466070d06a00d6c19b8c2b1ad01aec7bd0d8d0de43dcc66491ab1f004ee86278d301cc0315c97e130526764be49a492fb10f63ba877492fe25f0322c6f905f11d0a115c22d13bc182a3dfc2c1108927844f209e693d1⟩,
⟨3115,0xd90092c1b40c9054029404201f,49,0xd2f19a20cdc428035d0ab82b6878e8d881cdc38746630c6619fc3e087c2119f18563ba8844887b1dd23e1873011ea18ae47489dd0582189e4be497f12f825e04d2497d8c8b1be417c4742845708b44ef09e113c8279a4f4460a8f7f⟩,
⟨3115,0x6c801b40c9054029404201f,30,0x6618f821f0833747028ada066e15701a788db18564ee862792f925e04d2497d8c8b1be417c4742845708b44ef09e113c8279a4f4460a8f7f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3115,0x36400da064829404201f,46,0x28f851611b635a01a78d7a066e435c863067419fc33cc6648cb5188a467c7e70f751eee1ad86159349263e4c1497112fb25f24be06458df21efe3e0074291ea23a44ee82f88c4f182a115c22d13bc27844f209e693d1⟩,
⟨3115,0x1b20064829404201f,31,0x2b2c9bb8f0325f432786458f1f1c0a3b4428b0ada066e14642ae034f215e236c8c28c2b1efe3a1460a93ba0be2115c22d13bc27844f209e693d1⟩,
⟨4106,0x1b2006d829404201f,57,0x10ef2162368c0b70e9518bc3d1c62d8fe81a5e36347790d671d7c4ce0978130527264ca097e12fb25f24be06348c31192e4148624051615b62b6819b85190ab80d3c85788db230a45a47bf0f7f1f003a1462b801d003630548e913ba0be2115c22d13bc27844f209e693d1⟩,
⟨4552,0x364023011606d83500e706082f816e0ac0528258122088,15,0x46e067a8df61d2a3dcc65d11ab1efc3dfc60a91ea23a44f209e693d1⟩,
⟨5102,0x7801c20de06c028013a09b048823c11a060,3,0x2b2c6bb0d88⟩,
⟨5103,0x67032010107082c014a0a004e8244118087,5,0x114518b435a07c00e85⟩,
⟨5104,0x4041cc0e106e030417c0b70528280132091047823410e060,16,0x159645ac76b90b11aec31947bf0f7f26504e4c97c137725f430c47428c48⟩,
⟨5105,0x21d07b835c16e096047022010e037,5,0x16e21d8202400e801b⟩,
⟨5104,0x36400e606d030417c0b7058029413a09b048818006e021,45,0xcbc1d3c3a549f88e1e1ce445188a18cda27e036209f78f471efc3dfc7c30f801cc02b6864b92fd26504c1497c92f025f64ce097e0f82233e47a897c0c310be23a146240c1508ae11689de13c223a44f209e693d1⟩,
⟨5106,0x364021d07083681b2099,5,0xe1d1daa3b5c73011ea⟩,
⟨5107,0xf006702000e106e03601620a50500274122060,5,0xd81159835a07c00e85⟩,
⟨5108,0x11808741c20dd06c035c1a20be05b82c414a096048822010e037,9,0xcbc1d3c3a549f891441b643df87bf9328⟩,
⟨5104,0x364024a052826c04201f,61,0xc6522d6334856393f41c3c3c746c413f312084fc08e40ffa1de83df87bf8e6023d416083d78c69192e3e0028b051923a442bc97e12fd26504bf898292f925e04c7c97d937725f44fc897c0c3120a42b6c2f88e8518900cdc1a793ba182a2b682ae08db2014115c22d13bc27844f209e693d1⟩,
⟨5109,0x1b2012508743c01c008003f01b40d806b82f814a0a004d024411a060,20,0x17a045a85ec0acd1dba36046978f471efc3dfc7c00c57182a47489e413cd27a242bc56d139f⟩,
⟨5104,0x1b20125029404201f,70,0x5e80bd81dba0fdc8a290b512084fd48d500620cfa3ddc592119f1c3c47207908f1d1b1a398c28813f027e44ddc99c131f260a4e7c99412fd25f44bf097d92f925f031a46188c9720a4312028b0adb15b40cdc28c855c069e174085788db1efc3e007428e6023d4006c60a91d2277417c422b845a27784f089e4095518564f349e8900a⟩,
⟨5110,0xd9004041c20dd052824404201f,38,0x7f40dbc1ef433489f78c4821123620774930525f24bc097d8e61193030542f88e851dae29345190a311e3a145828f8a7e151e4fc0805045708b44ef09e113c8279a4f447bf9145⟩,
⟨5111,0xd9003301740a502e016809204401d005002200e,24,0x1eea1b441ba86db03720a9c93a920424d40098011002100e40dfc02e8614003630549e1885b27904f344d393d1⟩,
⟨5112,0x1b2012588743200fc07083741b40d806b82b414a0a004b0244118088,22,0x707107b20a445b882f8e9918cc45108cf8cd118b43dec7bd0c1523d4474884493c227904f349e8939f⟩,
⟨5110,0x36400e106e829404201f,71,0x42d883709431f0805b87b80f9b1bea284c6688cd200f631783688fe827f04fd8624033727ee4e7497812fc25f64be497c0e611dae32605268142019a28c84d38a311e423c6c78e8d88154a3dfc7c30e850c28007400d8c15277417c422b845a12aa30ac77482f2097e29f8547900a0a2c147c9de13c310b621ec84493f027844f209e693d1⟩,
⟨5111,0x364019d070836814a021,16,0x19164be89f9130626083dfc7428c150be2115c22d13bc27844f209e693d1⟩,
⟨5113,0x1b2007282940a004f024811002800c,19,0x84849806a524c82be8011002100c419f47bb8b240c282e9c00d8c1516dc4f209e693d1⟩,
⟨5114,0x6bc83300e10528280132088,9,0xa321462293476a8eb519c433807bf8e85⟩,
⟨5115,0x1c4066032018a0a5,2,0x8618f82⟩,
⟨5116,0x364022c10e83901ae0ac052825811c088,13,0x16e199832d48cf8f7323d4007400d8c1523a44f209e693d1⟩,
⟨5117,0x6c801ca0e1052824404201f,57,0x1fd0e720c44916123815f4008801080620cfa3ddc5920614174e2db843d8af605980e3409f89a712aa03345188e7227f64cec97c8d7e1ad04fdc7c005160a3e30ac9fb0e851f0c4fc897c12fd27f4312022b845a277817c453f0a8f27e04f089e413cd27a2402800d8c15⟩,
⟨5117,0x36400e1052824404201f,43,0x31789fe13fd1930387473913fb26764fc897e92fc25f24be06bf13fa18903e187300c1523d4115c22d0c2b14fc2a3c7f40d8d1ad04fdc80505160a3e4ef074285f127ec3e0084493f027844f209e693d1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5118,0x6c8043a0e4070829404201f,95,0x10181f903f102cc0088922123124c8498c109092f070027704d409bf125639b85268e1d08a21eb8829107b02dc32906de90b5216843b85a708cb119833cc7d88c4e0d6c35e898f8f7025c44bec97c8cb9167c34c0645919f27e44e7c7bf8f860c2839808f50c57003a474822b845a09a8108025f8a7e151e0b3038b0fe81b1a35a09fb900a0a2c147c74285f127ec3e0002e89551856006c60a8850069e0cdc9fe93ba277821ec84493f027844f209e693d1⟩,
⟨5118,0x36400e4070829404201f,26,0x62713fa1ede4be09ff0c1508ae116853f0a8f1b1a35a09fb900a0a2c147c9f813bc27844f209e693d11d0a17c49fb0f80⟩,
⟨5119,0xd7903841b2099,5,0xa321462293476a8ed7⟩,
⟨5110,0x1b20070829404201f,73,0xd440f3c18f83d681fa024e1a9491c0afa0044008464c0140019a38745188e6e26504be897c92f819164ffc1ba867d1eee3e0859213fe10a00d3c02e833727fa36341660d6827ee4fd87bf0f7f1f0c3e0074286141cc02e9c8f50c57003630548e90b6e277417c422b845a12aa30ac42d887b211229f8547900a0a2c147c9f813bc27844f209e693d1⟩,
⟨5117,0x1b20125889043a1d00c804041c00d7064030417e0ac0500258122088,25,0x10f1199430a00b70cda19b041487ce8c5e1a883fa062b801d003630548e90e0010b621ec84493c227904f349e8939f⟩,
⟨5118,0x364019906b829404201f,75,0x15583c789f9154a417c8cf867d12c035a07920f7b1eea36347f993fd12c428c464c115a1d0a2e9c8f5001b16dc16084aa8c2b09aa12fc53f0a8f2014145828f8c48182a115c22d12fa25fa4ca099712f8260a4be4978136025f62fc084f88cb26704bf0700085b118647487bf8f80066e0d749dd13bc10a0157056d13f610f642249f813c227904f349e885f1⟩,
⟨5120,0xd90092c3f419c0c803f81c00da06a82c015a0a5050027412208804001780b0049,28,0x223a1ebc898855620f6317c4fc8f191e3c2a9433e8cd112c035a07ba8d8d1f003a145d3801b182a2db884493c227904f349e88ada⟩,
⟨5121,0x3640199072029404201f,89,0x107d13f042344ea91971fda43c47ee90ee1b1033406798d601ee0467c7c30c571dd24d609c113a6263e4d809d992fa1e5816089b7901d1f3a33684be0cd818bc3fa0a000965149a29f85478e1d27fc39808f5109f11964ce097e0bf0118647487bf8f80260a4be49cf85160a3e135425f895518563800428055c10b621ec84493f01890305422b845a25e04bec19b835d15b44fd89dd13bc27844f209e693d10be24d3097c100a⟩,
⟨4221,0x1b200cc829404201f,117,0x20224782be8922126824c60fc410890b6128627544fc107d211a465c76b0e6e21e201886c40f771f0a2c9003d93fb185019b86689401027e284c4be09a719b433603d710521f3a407462f0d440da23fa0a0009651e58293470e93fe213e232c5f813b326704d8098f92f0274c4cec982939f26de4d609a608c325f44bf097d92f925f03dfc7c30f801d0a18507300ba723d4315c00d91d216dc17c42c1095518563ba426a84d4097e29f8547900a0a2c147c9e18e0010a0157042d887b21124fc0624033706ba2b689fb13ba182a115c22d13bc27844f209e693d1⟩,
⟨5118,0x1b2010282d80c805701f00e0064016,10,0x3f5840e15f449105d38b6e0f5c4f209e693d1⟩,
⟨5120,0x364014807c03c01cc0580280124088029,17,0xb9316a81a9c3530b2f042c08545d391ea23a42db89e413cd27a2018800d8c15⟩,
⟨5120,0x36400f807803940b0050024811006e029,15,0x49c91e0afa24d0498ca0011ab16482e9c00d8c1516dc4f209e693d1⟩,
⟨5121,0x1b2010e84041f00f006b032018c0c105b02c015e0ac054029814a0a002c0140088040,22,0x8280f8d213e40744658fa926f84cd47b8119f280019f47bf8f8023d447484aa87ae27904f349e89393⟩,
⟨5122,0x4d816c07501f00dc04c016,3,0x10183bf884b⟩,
⟨5123,0x364020506602d80d006602d01600ae05002480f805c02d014009002c00c,25,0x92f1308051c151126724e817f4a0106e702cc2be8935124424622e9c00e8b6e0f5c4f209e6813f134e4f4400d8c15⟩,
⟨5124,0xd9008741ec0ee07383781980ca06302d814c08e02d01600ae05002480f805c02d014009002c00c,13,0x9d513b624bc0a3926328062d387c693d1003630549ac0b3e⟩,
⟨5125,0x3bc1ce0c105802bc1520a60528280110040,8,0x263c4cd867988cb236c40747bf8f80⟩,
⟨5126,0xd90092c43a19008083e01c00da06b032018c0b6056029814a0a004f024411c08802c010007c016,46,0xa0210501e58427c6d19405233e3ddc35b1401027e0b30509897c134e334466d0cd8185018508f5001b182a47484aa8e0010a041485268a7e151e4d309b79393273e1b449e1885b10f61c587f4108927844f209e693d1⟩,
⟨5127,0x364021d0d403d81dc0de066032818c0b6058029814a08e04401680b0057028012407c02e01680a002c00c,10,0x8cf94040cdc3dfc30a11ea23a44f209e693d1⟩,
⟨5121,0x1b2012588742020f807003701b40d6064031816c0ac053029414009e04e824411c08802c010007c016,60,0x2262382c88e902e20f63e107c290b81ee0500435b1407027e25608280f2c12f8269c80e909f1afc0b304658d6827224ce098f130525e24bbc97714061efe3e00742801b182a255456d0e0010a041485268a7e151e4d309b79393273e1b449e1885b10f61c587f4108927844f209e693d1⟩,
⟨5128,0x6c804cc24b11087e83e010007c03701b40d106602c01580a502c012406e029,25,0x111d20f6453c8121035211c50007c20f851ee01ad87c30f801fd042249e113c8279a4e98509813f134e4f4400d8c15⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5127,0x364021d056029404201f,91,0x3cb080d1407236c34b88dc119f19e619b833e9408142625f01660cda19b035a09c812f1260a4ce499b9338266a4c7846608c528021c583688fe81f0047a862b91d20b0425546158ee909a8108025f93c31c00216c53990520f5c31ac428055c10f6422428b051f18c0326c64e8c8922b628c45190a4d1d6a3380624033706ba2b689fb13ba14fc2a3c9f8100a191641f42f88e8508ae11689de13c227904f349e88c151efe4d309b7939f⟩,
⟨5129,0xdc058029414009d0488238118088,6,0x978130719a235a07c00e85⟩,
⟨5130,0xd9008702020f807003441820b6056029412205e02c015c09a04901f00a402c00c,31,0x4ff893183f104284fe482989db17d0382c85c09b728002c904fc8f6f0aac1a6403106b6174e2db83d713c8279a4f444ac0ada027e006c60a8bf0⟩,
⟨5131,0x36f9b200a603c01c80cc03301900b4050027011005a00c,14,0x15109840dd049b85aa0afe16222e9c8e90b6e27904f344d393d1⟩,
⟨5131,0x1b2007c03c01c80cc05b02000d006602d01600ae05002480f805c02d014009002c00c,29,0x124924de10384c2077f10960a882fc86e7281624bc49f8b93028e1fa493192702574500c5d391ea0f5c4f209e6813f134e4f4400d8c15⟩,
⟨3115,0xd90029404201f,77,0xb3e21e8502c8a58b4e19e619b833e940a17e0233066d095826f64cd098e12ed0e2c269ca0386d11fd035f86c682cc2812456c6448a311464293464d8c601d6a29cc6700c6b191641f46240e00066e21401ae855c15b44fd89e1851614fc216c21004d409aa147c547908910f612fc9f8100a12aa30ac7bf8f801d0a185060a93ba0be2115c22d13bc27844f209e693d1⟩,
⟨4106,0x1b200580294122021,56,0x225e43989f8919502e23a5462d90520f5e466077611461b383d1c2a50da01e5e42bc7878d891b1a334466d0cd81efc3e0000e801b23a43174985132826de4be097112f925e04bec99c12fc19c031202f88e851efe32582aa8c2b182a115c22d13bc27844f209e693d1⟩,
⟨4221,0x6c8043a0b104f827412c091,12,0x1a56240c85788db1e1e315c8e913c8279a4f4462e8c15⟩,
⟨5104,0x1b201250294122021,52,0x19a436248a20ac41cdc387479f13f215b415286d009040a46240c85788db1f0c39808f50c5d26144b8897c92f026ee4be87c10f720d6c19d097d8f7a0a2c41f480512f819c031202f88e851efe325860a845708b4155461593bc27844f209e693d1⟩,
⟨4106,0xd900294122021,59,0x330c8a210dc1cdc3cf09f90e1d15b443ac2ed8da002e221408098f9b1a5e3fa0844887b230a4fc07c10f8423563dc835b06741ef440289a4934026144bec97c92f819c031746240f7f1f0c3a1473011ea18ae007400d91d20be232582aa8c2b182a115c22d13bc27844f209e693d1⟩,
⟨5104,0x1b2012582c414a021,50,0x7370e1d23123cf87c10da01ee04c287a512f925f034c064593ff1f623184798885014fc3fa01ad8a8f211221ec8c28f7f1f0c3e007428e6023d4315c2f88c960aaa30ac60a845708b42b681ae833720144ee89de13c227904f349e88f7a⟩,
⟨1501,0x1b2010e82c414a021,45,0xe1d1b3e31ec6308f701f723fa097d12f90bba322c9f9055226143dfc7c00e851cc047a862b85f1192c15546158c1508ae116856d0f7a215e414856d835d0a2c0d2446d93f0066e40289dd13bc27844f209e693d1⟩,
⟨1501,0xd9002c414a021,45,0xeed1d7c29f88868b241ede19f412713ff12aa1b0c6188c8b194c4c1097c05dd0a2c41481a48adb11b64fc07bd0f7f1f003a1400d85f1192c15546158c1508ae116856d035d066e40289dd13bc27844f209e693d1⟩,
⟨4365,0x1b2010e0294082021,46,0x70f0eed2616398c432117522ec3d1c79990520a2c2b6c857834906b63e0073011ea0bba4c1099a0ed71daa322c56d035d066e40289dd0c4719c04be02f88e851efe32582aa8c2b08ae11689de13c227904f349e88c15⟩,
⟨4365,0xd90087014a021,24,0x14fc2a3c8c288db221a4ffc64592f81efe3a1460a85f108ae116856d035d066e40289dd13bc27844f209e693d1⟩,
⟨2753,0xd900294080021,72,0x1582332462789a7146225540a2014502822be891b8069167c0d7c34c8622233e0dd433e87041ef63dd437907ae1e623cbc77c8f33119634c00658a7e10a0216c9f902b809f62a3c844887b230a3ba425f88db1efe3e007428e60174e47a862b801b182a47485b705f108ae11682aa8c2b15b40d7419b900a27744ef09e113c8279a4f442ee910d⟩,
⟨5104,0x1b2006a82e814a021,54,0x6970cf3189c32e06308f701fd03e086c68e6e1ad03c747c30f8023d4315c8e905dd1e66155485793f725f24bf498f92fb19164fc82a9105215b60d6c985051606922b046158ada06ba0cdc80513ba221a17c4742845708b44ef09e113c8279a4f4460a8f7f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5104,0xd9002e814a021,39,0x3dec7f4119f18c233046cf8e1d27e03df87bf8e60182a47a88e913281e661554857855220a42b6c1ad930a221a14581a48ac118562b681ae833720144ee89de13c227904f349e885f1⟩,
⟨1114,0x6c8014a021,47,0x2f405ec0ede1dd84fc085a90b41e8e4be46980c8b27e4154879990520a2c2b6c857834906b62b049cf930a221a177456d035d066e40282aa8c2b08ae11682f88f7e1efe3e007428e6018ae30549dd13bc27844f209e693d1⟩,
⟨1501,0xd9006741fa0e106b035418c0c105f02b014a0a004b02200c004f02080c002200e,43,0x4344566108a14e60444909120500fe0e004aa8d011fda3ee87b90f851e8e4238670137626704ea49c2134825f44c149841307260c3dfc7c30f801d0a4f5400d8c1527784f089e413cd27a2116885a115f⟩,
⟨1501,0x6c8043a0fe07083681ac0c605f02ec14a0a004d0258110060027807802200e,43,0x28b84d3895508ae0e1802e805b00fe06dc90302830a5a01c006585161cc617748af8bd017b00dcc76e8ffa10f23df87c30f801d0a006c60a93bc27844f209e693d108b44e7c46d90af1dd2387473011ea⟩,
⟨2753,0x3901a80cc04101800a404802000e804401c005,11,0x29c493923900722be89029204240606dc038005c⟩,
⟨1501,0x6c8043a0e105b829413e09a,75,0xe004aa81c41a0407cc9a4114622ec2fc0983050f0a202b048dc0b3e00b8467c1bc06c80cce3dec7bd0f751b1a1bc88068fe80bba2bdc40783370f3c276c6328c5d18c2311c6330c6306163cf079f0f421b3815342a88f331e5c42bc46d8ee91efc3dfc7c30f801d0a18505d391ea00364f188e90b6e27744ef09e113c8279a4f4422d130a2650160864c8c15⟩,
⟨1362,0x6c8043a0e106082dc15a0a504f823c082011,62,0x4ce89a7142601c80e201b703e62fc07a3933826aa4c209838d6b1e3a25f470e85520a2c2b04631030b1f0018507300ba716dc4ef09e1045a26144d302c10f2e1b1a3de87be0378278c017033e8f7500362cf866086c80f3c32e88cf8f7b23d447487bf0c99182a3ccc7bf932827904f349e886f2⟩,
⟨1362,0x364024a10e838416e0ad052827c082011,70,0x1c301bd134e01bc8630d0d1cde322c0f9917617e03d1c99c12dd25f44c209830d6b1e3a276c70e8f3c02dc153c69608640aa41b20878079e195632e8660805c233e0de033e8f7b1ef43dd46c68ffa0de43df87bf8f861f003a1430a0e6023d4315c00e801b278c47489e113c8279a4f4422d130a2650160864c8c151e5c3ccc857838d⟩,
⟨3115,0x6c8049421d08083941c20b7052827c11c04101800a4022008,49,0xfe8068e32e097c8cab1cdc42c488381fc1f0446ac5920f7e1efe3e187428614174e2db822d132825fc4e4c27885dd0aa438742a7858227844f209e693d1193239806cf91ea0d4445d88c487af15b62bd44320f332614305479710af⟩,
⟨3115,0x6c8049421d08804041c20b7052827c11c04101800a4022008,52,0x70c06f44d3806f218c34340b710f0191632ac96f8e7025f632e87b98f72233e30ac8c491761efc3dfc7c30f801d0a007400d91d208b44ca01c685521c3a153c2c113c227904f3464c8e601b3e47a84ed8f3c10c83ccc9850c151e5c42bc9e886b6⟩,
⟨839,0x6c8049421d088038416e0b0052827c11c04101800a4022008,57,0xa73020e0d1c6700fe818a032e03d10cab22ca386888381fc1f0846ac5920f7125f44ce499b0f4718561a8835b0f7e1efe3e0074286141cc02e9c8f5001b16dc4ef022d132825fc4e4c27885dd0aa4367c2a7858227844f209e693d119323d084320f332614305479710af⟩,
⟨839,0x364024a10e84401c20b7058029413e08e02080c0022008,40,0xa2c01c077601c21fd00e006d1895523763068655919f19683ddc33e83471efc47a800d91d227744ef09e113c8279a11689940c990bba0e342a909db1e782190799930a182a3cb885793d1⟩,
⟨3115,0x1b2010e830416e0b1054829413e08e,18,0x8780cab02dc467c7b68d1d1eee3df88f5001d003647489e413cd27a24ca064c8c15⟩,
⟨751,0x44009e0300100044018008,3,0xbbc0de81b7⟩,
⟨839,0x1b2012508742200e105b829413e08e02080c0022008,43,0x26647c10f8526aa3dc498393061ad6269c28b007d00e401c016602ef18560d1c7c0001b277811682a90e1d1cc0367c8f5097d0a9e16089e113c8279a32649a609db1e782190799930a182a3cb885793d1⟩,
⟨4106,0x1b2010e830416e0a504f8238022009,16,0x233e30686158f7712aa19f402e805c23d4006c8e913c8279a4f4464c8c15⟩,
⟨4234,0xd9008742220c105b82b01520a504f826c11c011,35,0x145877600391fd005046d1895515f446ec60d0b3e1956467c6158cb41eee3df830a0ba723d4006c8e90b6e27784f089e413cd27a24ca064c8c151e6640289019204⟩,
⟨839,0x6c8049421d07082dc14a09f0470104060011,53,0x44c019414589f492fb079e1be801c89551ee418c83110b17124e1a90592079e15f418f80fe80a701441a8833e908a247248149021203068e3df87bf8614174e006c5b713bc265017747970f330aa4153c2c113c227904f349e88c99182a4c2880510af⟩,
⟨839,0x364024a10e838416e0a504f8238082011,22,0x8dd8cab233e368c65a0f7706f20de03ae83471efc30548f513c623a44f209e693d126503ccc8578552⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨839,0x1b2012508741c20b7052827c082011,59,0x25247e688dc27e43a4c7bb89a712aa115c33e838600c8017402d805c00fe0bbc90302830a5a01c0065851615ee3be0776080f13b621dc7f403790f3c31886308c471b70318c18583470aa43df87bf801b278c47489de13c227904f349e8845a2650160864c8c150bba3cb879990af⟩,
⟨1362,0xd9008741820b7054829413e091,18,0x8780cab02dc3a4c65a0c491efc007400d91d227904f349e8932819323ccc62e8c15⟩,
⟨2268,0xcd105001c80e106e03601aa0c805602a014a0a004c024411806002080f8070030,14,0x5f80ac40e38430c6b4133e1ce04c1c9bc0f731ee43e187c00e85⟩,
⟨481,0x6c8049421d073838416e0a6052827c082030,93,0x724137427b04ac82ae16ae14f46f60c701ef83fe837908dc17d62e504b20a7300fa0b30073004c04280094957925324ce48508fc8141247248ec91c0afa0402078482993e3008402dc065095508ae3128624024e02dc46e083110f0167c46ac7c00614174e007400d91d216dc116870e8d9f1cc031d08f50f4213b63cf04320c5d26143cb8351067d0aa40cdc1a393ba27784f089e413cd27a232ac57b880f0f3c3df864c8c151e6642bc7bf9328⟩,
⟨481,0x364024a10e838416e0a6052827c082030,57,0x516051201f478e91071cdc017c065139a08ae457083505a51f043e1059211652162467c0f08cab1efc3dfc7c30e850c28006c8e9045a26504e4c64c84f10bba38746cf8e6018e847a87a1086418ba3ccc9850c151e5c19f42a90337068e4ee89de13c2215e4f209e693d1⟩,
⟨2268,0x1b2006d035816e0ac05381900a804101800a404802000f0074034019,37,0xa2814e203ec0fa8538086210bc0b08afa24140ef40e8804c020e48e891c12370096441c0fe047800be12a45d3801d278c2db89de13c227904f349e886a20196006c60a852d⟩,
⟨4106,0xc806301c20df06e83541580a004e024411c088,4,0x19a436248a21125⟩,
⟨481,0x1b2012508741c20b7052827c082030,54,0x73713f220144bc097112fb25f2338022b88dc0a2c3bb07f40f7b1f042c908cf8cba18a032e00f08f7f1f0c3a1430a11d208b4160864c84f10bba21907998f2e148238746cf8c5d1cc031d060a930a23d419f42a90337068e4ee89de13c2215e4f209e693d1⟩,
⟨481,0xd90092843a0e105b829413e041,63,0x3d1c3a6133826902e0898413061bd835a07be0d8d10ee31206d1816e237046ec8780cab1974467c78e91a518e021e4348075d0d24078433e85521e783d0870e88641b3e31d062e8337068e3ccc79710af1efc3dfc7c00e851cc047a800e801b278c47489dd13bc27844f209e693d126144ca064c8c15⟩,
⟨839,0x6c801b40d504882240b404101800a4048020,22,0x91d020124261a904aa804c00963128624024e003630545b713bc27844f209e693d122b4286852086a2⟩,
⟨2268,0x364021d07383681aa0c005b82b414a0a004b024411c05a02080f0074014,40,0x8ae33800e708b600c44be83c78e9512aa4bc897790f0199233440b703470e7219f47bd0f751b1a3df87bf8e850c282e9c8f503ac27aa007400d93bc27844f209e693d108b44ca065d0c15⟩,
⟨839,0x364021d07383841aa0b7052827c122041,37,0x3470ce81d746d1816e237643c074a8f301fd0237062e8c351efc3dfc30a001d08b44ca064c918510f64224547890a0196006c29684fb03c24f089e413cd27a2160865d0c15⟩,
⟨2268,0xd9067f043a0e407083681800ac05282400ae04101800a403c008,21,0xc8b27e43b1c02612fb00943dc83688f7f1d0a006c60a93ba27784f089e413cd27a2116835b06a2⟩,
⟨2268,0xd9067f043a0e407083681800a5048015c08203a014807803a008,30,0x92a123a0b28028817d82f90d761bc846e0ac10d4418505d3801b182a2db822d052d167c467c8f511d206e60cdc9dd13bc27844f209e693d1⟩,
⟨4234,0xd9067f043a0e407083681800a504802240b405702080e803c01d,17,0xe10938115c3688c51189c3dd433e88dc049c006c60a93bc27844f209e693d1⟩,
⟨4365,0x10e839c16e0af052827c110087,12,0x21e03a540b70f3018c23df87bf801d00364ca064c8cba⟩,
⟨839,0x1b2010e83901c20d505b829413e041,32,0x11b8017033e8f751fd044348450337068e2868520801b182a4ee89de1185151e13ec2c1090a2786216c43d908903c24f088cf91ea23a44f209e693d1⟩,
⟨462,0xd9008741c80e105b829413e041,52,0x39c1ce422b824e1eea3b5c0b70fe81d321e7c6db8f30116c333082f8cc11e7c38741a38cba233e3df87bf86141cc02e9c8f503ac27aa00748e913bc08b44ca064c85dd230a21ec8448a8f1214032c00d8c150a5a13ec0f093c227904f349e88582⟩,
⟨839,0xd79668843a11807903841b40d405f02e816e09f04d824811c08702e80e0040008,10,0x34d804d10c828d079f0a311c3a006c98512fe⟩,
⟨839,0xd9008741c20b7052827c082008,54,0x97e8e7219164fc8763804b22b40d1c552828d220e07f07bf8f861d0a18507300ba723d42db89de045a0bba29f85479185019614b45920f820e721a8833e8f7718c23cc07f400770da23dec0e713c310b621ec84484fb03c24f089e413cd27a2160800d8c15⟩,
⟨462,0x6c8043a0e105b829413e041,32,0x19864d2c7028c3227e430d44aa8457066e091411d805c049c0d1c33e8f771f043e100e71089230a07847bf801b182a4ee89de13c227904f349e885dd⟩,
⟨481,0xd9002c4080009,17,0x5c066e1960700001b182a4ee89de085b10a021ec84488db27844f209e693d1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨839,0x1b2010e82dc14a0a004f8220080009,28,0xaa419f419b805f00b6115c67012fa266c232c0f08f7f1f003a1400d93ba2778326460a8f3310a021ec84488db27844f209e693d1⟩,
⟨2268,0x364021d06082e816e0a504f8220074028,21,0x110d1fd03a4c65a06670cb019f47bf0f7f1f0c3e0074291d2193230549e1885b27904f349e88f33⟩,
⟨4234,0x44a21d0f803841820b705802bc1500a5050027c110087,29,0x102f21f842c486e0f841f0a44c08749191195605b84320d9f1ee2368c8868cb818c23fcc7bf001d00364c289941340270e4e4c64c8f33⟩,
⟨839,0xd9008741c20b7058029413e088,59,0x485091d804c01da0dd4526879e066e330465d11e6233e3dec6c687041fd0422823a845719c04e4097d1337266c232c7bf0f7f1f003a148f5001b23a44ee89de045a26144ca064c8c1510b629f85478f33068e3be82ee918525fc1ad846e0850211221ec46d81ce27844f209e693d1⟩,
⟨839,0x6c8043a0e105b829413e088,41,0x13391c3423448b28f8421623d088cf8cab10c8367c8868cb818c23fa07bd03471efc3dfc7c00e60182a47a88e9130a26504e4c77d05dd230a4bf8799885010f6422446d81ce27844f209e693d1⟩,
⟨4234,0x36400c105d02c414a04f01d00dc03a008,33,0xafa014624a091c8022052c4814902120305de01dc29203370da219607000f7a0eba18505d38b6e27744ef09e1045a0196006c60a93c310b64f209e693d1⟩,
⟨4517,0x6c8046021d07f03dc1cc0e106d03581820a5,13,0xe1a1f084594858919f1efe39808f511d227904f349e89393⟩,
⟨462,0x364021d07082dc14a09f,61,0x1239240a0288177837500e0188834c83370cfa47987ba8d8d0e083fa06d191bb2356469499c88cb2114276c79e0f420f3c32ac4320d9f18a0311c12703471e663be8428085b09f6422443d918511b607382ee8c991efc3dfc7c0001b182a4ee89de13c227904f349e8845a26144ca097f0582⟩,
⟨839,0x7e03ec0fe07b839c1c20d606a83041700b6,4,0x20d442cc8dc1050⟩,
⟨1501,0x6c803820f807b03b81d00e706d03041740a6052828012c05a02780e806e01d,40,0x4260504829867d24cc2be89f18cf32426484090b108a009a018023d049c12aa115c664894319c03e3c3600f7f1d0a2e9c00d8c1516dc4ef09e113c8279a4f4422d0b3e266e4be898f1336⟩,
⟨4517,0x1b2010e87042000ef07383841be0a8052827c112040,46,0x6868d3021f8450881591e620223df06c68ff31ee23dfc7428e6018ae305498513871df4461497f11ab25ba4cd89c813371df23aa07748f42211409383d701ce13b63cf042804fb0b04422443d88db27844f209e693d1⟩,
⟨4517,0x364021d0e084001d00e7070837c1ac0a6052827c11c040,68,0x15f4249c0149210007a074424e047a083c1c581c0007012aa115c7f4033718a231387ba8c49234a09380b710ef0bba38685d3801d16dc4ee89de045a0f5c3be897f00cb09f6160800d8c15167c4ce45268a7e151e3aa077489db1e780d1c7a10e1d1cc046148f5139b266c214043d908911b64f089e413cd27a207389c98f7f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<81 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0xa80140026804c009601280248048008e00f8023004523540f6401e0034007600e801c8033006e00d800f8032005c00b00158469005200a00138026004a009001180220042007800e801c0036006800c8018002e005800a8014002600480088010001e0034006000a001000180028004000600080008000 else 0x11a023004580890110021c0430085006a02100400081006200c0017807f00fc2b04016807d00f801ec03c807800ee01d803a806f00e801cc039007100e001b4015006c00d60080035006900d00198032806400c60188030806000be017802e805c00b6016802c8058158600f402b8056009c03fc02a8040) else (if page<3 then 0x1a402d405a00d101a0033c0670865019a033006580ca0192031c06300c50188030806080c0017e02f805e80bc016c02cc09400b0010402b805780ad015802a405580aa0150028005380a6014a029005180a20142027c04f009d0132027004d0098012e025804a809401240244049803801200228047808e else (if page<4 then 0x2220440087810e0210019c0838b7b0208040c0808100017602e805c80fd01f803ec07d00f901f003dc07a00b801ec039407200e101ea011005900f3008603c007900f101de03b807680eb01d803a807380e601d203a009a00e201c002dc02100df01ba037006d80da01b2036006b80d601aa035002080d3 else 0x2a605440a8014f029c05340a601180190052c0a501490290051c0a301450288050c0a10141028004fc09f013d027804ec09d0139027004dc0990131022804c0097012a00a61598029012d025804ac093855600a20494092012302440484090011f023c047408d804f0238046808c8117022c04540898112))) else (if page<7 then (if page<6 then 0x32a064c0c901910320063c0c7018d0318062c0c501890310061c0c30185001206100c18182030206000bf817e02fa05f00bd817a02f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d005700b3816602ca05900b1816202c205800af815e02b605680ac815802ae05580aa8154 else 0x2a4074c0e901d1039e07340e60fbc039607280e481c8038e07180e281c4038607080e081c0037e06f80de82ef03782e3c0dd81ba036406e40dc01b7036c06d00d981b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0bc8194033c06740ce019b033406640cc0197) else (if page<8 then 0x41a0830105820a041208201038206040a08103fa8203040408040fe910703f8412010001ff03fc43b442f881003f607e80fc81f803ee07d80fa81f403e607c884501f103e007b80f681ec03d607400f501e9007e07a00f381e603ca07900f181e203c0077c0ef01dd03b8076c0ed01d803ae07580ea81d4 else (if page<9 then 0x49a0930125824a04920920123824603c20914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f0016087810e821c0436086810c8217042c085410a021304240844108020f else 0x51c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d4007027404e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b609680da825804ae0954129825204a20940127824e)))) else (if page<15 then (if page<12 then (if page<11 then 0x58c0b14162007a05860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a82940526479c03714042806502c9fc90b605240a44148028f else 0x60e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005dc0bb417602eb05d40b9c17482e805cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416b82d605b00b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7) else (if page<13 then 0x6960d281a48348068c0d141a0834006880d0c1a1033e067e0cf019e833906760ce819c0337066c0cd019a832706660cb8196832c06560ca81948328064c0c94192032206460c84190031f063c0c7418e031b06340c6418c031727d40c5818a831406260c481888310061e0c38186830c06160c281848308 else (if page<14 then 0x7160e281c48388070e0e181c2838107080e0c1c1038006fe0df81b8837d20f40df01bd837a06f20de01bb837606ea0dd01b9837206e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a6834c else 0x79e0f381e683cb07940f241e403c7078c0f141e203c307840f041e003be07780ef41dd83b907700edc1d903b407660ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc039707280e4c1ca83b604a80e481c88390071e0e381c6838c))) else (if page<17 then (if page<16 then 0x2804102820584090810101c20304050808100c200840208000ffc1ff03fd07f84f9c9f683fa07f60fe41fc03f707ec0fd41fa03f307e415781f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec03d707980f581ea83d407a60f481e883d0 else 0x88a1110221855908841104220043f087c037821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a841408261048a031401082210409ff040d0818103c2070007) else (if page<18 then 0x908120c2410481090011fc23f047b08f411e423c047703de11d823a825908e84f5c239847208e21178238046f08d611b8236846c08d41188231846808ce1198232846408c2118022f845b08ba117012b045927c8116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446 else (if page<19 then 0x982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b055f04ab095412a424c047d08f812a025384a6094a129025184a20942128024f849e093a127024c849b0934125c24b04950928124c24904910920123c247048d0918122c24504890910121c2430485 else 0xa04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132026384c6098a131026184c2))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then 0xa8c15142a205430a8415042a0053f0a7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14ac29505dd0a5214a029385260a4a149029185220a42148028f851e0a30147428e051b0a34146428b05150a28144c28905110a20143c287050c0a14142428405070a0c14142820503 else 0xb22163c2c5858a0b1216202c385860b0a16102c185820b0216002bf857e0afa15f02bd857a0af215e02bb85760aea15d02b805730ae415c42b6856f0adc15a02b6056b0ad415a42d185670aca15902b185570ac415842b0055f0ab815682ac05550aa8154c2a885500a9e15342a6054b0a9415242a40547) else (if page<23 then 0xba217402e785ce0b9a17302e585ca0b9204182e405c70b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b50b6816cc2d405b20b5a16c42d805af0b5416b02d585a90b1a169c2d305a20b4816842d005960b3e16782ce859c0b3616682cc85980b2e16542ca05930b2416402c7058c else (if page<24 then 0xc1e1838306860c0c16182830486080c0e181830286040c06180830082180c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f9045a0be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bb8176c29f05da0bb217602eb85d60baa17502e985d2 else 0xca0193c327064d0c98192c32506490c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c2618483088610))) else (if page<27 then (if page<26 then 0xd1e1a38346868c0d161a2834286890d101a1c34206860d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833893e60ce019b8336866c0cd619a833486680cce192033306650cc8198c33106610cc0197c32f065d0cb8196c32c86580cae237032b06550ca8194c3290651 else 0xd981b2c36506c90d901b1c36306c50d881b0836086bf0d7c1af435e06bb0d741ae435c06b70d6c1abc35a86b40d661ac835681960d621ac035706ac0d561aa835006a90d50414c43086a70d4c1a94352069f0d461a88350809b0d3a50205eb14000d381a6034d06990d2e1a5834a86940d261a483488690) else (if page<28 then 0xe181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01b8037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd else (if page<29 then 0xe941d243a4073b01061d183a287440e861d083a087400e7e1cf839e873c025e1ce839c87380e6e1cd839a87340e661cc039907310e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c682d707190e301c5c38b07150e281c4c38907110e201c3c387070d else 0xf2203f809487900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780ee81ddc3bb07750ee41dc43b807730ede1db83b387660eca1d903b187620ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b)))) else (if page<35 then (if page<32 then (if page<31 then 0xf661f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e707cf0f981f343e507600ebe1f243d807c70f8c1f143e087c00f741ec83d887af0f5c1eb43d607ab0f541a783d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e643cd07980f2e1e583ca87940f260d383c901d9 else 0x101620284048808100e201840288041006200840088000ffe4fd09f887fe0f881ff43fe07c30ff61fe83e107f90ff01efc3df07f70fec1ef43de07bb0fe81fcc3f907b90fe21fc03f787ee0fda1fb03f587ea02041fa43f400b10f701edc3f387e60f6a030c3f207e50fc61f883f087b40fc01f7c3ef07dd) else (if page<33 then 0x10b2215c42b085510a8214c429085110a0213c107084d1098212c42508491090211c42308451088210c421052c108020fc41f083c107620e841c8838106e20d841a8834106620c8418882f106020b8416882c105620a84148828104e209841208251046208040c0816102a20504090811101e2038406880c else (if page<34 then 0x113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610c62180431085e10ba217042d885a else 0x11ae236046b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c51188230c8d288c223cc23042ad9405117e22f845e93ec117822ec26488ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e))) else (if page<37 then (if page<36 then 0x12182434485890a121224204838906120a241048189021202240047f88fe11fa23f032d08fb11f423e447c08f711ec23d447a08f31044208447908f111e023bc47708ed11d823ac47508e911d0239c47308e5103e2078472010511c6207440e08e211c2206c40d081911c0237c46f081711ba236c46d08d9 else 0x129e25384a6894c129625204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e) else (if page<38 then 0x132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1095612c225804af895e12ba25704ad895a12b225604ab895512a8254c4a90951 else (if page<39 then 0x13a227404e789ce139a27304e589ca139227204e389c6138a27104e1850b138427044e009bf137c26f44de09bb137426e44dc0136136e26d84da89b4136626c84d889b0135e26b84d689ac135226ac4d509a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994 else 0x142228405078a0e141a28305058a0a141228205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d2)))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then 0x14a8294c5290a5114a0293c5270a4d1498292c5248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d85198a35146828c85188a30145e28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12 else 0x15302a5c54b0a9515282a4c5490a9115202a3c5470a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c0a7614ea29cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a55) else (if page<43 then 0x15a82b4c5690ad115a02b3c5670acd15982b2c4a50aca15922b205610ac7158c2b1456213f327ea4fb84a48abf06600cbc55e8abc15742ae455c0a74156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a98552850d15482a8c5510aa115402a7c54f0a9d15382a6c54d0a99 else (if page<44 then 0x162a2c505890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad5 else 0x16a62d485a893e816a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b2516482c8c5908b2216402c7c58f0b1d16382c6c58d0b1316322c6058b8b16))) else (if page<47 then (if page<46 then 0x17282e4c5c90b9117202e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d9442c0b6116c82d8c5b10b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b54 else 0x17a42f445e80bcf179c2f345e60abb17962f285e48bc8178e2f1828b8bc517842f045e00bbf177c2ef45de0bbb17722ee85dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba217422e805250a77173e29e45cf0b9d17382e6c5cd0b9917302e5c5cb0b95) else (if page<48 then 0x182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42e8c5f40be717cc2f945f20be217c22f785ee8bdc17b62f685ec8bd817ae2f545ea0bd3 else (if page<49 then 0x18c8318c6310c6118c0317c62f0c5d10c8317060d13eb024c316862c93ef18b0315c3600c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631046200c3e187a30ec61c910d187030dc61a0c33186430c46178c2e185a30b06140c211844308060f8c1e1838306060d8c19 else 0x1930325c64b0c94192a324c6490c911920323c5168c82191416d86440c8c19161b0c6438c86186032046400c7f20bc31f8633884118fa31f063d0c79066431e061503311852315463b8c75184c309c6128c2418e80efc6118c7118e631c862d8c7018de31b86368c6c107a30746358c6a18d031a46330c65)))) else (if page<55 then (if page<52 then (if page<51 then 0x198e33186628cc4198633086608cc0188430fc65f8cb0197c1ed861e0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1187432bc9f28cae195a32b06470cab021a32a86548ca8190a32106448ca70aba32986418ca5021630d86518ca2194804286508c8d1940327c64f0c9d1938326c64d0c99 else 0x19f033dc67b0cf519e833cc6778cf219e233c06770ced19d833ac6750ac00f904fe8674895017be33a06738ce6145c33946720ce319c433846700cdf19bc1d8466e91c827fa153866d93fc01c6336866c8cd82014335c66b0cd519a84fe06698cd219a250241dd0cd0199e33386668ccc199633286648cc8) else (if page<53 then 0x18f634d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c1d1c6868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f619bc67c8cfa else (if page<54 then 0x1aee35d86ba8d741ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d36 else 0x1b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b3e30ac6d08da01b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d731af635e86bc8d78))) else (if page<57 then (if page<56 then 0x186a37c46f80def1bdc37b42a90deb1bd437a46f40de71bcc379466e0de41bc637886f08de01bbe37786ee8ddc20fa376c6ed0dd91bae37606eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30c001b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db6 else 0x1c6238c07178e2e1c5a38b07158e271c5438a47140e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b0e151c28384c70907cb1c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021bd838047000dff1bfc37f46fe0dfb1bf037e86fc8df71bec37d46fa0df3) else (if page<58 then 0x1ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987320e631cc439847300e5f1cbc397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e32 else (if page<59 then 0x1d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f0b4a3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e74 else 0x1dd634dc7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db82f8076d8ecb20cc4ffc76d0ed927e43b6076b8ed61daa3b507698ed21da237c87680ecf1d943b347660ec91d903b1c7630ec51d883b0c7610ec110263b0075f869b1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb3))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then 0x1e5021387930f251e483c8c78b0f221e420ed47900f1f1e2a3c7878e8f1c1e363c6878c8f181e2e3c507898f121e2039947878f0e1e1a3c307858f0a1e123c207838f0602663c147820f031e043c0478001091dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec else 0x1ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f451e8c3d207a38f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e07387970f2d1e583cac7950f29) else (if page<63 then 0x1f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c38f881f0c3e147c20f831f043e049fd8f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f68 else (if page<64 then 0x1fce3f087f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fc11faa3f007ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f7e3ef87de8fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa7 else 0x204e04d481310252048408c81110212040407c80f101d2038406c80d1019202c406080b90152028404c80910112020403c807100d2018402c80490081fe8401c80310052008400c801100120003ffc7ff0ffd1ff43fe47fc0ff71fec3fd42e303961fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe8))) else (if page<67 then (if page<66 then 0x20c0417c5f48f2720ba417082d905a20b2416082b815d20ac4154829105120a0413c8270347209a413070b904b2094412482390460eda1db03b5876a0ed21da08229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034205440c881888c0206040bc817102c20563c448149028 else 0x2142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a42308459033211242208439086210a421084190822102420083f907e20f841ec816907920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c832906420c6418882a1061) else (if page<68 then 0x21be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e31d885a90b4216642c85468ece216242c085790ae215a42b085590aa215242a085390a6214a429085190a2 else (if page<69 then 0x2236446888c9118222e445888a897d2228444c889097c12f64444888110f221c3974886110b221444248840ffc220c441488213e922064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b87fd90ec21d643a887490e821ce439887290e421c6438887090e0 else 0x22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c)))) else (if page<75 then (if page<72 then (if page<71 then 0x233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46140861184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c else 0x23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c9238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a48d411a7234c31588d211a3234446848d0119f233c46748ce119b) else (if page<73 then 0x2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d62f8c8f511e923d02f105e191e523c8478c8f111e123c0477c8ef11dd else (if page<74 then 0x24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c else 0x25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c))) else (if page<78 then (if page<76 then 0x25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c else (if page<77 then 0x26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc else 0x26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c)) else (if page<79 then 0x27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c else (if page<80 then 0x27b84f6c9ed13d927b04f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c else 0x4f8c9f113e127c04f7c9ef13dd))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 7, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5127) : wantedMask i=outRhs i := by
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
        · by_cases hh78 : i<4992
          · by_cases hh76 : i<4864
            · have h := outPg4800 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · by_cases hh77 : i<4928
              · have h := outPg4864 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
          · by_cases hh79 : i<5056
            · have h := outPg4992 ⟨i-4992,by omega⟩
              rw [show 4992+(i-4992)=i by omega] at h
              exact h
            · by_cases hh80 : i<5120
              · have h := outPg5056 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := outPg5120 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5092, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank13877) j)) : ∀ i<5127, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
