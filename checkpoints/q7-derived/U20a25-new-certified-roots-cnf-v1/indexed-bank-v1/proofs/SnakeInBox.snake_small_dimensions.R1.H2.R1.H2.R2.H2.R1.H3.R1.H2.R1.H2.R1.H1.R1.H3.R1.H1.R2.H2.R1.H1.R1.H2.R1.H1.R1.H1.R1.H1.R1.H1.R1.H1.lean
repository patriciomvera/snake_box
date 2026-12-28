import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<91 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x1af143c031e0502318a018040200404318a0180411f1805032eea1b02bb166a40201018090230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b0131cc201805057a041408011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,543) else (0x3801a80208349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a701de0207070a060401872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c1025050230ff01f00708063b582008043485120807110f060304872f8603b24028070603048631d0090e29018406053383224f132910042103050a00,493)) else (if page<3 then (0x2f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907032f8501eb440c0190031c0908200a033192743b18191f060236da0c44030336da0c35030436e605300f1c050232c542021c570729070401c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060202eb32c43b10401020090808170b0201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c30419100403600197080c04320f070333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c0601071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef100807290f0309050900,592) else (if page<4 then (0x2d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f08300c050900,600) else (0x1ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca074907032f8502a318166a28073108035b30fc02cd027c071f020f090430a403e10207070a071908035623018703045b34b8020634a83d01a2030501c01f081104030187029032d57a3a050401872f34bb0264070824160707240c0130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f0901319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f090602328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040332a55940241b09180318090101fe0109050310040d0c2501160c01039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f1014050800,612)))) else (if page<8 then (if page<6 then (0x36de080c030336da150318040236e31309030805020180610f0c034806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c0906032d32bb14020268144c0102150707020f0f0201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b337040401e12e2d5d2fd81b01a201af200402130908100f09010701020f0d0921190231b87a0640170a32070136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f180503030c0903150719070232c62f08060201a008112b090132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f070201c11e120e24050600,616) else (if page<7 then (0x180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d219200704130603019b01ad02082908080806080a0302e30f0e100b050402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e01070204142007051c0b023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f0611110818220182090101b40186328d01a63a100f090108020b01020502631101018701e132f6106c0c0b610801019f2f8502cf026227105c0801123c05385b050102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a18040849050a00,559) else (0x33f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f06030501018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380802070400,385))) else (if page<9 then (0x318a7b083d2018060204e12fda01bc241c030904101f030e20100e0235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185100804080a00,637) else (if page<10 then (0x201f020231e8470204300103610104100f01090400019e162ef002a36818180a15690a0161480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e090132d20180610f080c06021b02834e019207090f070333fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060131c3113f78040201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330a402a301be0230050402a301c0012f0807060202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c142118080800,509) else (0x1cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108071f0801594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f008070302130602379903041701020c070236fb1b0a17030408070a09000180010132a91d4203021010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100f077d050240010320040202020204090400,383))))) else (if page<16 then (if page<13 then (if page<12 then (0x18060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152405027c3b18111807083010151c03110d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b0200,455) else (0x1e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d020906022d32cf7b08382522070332d16b10086d1206380c0900,420)) else (if page<14 then (0x31c32020018504020c0a6a030231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e03050180700e010504380e0800,390) else (if page<15 then (0x30b61801a83f0a0806090f09010180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050236cc4d031c0207050701018d3320180705031108002eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418090201f62fda02019d230a030c0203020a1005020b067812012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060101b5019d2f8601d3018816020f08070a0709071207070f0207271502500a26262a050104872f8603a909612706012eef01b2019b080406021d0c050408020e020512470a26140103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a09060201e2018731a90199031c2003030a31070807091120081202338110018303042eef038a10086f0c060401c03f020501f00f03020418060134ae03100f040230a20390030710041559060a0e0b0131e12001850c100500,622) else (0x1004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e338006127705027131e67a03033392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432914f02047032d63737040334ab0104019d3390070920050101f00f05051e19060201e233c9071107091a02040703020309070e0302060f0709201118024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f018110e010915070130a402cf7c0f0709310705130a012f850104432eac03ea030331d9023b03032eef03b337400402103002022f85048a020330b801c03f0355050320200202200103101010110400,440)))) else (if page<19 then (if page<17 then (0x404020140020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e01028e02a72ed81a346002019a03110b07201a070f0a071107084816011b02d1018903031b03d1092004021b02d101990303101040030120010310023e030120043c110400,547) else (if page<18 then (0x2040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380804150400,450) else (0x31e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c050901400103200404170400,469))) else (if page<20 then (0x8023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a0180180300,469) else (if page<21 then (0x201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120023e190400,411) else (0x319c1b0180061e050103db30b8019d1b051a0a17070e03081f09080f0a0714130131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc0309182105024020020201e32d33a918020f080a071007080901070f1021051302042002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202601e021b0400,463)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x2f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060134ae010433a5018903100f1e0600018001012d33ad01fc0c0344060433af01fc0c0f384c0603028e339d0c130904181c09060603270d031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c060120200403015b32e70180600f100702092f0a0230c0745b111f090126061a051c0c0234885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090102a72ed801b20198070f09091028070905026d0f0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180241c0500,520) else (0x32ac0180403f04043191552b400f300a070335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f0908090708011801b70a062003150306200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c03012001030208380301338c03cb0109080d050c31090120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030535ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c11070140010302100202080810030120200203012e5b31dd3001800a081e100f0a070f10093810020180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c324260a691e0700,531)) else (if page<25 then (0x1b5328d01800f4011072039090101e35b01cb3092018f21170811100703050a070f100912025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f0a0401f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d33e9601f030e06032d01f92fd6026a740c061633111f0c050729100132e90180630c10090809270901019e2f85028b5543283f070230a3028b5553180f300702028f432fdf7c442018071127061a0c0231d702da063a191828172109015b01cb2f867c32047a3d030305060f24041101262313020180400b34031e060133ac3b08180a07070907080a26190c0e0235ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080135f7630c1009031403060902713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050231bc3702b7030732c4690282030e2a5030080330e701a52024291320401f09080f110d020180403f030401c7041c18030e060232c46902850e2a5006050180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04042f33ab3840152f3c07081917090c032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022f85028b01c03f0a0710200800,683) else (if page<26 then (0x3a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d060230a201ae020a01cf020f17110126400c010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b01a90c0102860180600f10063b200800,424) else (0x80102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c09012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a40804032120240700,355)))) else (if page<30 then (if page<28 then (0x32ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0133c6225e030132ff1046030233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c050201885b01f82f85038a11080807080a07070807090908082014013291186818040132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c030232a93d3112040132d7350e72040233b80e6e040e050132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a9702021040270300,488) else (if page<29 then (0x30cb01f00f050418161108014001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a4004020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a070233fb0104019d32e0020432ca37020302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f211906020230e001ef0830183806711305200c032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf402069280500,449) else (0x329118373709050601349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a5108022c0a000180010135b20d018203025b34b377030334e57202032f34bd026b10050234dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a050431d0172945040e01033d090110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c1718290900,441))) else (if page<31 then (0x32d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b04016f31db4603072ff702d53b0b0709071251090232857c040a04013592051a40052c0600,418) else (if page<32 then (0x28e31a16201a10e113f0a02080b0a01090e0301f00f020501f106080306050301e332d76f043c55060401f00f05030401ff030204040302bc32ee0838410f060532f37c010e070218070201f00f050517050235af7c0f09031520070135ad7e0f0918011f07017131e66b0f0918060301f00f090315031d070101f00f06221905011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f04025b2d01b531d50199070708122a02032315300f025b2d01b532ee07071a2f19060415100d0301e233cd1b61070807092009022f85028b01c00718021e070204872f8503d20810090710080201e233cd126a0708071a080301ff030607110f060202e833f60810040401ff060a030401ff050407180811070102bd2f32fe050408010906121d0504181010100132f10e061c4e220e12080233856a010e130e01110e09012f86028a019f08191f29070230e2403f05040810040b0902061f20090f0230e201a40418040530b858682018071101073f0a04018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a0802018041023c04032d33ab0801f10608210f0a090201b50c1e25040303db30b201bd30260b0f30050507300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f0300339001802e0300,574) else (0x2060202040438030102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f070135ea2107280709191708012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d28060302e05b1f030332a9180a1504031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007015b5b702c31f601180a0e090712470f0e010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b0701012e2d2d34a02020501917060a0c0133c43737030235b208061032301e20080201f831ce184f040333fb0104019d32e0020432ca010433c637300709050101800103400808030134a217092048380a063109002d2e31d902d10e340e285109012f861901f16040070e0b080201b530a4028a400707080a082f09071306500f0101f00f0302043806015b018702a72ed801b1019903421b0709060a070810100201e201f92f8602ca1f091c040a020309070909071005028e30d302f210071107090713060f0c04028e30d302f21007180907130607080709310f0101e230ff02ce7c0708070908290a015b33b301866a0708060433b301866a0906031e070201f00f03021c05025b2d32ab01f807111020380f0a04018932d502077131e60207029031d00185030702eb32c21303075b01e332c4116b03060531d001856b01020c06040192020b01091820300800,585))))) else (if page<39 then (if page<36 then (if page<34 then (0x3f070304090712070201b7182906012106037a01c0043b0a080f0f0802019b1c190703170502080a0a0201c038072808050201c038072e02050231a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e02410d0171329b4b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501432eac018b0a01c035030601071007590d02010d1806130505070a10560b02070f02270302050707220a030a3503020505121908030a350307170b0e070332ee08080511191107090f0a470a0d01712fb203957c040204892ed7018b01ca35030e070907120707081027100201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a06050101804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a70838050731da01082fa002ba350a0e05052ee902e73f11070907125609012fa00188020e01c0171809071102550c0130a103a337030231de01f00708061a40070110023e03011004020202023c0301100838310400,527) else (if page<35 then (0x35aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e050534b96b020b0135060301885a33c840410f0709080401b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01067e7b06110703041c04030b01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c040302e8338f7602070202030208070d01030137100004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060231d702e00310080720070401a33f070710050302b803152a040501cb380717040433941a03030f05051e21070709071251360900,531) else (0x2d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f1206012e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070201872d35a4060810061a08022d33a901ff03052f33ab018d720819060334a20f31480f050401990707010712060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060332e601e10707010710070401e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a0601612601a61a1905020201070c040759090f017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070134a70a0e64070807020c1b0505370d00,562))) else (if page<37 then (0x1ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705035b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060234860188056b07051c070301f807140d0f1106015a5c3383090840060631d901d2018e11231d190f0722100b0134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06380a0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501070708290a07070907120a0202a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f08015a32d10188074029160908035b32cf01f801061106045a32d1018870070f060532960195018870070708020707230b0135aa01062d34b1771030050435aa202048040335ad027c072121370700,529) else (if page<38 then (0x20240030130010102bb2eef02eb01802505010401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e2003014040020238080201018002060301043902002f34ca1803070707090712070f07320e0135af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d070134c907050c040433ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f070301b5019d2eeb01b001cc2f1210120707080c042f35a30703050706035b30fd02b11801910612070201f807050c1020380700,520) else (0x3f001020404380301040c0202080830030133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c11070101fe0105090a20093e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e02403b0400,465)))) else (if page<42 then (if page<40 then (0x2f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a2619070201071009020301050a0e1b07070401fd16290502110960080134a2070e221917060233cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c060232ee152a18100851070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e101148060102e608080511190a0707090f0b0330a202d308030619030b0a0902741901a629030608100805019d30b801af022707020807090f0901470e0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c3f0400,551) else (if page<41 then (0x21e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a0601463e7b122a0901060b10160711270e0101ff03050c240501021e0202041c020208180202101020030101fc03030618050235af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd09202048070235af7d0c120818060134a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060134a2110f204107181010090135af018912140c050134a2110f20411f060333d85101930418050233846e041f1108410700,511) else (0x70010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c02020808700301402060410400,329))) else (if page<43 then (0x31d101fb073509570603180802022eea01ce7c73222c02070233d4130186030334d001045b34ce1f030334e801045b34e60204348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f05013395010432f41f0140040201b5339301053b050233a1063c1e51050101b631c501af0f111110080710120b0201b632f40f100220080709070f033f0d0132f91b213f040232f91b322e0402338c0840210402018831d8260404029d10060a07110c04020607101d0430140101f0080703040602060103021c0701018902d22f8502f3171107090708110b0532e102f2100718090712070f0709190d01124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020120010208010202100201602008470400,468) else (if page<44 then (0x31fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f060130e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e040101f00c03091805012ff133039220190708101509011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030201cb2f8501bb01c00719100f090139024c0d0001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080303338579070120050133c8160a08711f060110010308021e030110010308041c030101f708060a180501101010490400,457) else (0x31a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101f00e01054102060233bc061103080e01050416100f0901390a0130b71b018301e0100f41010d2c0a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f4c0900,411))))))) else (if page<68 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then (0x30b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d1018903035b31dd01e0100f0a060431d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f030204050201f00f06031805010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d1838404e0700,340) else (0x1e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e040232b101c020180711013108022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180510200,366)) else (if page<48 then (0x2f850102432eac03f00301018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c0601349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e100501019c2f8501eb6e31030e07090708111f090e012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011808570300,390) else (if page<49 then (0x1e01f05030501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f090102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c020208081003016020020201cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c02025d070032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee5b0300,507) else (0x318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030102bf30a202f217041d071208022a01b607090f05061f090f260b012d018834a5047720060102021c030135ab027b08040202060202040418030102bc33cf07280402020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306083040600800,376)))) else (if page<53 then (if page<51 then (0x2d35a8020334e57202032f34bd026b04030808080301100206030110040202020204030133dd1001101907030d0f11080b03038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b008404302640700,389) else (if page<52 then (0x5b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e060201b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030131d902da06111030060301b5019d2f8702da0611231d19160a0133c916090917180907120f0e0b0134b1081001101108071012150b0234b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022f34bd021c0e0c02043709022d35aa0808690500,431) else (0x31f31321041001e8010209040612041321050221120134a30e08120f120707210902338a01991609091711071011100b0101e3328601e70121050532ab01f816120f11180712090234ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed803914604010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d70180700400,461))) else (if page<54 then (0x39b010203970102039304020101c020100f040201c02018030301c030020401e010080703050150020e019f11102f0907110a0202d808120f110807090f090201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a111024070133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a3030a03181c040c34090134a301021211051e1b01230a01338701f80d1248050231993401fc0102241d210221780b00,495) else (if page<55 then (0x2d7021e0218050501be021e02080709070501b5338310110f02080703060502110d0201e11707050c050201e019060533050330e21b01833801a503100f29090430a201b101dc1d04040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d0605019d2eeb1b01bb0196310f0a100f0a03141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a0803161217030707100708042f8601ae020a01cf020f0310040a0401d12804030904030808031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e07030601110803051b06011106061a080612200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be010203a7010203a30102039f0401860300,556) else (0x1c9040b18090f03010609013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c080302890830070805050701040101019f08211108071f070202c9100f11080710070334aa0708100121080709070f0b0207090f1907090f070302e2100f200907080703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de021008030441080201b728080a04045001a807210f11010e08037501a8070708021007050106120f28050401910e0121160a06042d32fb01c0030632a101be02300405319601e70405040531c401c02e020807060301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e1007035b02a52ed701b3019f1f06052ed7019a01b807183a06040198019f0718023806042f8501b301c0172105045b32af01b707231706043e0107060707090705030703021a040803020c0e021e1a070502840e1122180502110101870a00,510))))) else (if page<62 then (if page<59 then (if page<57 then (0x2d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02061009061907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060402e12002062efd02cd2008040601b2019b1311190b06070805308a01c0200804030907080302ca3f0502030710010609030185019f07180439060401d70a1a04040302ca460307110303070331e80e0209060f021d080401ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e230607040308120807032601060b09021e190713040302b62611070c040308080201af181910040401c02007090f050331c604080304290304080903200b020702b637070405070305030701870b00,523) else (if page<58 then (0x1cf010701b70107019801a618022f050402c931020502fe07180b070e060410111703051809020802bf0611030901b530a202e110020f081108055a33d00f1022050601e920020602d009020834b10810020f1108070502fa010602ee0106100f12030612170a03063394170208040638010701b00807210a070606121702050307070704121e0307020509070301b718240507050201b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a05020802041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06030199030b08020c040b040d0418070d031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c102f180a01870900,472) else (0x2001c01807051406032d32fb01df030501c31c1108040331c401b60a1f040508020e02080712070433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e05030708061b07050301e0100801063006025b319702bc0c0c02020f080401ff0a0e0a07052b0702019f180c1428050207080622081117070202d10806123005032d32fb01c038040432a101be2119040401cd01db0703050e10019f3b06010707080301f107030410050201f10707050b050201c80718013905036001980711103806030185019f071804360603019f243503030403080210050530fe5a028006030e020f29090360019807111020060408030802100f060502be08020707020b041109041c0c110c040402b0030b08020705040b040d04180d03019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b007183109071201870800,516))) else (if page<60 then (0x50304030e1f060301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f07027c1001ae10190205030e0e02080c0231d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d02050708120b040316100f090301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd10080719072201870800,512) else (if page<61 then (0x300103100808030102b30806011f2018070201c020100807050120020603014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01018101d0140d2f0502061b0f031d050231f002d6020807110603019907070802070917090f0a0202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c060102b0030b110909020403260a02182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d06035001af12062011071008020198019f05020a0e112908031b6b1801ce120703021303260b03028f432eac01b301c0050531f102c61102200504019801a60a0e02080711180903432eac01b301c00406019001a6180220011707031001b01028040501bf1001b03008070907110901321404030a041001880800,546) else (0x2b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0130ff2d029d070f12280710090202bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102b329070920050202a0130f1a03020a0117090a0202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100801890400,442)))) else (if page<65 then (if page<63 then (0x1c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a26018a0b00,434) else (if page<64 then (0x201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c03018d0500,363) else (0x2f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201c00f300302041f070201fb04030d040232af0103400103200802022f8502e112080f111007080202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c0301200802020404080301202002018f0400,431))) else (if page<66 then (0x2cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b070120010310080202020602020404380301050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f0818060240010310080202071101061805042f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef40020210301001910400,388) else (if page<67 then (0x380820030140010308041c030103c0010240010308100202040c10030101910309021105040404141c090c012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102ca0106051c01110a04060c060a0d0102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d138040301950500,379) else (0x221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e410701349101031808020233d01f020302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff030528082806014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0110010202ca0f062204042e32cc08100110190710090101c01f1907030d060131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd041820240602018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f0302040198070020010208010202400201103001970300,411)))))) else (if page<79 then (if page<73 then (if page<70 then (if page<69 then (0x60019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050c0f24070101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918019a0800,380) else (0x20010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a070402132103019d0a00,408)) else (if page<71 then (0x2c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701029c030418050103081409020309080b03060b040d1c0a01018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c1023c040402cc020908101b090703018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603080502060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f03c019f0300,446) else (if page<72 then (0x1f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c838040301a50500,343) else (0x5b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090132ab01f807070812210702020e0201291001ec030d170409100406090c016f31e0400302083802026f329002033010020233ab0104019d32900709040230080803012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a90800,417)))) else (if page<76 then (if page<74 then (0x551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a40708014001a90600,387) else (if page<75 then (0x1f807020401fe01111020050102b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301301001af0300,378) else (0x1fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e0220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080131d101f9060f021017070201ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f80707080210070231d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f503070e33050101f806011130050101f80601212001b60600,498))) else (if page<77 then (0x1fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e031017050101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03212001ba0600,418) else (if page<78 then (0x2020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a01c10500,320) else (0x100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec0920030208180202101002021001030808080301200103100206030120010310040401c90400,320))))) else (if page<85 then (if page<82 then (if page<80 then (0x401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042001cd0400,313) else (if page<81 then (0x2b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020801d70400,360) else (0x2d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04003381010132d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba08040201e40500,318))) else (if page<83 then (0x1ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f30200,286) else (if page<84 then (0x1c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3029d0200,278) else (0x1af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca02c70200,278)))) else (if page<88 then (if page<86 then (0x1a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed0200,276) else (if page<87 then (0x1830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d0200,268) else (0x5801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b10200018803a90200,218))) else (if page<89 then (0x2901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c03d10200,216) else (if page<90 then (0x2b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d03fb0200,274) else (0x2b37ab02002b36ff0200,10)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5762 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5762, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨994,0x1bab12503601900c1054828013208003881a80c2048,59,0x58e4ad592181f3222688bc05fb168a1dd02e381ca03920720000006d061a07ec102058605580f8820183a22cb459707d1866e1f3a1fb03f6881119a8352c4061048240a48045218a42255a203466d8d151a465218b39966f154036645488c6f295253dcb4082d218ae438841b09fb⟩,
⟨1414,0x3757b23d4ee6883380c1050026412208003c81c40d406102080f8060020,27,0x32b863e080a0fe62c3c58390290b1810b42d009a00d24219422506020c0e53dcaa9168112a4330066d8d151a465218b378c6f⟩,
⟨2028,0x6eaf647a9dce809283320c105f82c0140099048821c10007903881a80c2030,22,0x7bc916b22e236942e3858c0b9616642c3165c18de27ec6fc0de52b325674acb95a42b30563cacd09c2⟩,
⟨1069,0x1bd7dbf6d43647a6ece8892818208003c81c40c203d018009c048014,17,0xb6a101450d435906c30eec282c21687a0134021944b80c6f2aa4557c4fd8cc0⟩,
⟨2029,0x6f5f6fdb2307082000f20710308104060021,7,0x2028509065e0cc431bcaa9155f⟩,
⟨2028,0xdd5ec8f58fa9d12506641820bf05802a0140099048821c10007903881a80c2030,31,0x1c5038d88a7286a1fb4301042d00a8093809181300e161fb04e114dd29ee5548aaf96811a16315c008895213f6330066d8d151a465218b378c6f⟩,
⟨2060,0xdd5eb242020e106082000f20710350184082030,2,0x99e87eb⟩,
⟨2060,0xdd5ec8f59224a080830410007903881a80c2030,19,0x4d186b8880b11c0241447d08a7286a2030aaf96811a1627ec6600cdb1a2a348ca430c6f⟩,
⟨2028,0x6eaf647ac7d4e89283320c105802a0140099048821c10007903881a80c2030,15,0x46246d695d72b1e56043f6159b2b345660acb8c6f21c42030b378de5⟩,
⟨2061,0x1b23d6482000f206a03401840b4038,4,0x12682f4ca330c6f⟩,
⟨2028,0x6eaf647ac7d4e89281b00c105802a0140099048821c10007903881a80c2030,16,0x171e1fb06f290e217522ef84068cc019b63454691948618de59bc4a909fb⟩,
⟨2065,0x6eaf647ac9cd109283320c105802a0140099048021c10007903881a80c2030,50,0x3d006c70c0418044e10407231233d01ae8a12101e4c643fd880a0fd001f41e100b108060e88b2d14a929ba53dcaa9155f2d02315c8710df8002220305fe880d1980336c68a8d23290c31bc4a909fb2b385674acb95a42c885660aeb959b⟩,
⟨2705,0x37af9a4cbb87002000c105c02c014008002d8104078038018008002800c,8,0x2312451c4e1058a0c040b90a6194f7⟩,
⟨2065,0x3757b23d6489283320c105802a0140099048021c10007903881a80c2030,39,0x46248b991470b8a16283f685cb0b322a44216805000a80e881270123016204c0385965c1022575cacd94dd2d025974b300c5721c40044406080d1980336c68a8d23290c31bc4a909fb⟩,
⟨2705,0x19a20cc04701b00b8050027012c087030816c082018,3,0x16a4255058c⟩,
⟨2028,0x3757b23d63ea744940d806082c01500a004c821c10007903881a80c2030,31,0x938091870b2cb82a441560f46210a2e3c72408110fd82ef85d4880d1980336c68a8d23290c59bc637851a29865374b408c5721c400444a909fb⟩,
⟨2065,0x3757b23d64e9b04940d806082c014009904382000f20710350184060029,45,0x8a61efa1a986d287b60b1818082cd866913844624aeb958f2b485674acc959b2b345660acb8b8f177c20344060c6f29ee43886fc0c5e0ce219d81d100ab12a45968b2e166205580958091801113f61d98a6e9681⟩,
⟨2705,0x34d824a0cc85001820bf058026412208804382000e206101c00c0052027,22,0x4530f7d0d4c36943db058c0c04166c33489c218de27ec6fc165c2cc45664ace95972b485660ac7959a⟩,
⟨2564,0x6eaf647ac8d4d86402020e106082c013209104382000f20710340184082030,6,0x5a207f51408389499f0d0b⟩,
⟨5762,0x1bd7d91899c18208003c81c80d406102080c0052005,7,0x31c838a0144114e31bca6e955f⟩,
⟨2564,0xdd5ec8f591a9bd3609283320e106082f01600a004c821c1000790388184060029,24,0x14084624aeb958f1522566cacd14f721c419c41d100ab12a45968b2e166205580958091801113f61d98a6e9681⟩,
⟨2028,0xdd5ec8c4940d806403041600a004c821c10007903881a80c2048,33,0x5d6114c171c72d0e590fba3bf450214352d042044156094c04ac1d980918c5e0e1a598855007ec29ba53dcaaf968121c420d8b370aa207c400444a909fb⟩,
⟨2065,0xdd5eb2353619008083841820b004c824410e08003881a00c2030,5,0x7f516962d1099f0e25⟩,
⟨2230,0x6eaf645a9bd3609283320c105e02c014009904382000f20710350184060029,54,0x7de05bc0cee19402e582ba116c185063a8b8913402f2c35d06a60e2823c821086c302884b0c453943510224624aeb958f1522566cacd14f72abe0b4862b90e22ce63484b3706710cec0e8805589522cb45970b3102ac00a8095809189fb0ecc5374b408011⟩,
⟨2028,0x6eac4940d806403041600a004c821c10007903881a80c2048,41,0x8f617a422981728e5a0b183bf432104b4116c014002a02ac07440958055965a0ecc048cb2e0c5e0e1a5988550166f2ce61fb04a9051a29865374a7b955f2d02438841b09fb2cdc2a881f10011⟩,
⟨2230,0x6eaf6a1b230fc04001f20d806082e0100071034018409e030,8,0x16aa328440387fe0ff62d2caa91681⟩,
⟨2564,0x1babda86c8f53a24a0cc84001f20d806082e01600a0048822010e08003881a00c2030,27,0x32b465087fe0ff64b6c5c00d7125863ba48c514351c1a36dc5a288b62aa45a04b1d95d72b3636b4ac095982b1e5668acb8c6f⟩,
⟨390,0x1babd91eb2753a24a0cc83e41b00c105c02c0140091044021c10007103501a00c2030,28,0x18f8238864a865c10201f9c0c308a71ada35c4a1a861926884d1499e0a042aa455ccb4089fb0022336c68a94861a4631bcac7959a⟩,
⟨2564,0x6c8f53a24a0fc070032017e08003e41e40e806c03041780b0050026412208704001fc0e2061,12,0x168a38944d394351a684b0c4e1140825b4462463790e2⟩,
⟨5763,0x6f5f593a9dce806783200c105f02c014009904b024410e08003f81f40e206a030810406e021,16,0x13202c6063e0b0711c43f2460b85bc0ca031bcab6157321c437942e5864c⟩,
⟨390,0xdd5ec8f593a9d12506641f20d806082c01500a004c824410e08003881a80c2030,40,0x18f81d7033981230e165a0c72d12c3114e35b4a1a861926884cf05248a041ae24b8466401861b5a575cb1d958f2b0256a4acd959a2b30565c63794dd2ae65a0462b90e213f60044a430de5⟩,
⟨2564,0x4001f20f4070836c1b00d606a033418c0bc05c02d81640b0053029014009c04c824411c087,17,0x12bf28ac506897a91971c1258f0b1b16182b1e56307ae93b91dce41746fc0de5⟩,
⟨4280,0xdd5eb2753a10007a03a81c20db06c03501780b0050025c12208804382000e206a034014009a030,15,0x42e082f8db728302d146b68b55163c31f03ff07fb0fe65548b409486⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨390,0xdd5ec8f593a9d12503e41b00c806082c01500a004c824410e08003881a80c2030,54,0x4c80b18133632306b691b526223f649a60c641fa23b64b2215da1eba5614ac896382c783a3066410b8161e2c1c502133c286a4b0c9f40e5a1cbc383872d8e60210a42308479093211a3bf47478e48030c3794ab6168121c427ec6fc0cdb1a2a52186918c6f⟩,
⟨2564,0x3757b50d91e9b83f010007c83601820bf05c02d815008003881a00c20410180080022005,22,0x4b485fb0f7a227093e93021ae232b4650835d0e18201c3ff07fb00fa02d420194a929ba53dcaa91681⟩,
⟨2564,0x6eaf6a1b23d3709283f010007c83841b00c105f82d815009904802000e206803080c0040005,17,0x10d10b14181c2cd873d0e165970b2d03a2140853dcb40965d2cc043884fd89c2⟩,
⟨4280,0x1babda86c8f4dc1f808003e41c20d806082e015009004001c40d006102080c0042005,16,0x2581c2c35f965c1942596840387fe0ff60e8832f03c20c925374aa91681⟩,
⟨5763,0x36a1b230fc05c01f20e906c030410007f03881a00a0030,4,0x195a32843ff07fb⟩,
⟨2564,0x1babda86c8f4dc24a0fc04001f20e106c030417e0a804c82401000710340184060005,24,0x21a21628303859b0e7a1c2cb2e165a0744100cb418d7125a04b6c50209c229ee5548b40965d2cc042e04fd90e2⟩,
⟨5764,0x668823809c04801f40c2005,4,0x1380e882c6165a⟩,
⟨5765,0xdd5ed4364619908003e41b00c105f02c01500a004c824010e0710340184082030,32,0x1124396845086c40ce604b0091873d0e165970b420ca528ac35b497912f5228e4c6498e12b82312530ca6e968118ae438800895c72b2e58ecaeb959b⟩,
⟨2449,0x1babd91eb2449419908003601820b0054028013209004382000f007103501a00c2030,37,0x9910cb6266ca2886071ada4bd499c9683124e4b6c4580d712586229c8c514351408291c4e116852aa455b0b408c5721c427ec0088d4b19b63454a430d2318de58ecaeb959b⟩,
⟨2449,0xdd5ec8f59224a0cc84001b00c105802a0140099048021c10007803881a80c2030,34,0x2fe06660db0286c4bc099b286a32543ae0d6d25863230a468d7125b44bbc97912e119902644a7b956c2d02315c87109fb1a96336c68a94861a4631bcb1d959b⟩,
⟨5765,0x3757ac9d3709282020f906082a01200710350184060005,23,0x1ae00a886990eb831f033981230e165970b2d03a2114e0f083248d6d286a18649a2133c18de5374b4089fb⟩,
⟨5766,0x6eaf3441fc07c838417809c04802000e20680308104060005,14,0x67a13110ff630502018d6d01340e88b42058c2cb4530caa91681⟩,
⟨5767,0xdd5ed43647a6e12504001f20e106c030417e0bc05b02a013809904802000e206803080c0040005,18,0x3d006a50c0417ec096073d11421c2cb2e16862c8858e050209c229ba53dcb4089fb⟩,
⟨5768,0x6eaf6a1b230cc04001f20e106c030417c0b605802a0140099048021c1000710340184082030,24,0xce6048c450870b194a5970a2b16861d225910b1c95d42baa46408c494dd2d02315c0089093211e421472410e2⟩,
⟨5769,0x334809c0480184082021,4,0x74416281e10599⟩,
⟨5767,0x3757b50d91892833010007c83841b00c105b02c01500a004c824010e08003881a00c2030,12,0x2d0e5a20008908f2d12421472410e213f65974b300c57⟩,
⟨2564,0x6eaf6a1b2312504001f20e106c030417e0bc05b82a014009c04c824010e08003881a00c2030,25,0x9af0bda32b42e28ca52d0c4b7069a1644110635c4b1c163c25a045b850209c22ae65a04b300c5713f600444940c6e⟩,
⟨2564,0x1babda86c8c49419808003e41c20d806082c01500a004c824010e08003881a00c2030,16,0x2b9257544491189140837b477e89281cb45a1c637108d211e421472410e2⟩,
⟨5767,0x1a6e09402a013806802080f4060008,6,0xb2e070b0b1809582d00692⟩,
⟨2564,0xdd5ed4364624a0cc04001f20d806082c01500a004c824010e08003881a00c2030,28,0x25be46406b889c20bf81808b4382ac1dfa396845812c3114e50d450214dd29ee5a04849908f2d12421472410e213f65974b300c57⟩,
⟨5767,0x3757a9dd3707f01f20e105e02d815009c04802000e206102080f806c005,26,0x368079f24ca1b60988873d18282c1c1dc8d6d0134043c1d116840b185968b2e08a31142530ca7b96812cd05a24b2e9660⟩,
⟨5768,0xdebe9b815009c048020008203e01b80c0040005,18,0x12280520eec1c2c1d1165c0b1416302d007a00d2418082fd88b029ba53dcb2e9660⟩,
⟨5767,0x3757b50d91ea7449423110e87f03300f907903841820bf05e02a014009c04c824010e08003881a40c2036,30,0x2f685c4135e1c2c9e50ca90ec02d147480ca5134e4b5c96e0d341ae2443c44192ca25a045b872d16872ae65a0462b89fb002256b8ad109c2⟩,
⟨5767,0x1babda86c8f53a24a11888743f819807c83c81820bf05e02a014009c04c824010e08003881a40c2036,3,0x50d44539687⟩,
⟨390,0x6eaf647ac9d4e89281b00c806082c01500a004c821c10007803881a80c2030,32,0x2d0e5a204e111892c885760b1c16372c783a306640a042d1242148478e4813225a140c316812cba598062b90e213f600446a58cdb1a2a52186918c6f⟩,
⟨2449,0xdd5eb274d824a0cc83e41820bc058028013209104382000e206a0340184060029,28,0x18f819cc06886b8114e19306b694350c324d1099e118900a82a44127012c18de5374a7b968121c41cf44fd812300223794aeb959b⟩,
⟨2564,0x35920ea03881a80d2029,3,0x31f03b0075c⟩,
⟨2449,0x3757ac9d3609281f20d806082c0140099048821c1000710350184060029,18,0x2eb08a60b8e396872c8efd0fba26446f294f72d024388b310c5e0e7a27ec5020c6f⟩,
⟨390,0xdd5ec8f59224a06c03201820b0050026410e08003881a80c2048,19,0xe8805a899114085968b2e070d2cc42a800c30c6f29ba5a0441b09fb07c400446a587ec⟩,
⟨2449,0x3757b23d6389282020f907503040e206a03400c0052005,20,0x18e419cc21880d10d70229c3260d6d286a18649a2133c02580150127073d13f6048ca6e9681⟩,
⟨5765,0x34d824a0cc85002000c105e02c0140099048821c10007103080c0052027,8,0x2312575c548959b21c41cf44fd8de5⟩,
⟨5767,0x1a6c0cc05001b00b805002641100870400104070030,8,0xbac22982e38e5a1cb23bf43ee9662⟩,
⟨5770,0x1babd91eb1f4d824a0cc83e41820bc058028013209104382000e206a0340184060029,10,0xb428991025831bca6e94f72d02004439e89fb⟩,
⟨1641,0x1babd3609283f01c00ce066832010007c83a01b00c105802801320880438184070030,9,0x6070cd22708a46918925e443884fd8c5e⟩,
⟨5770,0x6eaf647ac7d3609281f20d806082c0140099048821c1000710350184060029,35,0x26c4331864e1ae2301030c93450cd2346468c0d1718e41d803ae0cc82d14575cb1d958f2b485674acd959a2b30565cb438de518de53dcab9968121c4317839e89fb⟩,
⟨390,0x6eaf64624a06c03201820b0050026410e08003881a80c2048,37,0x4320f6c31c8039835a0ec01d7010100ac00a401f41e100b508060e88b45165a02461cf4b2e070d2cc42a80b3781861a9631bca5494dd2d0220d84fd966e15440f8800887ec⟩,
⟨2705,0x6eaf591a9bd3609281b00c806082c0140099048821c1000710340184060029,43,0x4dc09bd8feb1b3c3f247de05c70b7819402e5860213401ae872d04212586229ca1a881100a85a1454886c4049c04b0a6e8d0b2cc4317809180112b52565cac795ff2b345a1c6f2873d13f64388a7b9681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1641,0x1babd646a6f4d824a07903601900c1058028013209104382000f00710350184060029,53,0xd9e1c564dc0888937b1fd6385c7e48e5a1f78171c2de058c258619402e58599286a292430c933c0cd2352466d0c850ec01d706640a912bae58ecaff958f2b485674ad4959b2b345660acb96871bca31bca7b96811a164388b38966e2cb8598839e89fb⟩,
⟨390,0x375624a06c03201820b0050026410e08003881a80c2048,46,0x45e81a205741808a6b006e0f6c31e063a81fb06b41d803ae00ac00a401f41e100b508060e88334965a0e7a59703869662154059bc69094842ce606183f614a929ba53dcb4082d218ae20d84fd966e15440f8800a0011⟩,
⟨1641,0x1babd91eb274dc24a0cc83041760b1054026410e08003c81c40d406101b00c0050010,22,0x5b50942070e34d03f5889625683968a1a86d8114e5198637966821c44ab4521895213f6571cacb8988⟩,
⟨1414,0x1babd91ea773a024a06c03041620a004c824410e08003c81c40d406102d80dc060020,30,0x2d4841301aa16302b40f591c2e382c72c85c70bac26682c30c6f29865a046fc0011148627ecacb95a42b302e3c5df0de517524388b37965c⟩,
⟨1414,0xdd5ec8f53a24a06c03041620a8050026412208704001e40e206a030816c060028,24,0x1c2e44442e3858c0b9616642c306692cb81c2c62b8a4313f610247af9597171e2ef86f28ba921c459bc6fc0c6f⟩,
⟨2028,0x353a14c08003f41c20d806082ec14009d04c824410e071030816c08800c,19,0x509067a112406062c545878e61160e456481495a42c8856605c78bbe1bca2ea4871166f⟩,
⟨2705,0x34dd9d10db02f81760b8053026410e036,4,0x11244ad072d08a1⟩,
⟨1069,0x6eaf647a9d12503601820b1054028013209104382000f207103501a00c2030,51,0x28a864f06b90ce61808548842d2cb816303f602e40fda1fac028005a00a81b10a1a824e02605a0809185861ebe571cacb8b8f177c2ea4406895229865374a7b95162abe5a0462b90e21bf000449568a4313f6379466d8d151a465218b378c6f⟩,
⟨1414,0x36a1b23d37092845821d0f404001f20f2078036019e0c805f02f01760b805702a0132091043813806c028,28,0x27c24f288438b3d20e03adc8ea127425be4b5ca31889223f6515882f889625684b6c72d14350db0229cae395f72c4a58ec4c40e0d⟩,
⟨2028,0xdd5ec8f53a24a0c803e41c20cf060828013a099048823811008003881a00c2030,9,0x7fb163c2c3c5838d6d1dca4344aa91681⟩,
⟨3166,0x3593a420b8030416209104001c40d40680308134060028,9,0x6c80f9e1e9863e07fe0ff61fcc5878c6f⟩,
⟨1414,0x1babd91ea7449419906c03201820b1054028013209104382000e206a0340184060028,57,0x130a262a35b42d60c141ae20b8c2fe032a01aa16642d00eda0b1841707728b0718bc1618b2e070b298653dcaa916811a1659a062b80111484290c4fd8de5209e3d7cacb8df82c885660ac7961c2b3438345a288b62c76566c6a5842d255a336c68a8d23290c59bc63790e2⟩,
⟨3166,0x3757b23d4e89283f81b60c803e419e0c105f02f01760a6050026412208704001c40d006101b00c002800c,24,0x19e84c443fd8d6d16da16b060a02e30b3216802c607ec2cb850d454888a729865548b408c5721c427ec6f28e0d⟩,
⟨1414,0xdd5ec8f53a24a0cc83601900c105882a0140099048821c10007103501a00c2030,59,0x51589750d4416783b883f6105f286a4b0c72d0e5b03563b3c652867318bc014002a06c4049c04b0091873d0b0c38345a288b62c76563cb220f5f2bee571cace15992b365668acc159729ba5a048710df8002800449568a42148627ec6f2904b19b6345469194862cde31bc6a5842d⟩,
⟨2028,0x1a6e0a0030416c0b1054027813808002080c0050010,10,0x2c785d60b1822c02e3965c0db00e2c3859668⟩,
⟨3166,0x6eaf53ba6e12506602000f906c030417c0bc05702b0140099048821c10006101c00d806000c,41,0x1196220035b482e85680b5830505838d7105b60b8c087899a0bc216303ee86420b8e5970450889a298653dcb4089fb0022113c84690851c90438872c93e81cb63a3cb3794352586396877e8de5⟩,
⟨4502,0x33a01980a003601700a004c822010e08002080e006e030,5,0x5d60fba171c72c8efd⟩,
⟨1069,0x6eaf647a9d12503601900c105882a0140099048821c10007103501a00c2030,41,0x7a905ea1e803c791960f7c31f0353067318bc0140127012c02461cf43f60e5a1cb2421477e8e480b0c352c216966f18de5374a7b96812cd0315c8710011255a290852189fb08123794827904b⟩,
⟨1414,0x1a6c0db02f81760b8053026410e036,4,0x11244ad072d08a6⟩,
⟨1069,0xdd5ec8c4940d80640304140099048821c10007103501a00c2048,41,0xc720f5210c417a87b60eee1a9833985862b8e565c02800540d885a1c127012c02461cf44c292480e02599c550042d18de5374a7b968121c420d8b370aa207c4004452189fb1bca413c8258186⟩,
⟨3166,0xdd5ed43647ac9d3709283f010007c83a01b00c105c02a010007103080e8060028,21,0x6661320266c30388b0286a35b446406d825863230a468d7125b64bbc97912e118de55b0b4089fb⟩,
⟨5765,0x3757b23d6489281b00c105882a0140099048821c10007103501a40c2030,30,0x3f60e5a1cb212d077e959c2c7831786a58cc02cb8336c1c5870b1a2a2810691948618de1468a7b96812cd0315c87109fb255a10246f28cc8⟩,
⟨1069,0x6eaf64624a06c03201820a004c824410e08003881a80c2048,37,0xc0c143c35b4a46909325e458ecad2159b2b3031c86a596870ec01d703b3073d2cb81c04b310aa02cde5a14664042d18de53dcb4090e2106c2a881f112ad148406184fd8de5⟩,
⟨5770,0x3757ac8d4de9b04941b60ce02f81760b8050026412208703901c40d406803080e8060029,37,0x5440ad0175816d82e50b3616642c614b9205231d46b68b060f521eb43d302f50f6c1ddc35306730b0c014002a06c4049c04b0a6194dd29ee5a04b2e16620e7a27ec0918011⟩,
⟨1069,0x375624a06c03201820a004c824410e08003881a80c2048,69,0x9af0cd032e42fe08c8132650d46b88c0c13362298961945b1ada4b7069a1440291a424c698940825de4bc86a48cda190a1d803ae076619905a28b1d95a42b8e566cacc15972d0e1cf4b2e098524901c04b311667154059bc69094842ce610b4825904f1bca31bca7b956c2ae65a0487108362ce259b855112ad1484290c0c309fb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1031,0x6eaf53a24a0cc840017c0a8050026412008704001e40e206a0340184060028,60,0x22f23fac5a285c716aa175863e06021ae21ea43d00e5a0fac1b1c96188a70c0250d4203880f17fa28483f4080d12a453dcaaf8df82ce6336c68a94861a4659bc637836d06ba01f4a5483c213f600443ff0cf40ff6100c1d1165a2cb81c2c62b95522d025670ad4959d2b2e5690b221598⟩,
⟨1031,0x1babd4e892833210006c030417c0bc054028013209004382000e206a0340184060028,50,0x95b92ae20e04c8c84293cc2d0c50d496192df25ea4750a288c8c1ae232385a29683194222d84038d4b080e58ecb2216492b365660acb90e213f60044b398cdb1a2a5218691966f18de1fec67d07fe08060e88b2d165c0e16315caa91681⟩,
⟨1031,0xdd5ea7449410006c030417c0bc054028013209004382000e206a0340184060028,32,0x2d101b601aa02e90b8e396872c8efd055807ec16d806d0b18113c25a0e48080e01f41e1040307445968b2e070b0a3452a4a61968118ae43884fd8011⟩,
⟨2006,0x6eaf53a24a0cc83601820b1054028013209004382000f207103501a00c2030,56,0xfea2d2c5a2917823023fac72c9119201049f080d0fd71f5839848ac90850b140b943f687eb17fa50d440696822986342cb2e966018ae59cc68a94861a4659bc1d100b500a80140127073d0246101c5218a4213f64ab4a6e9681002256a4ace95972b485660ae2159a⟩,
⟨2024,0x3757b7eda86c8f4dc24a0fe07e83f01b608003e41b00c105f02a013209004382000e206803080d8060029,35,0x1dd84ba07ad1020181c6b686bf0d4e4bf86b89453194a4b7c96e109f21704b6c72d143515222284453955221c41b10096073d2cb859681d100b529ba5a044fd8011⟩,
⟨2029,0xdeb81c40ca04101800b404800c,3,0x1ea417a87a0⟩,
⟨2006,0x3757a9d12506641b00c105882a0140099048021c10007103501a00c2030,54,0x6cf0e100b8a172c2fd87760fda3b3c6528c7c0d4c19cc3f40b45116c352c3eb163b2c8858f4ae3959b2b30565ca7b966018ae4388b398cdb1a2a5218691966f18de1b1009602ac00a0093839e81232cb859681d100b5080e290c52112ad29ba5a044fd8011⟩,
⟨1031,0x1babd4e89281b00c105882a0140099048021c10007103501a00c2030,31,0x1758b4408a10b8a5a2472d0e59210a3bf472407d62cb8596815603a2049c02d4091873d080e5374b40965d2cc0315c8710011255a290852189fb⟩,
⟨1031,0x375624a06c03201820a004c821c10007103501a00c2048,16,0x744596805a965c0e1a5988550040729ba5a0441b09fb07c400440c3042d⟩,
⟨2006,0x6eaf6a1ac9d3709283f010007c83a01b00c105c02a010007103080c0050020,12,0xd9a17ec4c4079f25b4317863794f72d0227ecb399486⟩,
⟨2006,0x3757ac912504001b00c105e02a0140099048021c10007103501a40c2030,54,0x36382e906ba396440400b71dfa33d0156131303f63050036809a0b4035b42c61684089e12d0b220f661ec65670b1c163c0fac01f41e104030744352cb2d0cc02cb8336c3858d151408348ca43167318de1468a5494c32aa45a0462b90e213f637e00088cc8⟩,
⟨390,0x1bab12503601900c1050026410e08003881a80c2048,44,0x29ac068863c05fb08621ddc3db006e00e60d680fd80ac00a401f41e10403074459683b0075c02461cf4b2e070d2cc42a80b3787d6080e10b452112ad030c005000894a929ba53dcb40883613f659b855103e2⟩,
⟨1031,0x37afac90cc83a81600a0048821810007103500e0060029,19,0x31f034586bf04bc09383ff02ac17003b647c50f851f08563c6be959a2b2e5374aa90a04⟩,
⟨1069,0x359212807501a80d003801800a4014008,7,0x7900000c7c02461a2c12f024e⟩,
⟨2015,0x34dc14008003041780b8058028013809104402181000710308104060029,14,0x4e1059b23121628aea96591afe360c7d1965c0fbe5974b30073d⟩,
⟨1031,0xdd5eb244940d806082c014009904882181000710350184060029,31,0x42ac2e2858c2586172c2cc94350c324cf06a5880c0fbe42148478ef51dfa101ca7b966021c459cc156042d14081cf44fd82d218ae5374b408c6f⟩,
⟨2024,0x1a9dd37092833c0d105f02b81580a004c824411607103680fc06c02e,13,0x7740f4c176c58385c720ba3e40a1a889a114e27ec7ce8fa3⟩,
⟨2004,0x6eaf53a24a0cc82f81620ae056028013209104402181000710340184060029,29,0x5c71f2417583ea07e80f94166c2d007fe0ff612905c0165c1daa3e8cac795a41afa56a4acd15982b2e1468a7b95522d02315c39e89fb⟩,
⟨1453,0x6eaf53b9a208003d01c20d806a02f01620ae056028013809904b824410c071034018408203601800a4028009,31,0x1a2433887740388173400005c70aa0014076b041305c622682d68fa31f3a360c2cd85990b4059642c6165a29865374a7b968105a4315c39e82ac⟩,
⟨1453,0x1babd4e89283300d805e02e01620ae056028013209104302000e206a03080d8060029,45,0x12f525be352c6b8880d0bc2163c31506590b141714b2c963c2156360c6c108a11f4659702d69435114e530ca7b965d2cc059cc9568efd089e424c84390851dea0ab02168a042cde1cf44fd82d218ae5374b408c6f⟩,
⟨1578,0x6f5f5920ea03881a808203701800b405200a,12,0xa01fb40000c7c038819cc3388689085a281039e94dd⟩,
⟨2024,0x69bb3fb9a20a0027010c071030810406e029,7,0x232c6c1859b2cb21630b2d073d⟩,
⟨1031,0x6eaf53a24a06c030414009904882181000710350184060029,34,0x2c516590b36360c3c28fa32cb81fa03c8062a0b5a421477a87d42096413c5218a42080e53dcb2e966021c40ab02168a042cde1cf44fd82d218ae5374b408c6f⟩,
⟨1453,0x4a00d00410148044014009,3,0xdf80b5⟩,
⟨390,0xdd589281b00c8060828013208003881a80c2048,27,0x3e8cb2e0d832cb40e841d105ad080e10b4502166f0e7a2a803778d99030c0f8863794dd2d020b48b2d965d2cc0315c41b09fb⟩,
⟨994,0x37579d011606681f80fa06d03401780bb05c02c816009e04e02641220870308104070030,8,0x220a27082ca06070b18171c328165c⟩,
⟨1031,0xdd5e9b43200fc07983381600a0048821c10007103501a00c2030,12,0x18f62d543fb07fe168859b85b9966918de5548b409486⟩,
⟨994,0xdd586641e60e407083601920c1054828013209104382000e206a0340184082030,45,0x8b007c42298b31040726243f747ef0fd11ef640c88180e0c1c2838447180e2c1c0837f07128dad2b7c563cac0959d2b365668acc15971bf037b07378c6f20b25778af516481ce8438882413f728385200a4112bb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨994,0x6eac4940d806483041520a004c824410e08003881a80c2030,23,0x56f4ac70f101c0839787070efd1cd20f889148e74286a4b0c9128cc81cde37cc8240c6f21c427ec6fc0dec⟩,
⟨1031,0x1babd6489283320d806483041600a004c824410e08003881a80d006101c00d8060028,40,0xb18163c70a89c20db046244bd080c101a352c2e3939b1c16383871c0e04286a229ca6514f72d0243884fd965c0e160f8862b95e82bae566c6d695812b30563cacd0dec2b2e31bcb399486⟩,
⟨2004,0x3757ac9ce8092833210006c03241820b0050027413209104382000e206a0340184070037,31,0x3dec93e93021ae223806d2880d231234ecb4090e213f637e0ace95a42c76575cacd8dad2b025660ac7959a1bd8565cb398cdb1a2a348ca430c6f⟩,
⟨2004,0x3757ac9ce809283320d806483041600a004e826412208704001c40d406803080e006e030,34,0x6ce09221f78171c2de12f11cb419402e58e8e258618649a2939b286a352c488880c14921f5087109fb1bd8565cac7959a2c76566cb398cdb1a2a348ca430c6f⟩,
⟨1031,0xdd5eb2449419906c03241820b0050026412208704001c40d406803080e0060028,28,0x268a34ec6a58d71101a17f02cb85990b4016303ea040718de530ca7b968121c427ec6f6165c0e160f8862b958f2b3458ecacd9673⟩,
⟨1031,0x6eaf59224a0cc83601920c1058028013209104382000e206a0340184060028,12,0xc3234ec6a5864912a4101cb398c6f21c427ecb1d959b⟩,
⟨1431,0xd3767f73a01c00a004001fe0c906082f01600a004c824410e080030810406002e,13,0x5fb12d219403de87b320b249f498112d023144624b3410e2⟩,
⟨1031,0x375624a0cc83601920c1058028013209104382000e206a0340184060028,42,0x32810570bf62c183638b1e0f5a229c6b69435268c20442cb87cd0fea1ff83fd8b4416e6101c6d88dad2bae563cac0959b2b345660acb8c6f29ee5548b4090e213f637b03858c570e1859a438683e2⟩,
⟨1431,0xd3706602800d805c02d81500a004c822010e08002080e0060028,8,0xbb61b603ee91960b8e396477e870b⟩,
⟨1752,0x1a6e05b02a006c028,4,0xd9a26203cf86d8⟩,
⟨1431,0x69b833014006c02e016c0a805002641100870400104060028,3,0x1b604580597⟩,
⟨1431,0x34dc1980a003601920b805402801320870400104060028,3,0x165c7420dec⟩,
⟨2024,0x1babd64e74049421d0fc06401c00d806483041600a004c824410e07103501a40c2030,32,0x1b383ef02e385bc0b18248832805cb0b324bc430c8a491d1c4b8469d8d4b1980336c68a8d23290c59cc63790e213f637b0b2e0cc8114e39689619435⟩,
⟨2055,0x33a024a0a003a81c00c105f82f0140099048821c100030,13,0x58f0b18171c70a91731384597045808a713f639689619435⟩,
⟨2063,0xdd5ec8f591a6dcd1092832010107003241820b0050026412208704001c40d40690308134060020,24,0x134e23206b89346140631c85f08c901954352c30c863e18de55ccb4089fb114e39689619435168836c46f61669⟩,
⟨2230,0x33210107503801920be05b82c014009f04e826c12c0910470234110087,14,0xa180ff21b383dec71591111f8837e0acd958f2b343828ad49597⟩,
⟨3166,0xce806641c00d8064830417c0b705802801320910438184082021,23,0x16302cc88b61c2e3ef02e385bc0ca0172cb2e0e5a2312575cacd8dad2b025660ac7959a1bd8565c63790e2⟩,
⟨2230,0xce806641d40e006c03241820be05b82c014009f04e8264122087,17,0x8b60b78385c70585f21cb44624aeb959b1b5a5604acc158f2b3437b0acb90e2⟩,
⟨1031,0xdd589281b00c906082c0140099048821c1000710350184060028,60,0x11822d5c5c48d7116264d1831d06070bcc17582e388b60b18203c318810f18bc46244038b44160c2dcc3f408b02586229ca1a8daf1c7036c46d68cc8080e31bca6195392ae600446f6165c0e1659b8b34870d2b2e5604acc158f2bd05668b1d95d72b36165c1f109fb21c4315ca7b9681⟩,
⟨2024,0xdd5eb2748419908003f41c20c105f02ec16208003c81c40d406102c80c0050010,2,0x5b50387⟩,
⟨1641,0x1babd6489281b00c9060828013209104382000e206a0340184060028,55,0x2e0076387f726c8512867a1316194a50f072b92b41cb44b0ca1a87e82614202c6b888fa11c0336c334880d12a4345469d8d23290c59ccaa90d0b2cd01024ae396442b3057a0acd163b2b363d7cacb859707c4438862b94f72d0237e063792ad1484290c20389fb⟩,
⟨2024,0x43a0ea06082f816209f04e8264122087,4,0x1eb2382c72c8df8⟩,
⟨2059,0x1babd646a6f3a024a10e87803380e106c03401820b1050027413209104382000e206803080dc060028,30,0x1ae87fe06642c3c60f05680d902c188cb8e610f4040a48ac86020c0e17582e585c70fd031bca6514f72aa45a04b340c57255a290c45809fb⟩,
⟨2059,0x6eaf59024a06c03241820b605882a0140099048821c1000710340184060028,33,0xd71230217f07f58e0b1cb216642d007ec0b18202c82c94350db04b0c204965c0e1659a438695a92b2e5690acc16152b32165c8710c5729ee5a0452189fb⟩,
⟨2063,0x19907083601920be05c02dc164096048822010e061,11,0x3c7075b94811124221c494105918dc31bcae39597⟩,
⟨3571,0x6eaf591a9bce808743f81c80e206702000d806483041620a004e826412208704001c40d006102080dc060028,29,0x11531c864c285a20d710f9a1f483ff0b0f0d902c183d010290c04181c2eb05cb0b8e1fa0a7b95522d0259a062b8f5f1bf031bc52188b0⟩,
⟨1641,0xdd589281b00c9060828013209104382000e206a0340184060028,51,0x15a016d8e1700e8171c1c305d60f8a180806a85990b4016306f988b0114e50d440792b41cb4202c33494c32cd000446f604092cb81c2cb34870d2b485768b2215982bd056687af95970b2e0f888710c5729ee5a046fc0c6f255a290c20389fb⟩,
⟨2059,0x1babd6489281b00c105882a0140099048821c10007103501a40c2030,2,0xb429673⟩,
⟨3571,0x34dc1b605f02ec1700a8053025806c028,3,0x4ad044906d8⟩,
⟨4280,0x37579d011088742000f007403841b00c906082c414009d04c8258122087030810406e030,22,0x98a11241d163bdc8ac92500c0e17582e585c70fd043886f616441ebe37e06378a421486412c63708b0⟩,
⟨2028,0x375624a07403841b00c906082c41500a004c824410e0800388184060028,42,0x2b40e1705b603542cc87ec0b1842e04940df306543b6875b8e601c283bc882c8c6e2986342c0088dec0812597038595982b8e563caf4159a1ebe565c2cb90e218ae53dcb408df818de4ab452189fb⟩,
⟨4833,0xdd5e74044221d08003c01d00e006c03241820b1050027413209104382000c2050027810406e030,24,0x2248398498a0c141d16494031d06070bcc17582e585c70fd054e4b4090e22c883d7c6fc0c6f1484290c82588b0⟩,
⟨1031,0x6eac4940d80648304140099048821c1000710350184060028,47,0x15a016d8e1700e8171c1c305d60f8a180806a85990b40163097088b0114e50d43f60b4b1688202c7228cc80cd2290c95684072bd05668acc15970b2e59a4b2e070d0e16530ca7b96811a1659a062b90e213f6004420483e2⟩,
⟨1641,0x3757a6ece80998494199068030417e0b00570280132096048822010e06101c00d806001c,21,0x112311343bdc70a8da50c0e1630328165c21c427ecace95a41b5a5604acc158f2b34565c63789c2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2028,0x8903bc1c408003a81c80e106c034019c0c506082fc16e0a004f024411a08a,10,0x8b1919727e64fbc9ac93581f8e3df49681615⟩,
⟨1641,0x3757a6e13309283320d006082fc16c0b00570280132096048822010e06101c00d806001c,2,0x4508669⟩,
⟨2059,0x6eaf3a026612506641a00c105f82c015c09904b024411008703080e006001c,19,0x448c7bb8ef71b4a181c2c606502cb831bc87109fb1bf05674acb95a42b30563cacd09c2⟩,
⟨3493,0x19907503901b00c506082fc15c09d04c824411a087,10,0x730912326b23ddc7e28fc41bf0565caed1598⟩,
⟨1641,0xdd5e9b849419907083601920c105f82c0140099048821c10006101800a404e01c,42,0x3d007760c0417ec2e585c50b18369440586a60cd21fb09b190321c18382c70a0e0e1c7037f0702105918dc31bca7b96812cc037e039e95992c1c565caed15982bd036c4ac7959a1bd8270852489fb⟩,
⟨1641,0x375624a0cc83601920c105f82c0140099048821c10007103080c0052027,34,0x2e585c50bf616304b487bd1c2a49e09650e5a0d4c598496188a722e6201ca1a86690b362708a7b96812cc0315c39e89fb1b5a5604acc158f2b3437b0acb8c6f⟩,
⟨2028,0x6eaf3a00fc06802e016009e04c824410e07f0308104070030,4,0xbc2181c2e38650⟩,
⟨2060,0x6eac49419008083841920c1058028013209104382000e206a0340184070030,16,0x1a962030b3988112cd259883f60d711c164cf499f133c1c08416487109fb⟩,
⟨2004,0x37579d012506641b00c906082c0140099048821c10007103501a00c2030,41,0xb440fea59a45b987b6268c1f5030106070b183178b2e0db10d4c166c35d12c3114e50d440611890cd2575cacd8dad2b0256606f6159718de4388ac7959a0258537400894f72d021cf420389fb⟩,
⟨2065,0x69bb3a224a0a0038010003e01c00c005c020,5,0x7a00eec180830089fb⟩,
⟨2449,0x3757ac9d63899c49410106081c40d406803080c0052005,17,0xd49132259e838d94862ce631bca7b95522abe342c4fd8673114e5374b408123⟩,
⟨1641,0x1bab12506641b00c906082c0140099048821c10007103501a00c2030,53,0x94e18fc4d189a28c960fea1fec5a20b73132210b032608112cdc59a4b3107d40d741a9833986b80d864b0c4539435101846243348db11b5a575cac795812b365668acc159718de53dcaa90c5721c437b00960054049c048c39e840713f65374b408011⟩,
⟨2004,0x34dc1980a003601700b6050026411008704001c40c204101f00c0052027,17,0x7760f4017ec30105cb0d4c1714450858c0fba166cb30073d210a392072c8efd⟩,
⟨1641,0xdd589281b00c906082c0140099048821c10007103501a00c2030,33,0x8a111901fb06b8933d267c46244e107d42bae56407021059286a4b0c7070e59211e3a1077e8e480cd204b0a6e94f72d02315c87100111bd81cf420389fb⟩,
⟨2028,0x9283f014007503a01c00d806082fc1780a004c824410e08003c01980c8030,9,0x140818fc249c4038a4913f6229c9619435⟩,
⟨2060,0xce809283320ea07003601980c906082f81600a004f8264122087,18,0x92f8fd1222016f045b0e311c2e17c86f615a92b3a565cac095982b1e56689619435⟩,
⟨2230,0x4941c808f03a01b00c905e02dc14009d04c824411e08702f00f804001f,8,0x1b363ef02b40f31066438501b68dec⟩,
⟨2060,0xdd5e74049419906c03041600a004c824410e08003881a80c2048,70,0x1ae82bb135e549824d84ad0664115428e05681cc22e8c60a063a0c6c2e0077488b60bda35c43d013460b181808303859b0bac171c406060118bc597028d14ca2a7255cc1690c570e7a27ec6d788a7258650d48c487ec1c7057a071307600eb81d982038cc80cd220d8a7b96812bae566c6d695812b30563cacd0dec030c565c63790e2⟩,
⟨2028,0x6eac49419906c03041600a004c824410e08003881a80c2048,43,0x202058f0b571ae22c185a2134516e659a43af0c7e2cc420308c487ec1b5e38e06d88dad2bae57a0ac795812b365668acc159729ee5548b4090e21bd8281063787660eb81d802038e26199019a441b0186⟩,
⟨1641,0x375624a06c03041600a004c824410e08003881a80c2048,16,0x2bce56387790e04286a4b0c7070e601d083bf43f60cc80cd220d86f60186⟩,
⟨2028,0x19a212508742380d806082c413e099048821c0c2009,12,0x5b616642c605680fd0385c6378a4313f601500280011⟩,
⟨2060,0x6eaf48424a0f004001c20d806803041760b60500274132087040018407c03801b00c004e01f,16,0x6640d682b40c1e0ee039848cb87a022b2180830394ca29ee5a042e589fb⟩,
⟨2060,0x1bab12507f03c010007083601a00c105d82d814009d04c821c10007103080e006c030013809003e00c,17,0x1424261445646b687ad19e80bd46b887700bc21ac44cd080c2d0259a062b89fb⟩,
⟨2230,0xdd5888443a1e008003841b00d005e02ec1580a0038818408202900f807402800c,22,0x98713e126144940a00141a1ada465c6b885ac18281784171859b0b40530ca7b96811a161cf4b2205cb⟩,
⟨3166,0x66884421e008003f41e00e106c03241820bc05d82c414c0a004e8264122087,18,0x98704b31c1044908960fbb1cc2465c7d6125022b21468871104b2b48591082c9085⟩,
⟨2063,0xcc83841b00c905f02ec1700b704c824410e061,4,0x2568203c72d0dec⟩,
⟨2060,0x6eaf3a024a0cc83841b00c906082c4140099048821c1000710340184060029,38,0x2eb0607101831782c608b60b96171c3f6165c2986342c9568a4220965910acc16152b3241644078f5f2b2e37e06378a4321c41b10096005400a00938091873d13f65374b408011⟩,
⟨2060,0x375624a0cc83841b00c906082c4140099048821c10007103501a00c2030,54,0x4a68d31122031f8985131319b44c44a1213bb190a2c186b696710f4c1eb467a0c7b2cdc0bd43f6862a0f4019ccb3486a5114259884060050049c04b0a6e955f2d020b4862b873d0246101c00892ad14845910acc0988101e3d7cacb8df818de290c4fd90e2⟩,
⟨2230,0xd6386642000ea07303841920b803c01a80cc064,10,0x6a492e419b451046428c7b2ce25670b1d959b⟩,
⟨2060,0x6eac49419907083601820a004c824410e08003881a80c2048,45,0xfd1217059889a89441152e2298b34966e116c3b6875b8e601c283b347968ef20ec01d703b30cc81018203c82c8d0b21c437b02038186106c4ab452189fb209656707af95970cd237e063795812b30563caf4159a⟩,
⟨2063,0x37579d012508743f019c06c03241820b7058828013209104382000e206a034018406e030,47,0x1fcc5878c75160c3484b39966e1a7659a415d042320521ed83d009a00c0e18082e585c70b181fb0b2e14c32aa40b4862b90e2255a26207af8df818de19cc3530054049c048c2cd86ba0258537400894f72d021cf420389fb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2063,0x1bab12508743f81f80ce03801b00c906082c4140099048821c10007103501a00c2030,51,0x171470b858c224840a498b8b061ada34c43d307ad19e810b017a862a0c98172cb34877610225988407859b00a0015035d06a60d70093809614dd29ee5a04b3002d218ae1cf4091840700224ab45210a4313f626207af8df818de229c9619435⟩,
⟨2230,0x1babce8088443a1c808003a01b00c906082c81620a80500274132096048821c0c204101c00dc060024,30,0x76504b31e5845488e99313227a46f48e1106d1d16181c2eb05cb0b8e1a1c3f410850a3443886f60a421486412c7af8df818de5690b22165c⟩,
⟨2028,0x37579d0125088443a1c807403601920c105b82c41500a004c824410e07103080dc060029,23,0x1fb012085c70d7417582cd858c116c5970a6194dd29ee5a0439e89fb024600449568e5a25683d7c6fc0c6f⟩,
⟨994,0x375624a0cc83601820a004c824410e08003881a80c2048,34,0x74712f225e831f83f6075c0ecc332040786732586229ca1a880c2c7657a0b2215a42b365668acc159718de5374b4090e207c4048c2038186106c00449568669⟩,
⟨2028,0xdebe9bb3a019807083601920b805702b0140099048821c10007103501a00c204101e00e006002e013809004000c,24,0x29ac31e00d206bf0fda1ff83b802ec113416308cb165c298653dcaa916681bd800500088e84210a10c82278e48⟩,
⟨2028,0xdebe9b849419806c03241820ae056028013209104382000e206a0340184060029,39,0x15a016d82de0b1831dc2e287ed117a1758339878511421fb021906b11334193802807d4049c04b0a6194dd29ee598039e89fb0246004422790851c90438872c8efd1bd850d49618e84⟩,
⟨994,0x1bab12503601820a004c824410e08003881a80c2048,31,0x33686a48c8518f63a4471307600eb81d9866407ec2ce259b8b34968707c4412c82792ad0cd21cf42038c6f29ee5a0462b90e2106c27ec6f60186⟩,
⟨1031,0xdd586642000ec07083601920c105802a414009d04c821c10006102080e0060020,19,0x48a47458d6722b6266c3038602138446248a38c6f29ee5a04871159c2c885660aeb959b⟩,
⟨1641,0x1babcd106642000ec07083601920c105802a414009904382000e206102080e0060011,15,0x46244e102e700da03541dc858c080e53dcb4090e20022575cacd83c2⟩,
⟨2028,0x37579a20cc83841b00c906082d81600a004c821c100071034018408203801b00c0050011,30,0x59e8ec916881fd46330c6c267c19a4b348e97114c1b606378c572bee565cadf159a06da01f4a5483c2002233d03fd8cfa0ffc100caa91681⟩,
⟨2060,0x6eaf34419908003b01c20d806483041600a004c821c100071030810407403801800b8050011,17,0x118913844c643010d6d0f4002e4363866929ee5a0462b90e20022575cacd83c2⟩,
⟨2063,0x37579a20cc83b01c20d806483041600a004c821c100071030810407003701800b8050011,10,0x46406071ae24cf499f080c0bf653dcb4083c2⟩,
⟨2230,0x37579d00cf038416e0a0047021c10004101d80e0060020,11,0x460470505c71ae2176c4ba09c20c0425c0a7b9681⟩,
⟨2028,0xdd5e7403320e106c03241820b0050026410e08003881a00c204101c00c0050011,26,0x6b680b9267a1b1c40608b61cde1fb04078c6f18ae56a4acb965c06da33d03fd835d0ffc554803e94a92d02100c1e10011⟩,
⟨2060,0x69b83320ea07083601920c105b02c014009904381e006c028,17,0xeb021b450f091494842cdc352cb348e791d7a229836c10e22b2e5670adf159a⟩,
⟨2063,0x6641e40ea070836019e0c904b0238110087,7,0x6ac78e0ec9270400500089597⟩,
⟨3166,0xdd5e74033c0e106082dc14008704001c40d005002780c002200f,7,0x460470505c725a00d303fa836d⟩,
⟨2063,0xd916a6c3320ea0708360192096047022010e04e,5,0x80f16885210b39966e⟩,
⟨2028,0x6eaf3a019907083601920c1058028013209004382000e20680308104060028,31,0x4cf06a58d3b101e3178b34870d1cde396840608b012a41fb01b6807d0784100c1d1165a2cb831bca54968118ae43880088dec2b52565cb1d959b⟩,
⟨1641,0x1babcd106642000e106c03241820b0054828013209004382000e20680308104070030,8,0x19e81fec334840307445968aa91681⟩,
⟨2060,0x1babd37674438010006082e01600a00400184082037018008003a005,11,0xb9c03a11890f0a270830100d50b4053dcb4088b0⟩,
⟨1031,0x3757a9b0cc84001c20d806483041600a9050027413208704001c40d006102080e0060020,30,0x7878ec91ad42c185a2099b161e2d2c30386020ff6270867a1189080e451ca7b95522d0243886f6159c2c885660aeb959b1d2e56f8acd0c6f⟩,
⟨1031,0x1babce886642000e106c03241820b0054828013209004382000e20680308104060020,34,0x8c489c2263218086b687a001721dd81ae87fe00fa100c1d1058a080e20302fd94a929ee5548b40965d2cc0438800895d72b3659a4b3108b0114239bc6378c57⟩,
⟨1031,0xdd5e74433210007083601920c105802a4140099048021c1000710340184082030,37,0xb3d1c203b249c10b440fea45c867d118919ee1ff88a385c50cbc5a242e584070cd25548b40965d2cc04388afb95972bae566cb3496621d2e56f8acd08b0114239bc6378c57⟩,
⟨1031,0x375624a0cc83841b00c906082c0140099048021c1000710340184060028,27,0x31f846287f60cd01f68303899b1190242c6b68d71267a4cf820388b0114239e4737870b0fd831b863794f72ae65a0462b89fb⟩,
⟨1031,0x1bab12506641b00c906082c0140099048021c1000710340184060028,40,0x268c46246b893190bf835b47be87a001721ebc363835d0c021ff803e83c208060e88b2d165c0e1639bc45812c3114e50d42038c6f295253dcaa9168118ae43884fd8df800225664aeb959b⟩,
⟨1641,0x6641d40e806c03241700b00548280132087,13,0x143c1d603cd086d0e7a1d7a37b0acb95da2b3056f8af4159a⟩,
⟨2028,0xd3708901d40c105f82dc15008a01d00a002200f,7,0x1b1c1a507af0b8e3df48b7070b⟩,
⟨3493,0x6eaf3440c105e82400c2005,6,0xb420d6d228e4c64a619681⟩,
⟨3640,0xdd5e9b83320e106082f01700b705802a0140087040018408203801800a002200f,21,0x5c70bc238283038d7118d84cf499f11890fd822d86378df82b3256a4acb95d72b361c2c1e1036d⟩,
⟨3705,0x35379d00cc84001d40e106c03241820bc05b82c014009904381e002200f,13,0x34c0b8e203c8b70d3b231243886f6163b2bae566c1b68e5a⟩,
⟨3640,0x1babd3706641c20d806483041780b705802a014009904382000c204101800a002200f,21,0x34c0b8e203c7050d4b18d84cf05248e7912a438e072d0c6f21c437b0ad495970e1659a4386836d⟩,
⟨3705,0x1babd3706642000e807083601920c105e02c0140099048021c10006102080dc060020,27,0x3f647e0115b1f583a2c74411591ace42146b796880c0e27088c4968100225670ac095a42c885660aeb959b0cd2438863788b0⟩,
⟨3640,0x6eaf4dc19907403841b00c906082c0140099048021c10006102080c005000f,19,0x23203038d71267a4cf873c88b00db038e01e103a22cb43694b2e070b0cd243886378011⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨4146,0x1bab13386642020e807003601920c1054028013209004382000e206102080f8060028,60,0x1d164c4860a0f34260018e875b91112258307867a0d9c1fcc382840405c70fa40d283638d710f404d1830116880c0e54e4aa910e21bd856a4b1e95972bb45910acc15e82b340db46d288b01cb41fb02fd88a729ee4b0c03e94a92d02100c1e1001107445968b2e070b2b3237e062b8c6f⟩,
⟨1031,0xdd589283320d806483041600a004c824010e0800388184060028,38,0x6b680b9268c1b1c6b887c5119040c88c487ec0bf64b0c45394351c70369403e83c208060e88b2d165c0e1619a4664040718de52a4a7b968118ae43884fd8df800225664aeb959b⟩,
⟨3640,0xdd5e9bb2ee26612508901820bf05b826412c08a04402000e206101800a404e020,28,0x66415a01ad0ef70eec17b44b8058a0f5e17146b886020c0e166c7be916e25a0270863794ca29ee5a04b2e96600e7a27ecb2e165a⟩,
⟨4146,0x6642000c105f02e016e0b0053028012c036,7,0x4ae044911892b8e565caeb959b⟩,
⟨3640,0x6eaf4dd97713309284480c105f82dc132096045022010007103080c0052027,7,0x172c2e28e3822dc59804fd965a⟩,
⟨3640,0x375797712506641c20c1058028013208804382000e206803080d8060029,45,0xc1519e22dc040807e7195a10b063f0151133625386b68d71267a4cf899e0d3410d040c844a08921c70396845095522ae6315c8710df82b32571cacb8c6e0d8804b039e805404ac27ec09194dd2d020044b2e165a⟩,
⟨4146,0x3757a6ecbb87002000c105c02c0140080030810407003701800b8040005,15,0x270830111890f40451c3bb058a0bf62030a7b96812cba5980b2e165a⟩,
⟨4146,0x37579770cc84001c20d806483041600a004c824010e08003881a00c204101c00dc06002e,34,0x7080b44101e59cc69d88f80fea35c48b911891cb2451c2e2865e0cc45a242e5903218de557cb40965d2cc0315c87100111bd858ecaeb959b2cd25988b2e165a⟩,
⟨1668,0x375624a0cc83841b00c906082c0140099048021c10007103501a00c2030,35,0x33686500684121635b4633133d267c4cf081906a60ce638e0b38966e2cd25988b2e165a00b40e8812b012c016a31bca6e96811bd857a0acd073d13f6048c2038011⟩,
⟨3640,0xdeb81c40d4069030810406c0300148044014005,22,0x219097018e80644a69006e00e606880fd835a0158014803e83c2080652a4a6e80140e7a048c3ae0760⟩,
⟨4146,0x7e01f20ea07403841b00c90608280132087,5,0xe8e25e84bc899e10e2⟩,
⟨1668,0x1bab12506641c20d806483041600a004c824010e08003881a80c2030,35,0x3eb0842858c18d601b41950e7903f638e002903c208060e886d2965a2cb831f881907600eb81d98664068418de52a4b4082d218ae27ec00895a42b3058ecacd8407⟩,
⟨2412,0x6eaf645a6ece884041f80c104001d80e206d03401980c806101f00f007002e,14,0x6b8896c268a1dd863f07ad129c35b4ab615732d0259b8b349662⟩,
⟨2412,0xdd5eb234dd9d110e84041c00c906082f814c0a004f827412c08804382000ec07503901c40d406803301840a003e01e00e006002e,14,0x7080b441b381fd49a3096c18e432583fd8c6f2aa45a04b349662⟩,
⟨2412,0x3757a6e12508743800e006483041700b0050025812008804382000e206a0340184060029,47,0x6ac7080ec916882d2c4b60991231245cc21604310b8a59b832605cb2cd2451c40896620b1459702cd965a00a81a9835d06b80d861b101d10256025802d4a7b965d2cc0005039e89fb258619cc453943529ba5a040918011⟩,
⟨3705,0x6eaf5919d112508743f00e807003601920c1050026412008704001e00e206a03301900c2030,38,0x6ce0e100b8a2d10b2d09a7074435c4b4483c20c9c172c4910d34268a186452492f125e43a3863d966e2cd231f8b310c6f2ae65a04b2e966018ae43884fd8dec114e39689619435⟩,
⟨1031,0xdd589283320d806483041600a004c824010e08003881a80c2030,51,0x3eb0842914f160c5a20303966900de0ca835d023b03f602b002903c208060e886d2965a2cb839e43ae0766140833204b60e5a0ce64b0c45394350d08048c39e876e080e575cb1d95a42b365660acb8c6f29525374b408c5721c427ec0088dec⟩,
⟨1668,0x37afa6e0cc03601700b6050026412008804382000e20680308104060029,16,0xbac22842e2965c2cb41f501d1012c016a5374a7b96600022396477e873d⟩,
⟨2004,0x6f5f4dc19807083601920c1058028013209004382000e206a0308104060029,36,0x11425a203ee89c223125760b1e10322678352466d0c8518f61d803ae076619901a10b38966e2cd25a1c39e876e18de53dc0088dec1d08423cb4490851c904388b2e9660⟩,
⟨2013,0x1bab080838418206102080dc060020,6,0x46406071ae24cf499f08b0⟩,
⟨2060,0x6eac38019807083601820b60580280132090044021c100071030810406e030,32,0x6b41dd8230807d08061e8043283a20c0416284e1080c23121f742fd9196116052a4a7514f72d020044847849c1dfa5a248428e4821c45974b300c57⟩,
⟨1031,0x6eac4940d806483041600a004c824010e08003881a80c2030,46,0x9b20f2c1bc448a4989809b18284cf404d0d6d07441630b42165a2cb8228440616482bd439d07880e750b2e1f50a1a92c31cbc398084290872118423c8498e841dfa39202038c6f298653dcb408c5721c427ec0088dec⟩,
⟨2004,0x37579d113388c044221d08003e01d40da06c03241780ba04f827413208704001d80ea06d03501a00cc038,20,0x25b03a808bd93e62600454898b9313129c31f863d8c9619e84b0cb1e96442cdc59a4b310d31⟩,
⟨2004,0x6eaf3a224a07003601920c1050026412008704001c40d406803080dc060029,70,0x98a114f1ada2c180a896731ac031f86a5852617961dd832d0b0f05ea1fec3ea0e4a1a62444880985680858171480910850c98172c2c508110b36596802800540d741a9835c06c30744095809600b518de53dcaa9155f2cba598062b90e2255a2908203873d13f619cca6e96810246004472d15972b385910acc0e84258650d4b349662⟩,
⟨2004,0x37579d112503801b00c9060828013209004382000e206a03080dc060029,18,0x73c875c0ecc281066407d418de19cca6e968102460044acb963b2b363a109619435⟩,
⟨2004,0x1bab12503801b00c9060828013209004382000e206a03080dc060029,40,0x1a4231e0b3702bd2cd201b869d823b03f61d703b303bf07b201481e100b508060e88b2d165c0fa858ecacd8e84258650d463794a929ee0b4862b90e213f64ab4203867329ba5a040918011⟩,
⟨3319,0x6eaf591a6ece889283fc19e07083601920be05d02c414009f04c821c100071034014007c03c01b80c005c01a,21,0xd600a4c217099189690fea1ef45a210081cce3fac67b92ad2cc259a4b310e5919f41ff8aa91681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨3319,0xdd5e74734624a0ff07e033c0e106c03241820b1050026412008704001c40d006101b80c005c021,28,0x142434ecb398cf70ad040488098e590ffc171432f06622d12193832605cb18de5548aaf96812cba598062b90e2255a290852189fb⟩,
⟨1668,0x37579d112503601920c1050026412008704001c40d406803080dc060029,58,0x9898d31277610ac35a8d6d160c33d063c04310c041eb43d302f50fda18a83d006a50bf633dcb1d96442c9256a4b2d005000a8566cacc15970d4c0e8812b0684025802d463794f705a4315c8710dec255a2908203873d13f619cca6e9681024600444940c6e0fa859b8b349662⟩,
⟨1668,0x1babce889281b00c9060828013209004382000e206a03080dc060029,46,0x878b060b184e002e28f310bac3980b4416891cd03bf484295e82b383928b1d163c1d1c40c863d8c7e0eb81d985020cc80d0859b8b34966218de530cb2e966018ae27ec6f612ad080e1db833994dd2d02048c00887d4⟩,
⟨1668,0xdd589281b00c9060828013209004382000e206a03080dc060029,40,0x2cdc3484b348c780eee0af40370d3b03f617ec3ae0766077e01481e100b5080658ec1d1159b2cb44658b2e06840ce631bca5494dd29ee5a041690c5721c437b095684070e7a27ec0918011⟩,
⟨2004,0x37afa6ece881c40da06502080e0064030017009002800c,5,0x97008581dd864b07ed⟩,
⟨3319,0x6f5f4dd9d107c02000e206a034014008203801b00c80600270120050018006,12,0x129831e063f07d429ac069035f86b20ffc1fecaa9155f⟩,
⟨3705,0x1bd7d3767442000e106c032417c0b8050026410e08003881a80d006102080d8060029,51,0x51149b194561e543a0c70a0b4419b4203cb398d491a762f2c5b50b4b170033dc7250d3410d04af084692bb1128224802800540d8809580960c6f29ba557c6f600140e7a048c0088e5a2ce259b8b3496622b8e565caf4159a2c76566c74208a1⟩,
⟨3705,0xdebe9bb3a210007083601920c105f028013208704001c40d406102080d8060029,13,0xc7e20641d803ae0766199039e4b1d959b1d08228463790e2⟩,
⟨1668,0x6eac4940d80648304140099048021c1000710350184060029,18,0x71c00b507445968b2e0e79286a229c34214dd2d020b4862b8011255a290c20389fb⟩,
⟨3705,0x375610006c03241820bb05b82c41520a004c824010e071030810406e030,49,0x16890c0e3eb098992511fac4d849a788c81e583cc46b88ecd1bc2394884e11c521184758788922929024278af415be2c885880ad215812b8e5670acd15982b2e4ad07420eaf1cb431bc685965d2cc0315c8710dec1484290c4581201⟩,
⟨4146,0x19ba06c02f01760b805882801320900438184082021,9,0x10131cb21714b2d03a22d120f082e5965d⟩,
⟨3888,0x1b4ed6467443320f807903a81d00e106c032411008703c01c40da066,14,0x5830f301bc22c70766944918fc3290b38966e2cd25988af4159a⟩,
⟨3742,0xe403a01c20d80678324132087,2,0x74f1382⟩,
⟨3888,0x674433217008003841b00c906082a414009904382000f007103501a00c2030,25,0xb551e601ff83fd8b4b16883a7866d0d491e4848a4a420d3b19ac31bc8710dec2cdc59a4b31159c2bd05668b1d959b⟩,
⟨4280,0x6eaf4859d10cc84001d40e106c03241820bb05882a414009904381c40de06d03501980c8028,23,0x4c147450d6d160c1eb43d306cb0f9a2d1074f122918f631f0871166e2cd25988ace16442b3057a0acd0cf4⟩,
⟨4280,0x6eaf4859d10cc84001d40e106c03241820bb05882a414009904382000f207103501a00cc05002080dc060028,17,0x1325261435c44870d340fec289085c0cfa0ffc1fecaa9155f2d02290cb249597⟩,
⟨2371,0xd3767444cc2300db05e01c20d806482ec1700a9050026410e08003c81c40d40680308144070037,14,0x7451229160c2ff4a42167311ec250c5b50b0f18de59b8b349662⟩,
⟨2371,0x37579d113306642000e106c03241820b1050026410e08003881a80d006102080dc060028,30,0x98b930a1a6235c44a6894e195a242467a10b80ffc1fec4a18f302c88571cace15982b2e31bcaa9155f2d0259a08710a42116048403858c57⟩,
⟨3722,0x19bacbb850013c09c040010406e030,7,0x163c2eb05c50b145968b2e88b0⟩,
⟨2371,0x1babce889281b00c9060828013209004382000e206a034018406e030,54,0x88302d72c90163098b85c5261417586b886020bf835b419007ad0f401b2c67a035d0ffc1fec03e840307443a288429093211a113c7340e48128640c8a1a92c31cf2484038594a9298653dcaa916812cd0598062b90e200224ab45210a43080e1a1045809fb⟩,
⟨3705,0x375622c08003601920c105b82c41520a004c824010e071030810406e030,6,0x7bd8e79240a48046378df8⟩,
⟨3888,0xdd5e7404940d8064830416e0b1050026412008704001c40da06101b80c005c028,57,0x115226263fa87ad0d311ae2171c21612500bf801502eb085e24f808086b6860220340c803d681240f401ebc3638e791cb4342c62b8df8255a2908521959b2b52565cb2215982b8856688cb08b01bd843882fd94f706da01f4a54968108060f081d1165a2cb827ec0088cf4⟩,
⟨4280,0xdd5e74033c0e105f028013208e04382000e204101e00dc060020,11,0x3fac8c08e590b8e17586b886020bf853dcb4088b0⟩,
⟨2371,0xdd589281b00c9060828013209004382000e206a034018406e030,48,0x244e3a2c6b3915b1ada1630363899b0b401e8085c143525863cc067a035d06da17ec3ff07fb00fa0f0820196442b520e88acc15972cb44658b2e094318de52a4a7b95522d02315c87100111bd84ab45210a43080e1a1045809fb⟩,
⟨4833,0x3c01c80d40690330190090028,3,0x54ec3710c74⟩,
⟨5763,0x10e839c1920b704b0238110087,5,0x1ab1d6a3b3400a0011⟩,
⟨5765,0x6eac4ce24a06c030414009904382000f00710350184090037,67,0x4c001a79112202449a892f85c70c0e5a2080d034a06b81f4c79807f725c23274a1e0d21290834ec63795521a16438852188b02b5258f4b2215982b885668b1d87d61484250cb3716690e1a5a0c1b6807d29525a0420183c207445968b2e070b1cf2566c95684070d0820d862b83e213f60044acb8e841cb44b0c6f60186⟩,
⟨5767,0x1babd646a6f3a02670fe07e836019e08003941b00be05e02e01620a8050026412c09004001c40c204101b80c005e005,24,0x26000d3c889101224d4497c2e386072d1040681a5035c0fa6342c62b88b000fa52a4b40840307840e88b2d165c⟩,
⟨3705,0x375626712503601820a004c821c1000710350184090037,54,0x5b87a00d8e3cc0b43943c18f6324065516852d060db42fd807d0784100c1d1166e2cb459a4b2e07d60e1a1c2c73c95c42c8858f4ad4959b2b345660acb8e841cb44b0c63794a929ee5a0462b90e2002237b09568a421486101c4fd868412860f880c30836⟩,
⟨3888,0xdd5eb2353619908003c81d40e807083601920bc05c028013209604381c40da02d,6,0x72813bb1ada2c183d687a6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5765,0x37579a4cbb87f02000f207603a01c20d806482e014009904382000c204101f00e0060020,9,0x58a22b6168074586020c0e31bca7b9681⟩,
⟨5765,0xdd5e7472ee19908003841b00c905e02e014009904382000e206d03501a40cc06102080dc060020,22,0x72c8f300b8a1e142eb168518f631f06478cf418de5974b300c5711603320b3716692cc45910acc165a⟩,
⟨5767,0xdebe6eb2ee0d805e02ec1700b1050026412c09004001b008203701800b4040005,13,0x10130b8a16282eb00740c040bd409207a029ee5974458165a⟩,
⟨903,0x1babce886642000e106c03381820b1050026410e08003881bc0d4061028010406e03001600a0040010,16,0x19ac0e1c5a206070f9a1e143658c6f2cd0290c45816692cc448403858c57⟩,
⟨903,0x1babce886642000e106c03241820b1050026412008704001c40d406903301840a004101b80c0050010,27,0x17142eb0e590c045a1c3d0038710105a14b2d03a229ee5548b408011116040c8908070b14844388b300c571d3c57a0acd0cc8⟩,
⟨5765,0x6eaf4859d10cc84001d40e106c03241820bc058828013208703881b40d406903300a002200f,21,0xe88277635b458307ad0f4c1b2c1a70b4418f631f064790e22cdc59a4b31159c1d3c57a0acd0cc8⟩,
⟨903,0xdd5e74433210007083601920c1058828013209004382000e206a03481980c205002080dc060028,21,0xb70f401b2c1ae88082d0a01f41c38c6f29525548b409668002240c8908070b14844388b300c57⟩,
⟨903,0x6eaf3a219908003841b00c906082c4140099048021c10007103501a40c205002080dc060028,45,0x13130c0e31903c293651e383cc075b0eb71cbc3c448e2943c290833d066b0d3b0fee32a8659838718de5548b408dec11603320b3716692cc440c8908070b14844388b300c572b2e5910acc15be2bd05668b1d959b⟩,
⟨903,0x37579d10cc84001c20d806483041620a004c824010e08003881a80d206102080dc060028,25,0xe5027761fac66b14861cc02b8c5a20f31161e2d2c5c003871d3c57a0acd0c6f21c437b05210cc80e16315cb349662⟩,
⟨903,0x1babce884001c20d806483041620a004c824010e08003881a80d206102080dc060028,43,0x1e1405c099b0c0e35b498293641cfa37887960f342bd25910aed15c02b7e56f01d10f111d1439787301085210e39a47340efd1c900e1c81912100e1631bca7b96812cc0315c87100111bd829084580cc8⟩,
⟨903,0x1bab12503601820a004c821c1000710350184090037,51,0x3f0092f0fac26263a2074591591ace42146b6858c1336168085c036d00fa0f0820196442b485604ad483a22b385660acb965a232c59701c394351cf233204a188b018de52a4a7b968121c400446f612ad1484290c20389fb0d080f880c30836⟩,
⟨2027,0xd3767441b00c906082f81620a004c821c06c028,9,0x15c72b2e2a447420eaf2420228438590e2⟩,
⟨2063,0xdd5e9bb3a024a0cc84001d40d806483041500a004c821c10007103501a00a003601800a0040011,47,0x34c44a6915b195c35b4639058c0f5a1ea404d06c717b022d8509094c12a434ec4078c5e1cb459a436c070d2986557c87109fb1bd850d4453965c06da56a4acb96442b3058ecacd8cf40ff60d743ff155200fa52a4b408011⟩,
⟨2371,0x13308741d40e106482f816e0a9050026412c087,4,0x244e395873d95c7⟩,
⟨2371,0xdd5eb2348419908003a81c20d806482f81780bb05c02a414009904b021c0e206d035019806c02e,11,0x3cc09138c7b0f521dc04a188a72b2e59b8b348881⟩,
⟨2371,0x3757ac8d21674033210007503841b00c905f02f01760b8054828013208703881b40d406601b00b802200f,20,0x1e1e35b45830c7b16881eb43d307a906981dc02e38e5a1cb239804a18dec2b3859b8b348881⟩,
⟨2063,0x1bab12506641b00c9060828013209004382000e206a034018406c030,47,0x2cf4764938227982d106b88b55195a250cb3488811eee20389029201101e0d7467d07fe0ff631bcaa9166821c437e09568a42286a229c1b6807d29525a0420183c207445968b2e07eb0d08290c2038c5713f60044afb9597⟩,
⟨2006,0x1bab12506641b00c906082a0140099048021c100071035018406c030,47,0x4f849aa117c287831747050ea70b84171c1a60b442d063968b3487d60db01c346378dec255a29081b6807d29525a0420183c207445968b2e07eb0d08290c2038c5713f60044ad495c72b2e3a78664080f286a229caf4159a⟩,
⟨2006,0xdd589283320d80648304140099048021c100071035018406c030,52,0x5ae03542c6006e20263f9872c87700b8e0d381a60b442cd222987bb880e1cf6481490087d61d3c332040795e82b525668acb8c6f298659a08710df8255a2908a1a88a706da01f4a54968108060f081d1165a2cb81fac3420a43080e315c4fd8011⟩,
⟨903,0xdd589281b00c1050026410e08003881a80c2048,72,0x290444189f296472c904f28989919519e8305058300b70ee02d1016b806d0134043c2d00d6d113420381a5034c2cd21630b4212052402171c4530e5b210e424c846844f0968165c7340e841dfa39203eb007d0784100c1d1165a2cb81faca1a88a7070e1a105218a42255a101c1f10dec00221468a5494c329ee5a04b340c5721c420d84fd8186⟩,
⟨994,0x9401a008203701800a402200a,6,0xf1825e000016b405a88b0⟩,
⟨1031,0x33a212807c01c408203701800a402200a,5,0xc7e0ec01d703b303e2⟩,
⟨1431,0xce888b03f012808003a81b00b805b81c408203701800a402200a,8,0x25b85100a0412ef25e8332020383e2⟩,
⟨1668,0x33759770cc05001b00b805b8280132088040010406e030,5,0xe8a210a42ac77a8efd⟩,
⟨1431,0x37579d1ca489284581f80cc03601920b805b8280132080038818406e030,20,0xc320f082cb840707421c2c79f8f4a0d0831bca6e94f72d020b48b2d965d2cc0315c4fd9659⟩,
⟨1668,0x1babce888b03f00e106c03241820b8038818408203701800a402200a,19,0x35c4464145b0c0e5100a46940825c84bd09790cc80fba101c1f103c218de5374b4088b0⟩,
⟨1668,0xdd5e7444940d8064830414009904302000e206a03080dc060029,65,0xc031ac04eec8818b060ad00c64190041405c630509239197209e460431507df1ae225703c289c20fba17ec2fa859b0b3216802c50e8a210a423c846844f2046416479f83a10d0831bca6194f72d020b48b2d965d2cc059a46cc8d7f2c30596445809fb286a4b0c2cb95981afc58f06c10d811b063e8c62b90e2⟩,
⟨1431,0x6eaf3a224a06c03241820a004c8218100071035018406e030,52,0x1fda0db416b832c061a100c1d09048231246043c289c21ae21f7430105fc0b3216802c50e8a210a423c2278ef51e941bbc34214352586165c45814a9298653dcb40965b2cba598087109fb1b0258f06c116591b0656acaea8d7f2b3035f87d18c57⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨9,0x1babce8e68c33c10107083601820b705002640e206102080c0052011,29,0x9061a426417a90ab0f5a02e434485c50eec17844cd87c912e8181c6b68d7118d84cf499f0a490a345a04b2e966018ae438839e83c2⟩,
⟨1668,0x1bd70340140082030014808002200a,9,0x1ce04bc081000005ad016a52a4a6e873d⟩,
⟨9,0x1babd63e74734622c0fc06781c20d8064830416e0a004c81c40d406102080c0052011,19,0x4b70a20140825c831ec63f07600eb81d98664068400120f082018c6f2d020b4862b90e2⟩,
⟨2006,0xdeb88a03c01b60cc04001fe0e106c034017c0b805b82c814009904401a007803801b00c005a029010007402800a,16,0x232e3050a0d02e31e0601d0a408000113007103620671049c530ca6e8689⟩,
⟨9,0xdd5eb1f3a394911608a03f01e00db06783300e106c03241820a004c81c40d406102080d8060029,42,0x63f12f20ec01d703b30cc80fac4cf86b887760bc217342ed89c20b36168032c85c50b1442ac8429093211a113c77e902320b23cfc1d080090e7a53dcb4082d22cb65974b3010e22cb459644508c57⟩,
⟨2027,0xdd5eb1c4942300d406602020ea07083601920c1054828013208003881a80a0030,14,0x63d8cad0fec1ff89148cc81ae23c0899e933e255a5548b408f4a⟩,
⟨2062,0x1c00d404001820bc05c02dc1600a9052028012e088,3,0x42e87881189⟩,
⟨2063,0xdebe9bb3a205002080fc07402000f8074028011,8,0x6a80b6c196030d0eec1734a5494c3⟩,
⟨2177,0x6eac4501fe0cc04001b00be05d82e016e0a004c82200e206f01f00bc04001f,15,0x3c0c983948126464c8860f03301ae20d743e914ca2d02127077e8cfa⟩,
⟨2177,0x6eaf4dd9d111407f83f8198080036017c0bb05c02dc14009904402000e206802800f8078030010007c03a011,19,0x4c4c60a0d6d05c61eb41868776110233d03ff07fb29865548b40844f2126423c77a8988⟩,
⟨2063,0x6eaf3a224a06c03241820a004c82181000710350184060011,76,0x220a44aca0c919727944e085a213e72ce6352c6bc0cc8110225481d40602101e26209080a43101c1fac2018c6f299453dcb4096482c9c5754adb15bc093842b8227908d211e423084385c52cb419648558efd114216802c510851dea3d283778009286a229c2cb95c82b5635fcb1e16181b0436006c0966e2cd2366487115981afc59646c18fa32cba598062b89fb⟩,
⟨9,0x37579d112503601920c1050026410c08003881a80c2030,53,0x2ec0fd60ca84070edd209041641d0880f0b40162832c90852118423c8558ef51dfa3d283778009286a228445385972b785660ae415d52b565638b2c963c2c3036006c08d7e1afe360c6c10fa318de530cb40965b2cba598062b90e213f659b8b348d99⟩,
⟨1431,0x6eaf58e21d08083841ac0d4060822c10006102080f006001f,19,0x352c4a913e70c04441c2f08fa11ae231ac636133d267c4cf0a7b96811f283e7c337163d⟩,
⟨2006,0x1bab07083601a00c1050026412208b0440218100071035018408203601800a403e01d,53,0xcda1a92321463d92f20ec01d703b30cc80fac35c43ba05e10b9a176c521858f0fbe1cf463794f72d020b486cd066e2b8e58e4b0b158f0b60113c8469093211e165c8438ef521c442b877e95992b1c22687ce0f9d18ae3e6c2d0158c1daa59b8b348d99⟩,
⟨1431,0x375624a06c03241820a004c824410c08003881a80c2030,46,0x40710480df81f582cb90872118423c85705a00b8e3bd477e84a41f22575cade95992b4856a4ac8158e2b1a563076a9059286a226845389171e7e146862b90e213f659b8b348d991f383e747cd8d832cb25968b2e0009⟩,
⟨2006,0xdebe9bb2ec08b04001a80a004101b80c0052011,16,0x55e078c34480000ee802901df94dd05a43e707ce8f9b116017eca7b866e⟩,
⟨2015,0x67404ce1990a003041400990458200082030,14,0x2eb058f0b8e12907c895a42b525660acb851a2cb84b0c45808a7⟩,
⟨2015,0xdebe9bb3a026706c03241820a004c822c10006a0280104060011,19,0x163c2eb058c0b8e42148558ef51dfa1f7c7a506fc0fac22c096188a729ee4388b2d165c⟩,
⟨2027,0x1babce806641c20a004582000e204101b80c0030011,21,0xfed2302171c6b885d6138417f01dc85a009485690ad495982b2e53dcb40965c1f283e1433708b0⟩,
⟨2027,0x1babce803841b00c9060828013209004582000e206a030810406e030,52,0x19e84c4c05b80aa2c88305000015aa05c6071c7f6830d2302171c3c80d710bac232c4e105fc077216802c61085211e424c2278ef50fd63d2837e07d60fba22c028d14a9298653dcb4082d218ae43887ca0f9c1f3a3e6c7c2866e08060e88b2d165c⟩,
⟨2063,0x37afa6ecbb0240116071035018408203601800a403e01d,16,0x61a071c3ba00000b9a176c71c059b0d081cf4a5494f705a419b820183a2⟩,
⟨2177,0x37579a2080838418209c04801840a0041018008003e00a,18,0x198032b03900000b4205ed0bc235b46b8933d267c52a4a6194ca2d0259641d1165a⟩,
⟨2371,0x1ac70cc84001d40e106c03241820b705802a4132078,9,0x12271e3c521069e95972b3856f8acd0f4a⟩,
⟨935,0x6f5f29008b02800f807603000f807402200a,8,0x39000001958094074e52a4a61866e⟩,
⟨3165,0xdd5ec8758f9480ff04001d40be05b81e00e206f035014007c030017808003e011,18,0x66d0ca41a924b7496f948126443078198032b1ae21f3c1ae87d229525328b408cfa⟩,
⟨3166,0x3757a6ecd106642000e106482f81780b7048021810007103501a00c204101f00c003e01d,43,0x59cc5830d4b15d85a1860a000005c6071c3d3030d0ee8317467a07fe0ff631bca5494c32aa43668b3716691b325924acb96442b3016c022489520c041680a7b866e074e100c1d10d832cb259681691681⟩,
⟨3165,0xdd5ec8758f9480ff04001d40be05b81e00e206a02800f806002f013008003e011,4,0x18ba0cf41a51681⟩,
⟨3431,0x3757b21d63e9bb2ec21d0fe040017c0bc05b82a414e09004581e00e206a030810407c030012007c03a014,29,0x1452262650f06b6809b19e816b060a000005ea0b8c0e3830d0ee831748f686c418de52a4a61866e2c9216801d38403074459641691681⟩,
⟨2371,0x1babd3766883320e106c03241820990480218100071035018408203e01b00c003e01d,60,0x1e164de85a2143c2ce652046a58898075047408e291cc09383c444458d67199031785218a421286254834884490c0431bca6514f721c43668b3716691b3222687ce0f9d1f36571cacb96442b3056f8af4159a2c76566c2d00f4a0df8203cb4088810b60100c1d1066e1b065964b2d02d2⟩,
⟨2371,0x1babce806641c20d8064830414009904802181000710350184082030,37,0x2db00a800001aa0202038e0cb018687740b9a176c4a185c709483e44ad215a92b30565c28d14a929865a04169066e08060e8844d07eb1f383e7462b8f9b1b065964b2d165c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨3166,0x6601b00c906082dc14009f04c822c10c036,16,0x1b2647e444b0892211a3d28adb95c920cc3bf4ad590ab22dc3e448710f9c⟩,
⟨3431,0x6f5f4dc0c904c822410c0710350184082036018008003e011,11,0x38e0000068403901bbc1020f4a055852a41690403⟩,
⟨3664,0x358e10007503241820be05e02e01600a90520280110078,7,0x52106a592272458574c7871189⟩,
⟨3664,0x3757ac7d3704001e80c906082f01700b705802a41480a004b822c110078038818408203e01d007c03a011,28,0x262633d060a0d6d016e026805c077400000d280e41644066056f02f68f101ae242e89680e5018de530ca65168105a419b824e05a0⟩,
⟨3705,0x8a43f01a80d306601e40ea06c03241700b7054828013208804301e00d4066,13,0xca419b447b46a48f111af048a06cd166e2cd236648460ef5⟩,
⟨3165,0x1babca406602000ea06c032417c0b805b82a414009904402180f0071035014007c030017807c02200a,25,0xd46290839e4b1c95ba2b801f3cb26164b2c9c0cf462e81c40000081003e834a29525a046cd166e2cd236643370d83⟩,
⟨3720,0x6b1c3f01000798360170078,2,0x6a31484⟩,
⟨2063,0x375624a06c03241820a004c8218100071035018407c030,84,0x160c3ee4b39943e1a9632cc6bc0e7927ca489c74415f42c7256e8ae016472c8c5914b219648262635b467a05a40b58305017a82e3061a1dd062e8a431ca0254834883a70c0431bca6194f72cdc59a46cc8f841f3e42b877e844f2126423c846108711020b482d006fc101e16308428ef51ace19b887105c718bc250c44d0f9c1f3a3e6c3f594350fbe100c1d1059713f65a046c196592cb459700048c57⟩,
⟨9,0x6eac4940d8060828013208003881a80c2048,41,0x35405b60cb018687740b9a176c407858c210a113c77a8d670b8e31784a1889a0fd650d43ef84030744165c3370f9b1f3a3e706c196592cb459700048387030c27eca5494c32d02315c8710836⟩,
⟨390,0x1a6ece8e5dc49612808083a81b00c906082f816e0a004c821c0e206a01b80c0058029,37,0x91e1b823a3863d8c7e0eb81d98664012c23902788353078f0f101dd8525966e2cd259886df941e221a59944b4898a26165660aeb959b1e0837b087116600e6819cc0918011⟩,
⟨903,0x3757a6ece8e5dc49610107503601920c105b828013e09904381c40d403c01b80c005200c,34,0x76493371c1406ac7040d6d1c1e3acc3d687bd05ea1e4c0c314dd2d020050b308969131458486df941e2616443472d15a92b2e3c106f610e22cc045b80918011⟩,
⟨903,0x1babd3767472ee24b07503601920c105b828013e09904381c40d403c01b80c005200c,19,0x1eb417a8d6d0f104c644f6838702465a0452580111314575cacd8f041bd84388b30116e⟩,
⟨1431,0x69bb3a20ea06c03041740b70548280132087,2,0x9080e6f⟩,
⟨2015,0xdd5e9bb3a397712583a81b00c906082dc14009904381c40d4037018008403c010,15,0xe1c18a853c0b8a0dbc28d0530149659685ff098a0e16165c9859660⟩,
⟨2027,0x3757a6ece8e5dc49610107503601920c105b828013c09904381c40d403e01b80c005800e,14,0x3e90d71067a4c9835301860ef45374b40965a0e16165c9859660⟩,
⟨2063,0x1bd7d3769033a224b11808743800ea06d03241820b7054028013a09904381c40d406601e00e806002d,33,0x2f500ee1e985830c7c1c9e4fd864e93e628783820b41900813c43acc34389670f7a1ebc3c990e2221a292c6f616612cd2598872d01230e1600448429147⟩,
⟨2027,0x1babd3767472ee24b07503601920c105b828013c09904381c40d403e01b80c005800e,22,0x6b887d225a00cf44f686a60fd61de8b408a4b2cb4575cacd8f041bd8438838585972616451c8989660⟩,
⟨2015,0x6eaf4dd9d1cbb892c1d40d8064830416e0a004c821c0e206a01b80c0042010,51,0x41e08a9135428a44f98a1e0e082d0640206b689e21d661e8834389670f7a203c3d787930fd6451c842913106a615142f907df0ce6048c38585972bae566cacb8f041cb45374b40853014960044b308dbf283c44346f610e212d226289859660⟩,
⟨2027,0x6eaf3a210106d03601920c105d02d814009b04c821c10007203881a80cc06101f00e807003001600a403c010,30,0x19e81930fa4269c6b88d34293e4d146e08e8e18ea31f863d875c0ecc332009606a50eec31bca6e95732d02315c00a00111bd859b8b349662⟩,
⟨2177,0x1babce8840418208003901c40d406102d00f006e03001680a404800c,19,0x24183b30c7e1ae24d109a30c721ada1ea43d682f518de557cb3716692cc419cca6e9681⟩,
⟨2371,0x6eaf3a210106d03601920c105d02d814009b04c821c10007203881a80c205a01e00e806e030014807802000c,18,0x9a28c7e1ae21d703b307c602581fac35287761102315c39a067302460044a6e9681⟩,
⟨3165,0x33a21f808003a81b00c905c028013208703881a40cc029,10,0x74712f218fc3a203ae0766199059b8b349662⟩,
⟨2371,0x6eaf3a397712583601920c105b028013208704001c40d406101e00dc06002900f005002000c,39,0x4c646b691930f5a45ac17a87bd0d4a1a983388c5d128610c83398734024631bca6e9681002259845ff0969131458f06df941e2616443487115d72b363bf472c85c52cc0315cb2d0dec⟩,
⟨3431,0x6eaf3a397712583601920c1050026410e08003881a80c2037018008403c010,35,0x352c1ca922c199039dc33492100e16250c77e8e59062a14f006a85c506de1468aaf96811a1643882980a4b002237b0b31165a17fc4c2ca0f098a2cc01f7c62b8c6f⟩,
⟨3664,0xdebe7441d40da06c03241740b6050026c13208703881a807c03701800a404c016,20,0x1b823a3863f0c7b1a681d703b30cc808ca04b0a750dec2cdc59a4b3107340ce6048c00894dd⟩,
⟨3705,0xdd5e7442020c104001c40d406102d00f006e03001680a4012005,7,0x2204219005000a85a040918734⟩,
⟨3851,0x37579d1cbb899849610106c03241820a004c821c100071035018407c03c01b80c005a029,42,0x5a389a7161234d003b8d7125c40bd497f93451d1c1eb46b78c7e18f61d783ae07661990093873c8c6f2ae659b8b34966217fc59086df941e2616598062b910d1bd8438839a067302460044a6e9681⟩,
⟨3855,0x125889038010007503681820bc05d02bc140099,6,0x93a89ed13b243888868a4b⟩,
⟨3664,0x6eaf3a397712588903800d806483041780b6050026410e08003881a80c203e01b80c0052016,38,0x3408c7e053c016848700411ae24d109a30d6d08d41e843d109a010ca3c2c78787bd0d4a1a9872806730e68048c63794dd29d45a0488680112cc250784b4898a2616598062b92c3⟩,
⟨2015,0x37579d1cbb892c1b00c9060828013208704001c40d406101b80c0042010,34,0x1ca8d4b2458332073b866924201c2c72815991c90451c7b29085226211fc2a285f21ace1f7c637955f2d02342c87105301f284434b31130b283c2628b300c57⟩,
⟨3431,0x34dd9d109400e806e030014807401a005,7,0x1a983bb024100e801400918734⟩,
⟨903,0x37579d1cbb892c1b00c906082dc14009904381c40d406101b80c004001e,29,0x186232616c817383871ace03548b705350b8a5374b408530221a292c008965a13141c2c2cb930b18de575cacd8f041bd84388b300c57⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨390,0x69bb3a397712584a01d40d8064830416e0a004f026410e07103500dc06002c,31,0x4b884938e8e030c31f863d8c5d0eb81d98664012c0d4c1de8b3716692cc45968b1e0dbf283c44346f610e20e6819cc09180110e16165c9859660⟩,
⟨390,0x1babce8e5dc4960d8064830416e0a004c821c0e206a03080dc060020,50,0x83c115226a851489f3143c1c105a0c80409e21d6635b434389670f7a1e8840787af0f2606188a39085226217c81c386730246575c385959b2b2e165c7820e5a18de5374b408a4b002259846df941e221a37b0871096913144c2cb300c57⟩,
⟨903,0x6eaf3a397712583601920c1050026410e08003881a80c203701800a403c010,32,0xebc31743b3012c0d4a16c82d089430ce6359c39a012318de5374b408a4b131458f06df941e261637b087101860fbe035429a910d0a60598062b8011⟩,
⟨903,0x37579d1cbb892c1b00c9060828013208704001c40d406101b80c003c010,25,0x3951a9648b06640e770cd2484038583871dfa39642e28c6f2abe5a0468590e21bd85988b2d130b283c2628b300c57⟩,
⟨2371,0xdd5e7472ee24b06c03241820b6050026410e08003881a80c203701800b005201f,41,0xd710fa44d1419e8c7e06a231743ae07661ca004b02e606a50ef431bc298165a131458f06df941e261637b07b28f94221a451cacc8e48210a44c42f9166018ae438839a067302460044a6e9681⟩,
⟨3851,0x1babce8e5dc4cc24b06c03241820a004c821c100071035018407803701800b405201f,37,0xc7e268a1d703b30d71049c175c73c8f0b17fc1cd0339812300225374b408f0f0f7a1e4cb308969131456647241085228e3d9489885f221c43e50886941e2616598062b8c6f⟩,
⟨3888,0x37af9d107c02000e806c034019808803701800a4048017,8,0x129a31f824486810ce25374aaf8734⟩,
⟨2371,0x6eaf3a397712583601920c105b028013208704001c40d406101b80c005201f,43,0x1d783b30f301ca001682eb80411ae24d109a30d6d13401e843d10f0b1e1e1ef43c989430ce6048c63794dd2d020044b30941e12d2262898592c31eca3e5088691472b32392084291310be4598062b90e2⟩,
⟨390,0x1babce8e5dc4960d8064830414009904382000e206a03080dc060010,27,0xe546a5922c199039dc33492100e16250c7241085226217c81c381860fbe31bcaaf96811a164388b31130b283c2628b300c57⟩,
⟨903,0x6eac4cc24b0fd04041f20da06082e8100071034018406002f,9,0x7fe0fa42dd06b892ff268a4d10aa91681⟩,
⟨917,0x3757ac8d4d88741ce0c905f02e016e09f04b022010e080038818407c036,12,0x134e2d1069a0e101ae22250b41887e1d6a55ccb4095c7⟩,
⟨917,0xdd5ed3b591a9b10e83c81b00c905f02e016e0a004f826410e08003881a00c203e01b00c005e029,18,0x7648b441c0e2d2c5c0036d0ffc0cf83e78ca4072a31bcaa916811bd859c4b370e5a⟩,
⟨2015,0x1babd4d88741f00f206d03601920be05c02dc14009f04c821c10007803881a80d006102e016806c03001780a4042014,32,0x173e3bfc764843b160c2d1032d0b0f16962e0002d09590ffc090809607ca0d620e5466d0bef2ce635246a58c6f29ba5548b408dec2cdc39680918011⟩,
⟨2015,0xdd5ea6c49621d08083681b00c906082e816e0a004f826410e08003881a80d006102e016806c03001780a4042014,25,0xbcb0cb434d03ff08940d641b1009807df070e5374aa9155f2d020044b210dbf221a37b08710e5a22dc3a9cae388a7⟩,
⟨2015,0x37579d112588743800da06c03241820ba050027c13208704001c40d406102e016807403601800b0042014,40,0x26a846e49f3143c25ae4b709710e8e18fc1d803ae076619901f7c92f11c813c4464c3c787880eec292cb3496621b7e44346f610e22cca25a4385859718de45b8753886b2cc2315cae388a7⟩,
⟨2015,0xdd5e74449621d0e003681b00c906082e814009f04c821c10007103501840b403a01b00c004201d,39,0x4cdc8c98ec9263206ac7040e0a1ada383c75987ad0f7a0bd43c987df062a14f029e96810a6000504b496121b7e44346f610e21cb456a4091870b0b2e31bc8b7086b2cc2315c06a8011⟩,
⟨2371,0xdd5ea6c43a0f807903681b00c905f02e016e0a004f826410e08003c01c40d4068030816806c03001780a404001d,34,0x5cf8eff1d9216985830b4405c62c3c5a58b8000a025403ff024202581f28358839519b42fbcb398d491a9631bca6194dd2aa45a046f6166e1cb4048c06a8011⟩,
⟨2371,0x6eaf53624b10e84041b40d806483041740b7050027c13208704001c40d4068030816806c03001780a404001d,29,0xbd4193c2f2c4a68d3411281a9c362073e0260250c1c38c6f29ba557cb408c6d002259b8b210dbf221a37b08710e5a22dc3a9cae388a7⟩,
⟨2371,0xdd5e74449621d0e003681b00c906082e814009f04c821c10007103501840b403a01b00c005801d,47,0x373c9f30b0625ae01d497102e31d1c4d142d085ac18fc1d783b0075c0ecc2810664094323261e203bb14c32d0231b4b3496622bd458486df910d1bd84388385859718de56a48b70ea710d6598462b95c7114e035400887df⟩,
⟨2015,0x1babce8e5dc4960d8064830414009904382000e206a03080d806001e,53,0x142d26884d187051683112835b48c98e0f1d661eb417387bd05ea01d02d8879312861f7c06a916e0a6a1714b408530149659685ff09692c6c36fca0f110d1cb456a4ae395972bae566c7820dec21c4048c385859710d62628b30930b2cc031bc62b8011⟩,
⟨2371,0xdd5eb1c4cc24b08083e41b40d806483041740a004c821c10007103501980c205e01f00c005e029,19,0x37047470d3418f626bc3e9075c199035c41c3934518de55ccb4096421b7e44346f610e2⟩,
⟨3591,0x37561b607382f81700b704b021c10007102f00f806c02f,9,0x9af0fa435c469a087e112855ccb408eb5⟩,
⟨914,0x1babce8892c33210107c03041780b7050027813208704001e00e206803301840bc03e01b00c005e010,34,0x1c90b061a6833d058789af10201ff83e90d71264c4a80703943c193a5210b398c7e1a9631bcaa915732d02598062b90e2149659b8b3496621cb4571cacb87d3⟩,
⟨3664,0xdd5e74449619908083e01820bc05b828013c09904382000e206a03401980c205e01f00d806002f01600a4042010,20,0x2a8031cc3c50d2c1932250032d0b0f10201ff84a606b20e7c04c01c914dd2aa4557cb408011⟩,
⟨3664,0x6eaf3a224b0cc84041f00c105e02dc14009e04c821c10007103501980c205e01f00d806002f01600a4042010,4,0x18fc1d703b30e50⟩,
⟨3664,0x6eaf3a397712584041b00c9060828013208704001c40d406101800b0042010,32,0x1ca0250cb3716692cc450784538f041bd843888a391310a8c0cf81a996810e16165c435898a2cc24c2cb300c6f0ef459682f90c570a8a1f7c0c30530⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3664,0x37579d1cbb892c1b00c9060828013208704001c40d406101800b0042010,66,0x69d87532ce62c188a792ff0cb42dd05878d190ffc26c03e90d711f584b407eb89ed18ba2764728033e0a8c0d4c2a295522ae65a042980a4b2cd25988b1e16421b7e507888688a72b321c2c2cb8c6f2b485660aeb959b1e0821acb308dec21c442148a391310ef459682f907df030c1e3cb32896913144c2cb300c57⟩,
⟨903,0x3757ac7133092c2020f906d03601920c105d028013208704001c40d406101800bc05201f,12,0x128617382f687601ae20e1c9a296421b7e44346f610e2⟩,
⟨914,0xdd5e74449619908083e01820bc05b828013208704001e00e2068033018407c03601800bc03e010,19,0x21f89680d71287817b464e9484072431f86a58c6f21c459b8b3496621cb4571cacb85f2⟩,
⟨2371,0x37561c00db06702020fb06082f81700b7056829814009d04b02501000790340100070036,8,0x285425387d60d341fae22504f11147⟩,
⟨2371,0x1babd4d892c4001c00db06702020f806082e016e0ad050027412c09404001e40e206a03401840b403601800bc052005,24,0x101a59cc5830fd31f5850a8a1a132612862dd058787fe0d641b1039f013029ba5548b408d0b18da292c4539147⟩,
⟨914,0x37579d112586642020f806c03241820bc05b828013208704001e00e206803080f806c03001780a403e010,25,0xf1c03563b245a20b8006ac0db43ff033e0f9e0e4863795522d0200500088dec1cb4565cb3994841a9659b8b349662⟩,
⟨914,0x6eaf3a397712584041b00c9060828013208704001c40d406803080c0058010,63,0x3b2459e887b168851eca19949016e82d2c5c00d710ffc17383e509c2072459cc6a589432aa45a040088bfe2bf8594c6df910d1cb4571cacb95a42b30575cacd8f041bd84388842914722621e3cb328969070e1de8b2d05f20fbe1c2c2cb886b1314598463788a7030c5078985966018ae59b8b349662⟩,
⟨903,0x37579d1cbb892c2020d8064830414009904382000e206a03080c0058010,25,0xc7e0ec01d703b30392070e59b8b349662283c229c385859710d62628b30930b2cc031bc3bd165a0be41f7c0c30c57⟩,
⟨903,0x1babce8e5dc4960d8064830414009904382000e206a03080c0058010,57,0xd3b17a659cc583114f25fe2dd0587863a0c7817b460a0d711f584b407eb89ed13b20e1c728078f18de54e4b408c6d149659a4b310bfe2c7859086df941e221a59944b4930b114e5664ad215982bae566c782086b131459846f610e2210a451c89885f20fbe0618b300c57⟩,
⟨390,0xdd5e7472ee24b06c03241820a004c821c1000710350184060010,61,0x12ff292045489d790782786393c9aa0ec927cc50f00d58e082d064af08040892112827887878eb30d0e259c3de87af0f260e1c8a39085226217c83ef81232bae571c38595992b36565c2cb8f041cb421ac45381862c8425a46df898a283c4c2c637966018ae43888868a4b002800446f61661⟩,
⟨903,0xdd5ea6c1f80e006e83681b00cc064830416e0b0050026412208704001c40d4066030810007601b,15,0x154463e13f713204eb06b68c6f2ad85a046f616092b303a104b80c14⟩,
⟨903,0x1babd4d892c2020d806483041740b7050026412208704001c40d406101d80dc060029,54,0x38c8d4b28b451409f393e122a44d101c38fac1f884214750110e224e389c4c494662cc0315c2980c6d2cdc5674b0715a40ce6048c00894dd2d0236c4993116e124e3df44f10dad1ebe563cacd15812b3037b0acb90e21496575cacd8f94221a56647420c6f⟩,
⟨903,0x1babce8892c2020d806483041740b7050026412208704001c40d406101b80c0058029,37,0xb1e06062c603af0b73160c36bc02d00500ecc2810664024102581a983bb03871ebe31bca8b0c571f2844346f616692cc4565cac795e82b343a1039a067302460044a6e9681⟩,
⟨903,0xdd5e74449610106c03241820b7050026412208704001c40d406101b80c0058029,38,0x4d387c61a6835c497113451d1c31f863d8b441c8a1d703b30a04199004b03530776261026201c386730e68048c63794dd2ae65a0462b90e2002259b8b3496622b3857a0acd0e84⟩,
⟨914,0x1a6ece8892c1d40d806082dc140099048821c050010,3,0x39bc1c6870b⟩,
⟨1361,0x49619908003a81820b80500244110087,14,0x6d689d71ebe46485258f94221a565cac095982b1e5668aeb959b⟩,
⟨2015,0xd3767444cc24b112087438019c0c806302020ea06483041740b70500264122087,21,0xfac28543f1084292ff221c3df48b71326225e27886d60dad1ebe43885258f94221a37b0ace963d⟩,
⟨2015,0x1a6ece8892c1d40d8064830416e0a004c824410e036,28,0x27864ebc82c10571e38520475b888622482a4496507df114e4434acc95c72b2e5604ad215982b1e5668aeb959b0aa23a106f610e2⟩,
⟨2371,0x43a1c00c806301d40c105f02e01600a0048822010e040,2,0x4f10dad⟩,
⟨2177,0x3757a6ece8892c2020c906082ec100071035018406e03001680a403c005,14,0x44084321ace03542d8857329ba5a0452581230e681e7c5fe1660⟩,
⟨608,0x1babce8899c39010107c83601920c1048821c10007103501840b403701800b405201f,26,0x5a209a71c8a1b0c664024104c0093873c85d70f4435c46b69345268855cc685966e2cd2598839a067329ba5a040918011⟩,
⟨3431,0x1babce8899c2020f806082000e206a03401840b403701800b4052005,16,0x18fc1a044a687a1134039e402d06c3049c19c4aaf87340ce65374b408123⟩,
⟨608,0xdd5e7444960d8064830416e0a004c821c1000710350184060010,41,0xc7e0eb81d986b3826011022ff07af894312ce1ebc3cf8673070e24a03ef855102460e48aeb95e82b1e5604acd959a2b30565c7420c6f29ba5a04b300c5721c4292c7ca110d002237b01d10186⟩,
⟨903,0xdd5e74449619908083601920c105d028013208704001c40d406101800b0052010,41,0x115d0be41f4c3f587760aac34646a91326138444bc4a18dac2bae563cac08f5f2b9a566cacd15982b2e31bc871053014963e508868dec0744061896187340ce6048c00894dd2d0222841300c57⟩,
⟨914,0x6eaf4dd9d108083601920c606082e816c0a0048823811008003881a80c203a01800b0052005,31,0x20203e90b1e161e35c458313451dcc31f863d875e20961d703b30a04248e04b03e986a50eec31bcaa9166e2cd2598839a067302465374b4088a1⟩,
⟨903,0x6eaf3a224b08083601920c105d028013208704001c40d406101800b0052010,21,0x58c0ef415003e403921c1c396473010851dfa39201c38c5721c414c088680111bd80e880c30260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨903,0x37579d112584041b00c9060828013208704001c40d406101800b0052010,54,0xace0dc92bd420242e28e45134e0d589e18b4716122c78404033d0fa41f186b8934518fc1d783ae0766199004b05ba06a50eec44902b2130813100e1c3398734024631bca6e95522ae65a04b300530221a00446f6166e2cd259881d10186258622841300c57⟩,
⟨914,0xd3767444cc24b0cc83a81b00c905d02e01600a90500264122087,8,0x290436b0913958f0cd25668acb8dec⟩,
⟨2015,0x34dd9d1133092c1d40d80648304140099048821c050010,14,0x6d60df7225e50706df0392230c39d41c6870b21c43e508868dec⟩,
⟨2027,0x34dc24b04f027007602c,6,0x2c6077a0a801f20298110d⟩,
⟨903,0xdd5e7444960d8064830414009904382000e206a03080c0058010,35,0x3d7c8c611922bb058dcb1e0c5d02581a943f58e59210a423c77e8e480aa20e1c8710f94221a37b039a067302460044a6e968111421f7c96182600744061862b8c6f⟩,
⟨2177,0x1a6ece8892c33210107503601920c105d02d81580a80500264122087,38,0x8e991bd20f041b49f0948e1f9e421470412ff1fa247c4993112f29043b9c76c89431b5836b4aeb958f2b024ab8b1e959c2b365668acc159721c444345258dec2586413c7061247⟩,
⟨2177,0x37579d112584041b00c906082e816c0ac054028013209104381c40c2030,51,0x33d03f19312199050d07988ee620ae3910b2915e72c885768ac7958e2b1a36b05ba112f2256507088713262b3a27887708ee01cbc39647301085210e423c8498efd1c902204706104f248e31bc6858c5721c444346368a4b1bd85990b3092c3⟩,
⟨3431,0xdd5e7442020c104001c40d406803081680a003701800b4052005,9,0x7a11cf21fec12714dd2aa45a040918734⟩,
⟨2177,0xdd5e74449610106c03241820a004c821c1000710350184060010,38,0x5a38b0916ae01dc6b882f510104d143d107ad18fc1d783ae07661ace2dd08920bfc11025548b30110d0edc19cc091801129ba5a0445087df258609801d1018618ae31bc3d78387⟩,
⟨3431,0x1a6ed1f84001780b805802b014009c0488238110040,2,0x77009e4⟩,
⟨390,0x6eaf3a224b06c03241820a004c821c1000710350184060010,41,0x11ff1e6a4bd0a2d14502c72586c9f095d52ba646489841247209e359c7070e5b1cc04214843908f1dfa39202a888810f5e0e1c3b707df258609801d1018618de342c62b90e2149637b0b321661⟩,
⟨608,0x6eaf3a226712584041b00c906082e816e0a004c821c100071035018406002c,48,0x1d923ccc5a213e12878269c96b92dc1ae237049a28e8e131231f863d87760eb81d985020cc80d741a9836180ab01581cd005788a729ba55ccb409660221a37b0b3716692cc40618acb95e82b343a10091870b0b2e31bc62b8011⟩,
⟨903,0x6eac4cc24b0fd04041f20da06082e810007a03881a00a0030,11,0x2c245a38b1e0fea35546b6934526881fecaa91681⟩,
⟨2015,0x37579d1133092c3f410106d030417408003d01c40d005001800a4022005,17,0xb470fea2bac9a307f30fec31f81c386bf04841ff805894dd2aa45a040918052⟩,
⟨2015,0x6eaf3a226612584041b00c906082e816e0a004c821c1000710350184076030,45,0xec91e662d109f0943c134e4b5c96e0d341ae237049a28e8e18fc31ec3b0075c0ecc281066407df0aac15404c495732d025980298110d002237b0b3716692cc4100c0c3163d2b2e57a0acd0e840e16165c6378c57⟩,
⟨2177,0x1babce8899849619908083601920c105f82e814009904382000e206a03080c005e029,35,0x269c69a0b4725e22c247470b1e1adc31f863d875e0ec01d703b30cc810101ff83e90d71264c270863795522ae65a04871166e2cd2598820181862c7a565cb1d959b⟩,
⟨3431,0x37ae08003881a00a003001780a4048008,5,0x6b204841ff8a6e9552⟩,
⟨608,0x37579d112584041b00c906082e816e0a004c821c100071035018406002c,53,0xb0626a22c788dc880828781f4896e0d7125e24d147470c7e18f61d783b0075c0ecc28106640d6724bc47204f10881248e1f4c3c407760fbe098002901230e16165c63795522d02315c8710a4b002259b8b34966208060618acb959c2c76575cacd8e84⟩,
⟨608,0x1babce8892c2020d8064830416e0a004c821c100071035018406002c,57,0x131219e84d8440414341e581f4896e0ecd1ae2378484e0e52238a47586e8122729024278757901a0eec461889212b425944c0492f927c13100980b2895d72bd05710adf16442b8e5664acd959a2b30565c7420e5a18de5548b408d0b18ae43888868c6d1bd810242018186⟩,
⟨2015,0x37579d112584041b00c906082e814009904382000e206a03080c0058029,49,0xf2f1d924ebc5a20b47134e34d09788d7125fe5908b1e15ea1d1c4d146b78dbf18fc31ec3af08bd13121d703b30a0419901a9405580ac0e6802bc0918c6f29ba55ccb40966021c444340088dec2cdc59a4b310186258622841300c57⟩,
⟨2177,0xd36e6e849617807803601920c105d02c01520a004c821c10006a0308120076037,24,0x17482e4047d08f21a9650149fb8cc8153239cc3348e7717e036f82a9098918de43882980f94221a37b0b371669⟩,
⟨2015,0xdd5e7442020d806483041740a004c821c100071035018409002c,38,0x8ae95cd1cb256ec77e8f1f0cd233203ff07d21ae24c984f107d30f101dd84408e7524201c2c3ef8c6f2aa4557cb408d0b2cc043885258dec2cc4100c0c308a104c0002441b0c57⟩,
⟨3664,0x34dd9d109402d807403001600a4022005,6,0x15786a50e68048c16908a1⟩,
⟨3705,0x337424b05d8184042011,3,0x15cc1de03b6⟩,
⟨608,0x6eaf3a210106c03241820a004c821c100071035018409002c,51,0x4b84487090a1a301a704a808651ae20b8c9a30b1b1ada2c249d78c8f013803540368b4710101ff82b9835c069c0d741ad034a00fa39e47280776224826203ef88a125860980a5494c329ba53a8aa916812cc0315c8868011080606180048836⟩,
⟨2015,0x1babd63892c2000ea06c03241820b7050026410e08003d01c40d406802800c0052011,28,0xfea4b405a389ed15d64c643f987f6031e229c69087341a7602ac05894dd2aa45a048710a4b002858ecaeb959b1d08048c0290011⟩,
⟨3814,0x19d10fc04001d40d806482e014009904381c40d2029,2,0x62e8760⟩,
⟨2015,0x1babd37674449610007503601920c105d02dc14009904382000e206a02800c0058011,19,0x15583bb07df1ace3b9802901232c761c2cacd85971d085a048710530002259b8b349662⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3851,0x69bb3a224b09404001d40d806482e81700b6050026410e07101800b0052011,14,0xb1e0c5d1b7e02ac4c48734015e39400919660221a00446f608a1⟩,
⟨2015,0x6eaf3a20d806483041740a004c821c100071035018409002c,23,0x1e208c608811cea48403858f0b11421f7c63794dd2abe5a04685966018ae4388b310403030c002441b0260⟩,
⟨608,0x37579d106c03241820a004c821c100071035018409002c,37,0x13e11e68332072d8e600ffc3bf41ae90872bce576cacc807d1ec45754ae987761cf2464898409880fbe0980a5495522d02598062b90e21f2844340088dec080606180048836⟩,
⟨65,0xdebe9bb3a224b08083f41b00c906082e816e0a004c821c0e206a03080c005a011,55,0x203c88706731c14225099b8ec927f614d070401ab2d060ed8804004103ea07ec4f100522bae58c4b07159d2b8e56a4385959c2b36565c75989670b2e3a1072d0c6f29525374b3010e20a60443452580141bd8100c037012400224c649a3134412d21e7c92387af⟩,
⟨2015,0x33a212808083a818207c03881a806e0300148090022005,6,0x3b3024a01561cd03398052⟩,
⟨2063,0xdd5e7444cc24b07f03e01d40e004001c40d406802800dc06002d,23,0x2f506390bf911f025304588aeb161231f85a38cad0f4c1ea43fa87fe0ff65548aaf96812cdc59a4b310d71⟩,
⟨65,0x1babce8892c2020d806483041740a004c821c100071035018406002d,47,0x4c489b20de2225e44ac84390931e583cd06df0e482c9057a8aef0e7a0dac19a46fb0cc8101e484038587df11424b0c020896918de537462b90e218da3e508868dec08061e7c3c9812426324d189a20d6d017206180089681⟩,
⟨2177,0xfe07c03601920be05c02dc1640a9050026411c087,11,0x4fec84f16832c62571c70415971d5e3a1072d0dec⟩,
⟨3888,0xce886642e00fe07c03a81b00c905b02a411008704001e00e206a03481980a0030,22,0x8f08cfa25803ac076688081bc632906478c9d19b431f865016712cdc59a4b310cc82c62565caf4159a⟩,
⟨4146,0xd646a6c4cc24b0e403e81d00d8064822010e04e,5,0xf2f1d924ebc5a20b47⟩,
⟨1457,0x37afa6ece8892c3320fe07c03601920bb05b02a411008704001fc0e206a03481980c205002000c005a014,33,0xc7217a810c82a105b10ae62d482ec103218f822c46480f3018de54e4aa915730a6031b4b3716692cc404900088bfc2cc0449088692c311423320af4159a⟩,
⟨1457,0xdebe9bb3a224b0cc83f81fa0f806c03241760b805b02a414009904382000fe07103501a40c205002000c005a014,24,0x26a246e48e2943c1d162c18a4216730f4c33d06a587f7195432cc2d8959c2b2e31bcaa90dec2cdc59a4b310cc8⟩,
⟨65,0xdd5e74449610106c03241820a004c821c100071035018406002d,48,0x1e6857a4aed0e7e2b7e56f07888e5e1cc0423077e8e480b62332040788a1258622043858054051c0db40fd807d1cf244848919308008235c49a2134618de52a4b300c5721c444346368a4b1bd8100c0370d6d017206180089681⟩,
⟨1457,0x34dd9d112584001b00c906082f016e0ac050026410e03a,7,0x575c8c9959b12ce3a10871110d⟩,
⟨2177,0xdebe74737424b08003601920ba05c0280132087038818406e030014809002200c,19,0x36fcb1e053418ba0ed805581f503f61cd0339805218de52a4a6e8530221a00446f60403⟩,
⟨2177,0xdebe9bb3a224b08003601920c105e02e814009904381c40c2037018009002200c,7,0x463073a92100e162204b3010e2⟩,
⟨65,0x1babce883601920c1050026410e08003881a80c2048,32,0xe1639fc147125003f6575073c91922610220445085b100824c646b680b9024801b83d7879f04c0100c0c314a92d02342cb300c5721c420d80048011⟩,
⟨390,0x37560fe067033010007103501a00b805a02800e807003001600a4014005,19,0xbf05718ada2cd2543c3bb82bd00b401403e9024e0fea1ff8a6e95162aa45a046b88123⟩,
⟨390,0x6eac46021d07f03781ba0da06c03381980c906302fc16e09904382000e206a02d014007403701800b005200a,14,0x9f313611e683cb066401861d401cd049380111bd85778af50c14⟩,
⟨608,0x7e82020fe07d83741b40ba,2,0xa1512ff⟩,
⟨390,0x37579d012584041b00c906082dc140099048821c100071035018406002c,60,0xd860cf42f407d20d8e06184538db404c038501b68c141db23eb07e21085221c171c6b88b80224e3df48b71326138440b07138db1128639bc6d68f5f18de5a041690c5718da292c7ca0bff131612c828d15992c2459086df942026184434871159d2b2e5604ad215982bae566c6e30dec⟩,
⟨1457,0x37af9d012586701780a004c824010006102800c0010005,15,0x8f884283550b1815d003681fb0a6031b403e83c929520e88b2d165c⟩,
⟨1512,0x1a6ed2003a81b00c105b828013208701d00b8058028,3,0x39bc36606c7⟩,
⟨390,0x1babce8092c2020d8064830416e0a004c821c100071035018406002c,60,0x10122e24b3709af0b4c26a0b348d710c74150836e9346183c27886b68e0a22dc02702e3857406b80d741a505e8051c16c41b6807d08060f246d283a2030c31bca5494c32a725548ab9968121c414c06368a4b00222ffcb2d165c12d24c3062b898b2b52565cad215982bae566c6e30dec⟩,
⟨2177,0x6eac1fc0ce06602000e407103501a00cc05001d00c005800a,12,0x15c61fccb348c780eee0af43e907f50ffc5548b408d71⟩,
⟨3888,0x6eac43a0fe07c03c81bc0da06c03381980c904c821c10007203881a80c205a02800f807403701800b005200a,25,0xd341d40269c5dd0b4611842fb8b3887d2190a0ae866d0c751a201d703b308810ce631bca6e95732d02048c0088d71⟩,
⟨3888,0x37579d012584041b00c9060828013209104382000e206a03080c0058029,63,0x33686428d100ec01d703b307fe0fa459c43da966e24ae59a43c808a610d63cc09a20d7125fe520868c8b80224e4c984e10db41aa440b07138db112863d7c63795522d020b486368a4b1f282ffc259051a12d2315c4c596122c8436fca10130c221a4388ace95972b025660aeb959b1b8c37b09618186⟩,
⟨3888,0x1babce8092c2020d8064830414009904382000e206a03080c0058029,14,0x2d88052080636941d10f302d020044b2d165c2b4856606e30dec⟩,
⟨2177,0x37560fe067033010007203881a80d005001d00c005800a,6,0x65688810ffc5548b408d71⟩,
⟨4146,0x1a9b0bf03e01c00ce06602000fe07203881b80d406903201840b404801f00dc050005,6,0x970890e1214269c0c008c2⟩,
⟨2177,0xdd584041b00c9060828013208704001c40d40610280120058010,59,0x1b608190c8f101059a43e9070d0d8e19a46640881268835c497f8d19264c27086da0d521c4e36c44a1838e074431bcaa915732d020b4862b8c6d149600445ff898b2cb45970259051a2c8436fca10130c221a4388ace95972b025660aeb959b1b8c37b096181861e6001040048836⟩,
⟨2308,0x1bd7d3769004960da06c03241820b6050026410e08003881a80d006102d014009003a01800b005000f,24,0x24ae1e403da886b120834787398d4b153239dc36606c70eee0ae81ae87fe18de5548aaf8d0b05a443887ca110d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3703,0x43a1ce0e507201d00de06d036019e0c905b02b8150096047022010e04e,10,0x59d91f823ce4e880d58f2f1d92005000895b5⟩,
⟨4146,0x6eaf34424b0cc84041fc0e806d03601920c105d02d81600a004c821c100071030814007403001600a002200f,48,0x1a2a20286a58d23290c59cc5a20e77268835b4b42111f1cb243408ae9669069c1f4892b870d0d8e1b4033489e218de530caa91681149659944b48c572bd457c0afe0dbf221a37b087115cd2b2e575cacd8da5081200441b68d71⟩,
⟨4502,0x1babce8092c2020fe06c03241820a004c821c10007103501a40c205001b80c0058011,55,0x33684880c8518f626bc4629344183c35b47f58e590138323cb3705c70ae82020b34834a0fa40d7036e82a30d984a808190d7118de530caa91573149650804b4930c18ae262cad49597030c3cc02d88da508125970ad215981b8c37b01b6808129525a040088cc8⟩,
⟨4919,0xdd5e9033a024b0e004041fe0c105c02800c202c014004401e005,14,0x1a505740d9802704f10d6d264c4d18a61968114963694204965c⟩,
⟨390,0x6eac2020d8064830414009904382000e206a030814009002c,31,0x48043c806d810d64658819133719902410040888129525a0487100112cb850805ff89692618315c4c595d72b3637186f601861e6001040048836⟩,
⟨390,0x375610106c03241820a004c821c100071035018409002c,14,0x816038e0744100c5c001861e6031bc62b883600125968b2e0041⟩,
⟨390,0x1bab06c03241820a004c821c100071035018409002c,67,0x34544050d3b1a465218b398b441cee447c72c8cc80b8e2410b34834e06940d743f606dd0d9848041470f7906da16c44f68f0f0102100c6d283a213b215440c30c6f29525548b40883614963e500088bff2cb459704b48c571316565cacc95ea2be057f0b1e0dbf28404c3088690e22b485660aeb959b1b8c01046f60009⟩,
⟨1457,0x19d012584041d40d806483041580a80500264122087,45,0x11bd26a841b483c148e09664bfca410db4210a382095712c31f9e3f448f88f7d264c3b6471389431c1836b47af8a4b2cb812c828d15992c8436fca1010e22b3a5604acc15d72b363ddc98615971b8c37b07ca110d⟩,
⟨2177,0x674049611008083601920c1050026410e07103080c005a029,13,0x1fb0806014803703c9074416c43b70c6f00225968b2e07af⟩,
⟨1457,0x375610106c03241820a004c821c1000710350184090010,35,0x52086da0e7325862a4873589430b620e381d10c6f18ae438852594202cb45970259130c0a34565cac095982bae566c6e30dec0f5e22040c30041001220d8a549681⟩,
⟨2308,0x89043a0fe07e83e01d40e006d03601920c105d02dc1580a004d826411c087,32,0x26a841e08a9143c27cc443895e108d25763fac84f13c127f63b2470401ab1d663df4b418e5a00280044b0916361b7e37b087115a92b8e56747bb8f94⟩,
⟨2706,0x13f099849617004001fc0f807103401740b405402800c005a01c,9,0xc892a5234642c10aeb0f4c1ea43ff07fb⟩,
⟨3691,0x13605b01fc0cc05a02a00f807a03701700a002c006,9,0xb8629a823d468c019f08d411844a80865⟩,
⟨2706,0x1bd7d3767404960fe07c03601920c105e02d81600a004c821c10007f03881a80c205001800b4050011,58,0x66d0910135e321463d8cb90f5202dc73596712cdc2314b3486d80e1a19a46640a9217462d1c31d063606a20d302f685950b8e45ac4e109e229d454e4aa9157321c414c06368a4b00282ffcaeb959b0f263ddc3d7930c2b2e37186f60f94221a31bc1e480b9010252a400892c3⟩,
⟨3699,0x3757a9b133092c46010107f03f41d40da06c03581920ba04c82000e206a034014006002d,22,0x83c1350210e523813013e6160c2c2463d8c7c168e32b43d307a90fea1ff83fd95522d0259086b8966e⟩,
⟨3703,0x1bd7d37038016c08003f81c40de06903081680a004001b80b405002000d804401e005,15,0x2e8c735863a0c6c0d442f683540b6402dc6548cb929d454e400a0793⟩,
⟨3888,0x1a9b11803f41d40e806d03601ac0c905c028013208703501980c804c,10,0x83c13b826a0421c74593e6160c31ec63e166e⟩,
⟨2177,0x37579d012584041b00c9060828013208704001c40d406102800c005a011,63,0x41e09dc1350210e3a2c5830705290859cc6a58caa1e601e983d488081cee3320739966e2cd2382036c06dd23de481454912c312080db4040955218ae14c06368a4b17fe262c6df942021c456647bb87af2618565c6e30dec1f284434637888129520f246d284092cb84d106b893461ada02e40089681⟩,
⟨2177,0x1babce8092c2020d8064830414009904382000e206a03080c005a011,2,0x2018881⟩,
⟨1457,0x1bab08083601920c1050026410e08003881a80c2048,6,0x44085b1106c00240208186⟩,
⟨65,0xdd583601920c1050026410e08003881a80c2048,23,0x369478785510b623ddc3d781862bae5664acd95971b8c5080986165c008237b063790e21f2844340048011⟩,
⟨390,0xdd5eb274dd9d112584041fc0c104001c40d4068030814006002c,19,0x2bac45387f3117215584b80c7c0eec2d1c65687d20fea35c463785302ce61ff8aa91681⟩,
⟨1457,0xdd5eb274dd9d1125840418208003881a80c205001800b0052005,15,0x1afc63e01300fec352c9a31345030c1ff85020c6f29ba5548b409673⟩,
⟨2177,0xdd5eb273a224b08083f81b00c105d028013208704001c40d406102800c0058010,31,0x45743e989430eec0e884c49180283c5640ac095cd1cfc56fcade15bb1ba833200c31660149652186f5859718de39d4908070b0b62004462b90e2⟩,
⟨2177,0x6eaf5939d112584041b00c105d028013208704001c40d406102800c0058010,34,0x5d885530f1024c86600d2c116227886b68d4b264c4d189a28881114239d42cb92100e1616c4aaf956c2d02315c871053014960044b398cdb1a2a52186918c6f⟩,
⟨2233,0x6eaf59224b080830410007103501840a203b,10,0x4538aeb117215584b805302ce62c3c5a38b4b⟩,
⟨2308,0x1ac912584a00fe07d03881b40d406102880c0052024,11,0x356c5758b74114e19cc63e0c9518de2c3c5a38b4b⟩,
⟨2371,0x1bd7d64838010007903881a80c205101800bc052005,14,0x32d0640114e24e040686a60d4e1cf809814dd2a7259cc5020c6f⟩,
⟨2706,0x3757ac9125840418208003881a80c205101800bc052005,17,0x8100fa424106b88d6d268a4d106a589431408048c63794dd2aa45a046369673⟩,
⟨2177,0x3757ac9ce8892c2020d806082e814009904382000e206a03080c0058010,32,0x1d30241c73f0560225e2bac5ba08a12586165c908070b15241dd845c8b47161e2d2c440955f2d02342c62b8530221a0044b398cdb1a2a52186918c6f⟩,
⟨3699,0xd3767444960f206c03041760a004c821c050010,9,0x11861cfe0e3438590e226100e889859660⟩,
⟨2177,0x1babd64e74449610106c030414009904382000e206a03080c0058010,9,0xa920b6239cc3bb09881102315c0089486⟩,
⟨3703,0xdd5eb274dd9d1125840418208003881a80d006102800dc06002c,14,0x6570c7c129c22c43fb0d4b268c4d140c307fe18de5548b409673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨3703,0x1babd64e74449610106c03041740a004c821c100071035018406002c,36,0x22ba27883e987880eec26248c015cd268a39f8add8d4b1ba833006640e77114239d42cb92102cc04388525967319b63454a430d2318de37ac38585b1080622040088c57⟩,
⟨2177,0xdd5eb273a224b08083601820a004c821c100071035018406002c,27,0x35b49a2009c1a9615cc405034a06ba01f43bb0e79131039dc201888118de52a4a6195522d02598062b80112ce63454a430d23⟩,
⟨3703,0xd64e6e849610007503601820a004c821c076010,11,0x4fa072d90871dfa39202a88de5074426284c490e2⟩,
⟨3888,0x1babd64892c2000ea06c02e814009904382000e206a02800c005e029,35,0x44bc5848dc2291a229ca2d87f30fec352c39a0b47194a31f0098012c1ae20ab03e687cf0d641f486b387fe1408048ca6e95522d024434008967319b63454a430d23⟩,
⟨4146,0xdd5eb274dd9d112584001d40d806082e814009904382000e206a02800e806002c,8,0x231839d4908070b1e601e203bb10e2⟩,
⟨4502,0xdd5eb274dd9d112584001d40d806082e014008003d01c40d405001800a4022005,32,0x23265760968163c0fea4bd45a392dc15d64c64a2108a1114e52343f987f6193a1cd06a5818f015602c40290a0402465374aa91681002859cca430d23⟩,
⟨4146,0x6eaf593a6ece8892c2000ea06c03041740a004c821c100071035014006002c,19,0x56646df09e11bd61b2c38591961cee15584c487c8206459a0b3010e20a6044345258011⟩,
⟨4146,0x3757ac9d37674449610007503601820a004c821c100071035014006002c,24,0x5583bf46b38e5b1408048c9f4070b210e566473f8f622baa1dd88c91308131040c8b4090e21f2844340089486⟩,
⟨4502,0x36a1ac9d3767f449623009404001fa0f906d036019a0c105e02640e206d01d00c0052024,13,0x10e010d64fa033993b819424c4c87e16482c7859cc67a148d⟩,
⟨4919,0x34dd9d112588c425010006d03601820ba050026410e06801d00c0058029,18,0x352916e04844438156108513da36fc7b195d82b4443885258f94221a1e200918011⟩,
⟨5765,0x6f5f5920ea03881bc0d405101800bc052005,12,0xd0201684ac8c7c048404b03e786b216f653740918a04⟩,
⟨2308,0x3757ac9ce8892c2000f906d036019a0c105d028013208703881b40d406102880c0058029,32,0x25be4bd443594510ce6323063e0d71192a24106b691962c784cdca6e968121c45984b398cdb1a2a521869187881cee100cb300c57024600445020c6f⟩,
⟨4919,0x66e8496100075036c1b00d0067830415a0a004c821c09c010,12,0x1cc03bf4599904b0aa237941d1112922585078871110d⟩,
⟨2308,0x6eaf5939d112583681b00cd06082e814009904382000e206a03080c0058029,19,0x24104080d4b2d0a250c50215522d0231b400896730eec39dc2019032110259806378c57⟩,
⟨2308,0x3757ac9ce8892c1b00cf06683041740a004c821c100071035018406002c,21,0x118c1cfe48403858904266e491c871148617002d2c3c407d30eec39dc2019032110259806378c57⟩,
⟨2177,0x6eaf53b9d112583601820a004c821c100071035018406002c,31,0x371c6a585511bca250caec03a21ce64648985930812081dd873b8b07168a100c5878b4b2064220463796812cc0315c8710c6d002259cca43166f⟩,
⟨2308,0xdd5eb242020ea06082000e206a034014006002d,11,0x35c4656934618f835b43d487ad0ffc1fecaa91681⟩,
⟨4146,0xdd5eb274dd9d112584041d40d8060828013208703881a80d202d,27,0xe886d21157283c375073b12101ce602e46b693441bd6352c3858cc014083320b40966021c40044b398cdb1a2a521869187af⟩,
⟨4919,0x1babd6484041f20ea06082000e206a03400c005a005,16,0xd02326863e0078195a0bd440807a20f5a35c46b6934526885548b408124⟩,
⟨2959,0x1ac9d37674449612806c033c19a0c1056028013208704001e40d406803080c0052010,24,0x2b1e3b9c7af8e122b34565c1d11247171e0ab05ff0bfc177c2ea4216880d0e7c31bcb3002d221c43e508869673⟩,
⟨4146,0x6eaf53b9d112584041b00c1050026410e08003881a80c2030,32,0xac0241457588a12586165c739870b171e352c99b8b07168a2d1c2018b0f169624108190c6f29ba557cb408d0b18ae14c00089673290c59bc3d78881⟩,
⟨4919,0xdd5eb244960ea04001c40d405001800b4052024,20,0x1abe2c245758b471ae2229c5aa8cad0ce631f06b687a60f521eb43ff07fb14085374aa91681⟩,
⟨5765,0x1a6ece884001b00c105d028013208702000e805c028,16,0x2b3656fc7240f10211e473c4f20e750da648404b490e22cc859846f5870b⟩,
⟨5765,0x1a6ece8892c2000f206c030414009904380e805c028,7,0x39fc8c913082d0a1c2c8710a4b⟩,
⟨5766,0xdebe69049610007c83c81d40da06c03041740af050026411008703600c005a010,17,0x7405ea16288a389a307443c3caeb85512b32566c6e38dbf21c444340920011⟩,
⟨5766,0x6f5f5939a412584001f20ea06d03601820ba057828013208703881bc0d405101800b4052010,17,0x68100f031f017a86bf12b22540121024e05585a185bd94dd290c04900088a04⟩,
⟨4502,0x3757ac9d37674449610007c83a81b40d806683041740a004c821c10007103500c005a010,35,0x27b44b395d810d64658339931918f835b43d487ad10205a18a6e95522d025974b3010e2221a292cb308cdb1a2a348c50213372d0a1e4c3cf94860248004492387af⟩,
⟨5766,0xcdd092c2000db06c030414009904381c40c2051,13,0xe5a1dfa4b0c2a88de516e80e88897941e18de43888868403⟩,
⟨2177,0xdd5e7441b00c1050026410e08003881a80c2048,40,0x1b8e15446f295d80744464898591962d0c352c5c78b07168a100c5878b4b266e2810b42903202481ebc3c9879f11025218b39966f1540598863794dd2d02598062b90e2106c00240088041⟩,
⟨2959,0x3757ac8d4de74049610106c03041780ad050026412208704001c40d406102800c005e029,46,0x69a0dc1134e47585a20fb220b83f245830b1e1ada4d106a48cda190a31ec67a07600eb81d9866408080ffc1f486b8932613842788aeb959b2b3040b06e3104b1bca31bcaa915732d0243888868a4b2ce259b89861420⟩,
⟨2959,0x1babd646a6f3a024b08083601820bc056828013208704001c40d406102800c005e029,14,0x36857403f60d28029008107920e885c794a92d020044b2d165c⟩,
⟨2959,0x6eaf59010106c030414009904382000e206a030814009002c,36,0xffc33203e90dd21ae256f8993159a13c436f873a8deb0dba1c345c787910f201f4cb3207772caa2a80b3795522d02438841b110d14962a88020930c2840262c4408009⟩,
⟨4146,0x6eaf64610106081c40de06801800bc052005,8,0x1a964d140980d710d641f48a6e9681⟩,
⟨4502,0x6eaf593a9dce8092c2020ea06c0304140099048821c10007103501a00a0030,30,0x58387f320b831f05a28cad0fea35c499309e21b5a40b0aeb95811ebe566cacc1597096437186f2851a21c4292c7ca110d26181ff8aa91681⟩,
⟨5765,0x1babd64e74049610107503601900c1050026410e08003881a80a004801800b005200a,24,0x3481cd012100ab00a40e888cb0aa029a61ddc15d10320ffc281009194dd2aa45a0400a001113165968b2e1673⟩,
⟨5766,0x1ac9d3605e01e00da06c03041740a004c821c10006a0308168074028,13,0x8a6120e39bc74c0e7e0dba1c34b398cdb1a2a348ca430c6f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1512,0xd64e9bb48024b0bc03c01b40d8060828013208704001a80c205a01d00b8058028,16,0x24ae1e403da886b120e3a6073f05e80d981b1cb398cdb1a2a348ca430c6f⟩,
⟨4502,0x6eaf593a9dce8092c2020d8060828013208704001c40d4068030814006002f,12,0x1020e881ae91960ffc31bca5495522d020044b2d165c⟩,
⟨5767,0x6a774dd9d012585f81b00cd060828013208704001fc0ec07103080bc050010,16,0x134e17385a285bc20b83f24259102c1bca0e381d10c6f0a344c30b2d165c⟩,
⟨2959,0x375610106c030414009904382000e206a030814009002c,47,0x15d01a5009c01025a1c5838b1e101220203e90d711ada4d149a20d4b198046582f40aa02d0c5a1466d8d151a465218b398b8f18de52a4a6195522abe55ccb408d0b05a420d8008804128402ffc4b4930c18ae262c4408009⟩,
⟨4140,0x33a024b06c030414009904381c40c2051,14,0xacb8f5f1b8c40b06f283a208062e006378f94221a4c30b2d165c⟩,
⟨4502,0x33a024b08003a81b00c10500264122087,4,0x1b8c15446f290e2⟩,
⟨5765,0xd36674049611008003a81b00c1050026410e05001800b004000f,21,0x9e12b321b746e3028e055807ec036857406941ddc8710a4b00224c30a10098b07444658b2d165c⟩,
⟨3888,0xdd5eb2449610007503601740a004c821c100071035014007403001600a402200a,16,0x348534c39a024205741ff805580521e60281009194dd2aa45a0400a0011⟩,
⟨1512,0xdd583601820a004c821c100071035018409002c,54,0x6df963c05584bbc0fd8c8c00da352c6478cc80ae8202840407fe06940d742f40f3019b6345469194862ce659bc550168501020f241d11196171e31bca5495522abe5a0468582d221c420d88868011008250805ff965a2cb825a49860c57131640b04408009⟩,
⟨2959,0x3757ac8d4de8fb3a024b08083a81b00c1057828013209104382000e206a02800c005a029,38,0x66d0c851a921d703b31344249e1fec3fb8d6d1f9e3f44ac087a10f44268c76c8ee72b3019dc2590dc61b7e383082a0de50a345548b4090e2221a59c4b37130c28401ebc0920011⟩,
⟨2959,0xdd5eb23537a3ece8092c2020d806082bc14009904382000e206a03080c005a029,13,0x1fb00a401b81e483a2171e31bca54968100225968b2e102c⟩,
⟨65,0x1babd6404041b00c1050026410e08003881a80c2048,60,0x120c31c86a48d1919b44d105758c7b190a35b45a38cad0f4c1ea43d687f51ae21ff83fd9326199027886e90dd32b7c566845312c31b7c39bc73a8deb0dba1c345c792482caa2a80b378c6f2aa4557cb4090e2106c443452596712cdc2a88020930c28402ffc4c5902c110200243d785e8⟩,
⟨65,0xdd584041b00c1050026410e08003881a80c2048,42,0x7060ed90e0612c81950e761bca0bd41c703a20f441eb405c8d6d2688352c6600cdb1a2a4cdc4820d23290c59cc0208c6f0a345a0462b90e2106c4c30a10165a2cb840b044080090f5e04902f40011⟩,
⟨65,0x6eac1b00c1050026410e08003881a80c2048,31,0x3c3caeb8f772b32566cacb8dc6055807ec03703c91b4a0e888cb00410f5e17a0816165a28404c30b2e0881002231bca549681106c3e508868009⟩,
⟨1512,0xcdd65dc4961c00df06602020d806483041780ae0568280132091,12,0x264c457485889e21e083bf48258f3f21c44434525930b⟩,
⟨2177,0x69bb2ee11004d814006002f010006c022008,9,0x6d0a6a00001a501c903f60810b3002d2⟩,
⟨2310,0x1a6e12584401b00c10500264120086030814006002c,37,0x11f71b283c08788120121181bbc7820ef5051c0ab0440866c0742596cb2e90e20a60565cadd8d922b6c35f83c7966512d24c2c3e987762cb859684c516591b063e508869660⟩,
⟨2959,0x1bab08083601820a004c82000e206a030814009002c,44,0x9500de45020f07030c59bc9930aa013c417a08258409120c31bc28d14a92d02438841b0a4b1b32565cae98d922b9e35fc3c4078f2cca25a498587d30eec5970b2d098a2cb2360c0208f94221a0024b300c57⟩,
⟨1512,0xdd584041b00c10500264100071035018409002c,58,0xf1033d00000db45490fa609500de43e90fc71e0e35c4583966f264c270855009e20bd0412c1d08403161e2e005c7851a2d020b48b2d965d21c420d85258d992b18565cae98d922b9e35fc3c4078f2cca25a498587d30eec5970b2d098a2cb2360c0208f94221a0024b300c57⟩,
⟨1512,0x6eac1b00c10500264100071035018409002c,30,0x20189060742412c4ec85e80f1e31bca5496812cb6597441b0a4b1afe5078b2e165a2cca25a4985898a2cb2360c0208f94221a0024b300c57⟩,
⟨2706,0x337597712587001820b00578280132095,7,0x45ac89889e2210a423c8710a4b⟩,
⟨2959,0x1babd37092c1d40d8060828013208604001c40d405002400c005a010,32,0x2cde4cdc55006891e7e1c2c77a83771524413c1d0851a2cb659748710d992b2e574c6c907bd0f265984b2e165a12d24c2c4c516591b063e508869660⟩,
⟨3888,0x69bb2ee11004d814006002d010006c022008,9,0x1c8000014d4037030d03f60810b3002d2⟩,
⟨2959,0x6eac1b00c1050026410007103501840a0048,35,0x484054906ef1dea0a381560f3007902e3c63794a92d02438841b05302b2e574c6c907bd0f2617a0b30965c2cb425a4985898a2cb2360c0208f94221a0024b300c57⟩,
⟨9,0x37560d8060828013208003881a80c2048,58,0x855913110d63f1439a0fa6085a3ffc5020b07168a59bc5500f3f05581c2c8330ef506ee2a4882783a108062c3c5a58b80171e1ef43c985e82cc225a4b2e098a26165968b2c95d32b2e56306c18d921b3201047ca110d001231bc28d14dd2d020b48b2d965d2cc0315c8710836⟩,
⟨65,0x19bacbb84001d40d806082f01600a004c822010e040,13,0xe5922623bf47b29599231827848710f94221a4c2ca0f09fb⟩,
⟨1512,0x34dd9d109402d80d003a01800b0052005,4,0x2581cd035288a1⟩,
⟨2959,0xd3767472ee12808003fc1d40d806483041780a004c821c0f007102000c0058029,20,0x13da4b4074285e81dcc3a20b1e0dbf13145078985966021c444344fd80112cdc59a4b310dec⟩,
⟨2959,0xd37674425010007f83a81b00c906082f014009904381e00e204001800b0052010,28,0x1ebe27908c915d82c6e58f062e85e80fd619cc72c88a1210a3bf47420e480aa20e885c78dec21c43e5088689fb2cc859840918011⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2959,0x1a6ece884a02000ff07e83a81b00c1050026410e07803881a809004001800b0052010,21,0x15d82c78464c97a92d025be52342f40d4b1cee2810b39966f15402e3cb3010e213f64c640089662⟩,
⟨65,0x1a6ece8e5dc2000ea06c03041780a9050026410e040,6,0x9080041261659804fd8deb⟩,
⟨65,0xd37674425010007f83f41d40d8060828013208703c01c40d404802000c0058010,10,0x73a918c071a0e88020870b171e43884fd9319⟩,
⟨2959,0x69bb3a397712584400c205001800b0022008,7,0x22043bb03c813145980298110d⟩,
⟨3165,0x92c2000ff06c03241820bc05b8280132087,6,0xaeb91932b364b4074210e2⟩,
⟨3165,0x69bb3a224b09404001fe0ea06c03241820bc050026410e07101800b0052011,6,0x4c40f0b1ca031748710011⟩,
⟨3165,0x1a6ece8892c25010007f83a81b00c105e028013208703c01c40d404801800b0052011,17,0x88223264b7c96808a10e6802ac6a58a042ce659bc5500c5d024643880089662⟩,
⟨3664,0x49610006c03041780b00548280132087,3,0x39d48c610e2⟩,
⟨65,0x69bb3a212808003fc1fa0ea06c030414009904381e00e206a024010006002c,15,0x494073f95d423244c2090092101ca01c2c62e80411a1643884fd9319⟩,
⟨3165,0x33a010007f83601820bc05002640fc07c03501000580110078034014005,22,0x57592c312c64b40ab289ed168e0af47b2834c069416302ba006f00da43887ca110d2cb82ffc4c589fb⟩,
⟨65,0x1bd7d3704001fe0fd06c030414009904381f80f807803881a80c2050024010006002c,33,0x5c7069445c836609ed13c2575cacc959b1b8c0a3815601fb18ba02041e483a212d259688cb098b28404c30b2e0041002231bca5494dd05a443884fd9319⟩,
⟨65,0xdebe9b82000ff07e83601820a004c81f80f807803881a80c2050024010006002c,21,0x104b1ef23c3ca0f09e323245964ae989061afe360c6c9004118de52a4b3010e226323e5088689fb⟩,
⟨2310,0x34dd9d10e004001820bc05c02b0140040,6,0x93a924713da278c8c909fb⟩,
⟨3165,0xd3767442000ff07e83c01d40d806082b014009904381e0090040,30,0x98a112f22564f9872d8efd1bd82a80b3796731a7e421c84992502c8858e4b0d95991ec45760aea15d52ba62418b3110e226323e5088689fb⟩,
⟨3165,0x34dc11008003fc1fa0f006c030414009904381e00c2050024010006002d,25,0xf0f2bae3ddcacc959b2b2e371815601fb00dc0f241d1165a232c5080986165c18ba004463793191f2844344fd87af⟩,
⟨9,0x1bab06c030414009903881a80c2048,33,0xf0f249650788c916592ba635fc6c18d9218ba1ebc0208f94263244346b88d6d13f6315062b0c5516e228806bb000918de52a4b408d0b2cc0315c8710836⟩,
⟨65,0x12504041fc0fc07803801b20c90500264128087,5,0x1651286856648778e49⟩,
⟨2449,0x1babd64eb1c4ce24a08083040e206a03080c0052005,3,0x28104c88c6f⟩,
⟨3165,0xdd5e74449410106c830413207d03c01c40d406102400c0052005,22,0x35b869902a21d7063f10ef154059bc4c8867302465374b4092c31160229ca1a8c6913f659b8b349662⟩,
⟨3391,0x6eaf3a224a08083f81f80c1050026410e07803881a80c2048,19,0x50d0a0a16511cda39c43858c5d1ada342c62b883600224ab452489fb258650d46348009⟩,
⟨3664,0x19bacbb83e81b80db067832818209904b022003c01c,9,0x11092b3245dc8890ef80b8a1628b2d165d⟩,
⟨1886,0xdebe9bb3a224a08083f41c00db0648304140099044021c10007f03c01c40d406101f00c0052010,59,0x6a470683a21ca035809dd13a413622c1832e0b0f17002d103fd85cb134e1f5040886b70d761a9875a8ecd0ce2014002a0ca418fc1d7812506730246166ca6e94f72aa455ccb30001400224ab445808a713f6396896194352ce235bcb398cda1a9252106a5966e2cd259889a20c6f⟩,
⟨1886,0x1babce889282020fe060828013208704001e00e206a030812007c010,56,0x1d140e8877c0e101b62566cb418b4427f656fcadd89a72c6c3aac69a0df71ce43abc736870b0ebc43ac7a590e819b42a806a4966f290859cc6a593441a7e31bca7b95732d02598062b90e2106c37e09568a4913f6229c72d12c3286a31a400496712cdc59a4b310d71⟩,
⟨3703,0x1bd7d3767441820b7058028013208704001fc0f207103501840b004802080f806e030,38,0x77c159b2d1256fc6d885fc1e3c37dc7390deb15402d104d0070b2cde269c4a3876619905210b39890e11f023e863794f72abe55cc685965d2cc043886fc08b01cb459b8b349662⟩,
⟨1886,0x6eaf3a224a08083f81820a004c821c100071035018409003e,39,0x38189fd8aa02c6c4ff8b378e721cda0db4b39870b00fa352c20383c208064d103af0d3f1cee35c4a5494dd2d020b4862b883617cc00449568a4913f6229c72d12c3286a31a40049662⟩,
⟨3165,0x6eaf3a224a080836418209903e81c40d406102400c0052005,7,0x28303b30c5d2abe5a045f309fb⟩,
⟨3165,0x37579d112504041820a004c821c100071035018409002c,46,0x2e28ed30b141630b44922921d6399455011c52cde5104b3992dd2902253c7390e6d1bd61c2c62e85cb0b32181c6b693460ebc1e14b31146618de5974b300c57106c37e000892ad14924b0c45808a7286a31a400489fb⟩,
⟨65,0xdd5e74049410107f03f01820a004c821c1000710350184090029,46,0x60f0e0a16c856a460515971700264470d86501bca382cb3703a20b8e2a881e105cb0082181c6b695391a16438841b0be600224ab45248e5a25865968842858c0b3623206b894f72d0222c0453943518d200244fd965c⟩,
⟨1598,0xdd5ec8b4db9d00cf06402020d9064830416e0b0050026412208704001c40c2041,9,0x5cb0b8018f88758be618d23968b2e1673⟩,
⟨2449,0x6d436442300b803681b20cc06482641000710330140060029,8,0xfe62c203b48c8427ce43a887390e8⟩,
⟨3391,0x6f5f6a1b22ce808c033c0e006c83301920b704c824410e08003f81c40cc0610280104060029,8,0xc6c17b42e585c0132254e4aa90be6⟩,
⟨3391,0x6f5f6a1b22ce808c033c19c0c803f41c00d906482dc1600a004e826412208704001fc0e20660308104060029,8,0x15c82c3c5a58d3f1b6240a4b398f4b⟩,
⟨3391,0x3757b50d9167404940fd07003641920c105e02c014009904382000fe0710350184060029,43,0x3eac19510e903f61da402903c2080625b01d10d3f2bae563cad215a92b38566cacd15982b2e39247a594a918ae438872d12c32cb419cca6e8123002242142c6059b119053dcb4088b0114e50d44fd965c⟩,
⟨3391,0xdd5e7404940fd07c03801820bc058028013208704001fc0f00710350184090029,50,0xd58ecf1c1a565c5a20e1b134e0ab01d106bb04ac02d434c875c1d6a32146520cda1a925210b38966e154434fc66d96731a9a352c63795730012005072d12c32cb419cca6e8836024600442c6059b119053dcb4088b0114e50d44fd965c⟩,
⟨65,0x6eaf3a024a08083f81820a004c821c1000710350184090029,16,0xecc23e069f9344008235c4aaf968117cc4ab452409fb114e50d46348009⟩,
⟨2449,0xdd5ed436459d00cc84041f80d9064830416e0b0050026412208704001c40c204101b80c0058029,22,0x4c890571700170032805cb0c0e1e1831f158f2b525670acd15972aa44388458067329ba5a040918011⟩,
⟨3391,0xdebe6883300c105b828013208804382000fa071035018408203701800b005200a,22,0x63a82ba0f8a26402fd859b0b581664219058c089e3be06de14f72ad822c072d067329ba048c008899b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3814,0x375626707e0184082030014809002200a,9,0x6ba0c0e0abc1e114dd2d024b0c45808a7⟩,
⟨2449,0x37579d008083f01f00c105b82c0140099048821c10007803881a80c204802080dc058029,31,0x336864289901a925210b388c0a2cdc2a884c88cdb2ce635346a58c6f2ad8002472d067329ba048c008899b1a7e37946b6965c106c0b4862b9681⟩,
⟨65,0x375624a080830414009904382000e206a0308120058029,27,0x1d98506099107443b986b69346268a0104091955f2d020b4862b883617cc27ec00892ad114e4b0ca1a8c6900125968b2e0c5d⟩,
⟨2449,0x37579d007f03801b20c105f02dc1600a004c821c0e206102080f006e030,35,0x6ac9b813c127f838ac70511112224563cb0715a90cd45668acb86501bca382c70d83a20b8e16301e105cb0b3217f06b88c6f29ee5a04871001400223968b2d165c⟩,
⟨3391,0xdd5ec8b3a019908083fc1b20c906082dc1600a004c824410e0800388184082028,13,0xe520de61c3431f15be2b1e56a4acd159718de292472d0de5⟩,
⟨3851,0x37579a212506601f80e0060828013208804382000d406102c00c005800a,29,0x14bb057815102af07c50bac15a031e06070bf6104c2d605990b18113c77c0dbc298653dca9c96811160229c72d12c3286a266c6b689fb⟩,
⟨4140,0xd3608743500ff07502f816e0b004b022010e028,3,0x3948379870d⟩,
⟨3391,0x37579d012506642020ff06c83241820a004c824410e08003881a80c2028,9,0xd3f19b031bc68589fb255a4b0ca1a8c69⟩,
⟨4502,0xd9183f01f00f007502000b0041,2,0x6a58a15⟩,
⟨3391,0x6eac49410107e0304140099048821c100071035018409002c,33,0x102c154056f869f959a2b2e3c2c6f282d218ae3968b2e00412cde59cc8cb13451322266c6b68c5d2586229ca1a8c6914924ab441b09fb17cc00246858c6f⟩,
⟨3391,0x375624a08083f01820a004c821c100071035018409002c,38,0xad58e711c141b1c2e387c506b00db460f060700fa17ec31b03c208060e8869f94a929ee54e4b408c57106c2f9800892ad14924b0c45808a7286a31a400489fb2cb4597062e8041⟩,
⟨1598,0x6eaf3a024a10e86a032010106c83241820a004c824410e08003881a80c2028,20,0x28ac427086d0eaf1cda1bcc386863e19b031bc68592ad149227ec72d12c3286a31a46f295a9⟩,
⟨3692,0xd403e01e00c805f02dc1600a90500264110087,3,0x3c647360eaf⟩,
⟨1598,0xdd5e74049410107e8304140099048821c1000710350184090028,40,0x161e18d85838c1715401c34736063e205256f8ac795a42b525668acc15971c363794a9c96811a162f9872d13441ae219302c605a013224d1896188a7286a31a452492ad001220d84fd965c⟩,
⟨65,0x1bab12504041820a004c821c100071035018409002c,48,0x3f60ab01950dbc1f585664ad215ab2b5438282e38c140bda30781b686350c6c01f420183a20c7c42142c605a00c9826446b893461a7e0104b2d165c18ba4b0c453943518d2292452412ad295254e4b40883617cc00244fd8011⟩,
⟨1598,0x6eaf3a224a0cc83641920c10580280132096048021c1000710350184060029,13,0xc7e0ec01d703b3096c21dc3d2c8778c5721c4565caeb959b⟩,
⟨2412,0xdd5e7444940fc06c83241820b0050026412c09004382000e206a03080c0058029,14,0x30387852d12229c77c14350c7c43b87a5965d2cc0315c39e89fb⟩,
⟨3095,0xdebeb274da24a075036416e09904001f40e206a02400c0052005,14,0xa88c7c0d6e1aa44538671286a2810496967329ba1cf44fd8123⟩,
⟨3165,0x12504001d40c105b82c014009d04c8244110087,8,0x2bae566c8c48ef81c2a451c8710e5a⟩,
⟨2412,0x1babce889281f80c105b82c014009904382000e206a0308120058029,36,0x2b523be471891730b8a163062e85cb0c0e166c3c288a7286a25b087590ee1e963360550166f182e396863794f72d02342cb300c57106c002400880412cc41cf44fd8d6d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<91 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x8000fc01f003d007800ec01d0039007000dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005c00b00150028004c00900110020003c007000d0018002c0050008000e00180028004000600080008000 else 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d1c70017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a01100218042) else (if page<3 then 0x17e02f805e80bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac01561f7c05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04300850108020c0410081 else (if page<4 then 0x1fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0 else 0x272305c09c1682026e04d809a8134026640c84a185b10bd004c80988130025e04b8096812c025604a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e04180828104020604080808100))) else (if page<8 then (if page<6 then 0x2f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a181420282050009f813e027a04f009d813a else (if page<7 then 0x36c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0e6b032e06580ca81940326064867b81910320063c0c7018d0318062c0c501890310061c0c28da52d0806100c18182030206000bf817e02fa05f00bd817a else 0x3ea07d00f981f203e207c021681ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7)) else (if page<9 then 0x46408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b171e08281048208040e22047980206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f6 else (if page<10 then 0x4e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c4098412f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a359c122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233 else 0x55e1a101d382ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d85ad04f409e413c027704ec09d413a0273)))) else (if page<16 then (if page<13 then (if page<12 then 0x5d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c3c2c15e82bc05760ae815c82b8056e0ad815a862a05680acc15902b10560101c1f10ee6 else 0x6500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b07ed05ea0bd017982f205e20bc017782ee05da0bb017587d4) else (if page<14 then 0x6ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d383f6034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580cac1950329 else (if page<15 then 0x7540ea41d403a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb839607280e4c1c88390071e0e381c68e7307180e2c1c5038907100e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b48368 else 0x7d20fa01f383e607ca0f901f183e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e907d607a20f401e783ce079a0f301e583ca07920f2073c83c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab))) else (if page<19 then (if page<17 then 0x85410a42140427084c1094212042308441084210041f083c107420e041b0834106420c0417082c105420a041308241044208040f081c1034206040b081410242040406080a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea else (if page<18 then 0x8d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216042b else 0x95612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c8238847008de11b8236846c)) else (if page<20 then 0x9d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac else (if page<21 then 0xa5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec else 0xad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b3016582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16142c205830b0416042c0057f101615f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b68e50 else 0xbde17b82f685ec0bd617a82f485e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c02d785ae) else (if page<25 then 0xc5818ac31486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830088b60c0017fc2ff07dd0bfa42e02fe05fb0bf417e440885f80bee17d82fa85f40be617c82f885f0 else (if page<26 then 0xcda19b0335866a0cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906512d121940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d else 0xd5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33913370ce219c0337866e))) else (if page<30 then (if page<28 then 0xdd61ba837486e80dce1b9837286e40dc61b8837092e10dc01b7c36f06dd0db81b6c36d06d80db237cc36b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae else (if page<29 then 0xe501c9c39307250e481c8c39107210e401c7c38f063e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e220e54388070f12d81c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec else 0xed01d9c3b307650ec81d8c3b10a040ec21d803af875d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac3950729)) else (if page<31 then 0xf461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca89040f28203c3c987920f221e403c7878e0f1a1e303c5878a0f1201043f587880f0e1e183c287840f061e083c087800efe06183bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b50769 else (if page<32 then 0xfc41f843f007de0fb81f6c3ed07d90fb03a283eb880c1cee1f544c887d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f1470387c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a4 else 0x105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a8814102620484038810101420244040806100a2010401880210020e1c40007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fa83f487e70fcc1f943f207e3)))) else (if page<39 then (if page<36 then (if page<34 then 0x10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c else (if page<35 then 0x115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a22102c30a9111062208440087f10fc21f443e087b10f421e443c0c5e10ee21d843a887410e621c8438887010de21b8436886c else 0x11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c08b7116a22d045988b2116222c045788ae115a22b045588aa)) else (if page<37 then 0x125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a12122420483890512062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec else (if page<38 then 0x12dc25b44b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a101a25244a40947128c25144a209421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e else 0x135a26b04d589aa135226a04d389a60ebc26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426404c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a117225e44bc097712ec25d44ba097312e425c44b8096f))) else (if page<42 then (if page<40 then 0x13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c48309de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae else (if page<41 then 0x145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06140a280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed else 0x14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e)) else (if page<43 then 0x155c2ab45560aab15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9300122a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e else (if page<44 then 0x15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf else 0x165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef)))))) else (if page<68 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then 0x16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f else 0x175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f) else (if page<48 then 0x17de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0 else (if page<49 then 0x186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf0 else 0x18e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31))) else (if page<53 then (if page<51 then 0x196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c73 else (if page<52 then 0x19e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3 else 0x1a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ec33d467a0cf3)) else (if page<54 then 0x1ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad035986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35187440d451a88350c6a10d411a8034f869e8d3c1a7634e869c8d381a6e34d869a8d34 else (if page<55 then 0x1b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e369862e8da41b4636886d08da01b3e3678b418d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d75 else 0x1be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37107360dc31b8437046e00dbf1b7c36f46de0dbb1b7436e42a88db81b6e36d86da8db4)))) else (if page<62 then (if page<59 then (if page<57 then 0x1c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c4238801c90e1f1c3c387470e0e1b0fd0386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df2 else (if page<58 then 0x1cea19a473a0e721ce239c07378e6e1cda39a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471b8e361c6a38d07198e32 else 0x1d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7448e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b0b2e39e873c0e76)) else (if page<60 then 0x1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb9 else (if page<61 then 0x1e763ce879c8f381e6e3cd879a8f341e663cc87988f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0e1e1a3c307850f091e103c1c7830f051e083c0c7810f011e00203877f8efe1dfa3bf077d8efa else 0x1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c))) else (if page<65 then (if page<63 then 0x1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c else (if page<64 then 0x1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc else 0x207a40f081d903a207240e081b9036206a40d08199031206040bc817102d205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc)) else (if page<66 then 0x20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b905620aa4150829905220a24140827904e209a4130825904a209241208239046208a411082190422082410081f903e else (if page<67 then 0x217a42f085d90ba217242dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c8430a92210a421084190822102420083f907e else 0x21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a83c3c86990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be))))) else (if page<79 then (if page<73 then (if page<70 then (if page<69 then 0x227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd else 0x22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d) else (if page<71 then 0x237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb91952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d else (if page<72 then 0x23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be else 0x247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe))) else (if page<76 then (if page<74 then 0x24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e else (if page<75 then 0x257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e else 0x25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be)) else (if page<77 then 0x267c4cf499e133b26744ce499c1336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f8260 else (if page<78 then 0x26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f else 0x277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f)))) else (if page<85 then (if page<82 then (if page<80 then 0x27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf else (if page<81 then 0x287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff else 0x28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f)) else (if page<83 then 0x297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f else (if page<84 then 0x29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf else 0x2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff))) else (if page<88 then (if page<86 then 0x2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f else (if page<87 then 0x2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f else 0x2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf)) else (if page<89 then 0x2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff else (if page<90 then 0x2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f else 0x5a04b40167f))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 3, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5763) : wantedMask i=outRhs i := by
  by_cases hh45 : i<2880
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
      · by_cases hh39 : i<2496
        · by_cases hh36 : i<2304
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
          · by_cases hh37 : i<2368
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
  · by_cases hh68 : i<4352
    · by_cases hh56 : i<3584
      · by_cases hh50 : i<3200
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
        · by_cases hh53 : i<3392
          · by_cases hh51 : i<3264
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
          · by_cases hh54 : i<3456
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
      · by_cases hh62 : i<3968
        · by_cases hh59 : i<3776
          · by_cases hh57 : i<3648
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
          · by_cases hh60 : i<3840
            · have h := outPg3776 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · by_cases hh61 : i<3904
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := outPg3904 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
        · by_cases hh65 : i<4160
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
    · by_cases hh79 : i<5056
      · by_cases hh73 : i<4672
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
        · by_cases hh76 : i<4864
          · by_cases hh74 : i<4736
            · have h := outPg4672 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · by_cases hh75 : i<4800
              · have h := outPg4736 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := outPg4800 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
          · by_cases hh77 : i<4928
            · have h := outPg4864 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases hh78 : i<4992
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg4992 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
      · by_cases hh85 : i<5440
        · by_cases hh82 : i<5248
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
        · by_cases hh88 : i<5632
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
          · by_cases hh89 : i<5696
            · have h := outPg5632 ⟨i-5632,by omega⟩
              rw [show 5632+(i-5632)=i by omega] at h
              exact h
            · by_cases hh90 : i<5760
              · have h := outPg5696 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5762, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326) j)) : ∀ i<5763, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
