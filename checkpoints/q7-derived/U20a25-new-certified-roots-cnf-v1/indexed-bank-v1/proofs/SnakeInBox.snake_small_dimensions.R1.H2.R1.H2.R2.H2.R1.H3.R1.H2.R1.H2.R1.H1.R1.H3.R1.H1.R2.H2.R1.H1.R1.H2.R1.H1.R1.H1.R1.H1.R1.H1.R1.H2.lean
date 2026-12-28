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
    let pair : Nat × Nat := if page<91 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x3383224f1329100421080201af143c031e0502318a018040200404318a0180411f1805032eea1b02bb166a40201018090230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,543) else (0x36ef01083801a80208349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f070236e6070108200b06071807050b01061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a701de0207070a060401872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c1025050230ff01f00708063b582008043485120807110f060304872f8603b24028072103050900,489)) else (if page<3 then (0x2f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907032f8501eb440c0190031c0908200a033192743b18191f060236da0c44030336da0c35030436e605300f1c050232c542021c570729070401c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060202eb32c43b10401020090808170b0201f008070315050201c03008030531a9271729450b0733070705130c0202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c30419100403600197080c04320f070333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c0601071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f0309050900,595) else (if page<4 then (0x2d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f08300c050900,600) else (0x30a403e10207070a07190803028e5c30a302e011221e19030c0722180d0356230187030401b431bc03a641070708092009045b34b8020634a83d01a2030501c01f081104030187029032d57a3a050401872f34bb02640708241607070b02018834a240500207380704028e33e96007080709102101060b0201e25b019d2f8602ca40410f070911200c04019d31a9724e2e0a040324090130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f0901319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f090602328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040332a55940241b09180318090101fe0109050310040d0c2501160c01039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f1014050800,635)))) else (if page<8 then (if page<6 then (0x36e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c0906032d32bb14020268144c0102150707020f0f0201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b337040401e12e2d5d2fd81b01a201af200402130908100f09010701020f0d0921190231b87a0640170a32070136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f180503030c0903150719070232c62f08060201a008112b090132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca074907032f8502a318166a28073108035b30fc02cd027c071f020f190724050d00,627) else (if page<7 then (0x2ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d219200704130603019b01ad02082908080806080a0302e30f0e100b050402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e0180601110501018037190c0616010609090402d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e0109050102e9019d31d9780f0702180f0902040209031008061201042c040802051d04080101c02010080703060136d70e01070204142007051c0b023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f06111108182201820901018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c0801123c05385b050102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a18040849090136de080c030336da150318040236e31309030805020180610f0c034806012d2d2e2d3284141101f807030c1217780e0236da0c0c1c44050600,594) else (0x1c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f0603050133a13e0180023008071f0802018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387402010080601070800,364))) else (if page<9 then (0x34a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f0302330602019d5a2eac02bb01af1120041b09022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c0a0201f730e7754b20010f070401f730e7754b20030d050a090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f050a0504080b00,621) else (if page<10 then (0x1e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060131c3113f78040201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330a402a301be0230050402a301c0012f0807060232ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a08030436d70f091820010605080201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060204e12fda01bc241c030904101f030e20100e0235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e1011080800,550) else (0x1f00807030213060236ef180f1107090f0702058f31bd3b12030b110704379903041701020c070236fb1b0a17030408070a09000180010132a91d4203021010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020201c02718180701090700019e162ef002a36818180a15690a0161480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e090132d20180610f080c06021b02834e019207090f070333fe0712030501e0100807053c080700,385))))) else (if page<16 then (if page<13 then (if page<12 then (0x48931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060104892ed801b2019c1c1f21071101071609092804100203af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108070702028e33df7907290a0703041f0a01594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090131a930018730040601c0270a070718060232c402eb019b2011070513070a0a00,483) else (0x101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a0702038c0c41030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152405027c3b18111807083010151c03110d0101c0201c03030e060102e9019d32e0040824090602020a10080c0e00,438)) else (if page<14 then (0xe024003010180010320010310043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e020230ca02ba2902080f1e5012170a021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e0800018001017010400d0400,417) else (if page<15 then (0x401030201914d030a12020408090101bd12111f09050601018d3320180705031108002eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418090201f62fda02019d230a030c0203020a1005020b067812012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f030204380601500a26262a050104872f8603a9096127060103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a1020690502019d2f8602d91a17061b07125f0a0232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060134ae03100f040230a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e02400f0400,555) else (0x33fb0104019d32e0020432914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d030402e901f831eb0b161a0f0a07070a02020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f018110e010915070130a402cf7c0f0709310705130a012f850104432eac03ea03032eef03905a030331d9023b03032eef03b337400402103002022f85048a020330b801c03f0355050320200202200103101010030130b61801a83f0a0806090f09010180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020608110400,449)))) else (if page<19 then (if page<17 then (0x3a00106039c01060399010603950106039038020507050307121c04060e090234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e338006127705027131e67a03033392023b400402202002023392026b0303339867020333b54a02033010020233b2126e0920110600,511) else (if page<18 then (0x4001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060236e3010603a53804060e10140700,459) else (0x2ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07051c160900,423))) else (if page<20 then (0x32ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c30180700,525) else (if page<21 then (0x39e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25190800,411) else (0x31d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd1c020111301a0700,408)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x1c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c060120200403015b32e70180600f100702092f0a0234885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050103db2eea1c01b101c90f020f021503050901262908110203db30b8019d1b051a0a17070e03081f09080f0a0714130131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b027105024330fd1e010c050928030e6a021c0d00,494) else (0x5b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030535ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c11070140010302100202080810030120200203012e5b31dd3001800a081e100f0a070f10093810020180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c0344060433af01fc0c0f384c04401d0900,515)) else (if page<25 then (0x19e2f85028b5543283f070230a3028b5553180f30070231d702da063a191828172109015b01cb2f867c32047a3d030305060f24041101262313020180400b34031e060133ac3b08180a07070907080a26190c0e0235ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080135f7630c1009031403060902713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050231bc3702b7030732c4690282030e2a5030080330e701a52024291320401f09080f110d020180403f030401c7041c18030e060232c46902850e2a5006050180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04042f33ab3840152f3c07081917090c032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045040403db30b201bd2a171207073f0603080c022f85028b01c0030532ac0180403f04043191552b400f30060435aa202060200a060335aa08380180040503db30b201bd231e070b07070f0a0601c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d2f87028a6060420608020e0a01019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f0908090708011801b70a062003150306200a00018001013281080872040132c51c02cc01934c1f0600,657) else (if page<26 then (0x432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea030332880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b01a90c0102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f0a0401f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d33e9601f030e06032d01f92fd6026a740c061633111f0c050729100132e90180630c1009080927200a00,460) else (0x3b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c09012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c001300707050201e230fe02e16a0f071a200304050b0101c030080703022407000180010101f83197053d027b06016a210200,415)))) else (if page<30 then (if page<28 then (0x32a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c060201885b01f82f85038a11080807080a07070807090908082014013291186818040132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c030232a93d3112040133b8010432d7350e72040231b801f80303100210600e090132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d02270600,417) else (if page<29 then (0x33ae30500f040234a7112a0180040434a7112a2957060a070233fb0104019d32e0020432ca37020302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b0749060203da2f8701b101c01008111007030609070f07093111022fd30202830e2a410f0918200a0230a402a301af0f211906020230e001ef0830183806711305200c032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100202025d01862d30fe02ab1a0f0b060117010612070f090723080601061701400103100404030103da2f8702ce3b0a07100712070f0709191c03291100018731fa100189040133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0133c6225e030132ff1046030233c6010333983d43280400,524) else (0x34e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe010433df79070140050110010308023e03010233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a4004020838020233fd010332d501aa020301b532f2112a0180050333eb400203301008290400,442))) else (if page<31 then (0x18b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201e233c81729410f070218200a0201f0030c031f0619070203da2eeb1b02cd060e0a600f0702181907030f01022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc03091820050132e102c940210712070f0709191c0c0130a303ad02610f0501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b04016f31db4603072ff702d53b0b0709071251090232857c040a04013592051a40040232911837370905060101e25b019d2f8602ca033d410f0702071120040f01349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a5108022c0a000180010135b20d018203025b34b377030334e57202032f34bd026b10050234dd01820840290500,488) else (if page<32 then (0x32f10e061c4e220e12080233856a010e130e01110e09012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08024330b701a2021c3f0603018041023c040333eb2801b709170b061007090801070f10200a110202e9019d32900a071007120701060807090910070307130201b50c1e25040303db31d21e0718030707100712161020050507301200018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe01260208180602400103020808030133f501cf290601210f070f132008070d013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac6102d0400,462) else (0x31f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007015b5b702c31f601180a0e090712470f0e010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b0701012e2d2d34a02020501917060a0c0133c43737030235b208061032301e20080201f831ce184f040333fb0104019d32e0020432ca010433c637300709050101800103400808030134a217092048380a063109002d2e31d902d10e340e285109012f861901f16040070e0b08022f86028a560a1f02031c07080a07500d0101f00f0302043806015b33b301866a0708060433b301866a0906031e070201f00f03021c0502018932d502077131e60207029031d00185030702eb32c21303075b01e332c4116b03060531d001856b01020c060432c51b5101f9081f19073a06090b040192020b0305028e31a16201a10e113f0a02080b0a01090e0301f00f020501f106080306050301e332d76f043c55060401f00f05030401ff030204040302bc32ee0838410f060532f37c010e070218070201f00f050517050235af7c0f09031520070135ad7e0f0918011f07017131e66b0f0918060301f00f090315031d070101f00f06221905011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f04022f85028b01c00718021e070204872f8503d20810090710080201ff030607110f060202e833f60810040401ff060a030401ff050407180811070102bd2f32fe050408010906121d0504181010301100,588))))) else (if page<39 then (if page<36 then (if page<34 then (0x712fb203957c040204892ed7018b01ca35030e070907120707081027100201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a06050101804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a70838050731da01082fa002ba350a0e05052ee902e73f11070907125609012fa00188020e01c0171809071102550c0130a103a337030231de01f00708061a40070110023e03011004020202023c03011008020202060202040438030102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f070135ea2107280709191708012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d28060302e05b1f030332a9180a150403103010310400,438) else (if page<35 then (0x1805f100c040302e8338f7602070202030208070d01030137100004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060231d702e00310080720070401a33f070710050331b60108019d309b01f80303120d070302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f0802019b1c190703170502080a0a0201c038072808050201c038072e02050231a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101c00f080a1701060e05500a0101b52d31a402a4400a070721010e02410d0171329b4b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501432eac018b0a01c035030601071007590d02010d1806130505070a10560b02070f02270302050707220a030a3503020505121908030a350307170b0e070332ee08080511191107090f0a470a360e00,583) else (0x5b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f1206012e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070201872d35a4060810061a08022d33a901ff03052f33ab018d720819060334a20f31480f050401990707010712060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060332e601e10707010710070401e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a0601612601a61a1905020201070c040759090f017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c07050536d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01067e7b06110703041c04030b01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f1101370900,589))) else (if page<37 then (0x5a5c3383090840060631d901d2018e11231d190f0722100b0134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06380a0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501070708290a07070907120a0202a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f08015a32d10188074029160908035a32d1018870070f020707230a0135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d370800,493) else (if page<38 then (0x1fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e2003014040020238080201018002060301043902002f34ca1803070707090712070f07320e0135af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d070134c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705035b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060234860188056b07051c070301f807140d0f11380700,520) else (0x1fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c11070103da2f8702c9033d210712070f0709190a0e0101fe0105090a20093e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d0208260620070101e230fe02ca40410f070910160a014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e1f013b1000,506)))) else (if page<42 then (if page<40 then (0x1fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a261907020107100902019d309101c03f05040c0c08020301050a0e1b07070401fd16290502110960080134a2070e221917060233cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c060232ee152a18100851070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e101148060102e608080511190a0707090f0b0330a202d308030619030b0a0902741901a629030608100805019d30b801af022707020807090f0901470e0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810203e0700,544) else (if page<41 then (0x40c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a0601463e7b122a0901060b10160711270e0101ff03050c240501021e0202041c020208180202101020030101fc03030618050235af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd09202048070235af7d0c120818060134a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060135af018912140c050134a2110f20411f060333d85101930418050233846e041f1105022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f0302041860400800,507) else (0x34b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b224018060234a50477100402020e30410400,365))) else (if page<43 then (0x30891b5101f94050060331fa01e30d501d200602081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f05013395010432f41f0140040201b5339301053b050233a1063c1e51050101b631c501af0f111110080710120b0201b632f40f100220080709070f033f0d0132f91b213f040232f91b322e0402338c0840210402018831d8260404029d10060a07110c04020607101d0430140101f0080703040602060103021c070135d3172107280709190801124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24450900,425) else (if page<44 then (0x1e0100f09393f060130e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e040101f00c03091805012ff133039220190708101509011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030201cb2f8501bb01c00719100f090139024c0d0001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080303338579070120050133c8160a08711f060110010308021e030110010308041c030101f708060a1805011010020231d101fb073509570603180802022eea01ce7c73222c02070233d4130186030334d001045b34ce1f030334e801045b34e60204348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d101892008490600,411) else (0x39a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d3f4c0800,418))))))) else (if page<68 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then (0x181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f030204050201f00f06031805010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101f00e01054102060233bc061103080e01050416100f0901390a0130b71b018301e0100f41010d2c0a0101f00e010918050101e01e010504084e070003b201804d0300,386) else (0x80102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d1018903035b31dd01e0100f0a060431d501e0100f410116070310101003010180010320020e510400,367)) else (if page<48 then (0x2d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c0601349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e100501019c2f8501eb6e31030e07090708111f090e012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c04075605000180550200,398) else (if page<49 then (0x703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe01050408105e07000180010104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c02025d070032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01805a0300,413) else (0x34b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030102bc33cf07280402020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f090102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b600e00,444)))) else (if page<53 then (if page<51 then (0x6021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393080402640500,374) else (if page<52 then (0x40802020206080301040c0403011001037131e66c0e02026d07003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030131d902da06111030060301b5019d2f8702da0611231d19160a0133c916090917180907120f0e0b0134b1081001101108071012150b0234b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022f34bd021c0e0c02043709022d35aa02032d35a8020334e57202032f34bd026b04030808080301100206030110040202020204030133dd1001101907030d0f11080b03038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180670200,421) else (0x32c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed803914604010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e6d0400,415))) else (if page<54 then (0x30810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a3030a03181c040c34090134a301021211051e1b01230a01338701f80d1248050231993401fc0102241d2102210a0134a30e08120f120707210902338a01991609091711071011100b0101e3328601e70121050532ab01f816120f11180712090234ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a3902047807000180770200,512) else (if page<55 then (0x1b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d0605019d2eeb1b01bb0196310f0a100f0a03141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a08031612170307071007080402ca16290a07100304080401d12804030904030808031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e07030601110803051b06011106061a080612200601060b060302b61e122104045602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050150020e019f11102f0907110a0202d808120f110807090f090201860c00018001012d35ab066d0a01810600,524) else (0x3e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de021008030441080201b728080a04045001a807210f11010e08037501a8070708021007050106120f28050401910e0121160a06042d32fb01c0030632a101be02300405319601e70405040531c401c02e020807060301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e1007035b02a52ed701b3019f1f06052ed7019a01b807183a06040198019f0718023806042f8501b301c0172105045b32af01b707231706043e010701b008280a070507060707090705030703021a040803020c0e021e1a070502840e1122040602d7021e0218050501be021e02080709070501b5338310110f02080703060502110d0201e11707050c050201e019060533050330e21b01833801a503100f29090430a201b101dc1d040401b201991629091806040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963119100f090101870b00,512))))) else (if page<62 then (if page<59 then (if page<57 then (0x1c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060402e12002062efd02cd200307019d2eeb1b01b201af120f0f02080a0601b2019b1311190b06070805308a01c0200804030907080302ca3f0502030710010609030185019f07180439060401d70a1a030402b329030d120204070302ca460307110303070331e80e0209060f021d080401ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f050331c604080304290304080903200b020702b63707040507030503070a0101c9040b18090f03010609013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c080302890830070805050701040101019f08211108071f070202c9100f11080710070334aa0708100121080709070f0b0207090f1907090f0703090102b30806015e0201870700,550) else (if page<58 then (0x1e920020601af0210030802d0090f1108050502fa010602ee0106100f12030612170a030633941702080406380707070404121e0307020509070301b718240507050201b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a05020802041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f09100f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02061009061907090f0a01870900,472) else (0x2d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e05030708061b07050301e0070909063006025b319702bc0c0c02020f080401ff0a0e0a07052b0702019f180c1428050207080622081117070202d10806123005032d32fb01c038040432a101be2119040401cd01db0703050e10019f3b06010707080301f107030410050201f10707050b050201c80718013905036001980711103806030185019f071804360603019f243503030403080210050530fe5a028006030e020f29090360019807111020060408030802100f1107041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a618022f050402c931020502fe07180b070505019d31e7121707030e0704101117030502bf0611020f081107055a33d00f1022080709071201870b00,492))) else (if page<60 then (0x29c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f07027c1001ae10190205030e0e02080c0231d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f040508020e02080712070433f4070e11111101070709022601ca0f071008071b052201870b00,519) else (if page<61 then (0x20020603014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01018101d0140d2f0502061b0f031d050231f002d6020807110603019907070802070917090f0a0202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af12062011071008020198019f05020a0e112908031b6b1801ce120703021303260b03028f432eac01b301c0050531f102c61102200504019801a60a0e02080711180903432eac01b301c00406019001a6180220011707031001b01028040501bf1001b03008070907110901321404030a041007011801a83f05040107070504090f0c01050304030e1f060301a201b20e310e030d070301c0010507061b3804041807080429050434a30707080210211707030e01880c00,557) else (0x2c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0130ff2d029d070f12280710090202bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102b329070920050202a0130f1a03020a0117090a0202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080701890600,435)))) else (if page<65 then (if page<63 then (0x200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7300c0222018a0600,450) else (if page<64 then (0x100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400202018d0400,370) else (0x200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e020230010310100202300e02018f0400,416))) else (if page<66 then (0x2c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b070120010310080202020602020404380301050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f0818060240010310080202071101061805042f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320201001910400,388) else (if page<67 then (0x8041c030103c0010240010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102ca0106051c01110a04060c060a0d0102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202432eac018b01ff11010f0708020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040301950500,377) else (0x31d101f807050c0e410701349101031808020233d01f020302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff030528082806014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0110010202ca0f062204042e32cc08100110190710090101c01f1907030d060131ef400202083802022f85038a0203202002022018020233ab1010080401276401c016101905020b0f070b01400103200206030131d902cd041820240602018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140041c01970400,405)))))) else (if page<79 then (if page<73 then (if page<70 then (if page<69 then (0x3ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050c0f24070101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b703040107094801990800,383) else (0x20838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503019d0800,423)) else (if page<71 then (0x2bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c1023c040402cc020908101b090703018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603080502060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200838019f0400,438) else (if page<72 then (0x1f00807031e050201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c138040301a50500,335) else (0x2ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090132ab01f807070812210702020e0201291001ec030d170409100406090c016f31e0400302083802026f329002033010020233ab0104019d32900709040230080803012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f00807212001a80600,427)))) else (if page<76 then (if page<74 then (0x3e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be0107014001a90600,387) else (if page<75 then (0x2b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a8140021001af0600,377) else (0x4e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e0220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f80707080210070231d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102001b60600,491))) else (if page<77 then (0x21e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc020121040201f903031e032001ba0700,414) else (if page<78 then (0x1f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e030201fc0309092a01c10600,320) else (0x40818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c90400,321))))) else (if page<85 then (if page<82 then (if page<80 then (0x1e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c0420030110081801cd0400,315) else (if page<81 then (0x2b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401d70200,359) else (0x2020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04003381010132d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b708040201e40500,313))) else (if page<83 then (0x1ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f20400,291) else (if page<84 then (0x1c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef029d0200,278) else (0x1ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c602c70200,278)))) else (if page<88 then (if page<86 then (0x1a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af02e90200,278) else (if page<87 then (0x18001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a803890200,270) else (0x5301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b1020001880101018303a90200,219))) else (if page<89 then (0x2601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015803d10200,216) else (if page<90 then (0x2b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012903fb0200,272) else (0x2b37ab02002b36ff02002b36fd0200,15)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5763 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5763, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3300,0x69bb3a224a07803a81b20b604c82000d4048,8,0x156259c08789674286c33909629663⟩,
⟨5763,0x66e81b60c105f02f014009904b02401100870308104042010,16,0x28303aa483615a52b544454acc95980bac3bf8843965b0cc60ee0b2f05dc⟩,
⟨318,0x6eaf3a224a07e030414009904382000e206a0308120058029,45,0xc8b0ee61df409606b80fb41ea482690512d06186c343079d058022f4a1b10ee21e23d3c8790ce5156259c052a8a54027c1c8c6bc14de2d0459a4b3082e71094598c7330ce41546319868b8c7c0ea828380918010⟩,
⟨1827,0x6eaf3a224a06c83241820b0050026412c09004382000e206a03080c005201c,17,0xefe0b3c1cd01dc165e2cc23d3c16108bd286c43c48790a0e05ce3198a6f1682⟩,
⟨1844,0x49410007003041780b7058028013e09c04c8244110087,7,0x3b9c930918c1c2e38988bb10e5⟩,
⟨1827,0xdd5e74449410006c83241820bc05b82c014009904382000e206a03080c0058029,31,0x322c3b9877d02581ae030485dc0bac1cd02d00db10e4616b8343079d117a50d88788f4f21e431f0a6f14f82d0459846330e660ea828380918010⟩,
⟨316,0x6f5f53ba6ece889282000fd06c830413208704001c40d406102400c0058029,79,0x38640dc83b82c92160098b0d6c13861f50aa59502035e4eec9d2848b16302a745ab066f16402d705cd88241028055460683000bb82604a470aae0b5c32c864486090f1a32b4366049e0d921b3435d86b80dac013802902ba027822f4674068304c802d4a1b0d212cf61de049f8d2f290e59d0b3814de29f0554caba166117ec004cb318e6619c8345c63e0754141c048c008131b⟩,
⟨1408,0x33a20f803881a40cc029,3,0x322c3b9877d⟩,
⟨316,0x37579d1125030414009904382000e206a0308120058029,44,0x249241348289683133418243c686b80d06160016106860f3a22f452a94360e4643b88788f4f21e43394558813c263604f8091875429bc53e0b41166105ce212850700100f44598c7330ce41546319868b8c7c⟩,
⟨318,0x37afa6ece889281c009e04e024010007103080f8060005,18,0x2eb03610b40182403e03ce0832198c1dc14aa2cbc23183fb08bd286c2838b3094f8⟩,
⟨1827,0x1babce889282000c906082c014009904382000e206a030812007c028,49,0x6f41938247041089b916d020385aa8dbd170804f873891c50fe63e048bb0d7c23184634aeb0e041ba039ecaa995742d0443944250bf6141c38140080ce41bf21c7c6331674290a34b46728d1718f859bcb351663117a50d88788aa3⟩,
⟨2035,0x33740db06082f81780a004c82581200880438184082021,2,0xb4183d7⟩,
⟨5763,0x3e81b60c105f02f01760b204e826412c088,4,0x220a566488d0efe⟩,
⟨318,0x37579d112503241820a004c821c100071035018409002c,48,0x1fd40e14ad5807c083244141dc11210b3c04f8b4185b32610185830d87f3256c48488250a5514a81c8c3ce88c6117a50d887710f119ca52a8a7c16822cbc59844250a0e00201e88b318e6619c82a8c68b8c7c1bf21c7c09e0c66⟩,
⟨1827,0x6b274da0ea070836413208003881a8090041,4,0x12c82a9c49f9674⟩,
⟨316,0x1babce889281820a004c821c100071035018409002c,55,0x106432403b81848167898b16830b66523898406160c364ad83f996492424412852a8a541d0a24985570ce11aae24383ce88c6117a50d83918d2f290e59d0b380ab1027c37e438f813c1ccc3390b318c7c29f054e8b410d172cbc5984633084a17ec2a8c50707a2⟩,
⟨318,0x6eaf2ec24a07002000e206a030816006002c0148044014005,30,0x5de8597190a54bc037006c180435e816882050ee6192032482c007a8014016083f007ae1064a5514f82a74283834314de2d04048c45e9436⟩,
⟨704,0x1b22ce8092828010006c83241820b005002641220870388184058029,20,0x2b5417448770eff0bce1e784ea05ae0b4036c463e165d1e9e231845e8a0e1ccc4b14a1b10f1⟩,
⟨2367,0x6eac1f806102080dc06001f,4,0xc36179c2ee08c6⟩,
⟨5764,0x37579d012503f01b20c906082c414009904382000e206a03080c0058029,32,0xb5c1e782d010ee1c4e17442ec093f2b54566016914f82d04339468b8c7c1e9e4b1446308bd286c0ee009f10f100202fd81738c662cb6597452a8a0e⟩,
⟨5765,0xfd075036c1820bc05702b014009d04c8258114088,9,0x106c223456947bd95992b303bf88ac9087⟩,
⟨5766,0x6f5f645a6dcd103f41b20c906082f016e0ae056028013209604502000e206a030810406e03001600a4014005,22,0x642877305a204b03f106cc0c1816b82d605a02d0a34b4b3790ee2cd431f0a7c0f4f118c1a18a6f0123⟩,
⟨704,0x1babce809282000d9064830414009904382000e206a03080c0058029,40,0x21da567434c96851dfc421c2d005ae0f3c5a18b420a54209a414416003b8027c048c3c294f82d040b9c63310e517ec3814008165b2cba339468b8c7c1e9e231845e8a0e1ccc4b14a1b10f1⟩,
⟨5764,0xdd5e7404940fc07003781820a004c823811008704001a80c205801800b004000a,15,0x3fbcad509d40bb0566030d893f05a4597446308bd141c39989629436⟩,
⟨869,0x69b833210007503041780b7058028013208701d00a002200f,11,0x3a6c1b28f8123185760adf959a2b38566c8728e05⟩,
⟨5766,0x24a0a002000e206a01d00dc05802000e8044014005,7,0xb3c04887e20bce0f384630a0e⟩,
⟨5767,0x1babce809282000d90648304140099048021c100071035018406002c,54,0x90396850db243b81b083621fb617607d80e1614aa5694ad503652b32566077f10870b405a18b420c24185a0e1430606480c9201f01eb841907700630a5514f82a745a081738c6617ec283870280102cb659746728d1718f83d3c45e8e66258a50d887882c0⟩,
⟨5768,0x1b22ce8092828010006c83241820b00500264122087040018406002c,22,0x2e895aa21dc3bfc2f3879e13a818582d605b30b4036c463e165d1e9e231845e8a0e1ccc4b14a1b10f1⟩,
⟨722,0x6eaf3a024a07e03801b60c1050026412208804382000d406102c00c005800a,10,0xad505d12b3024fc1690a0e2cba22f49629436⟩,
⟨704,0xdd5e74049410006c83241820a004c821c100071035018406002c,35,0x18582d605b30b405a1416907e221dc1b6882690510e2a2950b4416870580399846312c5117a50d88788f4f19ca31f0a7c16821a2e59a41738c6617ec2838702965d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨5764,0x6eaf3a024a08003641820b7050026412008804382000e206a03080dc06002c,61,0x116322ac5a149ba930c12f6481c0dd0d7c0dbc1b642fe83610bb038587ed968414aa3ec06120c2d06ca5914ad2964a2c1e56a83240649027c566cacc959818f6372449d0e6618f854e85fb0e05002606301c2807c2954106484385a02d0c18301eb8a0e0770596c00802e718cc53e0b41165d⟩,
⟨5764,0x6eac4940c1050026412008804382000e206a030812006e02c,41,0xefd222a39942ec061b06c41e78558967021f459d0a1b093e258a5a1063e15602cde2acc16007a2154601f0a550419118c1680b43060c10940f5c50703b82cb600401738c6629f05a08b2e813c⟩,
⟨318,0xdd5e9bb3a024a05e02dc1500a004a023010e08003881a80c205801b80c0058011,31,0x3858ad511762b4817607d80361184830b436c86480c9204f863d893a2a74596c1c2807c295410642d016860c180f5c507001005ce53e0b41165d⟩,
⟨318,0x375624a060828013209004382000e206a030812006e02c,40,0x7a81c843c70ab12ce059d049f013e068208146fc82ba2d08421c2d016860c18231863e14aa29bc53e0ab0168205ce31985fb02c00f442a8c425018c002010641eb83b82cb6597409e0a0e⟩,
⟨91,0x6f5c0e206a030810406c0300148044014005,3,0x16c05a94de⟩,
⟨869,0x6eaf4dd9d00cc84001d40e106c83041780b705802801320870400120082030014008002200f,18,0x553872112c83a6c30a0f8106ca46308728e05070a5668ad515982b7e566caec159c⟩,
⟨1556,0x69b41d40e106c832013208003881a8090041,3,0x59c03918ab1⟩,
⟨869,0x1babd3769b33a024a08003641820b0050026412008804382000c204801b00c005000f,37,0xd6c1112572098b0c172b7835e004c87070316168084790902c8c3bf86e48dd21cf60d9463e14c42d0443940c6001007ae0ee0b2d965d141c31d0a1b08bd1d6c1c8473308bc⟩,
⟨1827,0x34d99d006f03041620a004c821c08203601600a002200f,16,0x1fde56b82ec15cc06c2226436f121314aa43941c296681d6c1c8473308bc⟩,
⟨318,0x1bab1250304140099048021c100071035018409002c,28,0x6ca37e439187210c28016c63a9436117a04f803e03d708320ee063e14aa2d040b9c6330a0e0020596cb2e82c002781e88551884a⟩,
⟨1827,0x6f5f58e0b704001c40d406102080dc06002c0148074014005,17,0x773190a04b016887e20d98183022285ae01aa16b02d994f8118c1a18a6f0123⟩,
⟨5764,0x353a17006602000e206a0330184060029,7,0x20305900c890ef02c60b380c7c⟩,
⟨1827,0x6eac4ce24a060828013208704001c40d406102400dc058029,61,0xce7192435543b9877d086c2ac4b4210fb1362117881696850c2c24fc2f385dc0bb01a64ad28e27209a4144ace95992b3036c47140e212294421c2d007231ccc4b1463e14f82aa60b9c63310e51c0a5974b39166f15660b0009e07a2154637cc09f08c6141c1e1434314de2d0421280918010⟩,
⟨5766,0x1ac707c03c81d407103501a40cc029,6,0x6738c921aaa1dcc3be9672⟩,
⟨1827,0x375624a060828013208704001c40d406102400dc058029,34,0x33109970c181e3835c06832d0c59a0a428614123e43f463814360e461a180918c7c29bc53e0b410d1721ca0040b378ab3058004f03d10aa3109404f84630a0e⟩,
⟨1844,0x34dd9d012505002000e006082c0140099048821c10006101b80c0058028,19,0x374039a06d90bb01f882f386160c1816b02d985a01b6231f0b2e8df3118c28389629436⟩,
⟨722,0x375624a070030414009904382000e206a030812006e02c,42,0x30b05ac0b661680b4282d2155c355c48716742ce01f8855886da209a414438a8a540e683998962943618f853e0b410d172cd20b9c6330bf61c0a5974160013c0f442a8c4250df3027c23185070723⟩,
⟨1427,0x6eaf3a026612504001a00c105e02c015c0a004c825812208703080e006001c,9,0x118c2bb0164cace0efe21ca37cc2d0165d⟩,
⟨722,0x1bab125030414009904382000e206a030812006e02c,54,0x31e15a51c1856386db8eef1dbc39a870d0593210e16803f805b30f1c57f430b060c1c5e19883fd07210e2a1e78b3b93e80c28247c63a0c7521ee31c087a8c7b05a41c8c4630c7c299653e0b410d1721ca2838b2e966f15660b0009e07a2154621286f9813e⟩,
⟨1427,0x19d0125087416e09c048821c07e03b,5,0x5d81c7017b04cd0a0e⟩,
⟨1427,0x1a6cce8092828010006f030416e0b005002641220870388184058029,18,0x7f78e170bb017783c705932b543bfc4ea05ae0b4036c463e165d1be639983aa0a0e⟩,
⟨1596,0x3841b80d906082f01760b705602a014009d04c824410e024,12,0x20d84468ad290f92b32566034c8e28210e43946f98e66⟩,
⟨1427,0xdd5eb1f4d99d012504001c20d906082dc140099048821c0e206a03080c0058029,33,0x16860eec3ab409605d81af81b0c2ef07e60b5c168031e078e12f4265c826905614a8164c09187540f0a31f0a6f14f82d042838008165d18ea31d087e9668⟩,
⟨316,0xdd589281820a004c821c100071035018409002c,46,0x6ab863605fc59d04ea03410c741c487720e3e01aa16ccaeb158f0b4039ec6e806621b621c8438a85931178185087e8c70286c22f41690df3027c59bc55982c02cba04f03d1001018f85310a7c168221ca21285518a0e⟩,
⟨318,0x69bb3a2128075036413209004301c40d404802080dc060029,14,0xb380ab10ef043c816082c2076e36387d382e72cb85978b308da4⟩,
⟨318,0x6f5f4dc0d904c824010c08003881a80c204802080dc060029,10,0x1f404191b1c0ee0b2d165b2cba04f863e14de⟩,
⟨704,0x3757a6dce8e68c49419c0cc03641920c105b828013a09904882000e206a03080dc06002c,26,0x88d106c12f645643061666127e17703d485d61f9042b87d78efe21dc3d3c6728c7c29f05a0868b966118cc2838843914a⟩,
⟨505,0x37579d1125030414009904001c40d406102400dc058029,51,0x1aec30185dc2d0817587e490ae1f5e3bf855702ba1aae07e448707782ce859c055882c02294421c2cf165b2b325698b2d05ae1b1236286c7079d19c83e9c63e14de29f0554c68b82e72cbc59845fb0da4118c04f809e0a0e154621286331682⟩,
⟨505,0x1bab125030414009904001c40d406102400dc058029,31,0x1a0c35207780d701858b38078b11be2ac430607aa12521a007cf8d8e2cb4596cb2e81f9027c31f0a6f14f82d0431984250aa31b4804f04630a0e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨704,0x37afa6ece889281b20c1050026412008604001c40d406102400dc06002c,43,0x42b82eb0efe06c20ae8174820506823ec08438c240b3c164430606090c900f381eb84192cb631ecacc95a6076e596849d0d891b1436383ce8ce41f4e31f0a5514f82a74345cb2e165e2cc22fd84630a0e⟩,
⟨705,0x6eaf3a024a118067833019607e83c01b20c9060828013208604001a80c205001b80c004001c,26,0x2c9110f185a366c8ac8f960c923bf887710f11e9e43ac6728c7c2a745a085fb0a0e1b483e607d18d8e2cb4596c2d0165d⟩,
⟨704,0x1bab125030414009904802000e206a030812006e02c,59,0x4b849700d7c0c5a17f448c890f0bb0300896296741f2c192032494362ce0185055882c12c745668ac995aa2b525698ad2059c0c360f383fd08df0f543e207cf8f9807ae10646c703b82cb4596cb2e82c018f853e0a9d15602d04345c4250bf6154636904630a0e0e0607e409e0c66⟩,
⟨705,0xd6389284600f007503a41b20c9054826410006a,3,0x52149158ce5⟩,
⟨706,0x34dd9d112506601e00ea06c82e01600a9050026411008604001a8090037,19,0x33844870d2f290e59d0b380ab105823c20ade893a1b1236346720fa717ec59bcb350da4⟩,
⟨505,0xdd589281820a004c82000e206a030812006e02c,35,0x12e02d995a50c2c563846f8ee00f541a007c48f881f3e3638b2d165b2cba0b086ca104a1e840b0038181f9118c31f029714f82d04345c63310e510942a8c507013c⟩,
⟨316,0x6eac4940c10500264100071035018409002c,10,0x30a10f1286c22f40fc8da40278283863e0aa3⟩,
⟨505,0xd37674449612807c02400e203701800b0052005,11,0x1e344ce06b8077004b005585800d0c1d2c0919661⟩,
⟨704,0x33759a3125830416e0b00548280132090044021c0c2021,17,0x1134077039c41e891c50bac3e048b889f52bac374073d8c7c21ca29747cc1110⟩,
⟨704,0x34dd9d1cd1892c1820b70548280132090044021c0c2021,8,0x7700f7492692122406481c1601661⟩,
⟨722,0x37579a3125830416e0b00548280132090044021c10007103080dc058020,26,0x1dc113406c239c41a587ef238a17583c88d7c1f0245c499409d413ea27d8aeb0dd01cf631f0b308c6621ca29747cc1110⟩,
⟨704,0x37579d1cd1892c1820b7050026412008804382000e206101b80c0058028,22,0x1b0807c083217581dc0577249a484890192070dba0b4816014aa2d0459a4b3085442220004038f8c66⟩,
⟨722,0xd9183e01e00ea04001a80b0037,2,0x6ab890e⟩,
⟨704,0x6eaf6459d112583241820b705802b414009c04c824011008704001c40c205801b80c0058028,30,0xda15bc1da00e1474d8b5500f816ac1e585a00ade10641dc165b05803ad873314aa2a745a082a20c7a00260040b37966a2cc61c7c6331674⟩,
⟨1000,0x8801840a0030017807c022005,3,0x1f01b083d1⟩,
⟨505,0x6eaf3a20c9060828013209004382000e206a030812006e02c,49,0xb1a0b6e2d6032405ab079615201f40b8507704b14a0f8c0d058049383f8097b0f1a4848899099b22b44c2855682d20e3e07e47a790f221d431f0a5514de2a745a0868b966118cc21285fb0aa30a88444063d013c002059bcb351663⟩,
⟨505,0x37579d1060828013209004382000e206a030812006e02c,45,0x71f13e00a70a4702051af001b01e5818b0a9017581f404190f1a0ee0899099b23064568985141f225a2ab887c02d22ce859c055881f92cc631f0a5514c42d04345cb308c6610942fd855185442220297409e0010⟩,
⟨704,0x37560fd06e03681920c105d028013208003881a80c205a02a013009003a01b80b005000f,32,0x2322499c6be14810f5423581ba037521bc59945d10b190f1c484cb2b0bff27d02ab438c82d221e443ac8750c7c2ae85a0868b8c6621ca2fd8551813c⟩,
⟨1426,0x69b41e00ea06d036419009904001a8090037,6,0xb3a167005a42ac45570bf6⟩,
⟨187,0x1bab060828013209004382000e206a030812006e02c,63,0x2ffc5d782d221144d1477c89f42b3856f8ae00de019aa205c1ba87210de01e382c9166f15660b0014e02ba040a39942db85b900d817602c40c2406da35e032406490176020020c83df0770596c4ce8c0f28424c38b2e81f918f852a8a62153a2aa65a0868b90e510942fd8551854418f4297409e0010⟩,
⟨505,0x19d109403e00e203701800bc052005,6,0x2c0012c0d0c1ae03a58123⟩,
⟨704,0x6f5f4dd9d112583641920c1050026412208704001c40d406102400dc06002c,55,0x50d498a13281a0227d84ee88212ca45918aeb15bc0fd4374873d8e9b16aa4b145c20dbd1b70381038f81f9209a49383f8097b0f401e34897113213364c28a428aad2ce80b4887910ea18f85378aa98d172cc243945fb0c7a14ba3e6088800101be659bcb351663⟩,
⟨1427,0x359212807501c40d403701800bc052005,4,0x2581ae03bc074b⟩,
⟨704,0x1babce8830414009904382000e206a030812006e02c,73,0x12651f6e32647e581741630113c0c18bbf08c62e6c5e08dc911ac1fbc6bc11601af84d1499409d413ec2774aeb95912b9c56f8adf95c02b78277055591c524881c7c2c98ce8209a3484169124e0fe034bcb3a097b0f401e34b38099b23064c28a0e8c0d15621648160166318f85378aba16821a2e598463310e510942fd85518a5d027800406f980bb⟩,
⟨1539,0xd7a03581a8073,3,0x2e885ea0bbd⟩,
⟨1545,0xd9084a01f00ea03901c40d403701800bc052005,13,0xd1c0f00339c6740c921ab21dcc3be812c0d0c1ae03a58123⟩,
⟨1594,0x7b03681820ba05b82c01520a4050026c132087,6,0x8b891112b4039dc7388e7b⟩,
⟨1827,0x1bab064830414009904382000e206a030812006e02c,58,0x3f78d7c102e4ca066a89f513ec3c5caec15be2b22563c5c28dc0258a18e8a41948221bc471438c86090c061eac3d507f020ac59943c7165617fe2ab416910f021e443ac8750c7c29bc554cb410d1718cc43944250bf61546444052e80101be602ec9871421181e2674160013c⟩,
⟨1844,0x35edac709403a81b40d904c81c40d403701800bc052005,15,0x2e805ea0bbd18fe4fa087c10f62d0c32203b986830d0c1ae03a58123⟩,
⟨1954,0x1ac7133092c2e00f307502000e206a034014006002f,8,0x163420305ac0c880fd41fb040b9483⟩,
⟨345,0x3757af6d4de9b04960f906d03641820ba052028013209104382000e206a03080dc06002f,37,0x7ef02b235f06bc1346268a27d0adf0de019aa1e885c292c50c74520ca410e0227d043f087c10f62aa643945fb0a5d1f3044406f990562cac1c8439a166f00205378b410c7c⟩,
⟨1594,0xda06082fc1740b705802a41480a004d826410e037,2,0x31d0939⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2524,0x6eaf5360f807503681820bf05d02c01520a004d826412c09104382000e206a03401680b005002000dc06002f,28,0x3663adc4f58cb11c324ca06738b551af835543f507ec0fde242840b95532ac05a088728013002037ccb391674290a0b4868b966f⟩,
⟨2525,0x3757a9bd3666881f00e006d03641ae0c105f82e81600a4050026c13209104382000e206a03081680a004001b80c005e01b,51,0x2d3093b018627463adc5b18eed036815588040d7c0b4044449940efe13e85670ac8959e2c5657f4af895be2b8056f07b78de019aa27709ba93fd21862f5ca9d10e51f30004c6f987f00e421cd0600001029bc5a0869682d217ec345c63e166f⟩,
⟨2524,0x6eaf5360f807503681820bf05d02c015a0a9050026c13209104382000e206a03401680b005002000dc06002f,11,0x27acadf1328206635f073507ef13b8205caa99682⟩,
⟨1594,0x3757a9bd3666881f00e006d03641820bf05e02e81600ad050026c13209104382000e206a03081680a004001b80c005e01b,26,0x83792b02b7a56f06f00cd513b84fcc84513e813ba43946f982d217ec345c31d11c50e421cd0b378c0000205378b410c7c⟩,
⟨187,0xdd5830414009904382000e206a030812006e02c,57,0x144228963adc1d90f1720662c5c6da0db516402e4431d0bda290a59d01690159238a1c8439a07ab0f541fc082b16650f1c5958b37859215661c8c600165b133a303ca10930e2cba0b006f9841e017631f0a6f153a2d04345c872884a17ec2a8c2a2111018f4297409e0010⟩,
⟨345,0x6c8c2500ea04001e40e206a02c00c0052005,7,0x1b484aa094a02601df43aa9467⟩,
⟨704,0x24b07503681b20c906082dc1600a9050026410e036,14,0x44a0f81290427d487695d61ba039f073d90e514ba3e608880f4f⟩,
⟨1594,0x37afa6ece8892c1b40d9064830414009904382000e206a03080d806002c,37,0xb1a16b016dc1b305870c9001f01f403dd170a0ee0893924d2424480c90386dd20940b0038f81591aae43b863e14aa29bc54e8b34966117ec444063d0010117a598c45b90f2⟩,
⟨1827,0x19d107c01c40d2029,2,0x2c00776⟩,
⟨2524,0x1bc0cf06503241600a0048822010e04e,3,0x2d1082d0ed0⟩,
⟨2525,0x1bd7ce889984960fa07c02000e205001800bc052005,12,0x10182c686458b5802601fa83f606c4102e1c8ca6f1553⟩,
⟨1594,0xdd5e7444960d9064830414009904382000e206a03080d806002c,43,0x340441093140fde50d46be133113ea27d8b2916462bac374873d889424241c7c4ee924e0fe02e144bd87a00f1a44b8899099b261418e87a790f22aa65a0868b966121ca444063d0a5d002022f445b8c66⟩,
⟨308,0x6eaf593a6ece889984960d906082dc13208003881a80c204801800b0052005,36,0x101e50909708c891af834043f607ef1a0c205040b8134170a1e348979132133644b455710f81aaa05643bc0c7c29bc554cb41166117ec4440b37966a2cc6521cb3d9674⟩,
⟨2443,0x1babce8830414009904382000e206a030812005c02c,40,0xf2c4b48666898b13ea355c4fa15d6155c374073d899b13341b743c696692cc2439452e967419d03484697948718f837e438f81342ce02ac431d1663116e22f405d801002782a8c4250c66⟩,
⟨2525,0x1babd6489984960ea04001e40e206a02800c005e005,20,0x1ad62bf058d080f030a2d606448d7c0fd41fb03f788172aa65a08666967419d034846979487⟩,
⟨2731,0x6eaf5939d112583041520a004c821c10007903881a80c205801b00c005e02c,22,0x3cd897b2424449c5c289dd1a802f6c66695602d0431988880010117a59d06740d211a5e521c63e07e5⟩,
⟨308,0xdd5e7441820a004c821c100071035018409002c,36,0x13ec5054aeb079b1cf625ec909130a155c355455587a00fca262c38f81342cf6521cb3a1670156218e8b37966a116e598c63310e510942fd85518a5d0278004045e80bb⟩,
⟨1594,0xd37690049612807503681b20c9060828013208704001c40d403a01b00c005c02c,14,0x3d5125911701f4416006de0db205646ab90ee0f1c2fd800810f2⟩,
⟨345,0x6c8c2500f807502000e206a02c00c0052005,2,0xac8d57⟩,
⟨2443,0xdd5eb1b2ec24b06483041780b805b82c014008804382000e206802800c005e029,18,0xaeb959013ea36f49690b571af80ee03f507ef0538205c12915532d0429740918010⟩,
⟨2731,0xd9083e01d407203881a80d2029,9,0xd1c0f00339c6740c921ab21dd83b9877d⟩,
⟨2443,0x6eaf58da3ecbb09984960da06c83241820bc05b82c014009904382000e206803080c005e029,11,0x43b46da948307702e1420c8b91131643948880f4f⟩,
⟨2443,0x1bab064830414009904382000e206a0308120058029,41,0x252053810641dc105613162aac30187ab117859589f40bff155a05640918bf6002022f4607965b2cba43a887590f221e01fc031d097b261c2674a108134017604f0551884a18cc5378b410c7c⟩,
⟨3596,0xdebec8f3a026612582000f207103501840b005001800bc022005,20,0x18fe349465b8afc16b0205c2db858806cc0dd4052864807d002001ef8c7c295454e8aa98c7a⟩,
⟨5765,0xdebe9b44cc24b07503681b20c905c02c015209904382000e206a034014006002f,12,0x1a4833885ed87a22aa655805fb166f2cd4355c87710f2⟩,
⟨1779,0x6eaf4db9d012583241820b0050026410e08003881a80c205002400d805e028,37,0x10ed19103dbc64e8cb719aa5a148e288b105801bcc1dc0e0c18f85a08872884a17ec3e608880010117a596cb2e897b261c31984ce90ef0fe059bcb350d5721dc50848790aa3⟩,
⟨1779,0x3757a6dce8092c1920c1058028013208704001c40d406102400d805e028,18,0xac910ed1b7a520c1dc0b55170a10645ae06f3117a596cb2e8f4f21de5084551966a⟩,
⟨1779,0x1babd36e7404960c9060828013208704001c40d406102400d805e028,15,0x383020c83a60de6355c877168218cc21285fb0010117a50848790aa3⟩,
⟨1594,0xdd583241820a004c821c100071035018409002c,20,0x5801c8437808bc0de6262c31d0c7c29bc5a084250aa3017650844bd930e18cc267409a013c⟩,
⟨1779,0x34da12807503681b20c804c82000e206a02400c0052005,6,0xb3a167002b22ac45570bf6⟩,
⟨2443,0x3645ac707c83681b2099,3,0x4fa087c10f6⟩,
⟨5765,0x1babd646a6f2ec24b07c03c81d40da06082f016e0b0050026410e08003881a80d005001b00c005e029,33,0x11fb036632c444b15d619ce27d470c8d5525a42d540980d7c07701fa83f606c40fde0a7015d081704a45378aa9968221ca297400996722cde048c0080e66⟩,
⟨5765,0x3757b22d4de8fb2ec24b06d03641900c105e02e816e0b0056828013208704001c40d406101b00c005e029,29,0x13ff26fa422844896081dc63bbc6da8df31f9638641dc0b1716aa10645900b5c17225a148880c7a2ce85214555898b2ce434b4b378c7c⟩,
⟨5765,0x1babd916a6f47d97612583681b20c806082f01740b7056828013208704001c40d406101b00c005e029,15,0x94814e041907704134b428aab131634b463e16822ce459bc0918010⟩,
⟨310,0x3757b23d6389984960ea06d03641820bc058028013208704001c40d406802800c005e029,13,0x9f6026c3a6440b87a22aa6439452e815900202fd8a6f1682⟩,
⟨5767,0x1af6d6383581a8073,3,0x2e805ea0bbd⟩,
⟨5768,0x6c8c1d407203881a80d2029,3,0x31fc3bb0773⟩,
⟨310,0x6eaf647ac7d1f65d84cc24b06d03641820bc058028013208704001c40d406803080c005e029,16,0x21f636d46f9948307702e1420c8b91026c44400ac801017ec5378b410c7c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨310,0xdd5830414009904382000e206a0308120058029,42,0x129029c08320ee082681362d105a1c87c10f602b25a143d587aa0fe059943c708bc2cac1bcc0918c7c29bc5a084250bf61546004045e80bb261c2674b2d965d1800303ca108134027859bc559863a⟩,
⟨5765,0x3d81d40c105b82c01520a004c822810e036,4,0x1f0239dc44a0e7b⟩,
⟨5765,0x1a6ed2005e01d40da06c83201820a004c822810e08003881a809003a01b00b8058028,21,0x7aa24b222e03e896851a802f6c6668ce81a42355c69794872ce859c05588aae0dbc1b643c70bf6⟩,
⟨5769,0x1a6c12583681820ba057028013208701d00d8058028,16,0x22e227d48888e712bac56808e28e7b24941eac39086f0117843948880a5d⟩,
⟨187,0x6eac1820a004c821c100071035018409002c,60,0x28a83adc1d90de32066471436f95be1ef63e0c448958f2b1a35006e08df317b60e981dc0b18199a10645900b9119d027746908d571a5e521cb3a167015622ab8b4487f02d0a04d831d097b2cb62674a10930e2cba04d045e80bb002031f0ab0168218cc43944250bf615463e60888013c⟩,
⟨308,0x69b44962300b803e01b40d90648264100071035018406002f,17,0x7a2170a332845e948328b651446ab82d221da43b8a338c7c1a2e2fd8b37966a⟩,
⟨187,0x37560c10500264100071035018409002c,64,0x205a0edc58c041916401e58a1a911125a445c44fa89f624241c0c3aa895b199a33a06908d571a5e521cb3a1670116e2ac42c901340f401e34557165d1338507c9868c0e2cb65680b2d16502ba856906c50d8e1b1a36746d200bb1f30297463d1110027831f0aa996821a2e5970b2f166118cc43944250aa3⟩,
⟨308,0xd9169b84960d9064826405c02c,7,0x1e344cd942121dc59583ca9661⟩,
⟨310,0x1babd9169b82000ea07003681b20c906082b414009903e0100074028,26,0x89c10872c144c5883795d51aea4af4a41948113ec27bc8e290de0de01c64872931b1af043a88759656261c598c8770a0e⟩,
⟨310,0xdd5ec8b4dc10007f83a81c00da06c83241820a004c821c0f8071035010006002f,28,0x29042258747119625a422f030481360c062ffc9278c0f2cac598c87710f029bc5a088728a0e263635e000810ea21d643c83f287f0⟩,
⟨316,0x6d3b643a6ece884001920c105e02e81700ad0548280110040,7,0x56f8aeb0f1713ec48bc8e29212⟩,
⟨310,0x6eaf4dc10007f83a81c00d9064830414009904381f00f0071035010006002c,39,0x510893612df2c8a2258aec95d5232c4b4845b81f90e3e04f06738d552cde59a8b3b12492cc644c898514222842507409b07f00268355c7a790f229bc5a088729110141c4c6c6bc0010⟩,
⟨1594,0x1a6e125836419009903c012005c02c,11,0x1e344cd9421155c355cb3a1670156259583ca9661⟩,
⟨1942,0x69b41b40d906402640f0048,5,0x16741aae59c05570ab1⟩,
⟨2726,0x6eaf64610007803a81c00da06c83201820a004c821c0f80780240100074028,16,0x154c5754aea09e01bf227d04fb07210de0439498d8d78261c598c3cb0a0e⟩,
⟨1844,0x1bab08003fc1f20ea07003681b20c8060828013208703e01e00e206a024010006002f,23,0x22588cb12e125a422f039a0aa613165378b410d1721ca4c6c6bc00102cde2acc3f28c00181e598c3cb0a0e⟩,
⟨5765,0x34d810007f83e01d40e006d03641900c105e02b41400990438100074028,29,0xfef22ea44449fe8efe26fa387473511b42b3c56a878a92b22c0a56f8acd15d413c047146fc89f413ec1c8437810e522204c38b318a0e⟩,
⟨1545,0xdd584001fe0ea07003681b20c8060828013208703e01e00e206a024010006002f,46,0x8dd926b1ee04d849f9944226fa480096f93ff2c38581444b15d92bac57508cb12d2117818243c296851a5a52146ab8734249e4c38b2b16630f2c5378b410d1721ca4c6c6bc0f982220283800816722cde2acc3f287f0⟩,
⟨310,0x6eaf4dc10007f83a81c00d9060828013208703e01e00e206a024010006002c,30,0x96908b71400164caec871f2c9227c098b948e1aae59d0b380ab12cc644b8899130a2842182431d013600205378b4110e52220283898d8d78⟩,
⟨1545,0x34da0da06c82640f0048,4,0x1aae43b85570796⟩,
⟨187,0x1bab0608280132071035018409002c,22,0x304941f2cb436386d201361f3031e88880d7c141c318c6328c641464360405d8c7c2cc231984250aa3⟩,
⟨310,0x21d06d03581a80be05c02dc14c096,5,0x10a1257a52089f115c8⟩,
⟨1594,0x6f5f6439a212506601b20c9060828013208703881a80c203c01800a4048005,21,0x12c0d982aac2d704460b40118c77f0e5618f85378a7c10f21e9e231845e8a0e1ccc4b14a1b10f1⟩,
⟨1594,0xdeb89281b40d9064830417c0a004c81c40d406101e00c0052024,30,0x960aab0dac34a809b13e22b3018e8a6f10e521d443ac87910f000245974b3188c6117a3998962943621e236908770ce51464283868b8c7c⟩,
⟨1594,0x1bd712503681b20c90608280132071035018406002d,52,0x1a022c187e10c2406162c649c313560e2a0be0039810f0b583c5838385a0211e118c77f0e562be456f0acc1581026c3ad8390863a24a03998092165d258a36900091663286c4fa087710f11e9e43ac8750ce518f8531068b90e50f9628c83de0a0e⟩,
⟨1844,0x69b44940ea06d036419009904001c40d4048,6,0xa1b08bd0c28164868b8a0e⟩,
⟨1942,0xdd5e68843810006082f81600a004c825810e061,7,0x6306f9918c1dfe57508728010⟩,
⟨5765,0x3647ac710e84a01d40da06b035017c0b805b82580e206a03300e0060029,7,0x1aacb4406d6191034a809b13e2⟩,
⟨5769,0x37579d010e03e41b20c105f02dc1600a004c821c0e206102080f006e030,6,0x9a307960fe2597487e8e66⟩,
⟨5770,0x110038818408203001680a4022005,5,0x20500a001b41eb8419⟩,
⟨2366,0xdebeb1f4d824a07c83a81b40d9060828013209104382000e206a02400c005a029,32,0x18fe0c30223007308c616806e48e282b305a1434312501ccc22f449f1436131643e087b10fd29bc558087287cb0f785974b31812400201d505070df3⟩,
⟨2366,0x6f5c4940da06c830414009904381c40d406102400c005a029,39,0x339c6aa8c9217b60c30366804e0d0a04b013212c5117a2aaca1b0d2d290a43e80ac893e07705a283aa14aa29bc55805fb16722cde2accb2d965d2cc61cd031d0a32141c31f00920010⟩,
⟨5771,0x6eaf58fa6c12503e41b40d906082b014009904381c40d406101e00c0050024,45,0xce101341118305860d0b40425823183d71dfc39501dc16442c70566038a8a54255e04d84b08eb624a0399846312c5117a50d84c590f821ec43f46ae946718f853e0b4110e514642838b2d965d2cc600406fc8721⟩,
⟨3537,0x37579d007c03c81c00da06c83201820be05b82c01520a004c821c0e206102080f006e030,20,0x23664f9472f144225be24dc9ff95bf2b7a56f073e0dd00fe239dc6e88c7c1a2e43946fc8e66⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3537,0xdd5eb1f4d824a07c03681b20c806082b014009904381c40d406101e00dc060028,39,0x56b070b05d8036630b41b103850c9201f01eb841907701c546e88eb624a039989629436290a43e81690c7c295453e0a9d16821a2e43945fb0a32141c596cb2e9663002600406fc8721⟩,
⟨1942,0x6eac4940da060828013208703881a80c2048,49,0x41910440ee04aa071512c81e585120d57026c43e887b90f518ec494073314360f9c22f045e8dd12d161c8449f01240020519caa9956021ca2fd83d687cb0f7859bc55996682cb65974b3187340c7402ec4251682146428385518c7c⟩,
⟨1594,0x375624a06d030414009903881a80c2048,11,0x36903cb07340c7428c85070c7c2d04212855180bb⟩,
⟨704,0xd37092c1d40da06c83241820be05b82c01580a004c821c06c028,15,0x42484fa8dc92ba8566009b0eba0e2e0b008728a5d21d443ac7a78e66⟩,
⟨1844,0x69bb3a224b08803681b20c906082f816e0b1050026410e07103080d8060028,31,0x4db878b01b7211e0e1472a007c07ba56f0acc0b852b960ee009b112711304c348250eb624241c7cb3090e52220004c00810ea21d63d3c45e8e66⟩,
⟨704,0x6f5f4dc24b06d03641920c105f02dc1580a004c821c10007103080d8060028,26,0x75715ca21d856b0ad58fef0bb00db461683850c92020020c83df074c1cd01600c7c295454e85fb054418f4004045e8e66⟩,
⟨704,0x37afa6e12583681b20c906082dc1580a004c821c10007103080d8060028,14,0x73113e42b941c5c7c0927a0580399863e0f98222043a887588bd⟩,
⟨704,0x37afa6ed36892c1f00da06c83241820a004c821c0f2071035018406002d,43,0x31fc3e28cbb102820885c28bdb290633146711687240e1f3860008b012f6303c98706ec116e0b0045e82d202b243b887590ea18f85378aa995601a2e43945fb07bb0f5a1f2c7cc1110002059bcb350c63⟩,
⟨1844,0xdd5e9b84961c007b030417c0b7058028013208703880c005a028,17,0x73061616803e4965d229426d06bc071f13ea464073b968221ca29740920010⟩,
⟨1942,0xdd5eb244cc24b0e003041760b805002000e206a034018406002d,6,0x3d80b85232a449c63e1110⟩,
⟨2366,0x34dd9d106082e8162028,2,0x909071f⟩,
⟨1844,0x6eaf59224b07b030417c0b7050026410e08003881a80d006101b00c005a028,19,0x1ec0500041903180e98b2e893e0e2625ec3cb0734112c31f063310e50f76297400808bd⟩,
⟨1844,0x6eaf59224b07b03681820b7050026410e08003881a80d006101b00c005a028,18,0x8888efe1bf25684acd07171efc45c47c0927a25981cd07330c7c18cc1f2c7cc1110⟩,
⟨1942,0xdd5e6884960f6079030417c0ba05802b01520a6050026410e0790388184074036,20,0x1c343d8077c91c7211e3c7878a95be2b345764aeb95d62ba821f863e10e51f3044406318df9⟩,
⟨704,0x6eaf4da0da060828013208703881a80c2048,55,0x5d034a07c519122e6c65f8bd61af849fc3cb096b240e1f384a308b012f6303c987165d0dd822dc39a0d4017b633346740d211a5e521cb3a16700b242ac437982c018c62ab8304946718f85378ab016821a2e31984250bf615461eec3d687cb0c74049000800bb⟩,
⟨1844,0x69b01b40d606a030416e0b005602981400990488238110087,7,0x38a07741598026c494073310e5⟩,
⟨1942,0x7903681b20c906082c01580a004c825812208e,8,0x1dfc3ba0acc93e221d843a88758f4f⟩,
⟨1968,0xda8099849617007982000e2068033018406002d,5,0x8140f8a2e146489483⟩,
⟨2174,0x67404cc24b07903c01d40e006d03641920c105f02c015e0a60500264122087,20,0x286a51f08c80dc013d63fd0b2895d52b1c4f9087610e52220297498710ea21d643c87a78e18⟩,
⟨2174,0x19d0133092c2e00da06c83241820be05802bc14c0a004c824410e08003881a00c2030,13,0xff31a0c563440b8dc0170a520c43f0c7c1a2e31e87a78e18⟩,
⟨1942,0x3757a6c12583681b20c9060828013208704001c40d406101b80c005a029,57,0x11e719624e189610e6c19ce36d4b1987961a384f9887690ec0f6033a06ac890c1af84a0893f887e258a1cd082b0e180dac0ee009600ab0d0c1d2caa995600f96444009207dc2cac1eb4b2d965d1e9e2aac3018bff02b200405fb14de2d04303cb3190eb21d443c08790c7c⟩,
⟨321,0x1babd36092c1b40d9064830414009904382000e206a03080c005a029,41,0x1483028243b082b15c913ea22a084910901b925750acc01361d74494073308bc0f2c2aac3018bff02b231f0a5514de2d0443945fb07cb14ba004060796630fb859583d690ea21d643c87a790f0⟩,
⟨1942,0x34d80f606082dc1600ac0548280132087,2,0x73b9250⟩,
⟨1968,0xdd5e7404cc24b07d03241820be05802a414c0a004c822010e08003081600a0030,26,0x7f78e650bb056a81b68c2d2ba80e1432489f501000f7c0c603b81b80278ca55153a2d0443942a20c7a14ba0040b2d965d⟩,
⟨321,0xdd5e9b04960da06c83241820a004c821c100071035018406002d,57,0x12511f9250d476f89e82ca6576078995922b2056446e003b818480f7c8a50b750c9216802fe85a91af8176093f900d22dc1ec05c292c50f2c520ca4110de0de01b98390814118f854e8b410d1721ca2fd83dd87cb222031e852e930e0fb859583d6965b2cba598c8790f4f⟩,
⟨321,0x6eaf4d824b06d03641920c1050026410e071035018406002d,21,0x125227c45754aea119624fe4c6c6be0d7818ca31906c0814121d643a868b90e50f961f70b2b07ad⟩,
⟨1942,0xf907903681b20c105f02dc1600a6050026410e040,10,0x85092ba282a57344fa89fb21f63a648728e66⟩,
⟨1968,0x33a024b08801c40c203001680a4022005,5,0x205053801b420c83df⟩,
⟨1942,0x6f5f5360f207503681b20c105f02dc1600a6050026412208e04382000e206a02000c005a029,17,0x9b413ea1a28b3a15d62b1e05640d9879629bc43945fb0013024800406f98e66⟩,
⟨1844,0x1bd7d4de9b01d40da06c830416e0b0057828013209104382000e206a02000c005a029,9,0x734280c4fe03cb0eba24a01f2c6f98e18⟩,
⟨1942,0x1ac7133092c2e00f304001c40d406603080c005a029,9,0x8140f8a2e14b440c88290a520c6950c7c⟩,
⟨2174,0x35edac7d1f05c01f20f207503681b20b0050026c13209104382000e206a03300c005a029,12,0x10282e443e296881b6a31fcb4390fb131643e087b0df3⟩,
⟨1844,0x1bd7d4de9b04960da06c830414009904382000e206a03080c005a029,44,0x13620c2c34a07c51924339c02c004e1a3809704850d2d2d0c056443f07960d0c1d2c45e12c50e6841581dc07b018f852a8a6f15532ac02fd88880a5d024800403ee16560f5a596cb2e8c00181e598cb39166f⟩,
⟨2174,0x34d80c105b82c01580a9050026410e040,7,0x57584fa8e7b1ba049408728df9⟩,
⟨2536,0x3757a6c12583c81b40c105f02c01520a6050026410e08003881840b0030,27,0x39942ec01b306da57581c2864913ea020020c83df03180ee05ed14aa2a745a08872854418f4297400980102cb65974b318df9⟩,
⟨2726,0x6eaf6460f907803a81c00da06c83201820a004c821c0f80780240100074028,3,0x4d145530d78⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2536,0xdd583681820be050026410e08003881a80c2048,44,0xd1438601dc07be01722a9848702d2290a521c4f409e318f8345c5fb0c7a024800403ee165b2cba59bc37316560f5a37e445e087e0de01eec98716630e421cd0559814115462128b410a5d0c741f2c05d82c0⟩,
⟨3034,0x19d0125858010007103081780b0011,4,0xc9210641ef8c7a⟩,
⟨3269,0x1ac707c83c81d40da06c82e01600a90500264114087,2,0x701098b⟩,
⟨3298,0x1ac8d4de9b04cc24b07f03681780b0054828013a094048823811008703881840a2040,17,0xfb0260056947e496432b1c2c5c6da89e61dde2e145900b91222059589871663⟩,
⟨3537,0xdebeb1c1f00f207502000e206a03401980b405802800dc06002d,11,0x324867387c51aaa205048515532ac059c81690d17⟩,
⟨3269,0x6f5f537a6c12583f81e40da06c82f01700b6058028013208e04382000fe071035018408003e01800b405001f,48,0x1648068058b868a1dda5644ae00de019aa37442498b750c923388b3a02d2198a31f0a758d170f5a151063d0f982220004c0920010261c303cb378df90e424b1446c88bc2ae8421c2d005a907702f682fe8bf62a74596cb2e9663⟩,
⟨1844,0x6eac1b40c1050026410e08003881a80c2048,62,0x5ac0b1a16d02ca44108b75154c1f141690b8512203220a42948328b65144662914a11b216802fe85a91af8176093f900d22dc27504f408bc258a21f837807210e68519c63e153a2aa655d0b410d1721ca2fd83dd87cb18f42974b2e930e2cc61f70b2b07ad2cde2acc0a082c00c7402ec551884a⟩,
⟨2174,0xdebed3b643a6c12587041fe0c1050026410e07103080c005a029,26,0x34308bc196238a07270ee720ac38606f983b80f6052a8a6f07cb02480040b2d965d2cc649fc3ee16560f5a5750acd15d6⟩,
⟨321,0x37560da060828013208703881a80c2048,55,0x386877c8f60211e1c2c78f0f151bf21bc0373072110fc339c6aa90fb24a456f8acd15d92bae5754aeb15d4232c49fc98d8d7c1af0318c6328c641b021cd0b39166f156605043ee130e2cac598c1600c7c2d04345c872884a15461eec3d687cb01763e60888063a⟩,
⟨704,0xdebe9b73a224b11803681b209903881a80c204801800b405200a,23,0x43b4379879600001b5436901cd0d0609705ed87550e461a6c63e14de2aa655805fb0aae2cde59a86318609⟩,
⟨1844,0x1a6ed36e5dc4962300e006d82f00f207503681b20c105802bc14009904001c40d4048,22,0x5ed8ccd1a8033a04428d2124f434bcb3a08b72ce0164855890ed1a2e59848728bf614ba1824b2e965b⟩,
⟨321,0x1bab06d030414009903881a80c2048,44,0x110a49e845b82d2290a520839a093e05805974926930d2cb6318cb3795c92cb4575055706092cd436246c70d8d1b3a36900a08f9814ba444031d0c7c2ac05a0868b966105ce3198872884a17ec2a8c3e580bb⟩,
⟨704,0x6f5f4da24a075036419009904001c40d404801800b405200a,7,0x22f416414362ce018505588a0e⟩,
⟨1594,0x1bd7d3689281e40ea06c8264100071035016809003001680a4014005,25,0xc9219ce0c306aa804e12141a1813208bd155650d869690f121e4339416014de2ac0345c5fb0a0e024859c8b37966a⟩,
⟨1844,0x6eaf2ec10106d830417c0bc050026412c090044021c0e206102080dc06002d,13,0x13471af835e030680b90fe60ee0a7c16822cc231983de0010⟩,
⟨2174,0x37579d112504041fc0c1050026410e0710350184090037,5,0x8dc136e35f05190a0e⟩,
⟨705,0x6eaf58f9d112503241820b0054828013208703881a80c2048,49,0xe3f0e6817582cf05a000e60c2c3e4893f1af04d1c43f0efe2b38570078f118c1f025758ad602c11ba039ec73e16822cbc5984872884a0f9605043de0e050248004005d8e661d6c33905190a0e18cc345c63e0df9117a50d88788aa3⟩,
⟨2174,0xff06d82f81780bb059028013e096,6,0xad71108213846088909309⟩,
⟨705,0x1babd36e7444940c9060828013208703881a80c2048,59,0x52840ce85ab012201f020c85a0077017583fb087e2d064c246be05e70c1a185895b07f3127c412852a8a540582231845e943621e23394a5514f82a7459845fb07bb0f5a1ef0009966f2cd439986720d171bf21c7c31d001014642838a0e8c0d028202ec551884a05ce5a0863e0c66⟩,
⟨2181,0x6c8c1d40d906082dc1600ac054828013208704001c40d4038,5,0xf8112c239eca338e05⟩,
⟨705,0xdd5e9b73a224a060828013208703881a80c2048,57,0x18b1af01758b41948e10fc4c243058d7c0bce183430b12b60fe624f88250a5514a82214b1e8e8505a4231848c88bd2ce850d8b38061415620b046fc8e660e3e3390a6214f82ac0345cb308bf60f961ef031d001014642838a0e8c0d028202ec551884a05ce3198b410c7c⟩,
⟨1844,0xdd5e7401fe0e006d830417c0b0050026412c090044021c0e206102080dc06002d,29,0xfee0bb00e14ad505e72baa01f020c8eff0c2c46341dc07340fe60630a5514f82d04598463310e527e8507451907bc0020596cb2e88c6⟩,
⟨2181,0x33a01910a0036c1820b704c8244110087040010406e030,12,0xb40168c2f38efe0ba25668ad5158f2b1a59744630e66⟩,
⟨1499,0xdd5e9b73a024a06d83641920c105f02dc1600a004c821c0e206a03080dc06002d,31,0x176c2ee01a61c4038743450dbd110a1cd0b3a16771e9e339463e14f82a745a0868b8bf6280028c80098124002059a873307f118f624e83de0a0e⟩,
⟨2329,0xdd5e74049419e08003fc1b60c105f02dc1600a004c822010e07103080dc06002d,16,0xb46179c2d005d11b621cd063e14f82d0428c8b2e88c6141c399863d893a⟩,
⟨2401,0x32ec11004c822410e071030810406002d,8,0x40a01b41eb8419077037cc15d0010⟩,
⟨1499,0x6eaf4da24a06082f816e0b0050026410e0710350184090037,28,0x123256a89a3168905a459d0b3807f1156231ec2ed893a18f8345c5fb0aa3028228c83de09612cb659741608a0e01762128a551682⟩,
⟨1556,0x34da0ea070836413208003881a8090041,2,0x30a10f1⟩,
⟨2085,0x19d012505001d40e006082fc1400990438200078030,10,0x33408250c2c45d852c89d4118c22f4a1b0a0e⟩,
⟨2487,0xdd5e7402000e006d830417c0bc05b828013209004381c40c205802080dc06002d,37,0x15af2c923858a12941e185a30902ec0d01070a35e032486481af8179c05b807c01721064306861607701fcca7c153a2cc2319851907bc00202584b2d965d29545a084630e66⟩,
⟨2536,0x33a00db05f02ec16e0910438184082021,8,0xcf8385c88d05d80b4017702d6165d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨705,0x6eaf4da24a060828013208703881a80c2048,40,0x10fc17606be05e70c1a18584f412b612f61c4c4db8a54255e176c4128e66118c4b1445e94360c280b0431d0c7c29f05a081738c6610942fd855187bb181a50740a08a320f78283805d8010⟩,
⟨1499,0x6eaf3a019007e0304160091044021c0e206102080dc06002d,10,0x1a0830b0b9a1f2449f8d782d041ef00920010⟩,
⟨1499,0x1babce809281b60d906082f816e0b0050026410e07103080dc06002d,20,0x2b54246477f93470bb6221439a07f118f624e8a7c0a320f782584b2d965d141c52a8b410e66⟩,
⟨869,0x1bab125030416e0b0050026412008703881a80c2048,31,0xd9403e005b08320ee03f9818c2cc20b9c6330a3200202584b2d965d141c52a8b410e6618ec50d845e85db24a01f2cb3182c1028202ec4250aa3⟩,
⟨869,0xdd589281820b7058028013208703881a80c2048,44,0x24944c1c70c16451dce57546bc118c1a0216fc17f830b05f001cc06a85a00cc436c41b28c7018ec50d845e85db24a031f0a6210e515461f2c0a087bc024800404b0965b2cba598c1608a0e01762128a551682⟩,
⟨1499,0x1babce804001c20c105f02c0140099048021c0e206102080f006e030,17,0x60e2b540e14aea007c07ae10648c603b8031852a8b4110e514640040b2d965d⟩,
⟨1499,0x6eaf3a0100070836c1a00c105f02c0140099044021c0e206102080f006e030,14,0xad505cf1dfe39942ec05e70c2c19882ed94f82d04439451908c6⟩,
⟨869,0x6eac4940c1058028013208703881a80c2048,29,0x5dc0bb018588b609d40bb631c063b08c6286c22f0962836529f02a8c3e5814114641ef04b0965b2cba598c1608a0e01762128a551682⟩,
⟨1499,0x1babd3604001b60c105b82c414009904381c40c205802080dc06002d,23,0x176043f05e71af8185830689e8256c25e882b09b718f624e846314f82d041eec51907bc2cc6295052a8e66⟩,
⟨1594,0x6eaf4d8100070836c1820b7058826410e071035018408203601800b402200a,18,0xae688992c923ad89838d010de01c846bc00b700b602e4b4110e50f761ef00080a55⟩,
⟨1499,0x6eac4940c105b828013208703881a80c2048,63,0x591498395c91af0340444c85bf06161b5817c007301aa1a0c2d00aab13d018f0696897a02b21d5082b071320940ee031d16722cde2acc87e8c7421e250d845e85db18f85310a6f168205ce3198872884a17ec2a8c3dd87cb028228c83de0124002002ecb34165b2cba598c16092af14a829541b28a0e⟩,
⟨173,0x1babd3604001c20db06082c414009904381c40c204101b80c005a011,23,0x56bcb24860e260e34043780385015a02dcb45007c07ae1064a5516820f7628c83de00102cd0598c52a88c6⟩,
⟨173,0x375624a060828013208703881a80c2048,49,0xc9219ce0c306aa804e1214099055586860e260ee005696722d0e59bcb3b8ab3123e43f4878943611784b142ed92af06ca596cb2e96632cd00b04092001018f85378ab016821a2e21285fb0aa301764fd06069400283a05045190a0e⟩,
⟨705,0x37afa6ece889281b20be05c02c014009904802180e206a0308120078030,40,0x1fde0e142eb020e0bce30b47a602ba0c2c192416103d708321c0c1db813e295453e0a9d0d172cb85978b308bf6118c22f4a1b06141b4828c863e0a0e2b583628acc8d892cb659686c70fa7⟩,
⟨869,0xcdd65dc33c19c0cc036c17c0bc05c02dc1400990488184082021,13,0xf3c1fd43be48570faf222a421c2eb059e0bb816b0b2f165b⟩,
⟨706,0xdd5e74449410106082c014009903881a80c2048,49,0x6830e461a6c38f82c21e9e4df4366060f0c2c0d9452d14de29f0345cb3093f42800050446308bd2c103634b2d0d8e2b585698acc8d8905823e046c50fa7258a50d830a0da4146431f03e580ad0f78283805d8aa3109443946331682⟩,
⟨705,0x6eaf3a224a06082c014009903881a80c2048,39,0x3d3c1600ee80e3e3ffc81587f624e445288c602c205823e04aeb165a1b1036286c70fa729f05a08b3082e718cc439442507cb0f7802ec45e92c5286c18506d200ad146428385518c7c⟩,
⟨706,0x375623007f83781b60ca04d01840ba01d,5,0x141e1af0443c2df8c24⟩,
⟨705,0x375624a06082c014009903881a80c2048,47,0xee07c704191722192016104b82b205694ad695ab23043e542ec05e71af8185841307f20d003e8c7cc0d8e2cb4596cb2e82c10a5c53e0a9d168210942fd80a087bc01764b1446308bd286c18506d200ad14642a8c63e0a0e⟩,
⟨318,0x6eaf4dd9d106d83641820b7058826412008603881a80c204802080f006e030,27,0x448488405d62612179c6be06160c1a4ad81eb893e076e04f8a7c16822cb85978b308a32118c295052a8d8c2cb659686c70fa7⟩,
⟨318,0x37579d1125030414009903881a80c2048,45,0x6830b0043c8366068605801a6c30b071f06ca412809f15992b4c56b0b2d0d891b1436387d394de29f05a08b3082e718cc439442501410f7802ec96288c6117a50d830a0da4015a28c85518c7c14a829541608a0e⟩,
⟨173,0x1bab125030414009903881a80c2048,52,0x5801c4c49483b80832192016104b82b4a56ac8c10f950bb0179c6be061612f620983f906801f463e847cc0d8e2cb4596cb2e813e0582231896288bd286c18506d200ad0f7828c85070c7c0a5c53e0a9d168205ce31984250bf615461eec05d8141⟩,
⟨318,0xdd5e9bb3a224b07d03a81b80c105b82c014009904381c40d403701800b4022005,24,0xb004c5c12e00aa0e960a70343071f2c8a39ecaea95d623204c6c6bc00b929bc5a08872812412f21eec88807cb⟩,
⟨318,0x3757a6ece8e5d84960fa07503701b20d606082dc1600af050027013207103500dc06002d,31,0x4ff0a3d941521424ae89bd09f513f658c8ae40ff303683b9c7740e181be60ee009f0eba12f2399887287bb0f9629746c70013002259687cc1110⟩,
⟨170,0x69bb4819d10e084a01fa0fa07603a81b80c1058026410e07c03881a806e0300170090022005,14,0x6fc8f150dca1c7c8ec00aa26285094872931b2b7c5758b2295d5⟩,
⟨704,0x6f5c1c008003081600a003000f806c022005,6,0x1b6864900f80f44a55153a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨170,0x1bab133092c1b60c1058028013208003881a80c205801b80c005a011,40,0x16c635f05ac1192163402a83e10d010aac02dc2a405c3058031f0a6f153a21ca1eb42a20c7a14ba5084897097b26141eec6c70124170a44c86bc00b900225968a0f966118cc3e608881682⟩,
⟨170,0xdd589984960db06082c014009903881a80c205801b80c005a011,36,0x287a4cec89416452c9449fcaea95d41af827dc6328d8101544c6c6bc00b918f85a08872941d14ba44c8897124926141f2cb32966228420044b2d141f2cc231987cc1110⟩,
⟨705,0x1babd20674449621d0e0030417c0b805802bc14008e04382000e205001b80c005a005,20,0x49c1d2c37286d61fe60138683030b10421f244da0d7813ea4640a6f15532d041eb452e8124⟩,
⟨869,0xdd5e7444cc24b07f03c81d40e005802a414c0a004e026412208e04402000e206a02800dc06002d,8,0xf5c490866a8f1e2b7c3b9477407cb⟩,
⟨705,0xdd5e9bb4819d1133092c1e40ea07003641820b00578280138099048821c10007103501680a004801b80c005a005,25,0xdd10e4643c855896700d081a1838f836524fe47cc16094de2d0443945fb166f2cd4598c0920ee81dce38603e58df3⟩,
⟨170,0x37560c105802801320710350184090037,46,0x98d8d7813ee31906c082c11dce38606f983b801542e14962813e18f843944250bf615463034a00141d18f429748ad1132225c25ec3dd924926141f2c05d96652cc450846c700112cb4507c0a0966118cc3e6088800ad⟩,
⟨318,0x375624b06d830416e0b00500264120071030814006002d,29,0x3cb0a9008300ff829c0e3e39ecaeb11901af002e403683b829545a0887285441b1c0044b2d141f2cc23e604bc87bb18cc4440a1087cb⟩,
⟨170,0x1bab06082c014009903881a80c2048,36,0x257422a04fa95c81dce3ba070c0df3027c3ae84bc8e66170a22dc45e80aa21ca21283dd8a5d22b444c8924930a28421f2c05d8d8e2cb4507c0a0966118cc3e6088800ad⟩,
⟨170,0xdd5830414009903881a80c2048,29,0x3cb0a9008300ff829c00da10641dc1051127c02a800892492cb43e60985141f284244402a200ad02821f2c05d884a29545a08b308c66⟩,
⟨173,0x337424b0480184082021,3,0xee033203d7⟩,
⟨187,0x69bb3a39770a003a81b40c005b82c015c0a004c821c10007102400c004001e,15,0x39d838f86090ea8189830c05b30a924c34b30854422204ce0b318a0a⟩,
⟨187,0x37afa6ece883681800b705802b8140099048021c0e206102400c003c00e,13,0x7c08320ee005d801018f852a8a7c0a32015a282899c1661⟩,
⟨187,0x37afa6ece883681800b00500264120071030812006002c,38,0x3048f030c4c42b815d05b30bac085c20c85492cb60edcb2d15981b1c367405d85de06e81fc03c688b70ac81e7431480ad295453e0b2e165e2cc215107cc11102670598c5190a0a⟩,
⟨321,0x1a6ece884a01fa0ea06d03601780ba05b82c015a0a004d826411008703881a807003701800bc048005,27,0x472ca1e893025bc322097992f20ee63354a4706830d0c1ae00fc963d2b32566038f8dcc1e0639d8b37966a2cc61fc08710e66⟩,
⟨535,0x34da0f007503681b209904001a8090037,5,0x10ee121c16483048bf6⟩,
⟨705,0x1bd7ce887e01fa0d805c02d80e203e01c00dc06403001780a4048005,10,0x6a012f219aa1ab8a4706830d7007e4a6f14eb⟩,
⟨705,0xdd5e9bb3a224b07e83a81b40ba05c02d81600ad050026412208704001c40d404801f00e006e03201800bc048005,25,0xd5713ba3a00b3a0b912ce036cc55895902b3c38b4acd95981b961c7c160963d1b985a088880df3042e598c68b92c5⟩,
⟨321,0x1babce883681600a004c81c40d406102400dc06002c,44,0xe3e07e487010e60582050410b8df3249c1fc00088d8e12f635e03c6965a0b0e26b04da06a410f2260433205dc0b581fe0314879d118c31f0a6f14f81a2e59847cc11102670598c5190a0a017602a86331682⟩,
⟨705,0x6eaf4dd9d110e87e01d40d806002e012c08704001c40d403c01b00c0058029,31,0x5148979143d25c2322039187730eec3354449812c1af81b0c3f3078d0ac827503fc075429bc53e0b41054426702828b37966a2cc622dc00815c8⟩,
⟨869,0x13306641d40d805b82c015c0a9050026c132087,3,0x449873b0e9d⟩,
⟨1426,0x1bd7d3686401f20f406d03601740b0050026c13209104381fc0e206a030814009004101f00c005e029,17,0xb551b7a26e45588d402ce037383bc0cd510081fbc63e15532ae859a85190df3⟩,
⟨1426,0x6eaf3a20f906d03601740b0050026410e07103501840a004801f00c0058029,32,0x1b9e4b84a490d7c0b24523888813382cc65640acd878d130235e04d602c12c785670acc0f031be602ecb410e6621c422dc0a08a3218f828280550c66⟩,
⟨1426,0xdd5e7441b40d805802b814009904381c40d406102400c0058021,46,0x36208040d061c8c2c90b911b663dec2c3865c0bb85378aa996611f305678ac8159b0ea8048c00805b30f1a2604160871f06ca22f488813382c785670acc0f031be602ecb410e6621c422dc0a08a32141402a863e0c66⟩,
⟨869,0x6eaf3a20da06c02c015c0a004c821c0e206a030812006002c,47,0x4390a490c880e461dcc3bb0cd5025835f036187e60c5216486bc078d1358260416087540e3e0d9463e14de29f0444099c0a32141459bcb351663117a438800815982b3a58f0ace0f031be602ec05516821ccc22dc0a08c66⟩,
⟨869,0x37579d106d03601600a004c821c0e206a030812006002c,30,0x5b613c416b035902b48eef1dda06d03c68e181d741fc01b295902b3656607818544267022f46f980bb01545a0873308b7028231980098010⟩,
⟨1426,0x9401e40e203801800a404c005,2,0x96077d⟩,
⟨1499,0x37afa6ece883681b20c005802b814009904381e40e206101e00d806002c,32,0x27cc4ffca41108a2b80225072a0e9d1d361c7c2c906c324921e342c3856413a817702d607f80c4c5378a7c16610a884ce051908bd116e00404b20a0a⟩,
⟨1499,0x1bd7d3767441b40d906002c015c0a004c821c0f207103080d806002c,18,0x92488940f341c7c6a0077d12b025484d885db2ac059a499c0a32116e2fd84b20a0a⟩,
⟨869,0x1babce883681600a004c821c0e206a030812006002c,19,0x1fe02b209810f1a1fc02ed89640c120d94a7c16820a884ce0b318a32141402a86330141⟩,
⟨187,0xdd5e7441b40b005002640e206a030812006002c,37,0x3910e063c2c3aa06090c3018982d985490bbc18a43c6866413385968acc0d8e1b3a0d9487108b70282107805d852e29f05a08b3085441f30444099c1663146428280550c66⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨321,0xdd5e7441b40d806002dc1600a004c821c0e206a03080dc06002d,52,0xe3e3a78164137c1dde3bb434512852b7e56407f9959b2b303ae8b010f03249237306be09610b0e160446e09d4015a19902ee05ac0ff018604630c7c295453e0b410d172cc20b9c8880c7a267059a8b318a320f961ef05050c66024800408710e66⟩,
⟨869,0x69bb3a22660a003601800b7058028013208704000f0060020,10,0x7818e9d1bf21c7c3aa09d40c3018a45050e66⟩,
⟨321,0x6eaf3a20da06c030016e0b0050026410e071035018406002d,45,0x11c71d34326438f8ce806181a106908341172234bca4396741dc03bbc34515bf2b20566c78189610b0202b433205dc0b580d9445e81411ccc31f0a5514f82d04598499c166a2cc628c83e587bc141431980920010⟩,
⟨1499,0x6f5f3a226612583fc1b40d805f02e81600af050026412208e044021c0e206a030812008203701800b405200a,39,0x2c804020b171a0c45389fb8ff322224f9c3918e6a1cca399c6ea8f03287e5668727159e2b24563cac68ab10f2c1a28b380686059031f0a6f1553222028c8b37966a2cc61ef00920010⟩,
⟨1499,0x1babce883681b00b0050026410e0710350184090030,53,0x137c1dde3bb494295901fe65808716959b2b3037306e590e00dca1c7c2ed924912f635f04b085870b0223704ea00ad0cc817702d607f80c30231845b92c5028231f0a5514f82d04345cb3082e7222031e899c0a320f761eb43e587bc017628280550c66⟩,
⟨1550,0x1a6d09403a81b40d904c82000e206a02400c0052005,5,0x10ee02b21bcc5fb0aae⟩,
⟨1499,0xdd5e7441b40b0050026410e0710350184090030,39,0x421c6e48ee51d3a39ec38f860e12c216044ea00ad0cc817702d607f8116e22f43130964042e18242ed801018f852a8a6f14f82d04345cb3093382cc628c83e587bc017628280550c66⟩,
⟨187,0x6eaf3a20da05802801320710350184090030,35,0x1064108839105743c2c45b8703118c1d504b686090c301898332165a2b3036386ce85db0f7802ec29714aa29f05a08b3085441f30444099c1663146428280550c66⟩,
⟨1451,0x6eaf3a20db06002c0140099038818406002c,53,0x12e11aae22502d5871f16b02fd83aa0b1a06ca1898310810f0b6635f02eb0548116e22f43f305de0f521e743c694c42a7431e8b37966a2cc630348c191320c5215842a20a32141453e0b410d8e00225968a0f8f98222059984bd930a133659846331338⟩,
⟨187,0x37579d105802801320710350184090030,41,0x15bf2b963a68454108f2120399872a0e9d116e22f4372871f118c1d504b686180f781eb42d589d41b1c18a44bd965a0ac24c28a0f899b017653e0b4116610a883e608881338146428280550c66⟩,
⟨1499,0xdd5e7441b40d806002dc1620a004c821c0e206a03080dc06002c,51,0x24c064412f325e41dcc66a812c291c1ae00fc86860e3e472882312492c7a56643f80dcc1e0635e03c68df30b0e26b04da06a4130202b42ee05ac0ff018a43ce88c618f85378a7c16822cc2444099c0a3214143198b37966a2cc600408710e66⟩,
⟨705,0x37579d106d03601800b8050026412c08703881a80c203c01b00c0058029,21,0x2c12c7a56606e60f031be6161c05685dc0b58186063e14f82d045984888133814641d505050c66⟩,
⟨1556,0xdebe9b43f00f907a03601a20b804881fc0e206a030814009004101f00c005e029,16,0x16aa41684dc8ab11a8059c0979077819aa20103f78c7c2aa655d0b350a32⟩,
⟨1594,0x7f83f41f20da06c02e816e0a004d8264110087,4,0x1b9e5248970948e⟩,
⟨1556,0x1bd7d3687e039019007c83d01b00b8050024411808804381fc0e206a030814009004101f00c005e029,12,0x15623cd4b380e200ef0335477088040c2831f0aa987ef⟩,
⟨1779,0x37579d107e83e41b40d805f02e816e0a004c821c0e206a030812007c03601800bc052021,37,0xd4011202704770866f172218503f78d7c0c745238aba16822cc628c87ed92490fe002ecaf5963d1b98444087115c82b305640acd8f031be602b45051338015459846330e66⟩,
⟨1779,0x6eaf3a20fd06d036017c0ba05b828013208703881a80c204801f00d806403001780a4042014,39,0x35f06b589c115f82d606a0066f170a2c805ae08aa03321b1036b004e0d06099039186f329bc55d0b410a32002622f43aa012300205720acc0f031be602b45051338015459846330e66⟩,
⟨1556,0x1babce883f41f20da06c02fc1740b7050026412208703881a80c204801f00c005e029,30,0x7708b91201018508b08d7c0c745238b41166314143f6c92487f018cc02ecaf5963d1b98444099c00aa21c45738acc15902b363c0c6f98e66⟩,
⟨345,0x37579d106d036016e0a004c821c0e206a030812007a03601800bc052021,48,0x16aa59d070c81591dc219b45ae0b910332013834182640e46185037995902b363f6c78192491be6161c056865c0bb831f0a6f16822cc24ce0b351663146402ec0098e660ea8048c008045e10f216cc6bc09ac141402a863307f0⟩,
⟨345,0x6eaf3a20da06c02dc14009904381c40d406102400c0058029,35,0x18e839182ba025809386be05870d861f982ec862902b235e03c689ac0b66260416081230ea85378a7c16822cc2444099c0a321414319800810e21ccc176c05d80aa⟩,
⟨705,0xd3767444960b10548184082021,8,0x2492411c8230587015a17702d61661⟩,
⟨345,0x37579d106d036016e0a004c821c0e206a030812006002c,48,0x128c25905e60d5717924b68b3a16701af82ac43f31242245233543c688a1115430002b209d40ca418a41608e622b9056607818eb61bf21c7c0ac88bd0bb63998a338c7c29f054e8b41054418f44ce0b318a32141402a863300bb⟩,
⟨307,0x1babce883681b00a004c821c0e206a030812006002c,39,0x35006e7148e0d5c33540fc86b7026635e03c6871f1be6161c4d6087913020b0405685dc0b581fe0314879d118c22dc0ac94de29d653e0b41166122204ce05190a0a0154319805d8010⟩,
⟨345,0x37afa6ece883681b20c005882640e206a0308120060005,34,0x64294bd193a151450e894d0b6626c42b206180bb2194831482c10e3e22f44ab89640c1c085c3048bf618f85378a7c153a2ac0345c2a20c7a2670598c5190a0a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1499,0x37579d107503681b00ba05b8280136099044021c0e206a024010407e03701800b405200a,23,0x373874a8c8815624b84391877319aa59c06be012c0d0c0b2046e06cc29bc5a08b37966a2cc604900080754⟩,
⟨1556,0x37ae08003f81e00ec071032015007803801900c005a01e00e006c012005,15,0x15c82a28c9629782e9c5d587c906161104223004e00a455d03dd8124⟩,
⟨1779,0x4a00d406402080e806c03001700a404801e00e006c010006,9,0xc070a8a3204a5c94d3035609381318754⟩,
⟨1556,0x37560f907b82dc100071032015007803801900c005a01e00e006c012005,6,0x6be061425c23574b410d40⟩,
⟨409,0x1babce8836816e0a004c821c0e206a0308120060029,75,0x2ea45ed94ee0cda17140cc8d7d0d064ff039186140f920c2c220804e00a41bcc5e00caa27ce50f443e137726f63500a4108a81154176c0da15c82b3058dc7818dcc1ccc438863e14de2ac00b9c2a2111000261eec3d6812413a81fe02c080ad12c21990a5511f12492161c2d616612670177030c0754146453e03de0a0a0f9604cc0ac801001545a0863300bb⟩,
⟨1499,0x1fe0f907903a81b40d806b03241740a004d8264110087,12,0x287a4e649cb8dce2920395c9fc908a2b304f9c6ea8e6e⟩,
⟨409,0xdd5e7441b40a004c821c0e206a0308120060029,72,0x1cca175878085a0277240dc58b896027d01f086458d3d18fe0c2c1860441088c1b1c365804e00a41a0c13207230bb6385055887962ce035f034302c811b822dc962819923e249244b085810b0e02b433205dc0b581fe030c075418f852a8a6f14f82aa659841739110267028c8b37966a2cc61f2c3de0a0a024804cc0ac80bb01543198b410010⟩,
⟨307,0x6eaf3a20da050026410e0710350184090030,38,0xb3a16701aae2ac492112291cc45720acc08a11e063ad873308b7117a23184ea06260c3018a41608df90e3e06643de013302b231f0a7c16822670598c5190a0a0154319805d8010⟩,
⟨345,0x1bd7d3767444960db05881c40c204101f80c0058005,28,0x208c1c7c1dc075400f818845c285d6117a0dd02ef07a90f3a1e34a5514f81464507c8c191320ac21510888166612f64c284cd9661⟩,
⟨187,0x37579d1050026410e0710350184090030,56,0x11423c0c66a8bf6100819241c2038327882d6058d07c200f802dc1dc0e66170a411c45b88bd0e3e23183aa11f10c301f644b087bc0f5a05644ea062912f61584899130a283e266c0998010295453e0a9d15532d0459842a2111018f44ce0b310a32141402a863300bb⟩,
⟨307,0xdebe9bb3a20c0050026410c071030812006002c,38,0x20c821207220ae878187030c121d50313060a0b6642b82a485d6116e17783ce878d0a5c52a82a216632b303674b2d941f133818a4332165a1b1c3e608881661267028c850514f8⟩,
⟨187,0x1babce882801320710350184090030,36,0x83208441c882ba1e1622dc3818609118c1d504b686260c301ef00998664283e5968acc0d8e1b3a02ec5190a0a2cc614b8a5514f82d04598463305441f30444099c00aa⟩,
⟨307,0x1a6dce8099849616007f83f41b00bc05b828013a09904882000f40710308178090020,42,0x6ab8be32ce859c05588ed003683ae87be8fc81f60309032686491c322d709e20b581ac840b4acd15981eca18e86e48e6621c431f063d130e2842303c00980111be63638b2d165b2cba3e608881087⟩,
⟨91,0x6eac14009903881a80c204802080c0058029,48,0x24b21ea83e8887f02660b4c6be055d0be417782d005880b6626d030703b80c401860311805b0ea831f0a6f153a05ce1510a108c0f12f64c38633099d00225968b2d965d1f30444031488bd0c26199405d9338015453e0b410a32⟩,
⟨307,0x37579d012583fc1f20f006c02f816e0b0056828013e09c04c82200c2036,44,0x26f83cdc7768db322f850f47f7018b1c2c4af475f0d78112022b0455063a25c231f0a62168218f40044af596021b984c38a1095992b545678ac8159b11265720acc0f031ccc3638b2d165b2cba3e6088810e2⟩,
⟨409,0x37579d0125836016e0b00500264110078038818409004101f80c0058028,49,0x8008320ee06de0ab1162e59c0b3a0d570266043c2e10d7c0bb016203f303740bbc59a837106d90e423a74a5514c41a2e59984bd930e18cc267400889d4117a184c33294f82d0428c8ac8159b1e0639986c7165a2cb659747cc1110⟩,
⟨530,0x34dda40cbb07d833211005b82c414009f04b022010e071035018407e03a01b00c005c02c014008003c005,25,0x3851c2c01f0a17124228ae10646be88a111540ee02e28e620f9c1e40a7786d9059e31f017389d4117a56a8ae41598⟩,
⟨712,0x37579d012583fc1f20d805f02dc14009f04c822010007103080d804001d,31,0x2e143269434185a373c2df8e16257c35e044808ac0c744b84a9d168218f44c38a1088bd21c456a8ae415981e0639986c7165a2cb659747cc1110⟩,
⟨1556,0xce8092c22007103080c002200e,8,0x1001064008965a2cb659747cc1110⟩,
⟨530,0x6eac1b00b7050026411007803881a80c204802080c005801e,58,0x58b9059156259a87708e170e2a0ee030a16702ce8355c1640fdb1af83df43f303740fe0084808785d80b1031f0a5514c412f631984ce80110c262750b1b8dcc21c44c38a10959a2b20566c7818e661b1c5968b2d965d1f3044400cc805b0c52199451914f82d0402ec99c00aa⟩,
⟨409,0x37560d805b828013208803c01c40d4061024010406002c,25,0x3b80f20185036c836c0bbc08480cc94aa0a88596cb2e897b261c31984ce86290cca02ec99c0a32015453e0b41005b⟩,
⟨530,0xd37674049611004c82240e206101f80c0058028,15,0x20020c837407701b646f98df9133a3638008965a2cb659747cc1110⟩,
⟨409,0xdd5836016e0a004c81c40d4061024010406002c,38,0x1dc07901d3a185036c836c0bbc16202d8096403323c0c733054412f64c384ce8d8e2cb4596cb2e8f982220275045e86130424016c3148665146453e005d933801543198a551682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨409,0x6eac1b00a004c81c40d4061024010406002c,51,0x201066a8b911e2e36ccadf95902b3c566cacc10461e060ee073286140bb01f9c1ba05de0fa2471492c90e00f541bb043f81992aa650844bd930e133a3638b2d165b2cba3e6088806130424016c3148665146453e005d933801543198a551682⟩,
⟨712,0xd3667404cc24b088036416e0a004c82200e206101f80c0058028,27,0x42289f313ff29043724ae00e771d3a392438a83b80c281ea81ba16650e421e38b2b1421133a3638b2d165b2cba3e6088809d4⟩,
⟨1779,0x1bd7ce8092c0f20710308160082030,8,0xc92201440314f82a7431e85190665⟩,
⟨91,0x37560a004c81c40d4061024010406002c,21,0x2c8117818243798bf60332084802d94aa18cc508431488bd0c26199405d9338015453e0b410a32⟩,
⟨409,0x3dc0f7078036017c0b0057829814009f04c8258110087,12,0x278650bc9ba137b1fec3fbc6d50e1b2b3656a8acc0f03⟩,
⟨530,0x37579d012587b81b00b7058029014009903c01c40c204101f80c005a028,46,0xb3a068a1c30355c1dc12e10c2835f01b605f20bb00664b3507071a2e15103de012400225640adf959b11543ae87bd930e0f9631f04ea15c82b303c0c73309611b1c5968b2d965d1f304440a5506130cca53e0b410a32⟩,
⟨712,0x19d00e306642380f407803941b00d506002f816e0b1053028012c0940470220078036016808003c014,39,0x3b849b8901f1faa4d9c450935d26aa4d9083b0c2405f03fbc03985c20bb016203e595aa2b045664ac815c52b364dec9bb81b4002600446c7165a2cb659747cc1110267022a8ae41598⟩,
⟨530,0x6eac1b00b705002640e206a0308120082030,87,0x2d981ae0b2019622d5458b8ce71da040dc6aa9672156259bcb38166a2ce81c546ab83b825c218506be11110aba0db02f90602059004d8a1e937726f62a640da100c04244af884811ce290422a04550eba1ef65678ae415982c5657947818dcc18f85310a8f0d170a884c38a1080130022184c4ea06290f962584a55062608ba25b43aa06180f78016c51914f82d0419947330d8e2cb4596cb2e80bb1f30444099c00aa⟩,
⟨1779,0x13303801b40d905f02dc1600a90500264110087,11,0x4df484510ed21f658209ff94821b9239f073b8e9d⟩,
⟨530,0x37560b705002640e206a0308120082030,55,0x39880d995ca2b58385861685d817b4027420c83b80e2a403037986e624941c84b2b060917ec0848733153a18f44c38a1080130022275031488bd0c261eb43e589611b1c5968b2d965d1f304440a55062612da1d5030c07bc00b628c8a7c16820cca02ec99c00aa⟩,
⟨1844,0x67404cc24b11808a443a11c074839017c0b005782b014c099044018408201e,19,0x520c58d0f601b50386c732810f0bb0162063e130e1b1c0044b2d165b2cba3e608880665⟩,
⟨1844,0x37afa9bce8092c1b00b805802bc1520a605002640e206102080fc06002d,40,0x290e3d803450e18077018501b60734238e3c7878a95bf2b20566cacc0dcb18f853102a209d4117a184c33294f814641f2c3de0124002237304b094aa1b1c5968b2d965d1f3044409871421⟩,
⟨1946,0x7d81fa0f907903a81b40d806b035418e0ba05b02a414009b04c8258110087,9,0x137b258252486e710992484566078193fa⟩,
⟨1946,0x69b44600fd07903a81b80da06b031c1740b6054828013609904b022010e0780350190098048,21,0x13521562326058b967019ce59d06aa8d570f3441d89fd108a27ce59c8b37966a2c6e56647818609⟩,
⟨91,0x1bab05002640e206a0308120082030,74,0x5b693c416b02c68a41879a26ec3fbcad515981e0630906d50e65013217602c4036c0f8435e018602e9016e02e403684190770411c80607341b981f38304966a0fa21bb045e02120ea825b43130618024825843de07ad00b622f44ea06130c5219945190c7c29545310a7c16820a8850844bd930e18cc26746c700112cb4596cb2e80bb1f30444099c00aa⟩,
⟨530,0x6eac4600d805b828013209103881a80c204801b80c005e029,45,0x9b90fc635f09708d401b024b8c74a8b5525905a187290c8815621dcc66a96700258164c35c06860e9631f0a6f15742d0450846c7166f2cd4281402d930e21c457ac09180112cb4596cb2e80bb1f30444099c00aa⟩,
⟨1844,0x10e87781f60e006f83681a20be05b829812c08e044021c06c006,7,0x4f08a19137126ee22a80da15c8⟩,
⟨307,0x6eaf3a024b07c83941b00be05b82c015a0a004c822010007103081780a003e01b00c005e01e,27,0x4bc86a00cd51382205c3f78d7c28a404ccaa995742d04345cb1e8dcc1b1c5968b2d965d1f304440871130e284217602e10588⟩,
⟨307,0x3757ac7ce8092c1b00d106602f816e0b0056828013208e04402000f0071035018407c03601800bc05201e,36,0xfd8324840b8ce7155635540998caa287a3494a418d6427601f849ec8c2d1fde31f0aa996822ce44388ad515c82b303c0c7330d8e2cb4596cb2e8f98222022f45c885d8⟩,
⟨307,0x37560d805b82c0140099048822010007803881a80c204801f00c005801e,61,0x9b91a802d549718e951ca45a185588c882d081de03b9877619aa205c3f78d7c22e404cc7768e170bb031f0aa995742d0459bcb350a052bd608483900e492b7e3730871130e0f2a2e446d994212b3c5660ac8159b1e0639986c7165a2cb6597405d8f9822204ce03d516651416016c0550c66⟩,
⟨1946,0x1babd63888443a2000fc03a81c00d806002f81780b805b82c015a0a604b023010e08003c01c40d406602f00f806c02f,18,0x99a92f025c2512c9358d551f6c50f467391ce290432c445408aa0fc2345cb3915c8⟩,
⟨1946,0x1bab06c02dc1600a004c822010007803881a80c204801f00c0058021,78,0x971968619aa4df040a13b51a023ed895f11ce257a22a496991610f3438647d80ee01c723f208a2908706aa44442ad036b0c0404cc63e15532d04345c2a20c7a2cde59a850287f02c0458f4b2a15c82b9c5694acc82120e403924adf8dcc21c44c383ca8b911b665084acf15982b20566c7818e6607700f7c6c7165a2cb6597405d8f9822204ce03d516651416016c0550c66⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1946,0xdd5836016e0b0050026411008003881a80c204801f00c0058021,39,0x205c362077d0b241d543cd0b911b665378aa99682284200443ca959e2b3056403900e4907700f7c3d515bf2b363c0c7330d8e2cb4596cb2e80bb1f30444099c16651416016c0550c66⟩,
⟨1966,0x6f5c1f20f406d03601740a004d826411008704001fc0e205e02800f806002f,8,0x1b9c350066a89c1102e1fbcaa99574⟩,
⟨1966,0x1bab133092c1f20f207503941c00da06c034417c0ba05b828013e099047022010e08003880f806002f,33,0xb3b20ec2c689be1364286842282ed92f21b9e3fb88c012e122f835f03d714522d04345cb01163d1b9844408711599172230b49ec8fef2b5456607818e66⟩,
⟨1830,0x37560f206c034417c0b7050027c13208e04402000f0071035018409003e01b00c005e029,39,0x2ac43930aab2ce0339c69696741aaa355c3d7143d18f831e8a1096722cde59a8502805b261c22f43f08c2d1fde56a8ae415981e0639986c7165a2cb6597405d8f9822204ce005510e2⟩,
⟨1966,0x1ac7133092c2e00f307502000e206a02800c005e029,4,0x2d1052143d10d2a⟩,
⟨2033,0x1bd704001e40e205001800bc052005,7,0x205c362077d0b241d54a6f1553⟩,
⟨1830,0x37560d805b828013e099048823011008003881a80c204801f00c005e029,51,0x26e46a00b5525c63a547290ab12ce05a183bc077619aa205c3f78d7c22e41c983f887ae17223b8470b8c7c2aa655d0b4100112cde59a8502805b2bd65640acd8f031ccc22f41090dcc1b1c5968b2d965d1f304440871130e284202ec99c00aa⟩,
⟨1966,0x66884521f807c83c81d80e506e83681b00c905c02dc1480a004e824410e018,6,0x9b104c723724b5c9cb9452⟩,
⟨1966,0x6eaf4db9a211488743f00f207603741b40d805f02e016e0a4050027412c09104382000e206a03301840bc04801f00d806002f0148084030005,27,0x35005ed88aa0cda1b583f885920eaa5a186aa87ae156259c06448ce7195432c4a1e87e118f85378ab016822ce459bcb3515c8⟩,
⟨2035,0x3757a9b0c803f01d40a004e824411c08804001c40d4068033014006002f,12,0x1dd82c5c5aa8c89165e1fa84078814102e554cb410d78⟩,
⟨2053,0xdd5e9b41fe0f907b03c81d40da06c02e816e0a004e826c132091047022010e08003881a80cc05002400c005e029,16,0x15623a54b3812f20ef033543f9863a2cd458f46e610e22b20566c7818e66⟩,
⟨2035,0xdd5e9b41fe0f607903a81b40d805d02dc14009d04d826412208e046022010e08003c01c40d406602400c005e029,25,0xb17165a40b464916740fe620506738d572d0c35544028b911dc2554cb4116722cde59a8ad295992b20566c7818e66⟩,
⟨2053,0xdd589f84cc24b07f83e41e80da06c02fc1740b7050026411008704001c40c2030,14,0x597881416342e149990cd51af0373c6e7063a2aa65a0888812d3⟩,
⟨2053,0x37560ff079036017e0b70500274132091046022010007803881a80cc06102400c005e029,41,0x8170fd42d705aa96741aae5a1840292be278822a470c8e1d0fe631f0aa996822cde59a8502805b2b9056607818e66117a08486e60d8e2cb4596cb2e8f9822204388987142101764ce005512d3⟩,
⟨1946,0x6eac1b00b7050026411008003881a80c204801f00c0058021,68,0x1c322d54770813516b82e443f8880522c21eb883a03551f60421c2ad036b2222176039311ca24c03f6c92e079a0a5c5a082a20c7a002259a850287f02c7a5670acf15ce2b305694acc959004241c8072487aa2b7e566c7818e662cca0ee01ef8dcc1b1c5968b2d965d1f304440871130e284202ec99c07951416016c0550c66⟩,
⟨1966,0x6f5f69db21ce8092c3f819908003fc1fa0f2075032417c0b805b82b414009604882200e203e01b00bc052021,37,0xd6427724f647708fee1fde3f6c2ec0d5e06d60e146b5931506aa4c60a29926b196250f44498544261c50846c7165a2cb659747cc11102b3256a8ae415982b20566c45e9264⟩,
⟨1946,0x37560d805b828013208803881a80c204801f00c0058021,77,0xbbc030632485d78b1706aa45548168fb01f90421c1b591110bb045c83d70ab12ce02ffcb3a0ce71aae355431d12641af835e06a8867418c631946320d810f3431f0b410544181e0044b39166f2cd42814b1e96492b3c5660ad2959904241c8072487aa2b7e566c7818e662cca0ee01ef8dcc1b1c5968b2d965d1f304440871130e284202ec99c07951416016c0550c66⟩,
⟨1844,0x1a6d12588c043a1900b803c81be0da05f02dc1600ad050025812208e044021c10007103701a80c204801b00c0052006,27,0x4f9c79b92d7287a2ac475e0ebe2d085a1839a07762760205c9ec8b911dda36cc63e111018f459bcb3515eb2c2658f4acf08bd⟩,
⟨1844,0x69b44962300b803c81be0da06c02f816e0ad050026412208e044021c10007103701a80c204801b00c0052006,29,0x13c225c25008979105a1d2a2ac4b3816860ef01dd866a881717223b847ed873418f831e8b37966a21c4584cb1e95982b20566c7818e66⟩,
⟨1966,0x6d81e60be05c02dc12c036,3,0x22b095e9482⟩,
⟨1479,0x1bab06c02dc14009904401c40d406102400c0058021,72,0x1ac84ee44ba931524d655889fd13c4287a53b47f7117c112649902e38d7c1af031946320d810e681eb87f78e170bb01f9c2ac89d40f3422f410907201c920ee01ef8c7c2aa65a082a20c0f133a004c0088a050f2a1ea8b328a0b00b63198b248dcc21c44c38a1095992b545720acc15bf2b363c0c7330d8e2cb4596cb2e80bb1f30444099c00aa⟩,
⟨1946,0x33a024b08801c40c203001780a4040011,12,0xd808142c4029c07d01064008965a2cb659747cc1110⟩,
⟨1426,0x1bab06c02f816e0a004f826411008003881a80c204801f00c0058029,46,0x2c9075502661b107ed87340e4c3fbc70b860229bc554c0098011140a1ea8b3295aa0f5c08481dc079a0b8e52a8b410dcc261c50843ca8a0b00b63198ae415981e0639986c7165a2cb6597405d8f9822204ce005510e2⟩,
⟨2035,0x37560d805f02dc14009d04c823811808804001c40d406102e012007c03001780a404001f,49,0xd5525c2339c3f98cb111260d546be036d0bfa19343f88b911dc231f0a9d054418f40044b39166f2cd4281402d95902b361eb810903b80f3452a8b410dcc261c5084ae415981e0639986c7165a2cb6597405d8f9822204ce005510e2⟩,
⟨2054,0x1babd7b6a6c1ee0ce05b81840be01f,4,0x25b435f02ff85fd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1426,0xdd5836017c0b7050026411008003881a80c204801f00c0058029,61,0xc8916aa32a85ae143d0c9a1f844030355112038641c287f318483ec07e41145210e44442ec05920f5c31f0a9d0c7a1800303cb350a050f545994ae4159e2b305694acc8f031ccc08481dc079a0b8e52a8b410dcc1b1c5968b2d965d1f304440871130e284202ec99c07951416016c0550c66⟩,
⟨307,0xdd5836016e0a004f826411008003881a80c204801f00c0058029,35,0x1fc45c881331b663f6c3930602284200443d516652b3c5660ac8159b1e0639986c7165a1f3044401dc079a0b8e1e54505805b18cc4ce005514aa2d04596cb2e80bb⟩,
⟨1830,0xdd5836016e0a004c823811008003881a80c204801f00c0058029,58,0x1aa836d100a19343f89074172247287708ee02a74151063d001121c45670ac8159b0bb045842c915ce0fe030907d80fc807701e682e3879529545a08ad29599228a1ea8b328a0b00b63198843911102665678acc0f031ccc3638b2d165b2cba3e6098714210176444099c00aa⟩,
⟨307,0x6eac1b00b7050026411008003881a80c204801f00c0058029,54,0x5aa8b5c026a1fc440292bd11520d5470c8e1d070a1c989698fc822c24444099859218f40044b350a050f5459943f815c82b3c5738acc0f031ccc08481dc079a0b8e52a8b410dcc1b1c5968b2d965d1f304440871130e284202ec99c07951416016c0550c66⟩,
⟨309,0x6f5f69dac8d4de7404cc24b0fe06642000ff07e83c81d40e606482b414009104401c40d003e01800bc052020,42,0x5aa836e20b4162077082f81fb601384b1045d18483578127812c070a4c546b586b906aa514c98c126b196250f4a6214de261c50846c716722cde5660ac8159b02460044b2d165b2cba3e608881264⟩,
⟨307,0x37560d805b828013208803881a80c204801f00c0058029,75,0x42688aa8fb01f90223488892be2120385c4548ed425be36a475e013515622aacb380d2d2ce8339c6ab8d550c7449906be0d781aa2318c6328c641b0204cc45e821207701e6863e14aa2d0459c8b37966a140a1ea8b3287f00f2a282c02d8c662c7a59246e610e2261c5084ae4159e2b9c5660ad295991e0639986c7165a2cb6597405d8f9822204ce005505c7⟩,
⟨309,0x6eaf5379d012588743f01a806c02e016e0ad054828012c088038818406002f,34,0xb3a03671aae45c89210d7c1aa2318c6328d81102e0dd42ec061407d0106466a83b81bbc39248e28c7c2954554cb410d8e00225968b2d965d1f304440b3795aa⟩,
⟨1426,0x1a6d12588c02e00da06c02f816e0ad050027c132091044021c10007103701a80c204801b00c0052006,10,0x39a0fef1c2e56a83d715c82b303c0c73310e2⟩,
⟨1426,0x1bab06c02dc14009904402000e206a030812006002c,77,0x103715624fa495f12da15e82d585aa88a81120386470e8ee116402d705c8864d184835f07d80fc8228a421c2ae85df222217602c9153a2aa6151063d001300225720acf15a52b3256404ea07e7026608481dc079a0b8e52a8b410720026a56fcacd95981e0658f43d50e662cd42814b328dcc1b1c5968b2d965d1f304440871130e284202ec99c07951416016c0550c66⟩,
⟨307,0xdd5836016e0a004c82200e206a030812006002c,88,0x278839406b21155205a168017c004e12c41174612024f0d062ac498a8d6b155659c0a29926b24d834b4b3a143d1aae224c31d12641af835e06318c6518c836042c908bd0f5c084836189d4077004cc3cd01230e4004d42e395bf2b4a5720acd95992b305924b1e95eb2bbe3c0c6e60c7c29545310a6f168228420044b39166f2cd4281498710e21ccc3638b2d165b2cba02ec7cc111026701e543d516651416016c0550c66⟩,
⟨307,0x6eac1b00b705002640e206a030812006002c,23,0x1e681ef83b80e4037cc6fc81330f2a52a8b410d8e2cb4596cb2e80bb1f30444099c16651416016c0550c66⟩,
⟨309,0x6eaf4dda6dce8092c43a0ea06382f816e0a6050027c13208e03881a80cc04802000c005a010,33,0xe5d15624ee4b3813fa162e32246bc07c20f8a1f24185813600e64dd81cd05881fde1808b4114212cd443887330d8e02480044b2d165b2cba3e6088815aa⟩,
⟨530,0x3757a6d12583a818e08704001fc0e206a02f014009003001680a404800e,11,0x2da01ae0b551da02ac4b3806842a3c5a08b350a99⟩,
⟨1426,0x1a6d10e86401e40c7050027412208e044021c0e206a03301840a2048,12,0x191232a858b943d1f922a747708b2016b82e4463e166a⟩,
⟨530,0x375621d0c803c81b00c7053028013a09904402000e206a03301840bc04801800b405200e,41,0x8140f845a1858b85db1dd638505588d7c2ce00848342059218f8554ca10966f2cd4281498701241c300ee03d8001129545a083ee07ad1416016c6330d8e2cb4596cb2e80bb1f30444099c00aa⟩,
⟨1479,0xd6388742500f3075036817c0b805b82580e206a03300e0060029,4,0x2d0a5214a0313f8⟩,
⟨1479,0x6eac1b00be05b828013208804001c40d406102400dc060029,70,0x3268c2406d641d8109135527ee17fc263943d1da038506d48ab12ce01a102c905c7210e44442ec01350d0c1d2c63e052e29bc54e82a20c7a1800303ca10966f2cd4281498710e202485664acf15902b3606d070c03b80f6052a8b410eba0fb81eb40998a0b00b63198acc0f031ccc004c0088d8e2cb4596cb2e80bb1f30444099c00aa⟩,
⟨1499,0x6b234da0fd07a035414009904b0220098048,6,0x78093b915622c5cb38166a⟩,
⟨1830,0xdd5836017c0b7050027c13208804001c40d406102400f8060029,65,0xd7c138218e85c60d570edc1a10b3a05db1af01f083e4830b00e630b41cd0588026a3fbc3010c7c2ac055d06078a05261c0490ad50d40257c22a009b13771154171cae401b41c300ee03d814aa2d04004c00890e22b303c0c7330eba0fb81eb40998a0b00b631986c7165a2cb659747cc1110284202ec99c00aa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1844,0xdd5e9b44960f4075035414009904b0220100071035019c0a004801800b4052024,8,0xbb635e03e107c910201a10aa99682⟩,
⟨1946,0x6eac1e80f206c03581aa0a6050027413209604402000ec071035018409003001680a404201f,49,0xb1717923f242458ee10cda2c805c8873404241568249836b18f815106000c0f284259a8502930e02485640acd8a99036838601dc07b029545a083ee07ad1416016c63315981e06004c0088d8e2cb4596cb2e80bb1f30444099c00aa⟩,
⟨2017,0x3757af6d36892c4420f707a03941b00d506382dc12808704001c40d4061028012006002d014809004001f,14,0x612064d20ec20189aa8ed0156259c03420c7c2a745a0863d166a⟩,
⟨1830,0x6eac1b00be05b828013208804001c40d406102400f8060029,66,0x5588ed016302bd07e48ee116402d705c887e10f3444442ec0726026c50f495f109026ee4dec6a007ae115022a82e38c7c1800303ca10966a140a4c3887101242b325720acf15902b3606d070c03b80f6052a8b410eba0fb81eb40998a0b00b63198acc0f031ccc004c0088d8e2cb4596cb2e80bb1f30444099c00aa⟩,
⟨1830,0x37560d805b828013208804001c40d406102400f8060029,51,0x2da05aa88211da01f085588b172ce01a105c88d7c1dda3bbc93d92770e4c31f0aa9966a140a4c3809215902b3606d070c03b80f6052a8b410eba0fb81eb40998a0b00b63198acc0f031ccc004c0088d8e2cb4596cb2e80bb1f30444099c00aa⟩,
⟨1946,0x1bab06c02dc14009904402040e206a0308120060029,68,0x10261f085b305db28a62d5409b0cb1287a3b4070a0da915622aacb380d2d2ce8339c6ab8d550c7449ec6a88d7c1af0318c6328c641704360463e15532ce459bcb350a052c7a3730871130e284206d070c03b80f6052a8b410eba0fb81eb40998a0b00b63198acc0f031ccc004c0088d8e2cb4596cb2e80bb1f30444099c00aa⟩,
⟨309,0x1bab06c02dc14009f04c82200e206a0308120060029,77,0x48b034219b45cc14af059053c006a8734197c30b42e2039a0b10066409a8fef0c0414b8a620d17181e267450281242bca58ac6e6130e2b542a646a01090257c22a0a1e937b18f81eb85e0013626ee22a82e395c8036838601dc07b029545a08009801121c456607818e661d741f703d681331416016c6330d8e2cb4596cb2e8f982220508405d933801542750393079a⟩,
⟨309,0xdd5836016e0a004c82200e206a0308120060029,69,0xab11da02c6057a0fc91dc22c805ae0b910fc2156488885d8026a04d8a1e92be21204ddc9bd87ae115022a82e389d40e4c1e680da0e1807701ec063e14aa2d0415106000c0f2842004cb350a05261c438809200111d741f703d681331416016c63315992b905678acc15902b363c0c7330d8e2cb4596cb2e80bb1f30444099c00aa⟩,
⟨409,0x3757a6ed36e7404960ea06c02f816e0a9053028013e09904702200e206a024010006002d,52,0x277241d858c136415623778912109f288833006908c891a5e59d02ed93fa1af042289fc07c20f8a1f246808136061601cc9bb05c30b103fbc30116822842438809215992b3856a8acc15bf0374004c008959b1e0639986c7165a2cb659747cc1110⟩,
⟨712,0xdd5e9b73a024b116088443a1a806c031c17c0b805b82a414c09d04b025011008003881840a004801800b403e011,39,0x2ec083b167026c8514c558943d245241d06ef0bb31848427c326914b153a0db46bc03630580185005c83df18f852a8a9d16820a8831e86000c0f28423638008965a2cb659747cc1110⟩,
⟨922,0x10e86a01d40be05b82bc1520a004c824411c087,6,0x84f8e0d1d34411c7330eba⟩,
⟨712,0x37560d805f02dc14009904702201000710350184090030,43,0xb2020c83b80734421c88885d8033206e863e142100260044502930e21c43ae83ee07ad02665664ace159e2b3056fcacd8f031ccc3638b2d165b2cba02ec7cc111026701c8009a96651416016c0550c66⟩,
⟨1479,0xce8092c2200af04781c40c2030,10,0x1dc06141c300e146c7165a2cb659747cc1110⟩,
⟨1830,0x3757a6dce803681b00c705f82dc15e0a90500264114088030816809003a,37,0xd571554232045e948529063984a1e85fd26f233548e385d81af83c7874d116d24f649dc4ea0c7c2ac055d0b41166f2cd4438875d15982b7e566c7818e661b1c5968b2d965d⟩,
⟨309,0x6eac1b00b705002641100710350184090030,66,0xb380ab12ce8489ca1e8d571bbc2a7431d0e5e06c618506a88d7c1af00ee02ec0c6318ca31906c0839a03320b2039301ba0e4004d4adf959b2b3058f47818dcc18f85084607899d00260044b32966f2cd4281498710e21ccc3ae86c7165a2cb659747cc11100b8e1f703d681331416016c63300bb267002a8a551682⟩,
⟨307,0x37560d805b82801320710350184090030,23,0x1ec01dc07201be637e409a813329545a086c700112cb4596cb2e80bb1f30444099c16651416016c0550c66⟩,
⟨309,0x1babd36e7404960d904c81c40d406102400c005e011,21,0xab121dc59c070609dd08325a08008965a2cb659747cc111017ec22f410b8c630c12508468b8c7c⟩,
⟨309,0x37560b705002640e206a030812006002c,42,0x84513e61b924ffca41159c112857008230e49077004d43d50795042e345c6fc87200c1c318c3048011284204cc502930e29bc5a0863e16651416016c6330d8e2cb4596cb2e80bb1f30444099c00aa⟩,
⟨409,0x4cc22506d02dc1520a004c823810e006,7,0x39880d995ca21c439986fc8eb6⟩,
⟨704,0x6f5f3a0266125836417c0b705782a414009904001c40c2030,27,0x38582ec0c2d05802f6820c83b8208e1bcca9d054418f42fd86fc95ac0332171ca55001300223638b2d165b2cba3e608881421⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨307,0x1bab05b82801320710350184090030,53,0x13fc27fe515c44d07d71ca8421cb1b91111cf845b493d9277058056800cc85c70fb81eb409a8720117a183810b8c63155c18240998c7c29545378b410d17284225ec4ce8d8e00260044b2d165b2cba3e608880a05261c02ec99c16651416016c0550c66⟩,
⟨309,0xdd5836014009904001c40d406102400c005e029,51,0x26e43f18d7c292035009798b5525e458f47128e951cdc4398b430c8815621dcc66a83b82ce01a0c05605930d701a183a5812318f85378aba168228423638008965a2cb659747cc11102cde59a8502930e01764ce045d81331416016c0550c66⟩,
⟨409,0x1babce809984960d805f028013208e04402000e206101800bc058011,49,0x9ba1af82e606b58d252a8a2bf058d07a40b6e2ecc3268bda185a3fbcad5159819383c0c6bc0b581042205c732809b06e80d981ba85d80b1018501f4041907be52a8a62153a2aa655d0b410c7a181e3638008965a2cb659747cc1110⟩,
⟨409,0x37560d805f028013208e04402000e206a030812006002c,53,0x1670191232a855887ec287a48a440b87a219aa47e45c88eb020663840adf958f2b3656607170dcb208c0ee00cc8c7c2aa65a08a108d8e2cb4596cb2e8f98222059bcb350a05261c02ec99c12c5026643808e28720026a1e543d516651416016c0550c66⟩,
⟨704,0x19d012584401b00ad054828013208f04401c40c2030,15,0x56fc819959b07703c0c30a0e1d1c340e146c7165a2cb659747cc1110⟩,
⟨712,0x8c044221d07f83f41e40ea07303781b40d806302fc1700b20568290132096,11,0x49b09981331214c4f9c845106f28a650f4b249264⟩,
⟨922,0x3757a6dce803601800bf05b02b41520a004c822010007103080c005e011,48,0x19a03ce01640eb71d7c3c5893815bf25605738acd95992b3033547818d78102e4488732809b06ea17602c4061407d01064a338c7c29545310aa9968200221fc08e295df2bd637308700d8e2cb4596cb2e8f9822204c38a109338⟩,
⟨309,0xdd5836014009904402000e206a030812006002c,66,0x5a6137c0fd4341891488170f44335475f112217224e8c758103322be384077695bf2ba0563cacd95981c5c372c82303b80734066416016022bfa57c46e611c521c01c8009a8c7c2954554cb410d1718f450846c7165a2cb659747cc11102cde59a8502930e01764ce096281330f5459943f807951416016c0550c66⟩,
⟨409,0x69b425010007503681b00ba050026c13208703881a809003701800bc052005,19,0x58f49798e951cdc4398b430c8815621dcc66a96700d06164c35c06860e96048cb37966a⟩,
⟨922,0x11603f41aa0bc05c02c8148099,3,0x41c89fd108a⟩,
⟨1550,0x19d00cd06402200da05d02b41520a004f026c11c088030814006002f,12,0x1f903b8082303b807d044442ec00112cb4596cb2e8f98⟩,
⟨1594,0xd3683601ae0a6050027c13208e044021c09c048,5,0xb5615623b5470a0daa⟩,
⟨712,0x46022110e83fc1fa0f207503781b40d805f82c815a0a9053826412c087,5,0x2c81d6e3af887011c5⟩,
⟨309,0x6eac1b00a004c82200e206a030812006002c,66,0x30a0366077018e881982c822fc3fb83070e6727ce0e68ac812b02b3c56a8ace159b2b3256607430e871aa258f46e602c0238a4380390019924c835f06bc0c6318ca31905c10d81026a31f0a5514de2d0450846c700112cb4596cb2e8f98222059bcb350a05261c02ec99c08bb02661e543d516651416016c0550c66⟩,
⟨309,0x37560d805002640e206a030812006002c,29,0x5932ce01c805588df91bf404d43ca8c7c29bc5a086c700112cb4596cb2e8f982220281498700bb2670599445d81331416016c0550c66⟩,
⟨409,0x6eaf4dda6dce8092c4600f2075036015e0a004f826412208e04401c40d4066024010006002d,33,0x5db27f44f9c70a0ab123e259c03450c891af056403e107c50f92566c18580731e06170c2c40e650c045a08a108d8e2cd40490008965a2cb659747cc1110⟩,
⟨530,0x6eac1b00b8053028013209604402000e206a0308120060029,71,0x1934612036b20ec08489aa93f70bfe50f49f38ed01da8385055896700d0816480da153a0a8831e86000c0f0026421cacc15992b20566c26405a00b5217600cc8dcc28421e58962966f2cd4554c1dc07b00d0c53780920011117604cc2e394aa2d041f703d68a0b026a2814987005b18cc31f02970d8e2cb4596cb2e80bb1f30444099c00aa⟩,
⟨704,0x37afa6d110887439019007903601700b2057829c14009d04d825012208e044021c10007103501980c204801c00c0052024,21,0x11d51d7a41bc55894521fa45a10b430cd51dc03bb4a1e868323e23aec36b0c7c29bc554cb37966a⟩,
⟨712,0xdd5e9b449622c11487201e40ea06a83181700b20500274132091047022010007103501980a004801800b4052005,24,0x23820e6879b8d782d0c1ef84da0814061601d83e10b171dd62ac4b3806842aa65a08b37966a0f9604903c29590⟩,
⟨530,0x1bab06c02e014009904402000e206a0308120060029,69,0xb4b15e84e8c7e492791dc23bbc5900b5c17220b209f38e671cd80848160159025605670acd95992b30132084385a00b5217600cc95fd2be257ac6e60c7c0a5c50846c705c70fb81eb43a583b80f6052a83cb068629bc0490008965a2cb659747cc11101176282c63312c5026659bcb350a0500b64c3805d9338015404d4aa99682⟩,
⟨704,0x1bab06c028013209604402000e206a0308120060029,59,0x3bac58b8ab10f8459c040a06840b2444440cc959003685678ace959b2b303c0ca108d8e0026171c3ee07ad07701ec0a5506d60d065a1887302120f2c1a1896295532cde59a8502930e18f8049009a80112cb4596cb2e80bb1f30444099c14de2d041d2c45d81331416016c0550c66⟩,
⟨712,0xdd5e9b4496190075028013a091047022010007103501a00a004801800b4052024,10,0x7758b1715621f08b3808140d08554cb41166a⟩,
⟨1426,0xdd5e9b44960f407503601aa0a004e824410007103501a00a004801800b4052024,10,0x81b8b1715621f08b3808140d08554cb41166a⟩,
⟨1427,0x359217807c03c010006a03401840b4037,3,0x355c48c1674⟩,
⟨712,0xdd5e9b44960f407903a81b40d806b028013a091047022010007103501a00a004801800b4052024,4,0x27ce56482c902c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨530,0xdd5836014009904402000e206a0308120060029,58,0xac913e71dd640dc58b8b2005902ac4b3805930b4016a42ec0e651cce0b00b4310e625fc08483cb03b80d0c1ec063e14de2aa6558068b9421181e3638b37966a140a4c3896288bb02660490008965a2cb659747cc11100b8e1f703d681351416016c63300bb267002a8a551682⟩,
⟨704,0x1a6d10e85e01e40f007482a410006a0308168090037,7,0x59c055885932452490866a8c7c⟩,
⟨712,0xd7b69b43f00f407803a01ce0d806382a410e0800350184090037,12,0x17980b486ab8bc92ce859c055892341dae3b509bd8c7c⟩,
⟨1426,0x6eaf4db9d0125888439c0f407703601aa0c605e028013a09404802380e206102400c005a01f,26,0x5ab0ab116964d447f00fdf1f8841d87d8115506c635e030a00b9077052a8b4100112cb4596cb2e8f9822201f2cac115a5⟩,
⟨712,0xdd583c81b00a004c82201000710350184090030,61,0x10470b244f9c88885d81cce36a80da02c8287a49e48e3908f23a2476078f0f1605805678acc95981d0c3a1c63e15601a2e300060780130022281445d81330b8e1f70a5516820dcc1eb409a95fd2c7a3730870072004245994505805b18cc3638b2d165b2cba3e60888130e284202ec99c00aa⟩,
⟨1427,0x6c8f5edac707c03c01ac0d404001a80c2037,6,0x5d00bcc17680b486ab8c7c⟩,
⟨530,0x6eac1b00a004c82201000710350184090030,38,0x91712330b262ac4b381485290e50189fc02c82c7a373087007200424345c6000c0f28423638b2d165b2cba3e6088816652cde59a8502930e01764ce045d81331416016c0550c66⟩,
⟨712,0x8b04420fd06c03541700b205602a013a099,8,0x20ec47548df915527f40e68843914b⟩,
⟨1499,0xd916a6c2980da06a03300e206102d014005a005,10,0x18d017116482ebc03b07c2162e2ffcb3a166f⟩,
⟨409,0x1bab07903601700a004c82200e206a0308120060029,64,0x1b9e501ca470d570bb64f9c16412b0205a5670acc95981eca132084385a00b5217600cc8dcc18f814b8a8b9421181e3638b350a05261c1f2c2e387dc0f5a36045c10c631af031906be0c6504241e1434314de024822ec0998a0b00b631981dc07b0002259687cc1110267002a809a94aa2d04596cb2e80bb⟩,
⟨409,0xdd583c81b00a004c82200e206a0308120060029,41,0x9b10d280c2c3e28c9200b00138673825c1aaa5a1887301990d0c1d2c63e14de2d0459c8b37966a140a4c3845d81331416016c6330124026a0044b2d165b2cba02ec7cc1110267002a86318212⟩,
⟨1426,0x3757a6dce8092c2000fd07903601920af054829814009904802200f0071030812006002d,40,0xb2444442ec0daa1da850f493c91c7211e47449f40e921e3c3c5870a0d47245231f0b37966a0b8e52a8b410e872bfa58f4acc959e2b303a186e610e0261c3638b2d165b2cba3e608881421⟩,
⟨1479,0x6b243f010007903a81b40d805c02a40f006a,5,0x121b19c2355c6979674⟩,
⟨409,0x6eac1e40d805002641100710350184090030,41,0x10471e3c16489148ab12ce0171cacc0e862c7a373074390e00dcc1c800cc8c7c28423638b2d165b2cba3e608880a05261c02ec99c16650fb81eb409a8a0b00b602a86330d8118c635e06320212⟩,
⟨409,0x37560d805002641100710350184090030,24,0x1aae373ca429482290206646318d81042450846c7165a2cb659747cc11102cde59a8502805b261c02ec99c00aa⟩,
⟨309,0x1bab06c02801320710350184090030,23,0x1ec01dc07201be637e40cc813529545a086c700112cb4596cb2e80bb1f30444099c16651416016c0550c66⟩,
⟨91,0xdd582801320710350184090030,17,0xc63042e182409a88bb02662814505805b28424c3805d8c7c1a2e319899c00aa⟩,
⟨187,0x3320f207503601920b00548280132087,4,0x1cfc48a48701598⟩,
⟨307,0xd3686641e40d805802a4140099044021c10006a0308168090041,14,0x4ad896419c233546f10d2f2ce859c055880bb18f84380adf959b⟩,
⟨309,0x1a6ece883601800a004c822010e0710350184090031,36,0x117a38b42c98ab1155459c0a429487280c4fe00998c000770372c87005651338266c4cd071f2cde20b43a00401146459a8505166318f8345cb3085441f30444099c0861⟩,
⟨409,0x1a6e06001c4062029,3,0x282c3a00748⟩,
⟨307,0x1a6ed3683c81b40d805d02e014009b04c822010e08003881a80c205a0240104074031,4,0x266372c4158861⟩,
⟨307,0x1a6ed3685e01e40d806002e0140099044021c1000710350184090031,32,0x1a802f6c44a8be3117633841600cd51bc434bcb3a1670156202ecacc0e871b961c80b328a0b026631f068b911010c206649871421181e267409a9338⟩,
⟨530,0x34dc0c005401c4074031,5,0x166514161c804158199⟩,
⟨704,0x1a6cce803000e2031,5,0x82e12e24c384ce9338⟩,
⟨187,0x34dc17807903601800a004c822010e0710350184090031,21,0x5c72ce0318c6c08ab1026602ec63e0dcb10c258f46e610e004242674888130e28424ce01600135⟩,
⟨187,0x1a6e0bc03601800a004c822010e0710350184090031,42,0x2008a0b077022ec6e00895117a164c6318ab11aae2aa8b3813e82cde521ca419482280c4fe0b3500bb05805640acd8dcb21c00848600165b133a303ca10930e2cba04d463e0d171f30444099c0861⟩,
⟨187,0xd3705e01b00c005002641100710350184090031,20,0xad620b4b2e90871338596c77d90e02cb456603818d8e1b3a02ecb3085441f30444099c0199⟩,
⟨307,0x1a6e06002a00e2031,5,0x99d04241c7c99c0199⟩,
⟨309,0x66e81800a904c82240e2031,14,0x1fe965d1338596c1db965a1b1c3d086fc965c2cbc3e608881338⟩,
⟨530,0x34da23007903681b209904001c80e206a0308168090038,10,0x666895b2ce859c06740ab11a4243b463e0609⟩,
⟨1426,0xd3767442f00c0050026410e0710350184090031,39,0x36e09be9483280c4fe010916082b1e39f073d8957116e22f44b203b8042e2ab830485651338266c4cd082d080228c8505166318f8345c2a2111018f44ce04308bf6017604d40999661⟩,
⟨530,0x34dba40cbb05e01e40da06c82a414009904381c40d406102d0120082031,17,0x7861cf857041090957077025903ef07b5080221845fb021718c6182468b8c7c⟩,
⟨530,0xd3705e01e40c0050026410e0710350184090031,48,0x2222421c8b68dc9249e226844a0d4017b633346740d211a5e59d0b380ab121da56803798e7c1cf622ec5058212222031e84308bf6181e596cb2e897b261c267445e821718c61824a109338017604d409996610580164868b8c7c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1499,0x37af9d006001e40e206a03401840b005002080d806200a,20,0xb8a15744e594ef0c7619241678a1d0cca1f783da94f82a74151063d099d26702f6c6319560⟩,
⟨187,0x6f5f4dc0c0050026410e0710350184090031,41,0x108f1d34394cade08941cc2374073308bb1416176c5c28cca290a520ca41145b28a2084845e82172cde318cb350609058050842c9146718f8345c173933810c243805fb00bb026a04ccb309560⟩,
⟨91,0x6eac14009903881a80c2048,16,0x141420b4b2e899c2cb659686c700bb00b63e60888133801545a08b308c66⟩,
⟨170,0x33a21f80d403841b00c105c02c015208703c01c40d2049,6,0x8e90c8b1d602b4c56a8cd5⟩,
⟨187,0x6c8c3320f007083601820b0054826411008003c0184092041,3,0x28546a48c7c⟩,
⟨530,0x10e87e03500f907903a81c20d806082c0152088,3,0x3c9c921133d⟩,
⟨535,0x369d9fece886a01f00b805802a411008703c01c40da066,11,0x471478a87a91d6e1f146588c8b2ce459bcb351663⟩,
⟨768,0xdebed3b4dd9d107c03840f0071034018409204101d80dc060005,24,0x600322c0270052152e09d809381770cea183043807e529f05428b39166f2cd4598c46308141464201055d9553⟩,
⟨1426,0x1bd7d3767444600f207083681b00c105d028013208804381e00e206a0308124082030,36,0x1e2a471c3728c980fd8326c10b966612f60c006738d550424201040a159801543a18b1e9553157659c8b37966a2cc643945190e87127c22dc741871f029253780080c7c⟩,
⟨1499,0x4621a806c02e01600a90500264110087,7,0x3c54735108f1e063d9cace8e05⟩,
⟨1426,0xdd5e7444940f206d03601820ba050026411008703881a80c2030,58,0x2ee01a20c2c11d40d409d40fd446300d8931b29a65408a578d7810f626c46408c8402ee201050f0a1d12ae250048588e1122a2b3c56e05920bb62318a1b08b7258a3a0c49f0c7c0a5c53aca7c150a2aa6558055d801321ca28c87440e870e3e052450714de2d04016c0080c66⟩,
⟨1550,0x37579d108083e01c20c103c01c40d0061028010406e030,12,0x1916236433d8660101e35f0308133e267e55d0b410a32⟩,
⟨1556,0x1babce889281e40da06c03041600a004c822010e07803881a80c2030,44,0x42e1f6865d07ef1af84c108c6060e19ce355410908041028566005514361d0c58f445b92c50bb639e463e15532cd22aecb37966a2cc643945190e881d0e1c7c0a48a0e29bc5a0802d801018cc49f89818592⟩,
⟨1594,0x8c043a10007c83c81d40da06c02e016e0a9,2,0x9641242⟩,
⟨1668,0x3757b4ed37674436c0f805f02e016e0b204b021c0f007103781b40cc03a,11,0x1fbc6be078d1cc61f146588c8b2ce459bcb351663⟩,
⟨1830,0x6eaf69da6ece886641f00da06082f016e0b2058826410e07803881a00c205002080e8060028,32,0x27d00e686bc12da0f9235f036e909f19741fb066006841008205063e15532d0459a4b37966a2cc628c8ace10a121ca3ad838f8a551ccc5720acc0d57⟩,
⟨1594,0x3757a6ece888c033210007903681b00c105d82dc16209904381e00e206a0308124082030,21,0xadf0e4c339c6aa863a256c31f055d96722cde59a8b3190e50e3e0524a6f1682002026689819598⟩,
⟨1830,0x6642000f907903a81c20d806082e0152088,3,0x3ca49211598⟩,
⟨1844,0x1babd646a6c3f810007d038410007103401940a0030,8,0x162e4ef8406080f1a022050aa99682⟩,
⟨1844,0x1babda76b234859d10fe04001f40f807083041780b104001e00e206f0340140060028,16,0xf9235e036e93180fd8326064587342ce459bcb3516631a022050aa99682⟩,
⟨1942,0xdd5e9bb3a20fb05d82000e206f03401940a0030,10,0x6be07ef26181e3440787c513342050aa99682⟩,
⟨1844,0xdd5ed3b591a6ece887f02000f807083041760b103c01c40d00610280104060028,17,0xd7826181f246be06dd19741fb064587960e68201040a15532d0459a45191303⟩,
⟨1556,0x1babce889284600f206d03601820a004c822010e07803881a80c2030,30,0x56f873419ce35543931436258a18e82e38e862c9258f463e0abb2ce459bcb35166321ca1c7c0a48a0e29bc5a0802d801018cc16489578614⟩,
⟨1556,0xdd5e7444940f206d03601820a004c822010e07803881a80c2030,27,0x490c6ab8f1627d039a8733908a211e3c0c7b3959d0c2831f0702966f2cd4598c8728e870e3e052450714de2d04016c0080c66⟩,
⟨1426,0x6eaf3a224a07903681b00c1050026411008703881a80c2030,42,0xb22964b26324c9c9a3930c260820380d89502190834186bc0d3d152a32ec6a00d0102ee201050f0a1d17b620504ab894012c82b3c56e061426061648a8515532ac05a0855d805b002600405190a0e⟩,
⟨768,0x37afa6ece887e03320f207083601820ba04c822010e07803881a80c205a024810406e030,32,0x2ccc25ec10b830019ce2a5c6aa8804102805dc10900aa159256fc05d959b2b3031f0a8515531a2e2aecb37966a2cc64394519071f127c0524a6f0010⟩,
⟨768,0x1babce889284600f206c03041740a004c822010e07803881a80c2030,62,0x6090b2f165235e06b60b17262a443067193a21fba31c46390c731dda3b807778dc322245644acf0db02b7c5700ade0f15210e423c84910961cd4386873287f41caa3c0c1801436116e4b1473f8e83127c31f0ab6966a2cc64394519071f02922838a6f168200b600406330c0d0b2457c4b1e9649⟩,
⟨170,0x6eaf3a21fc0fc06641e40e106d83601820bb05802a413208804381e00e2061024810406e030,29,0x80f260e322c6808a970c1c201040a0177042402a856495bf0176566cacc0c7c2a14554cb410d1715760040b37966a2cc643945190c0d⟩,
⟨170,0xdd5e7444941fc0fc03c81b60d806082ec1600a004c822010e0780388184092030,25,0xdb01e2a421c8478e6a0fe8395478180aa286c22dc9628e7f1cf231f08728a320e3e052450714de2d0400406331261⟩,
⟨187,0x43a1f808003e41ee0f2075036016e0a9,3,0x50f496f1232⟩,
⟨530,0x1babda769bb3a21b607c02f81700b7059025810e07803881a00c20580248104074030,11,0x2a5c342017710082050a8515532d042aec0080a32⟩,
⟨187,0x3757a6ece888743f0100079036017c0bb05c02dc13208703c01c40d406102d0124082030,23,0x2b7c1090ce7159235546ab80bb21424ad875b0e6618f859c8b37966a2cc61c7c0a494de2d0400404cd15c8⟩,
⟨187,0x1babce8892846019907903601820a004c822010e07803881a80c2030,33,0x73415be339c6aa872619c650d896280bb2b3031f055d96722cde59a8b3190e50e3e0524a6f16820020319860692af14aa02a818016492c7a164802d8a0e⟩,
⟨170,0xdd5e74449423007903601820a004c822010e07803881a80c2030,35,0x506498b1308127e1758a1b0152116e4b1484390961ccc399472a8f030176412895780aa26060c00b24963d29545984872871f02922838a6f168200b600406330592⟩,
⟨187,0x1bd7d3767444620d8060828013208804382000c20500248104060028,33,0x78d0f780fa030b03b80bce1fd846305d61130266833181521cd43994825093e14aa421c78185db1ece5704ae6959d295453e0b2f16611c0a0040872871f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨170,0x37579d112503c81b00c1050026411008703881a80c2030,31,0x2e685df0a9502ee28704020a1d17b62b3c56e00aa181a1648a338c7c2a14554cab0166f2cd4598c05d814929bc00405190a0e1576016c6331682⟩,
⟨530,0x1b2312504041e00d806082a414009904382000c2049,7,0x4b14a1b0e79142a4abc63e0a0e⟩,
⟨170,0x1babce889281b00c1050026411008703881a80c2030,30,0x5120acf1aa208484020cd0290a02a8b1e80bb0e3e05245190a0e28ce31f0a6f15532ac05a0868b8c6615c82aec02d80102cde59a8b3190e5⟩,
⟨187,0x1bab12587e82020f906d030417407103501a00a00300148090010006,11,0x658692880f10344d1445e874b04b85378b410d81⟩,
⟨530,0xdd5e9bb3a224b0fd07003340da06082e01600a003c01c40d406102480c0052005,34,0x2b2878d15921f140a58c8b1aae02ec3688817102809486c089f22a14554c55d80132cde59a8b3185442220297412788b70e9609703b002b002465378b411189⟩,
⟨318,0x6eaf4819d112588a41b60c1058028013208704001c40d006102800c0052008,23,0x3fd870c127a027c34183ec878d102e0948aa996620dac093c45b874b04b8048c00814de2d04266cb308c66⟩,
⟨318,0x37579d112588a43f41c00cd03041600a004c821c0f00710350184060029,19,0x4c6c6bc09f618c8360409f097b133608488c4966118cc2aec00810e514ba0ac03b0005b⟩,
⟨530,0x34dd9d112585201f007803881b40cc06102480b8052005,13,0x5650f1a2b243e2814b1916355c55d966f2cd4598c2a21110⟩,
⟨768,0xdb03fc1f20c105b829812c036,3,0x22a896912e1⟩,
⟨1426,0x6f5f37427e133092c12004901d8090028005,6,0x418afc077015a44ce0544⟩,
⟨187,0x37579d112588903f41c00db03681820ba050026412c09004001e00e206a03080c0052005,38,0x95d08a821ac49e83ec897b0b242d6040703000176084836888171028094863e150a2aa6598455d80132cc4439436b024f08ba22f445b874b04b81d80158005b02465378b410c66⟩,
⟨1499,0x375624b0e003041700b705002040e2061,8,0x232c4b4898d8d7c1af031946320d81⟩,
⟨187,0x6eaf3a224b11208743800da06082e81620a004c821c0f00710350184060029,20,0x1763d8c63e0e051ccc5720b1f05db116e1d2c12e07600560016c091801029bc5a0863310e5⟩,
⟨1550,0x34dd9d10db02ec1700a604d826410e036,2,0x44c1126⟩,
⟨187,0x37579d106c0304140099044021c0f00710350184060029,52,0xf842c683c691320b2402ec7b1860e16b0203818002120da2205c40a02520bb604f8aec163e2b3c5720acd159c2b3656607818e66116e22f43a5845d0dac097012781230ec00ac063e14de2a14554cb41166118cc2aec02d8e050020439488800aa⟩,
⟨318,0x34dd9d10e006a01d00c105d02e01600a9050022010e040,4,0x23a227d47580f24⟩,
⟨530,0x37afb4ed3767444961a80c803e01700b0054828011008704001e00e20680308124076030,31,0x3bb458b858124de20301dc02171916014454b804a02ee2b242ae05650aa82670a851661002059bcb3516630a884440b3a0d571028205c55d9553⟩,
⟨530,0x37afb4ed3767444961a80c803e01740b8058028011008704001e00e20680308124060028,19,0x3c548e386e519301fb064d82172ccc25ec10908171028554c55d96722cde59a8b31871f⟩,
⟨535,0xdebe9bb3a224b07903681b00c105d028013208804381e00e206a0308124060028,24,0x19aa08486738d55248404f86c089f42b205668acd95981b963a1c63e166f2cd4598c8880a5d1cfe24f838f90e5⟩,
⟨318,0x37afa6ece8e5d84961c00cc83c81820ba05c028011008703c01c40d406102d0124060028,27,0x37141dc0d8100a208480250ce7159235546ab924219aa04f8adf95902b36566063e150a15760040b37966a2cc6297438f893e⟩,
⟨318,0x6f5f4dd9d112583c81b00c105d028013208804381e00e206a0308124060028,45,0x1ff0bac01b4028815207703b943c692590fe04580ae715be2b784ca078a89f713ea423c8490e6a1c343954781813e23064568a0f899b181a085c73f8e83127c31f0a55166115760040b32966221ca151052e871f⟩,
⟨318,0x37579d107903601820a004c822010e07803881a80c2030,35,0x1b741b0806d0bac083810609f501740f74028841e1d1015dc89303a4261a4c288a41303027c1c7c05d94aa2d0459a4b308c661576016c00810e50a88444052e80aa⟩,
⟨535,0x1bd703c81a00b005002480c005200a,2,0x1648755⟩,
⟨932,0x6b1c2f00f007502000f206a03401680b0037,2,0x485090e⟩,
⟨932,0x37afa6ece883801b00c1050026c13208804381e40e206a030812406001b,26,0xae4159811383c0c7418e66116e0e9038f82171a8015bc5ed8acf15b8318c63e153a2ac0345c1738abb2cde59a8b3190e5⟩,
⟨1426,0xdd5e9bb3a224b07c83cc1d40d806082e81520a004c822010e07103501a00a0030,25,0x7c90f1a15a46bc08140f4420689a28d812c864b146e78dcc1d06554cb41166f2cd4598c872854422205074a409482⟩,
⟨1499,0x36460fd07983c01b00c105e02e0158078,3,0x4d146a70d57⟩,
⟨170,0xdd5e7441b00c1050026411008703881a80c2030,40,0x152e322040b818018c835e02ed8177159a303098192610b24355c66814850e3e04f805d83a418f444402a200aa21ca519c63e150a2aa65a0868b966118cc2b9055d805b002059bcb351663⟩,
⟨187,0x43a1a807903a81d00b805802a4110087,5,0x143d1d6e471c78f0eb0⟩,
⟨318,0x6f5f4dd9d1125887435019007902e81700b0050022010e08003c01c40d40680308124060028,10,0x67382121aaa490805d8c7c2cde59a8b31871f⟩,
⟨318,0x6f5f4dd9d107903681b00c005d028013208804381e00e206a0340184092030,52,0x1592355c0bb9242153222840dd0e66116e231830c100c0f781b943ec878d12f61f9c2b209d40c9818a4160813e2b20566cacc0e861b983a1c63e14f82a1454e800996622cde59a8b31854422204ce051910e00e3e0524a6f001010082aec5051553⟩,
⟨318,0x37afa6ece883c81b00c005d028013208804381e00e206a0340184092030,37,0x104707700d9403488b7117a231830c03370f781f643c687e70c5225ec2b09132283e266c09f0804100252a8a7c15532cc22aecb31054422204ce0519071f02922828a6f0010⟩,
⟨530,0x8743500f907503a017c0b70548264110087,9,0x12de2142427c8e70dde1d6c399887015c8⟩,
⟨187,0x34dd9d10a003e41e40e806d03601800ba054828013208804382000c2030,19,0x1ef030c079d118c22dc10909d40c520b0405d95981baa37307438c7c1414444099c10e0⟩,
⟨530,0xdd5e7441b60d806002c014009904381c40c2030,17,0x365116e22f446306180f7816aca7c1682146415842a20a0a22204ce0b308c66⟩,
⟨345,0x1babce8836c1b00c005d02801320870388184092030,33,0x6d00d222f41dc08c6208e18603ec87bc0f5a0564109062912f61584899141f133652a8a7c16612cc41510888133814641c7c0a48a0a29bc5a080080c66⟩,
⟨187,0x37afa6ece883c81b40d806002e8140099044021c0f00710350184092030,13,0xc8b01762b4c56a8cd5027c53e0519071f02922828a6f0010⟩,
⟨318,0x6eaf3a20f606c03001740b7058028013208703881a80c2030,22,0x4c087f80f1a23184ea07f0112a39dc73b014118f853e0519071f02922828a6f1682002031980ac805b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨321,0x1a6ece8850018008001b80c005c02c,6,0x4c087f80f1a1e744630a0a⟩,
⟨530,0x6f5f4dd9d107983a81800b604001c40de06d03501a00a0030,17,0xb5816cc2c6864407c20f8a05043d108b7258a53e0aa9966f2cd4598c99c1483⟩,
⟨187,0x1babce883601740a004c822010e07803881a80c2030,37,0x9d4026c18a4acc02c11e0604f875b0e66042420104008cd0290450189fc00bb02b2519c63e14f82aa62b9055d9663267028c8870071f0292282805514de2d04016c0080c66⟩,
⟨318,0x369c0eb,7,0x5118a2716722cde59a8a391458⟩,
⟨345,0x36a6072,4,0x1a4259fca351467⟩,
⟨530,0x36a60e0,7,0x30d863e166f2cd451c8a338159⟩,
⟨869,0x36a39bb,5,0xce82cda5984a370cf7⟩,
⟨932,0x1b4c0a403841a209102c00a4010005,11,0xa003b4016e15662c64b3796722cf0416c82f8b91⟩,
⟨1426,0x33a00e10508180076005,18,0x4985a00bb052fca59015c228845ac45e8c5f07704ce04ce90dc2086596cb2e8682⟩,
⟨1451,0x38419e0c9057827c132087,14,0x8f981b72b3639cc73a0e651c383b406fd0013002043548bd90f1⟩,
⟨1550,0x7803bc0e106e03541a00ce064828013c060,7,0x4598a168c4d189c4e289fa13f0⟩,
⟨1556,0x34dd9d106c02f81640a9050026410e036,9,0x8a82b9056607818eb61ccc22dc6fc90e0⟩,
⟨1594,0x34dc0f207803a81c00d8064030416e0b00500264122088043810007602c,45,0x12d9215650d49f11152229e44a89be0e191c403b807d80fc8210e36cc3d08f8122e24ca04fa8db913d65760ac815a52b045678acd159c2b365664acc0f031ccc3814b0116132ca837304cd966121ca4440507099a⟩,
⟨1668,0x99849617c04001fc0fa07a03881bc0c2031,6,0x5948afc18242d6042a8b68⟩,
⟨1830,0xdeb899849608003f81f40e20680308140076031,12,0x165e2be05bb89c50ace1a10aa9956d2ae815902b48544⟩,
⟨1844,0x67442900f803c01980c205a0280124052005,7,0x52c5648c8b1aae59bcb351663⟩,
⟨1830,0x37579d107903601820a004c822010e08003c01c40c2029,50,0x3930d781af84d149a309eb2b34375439a02650f124b1431d0d1718f853aca85166915c82aec43087280e4a1d14091805618f437304cd90e513340ee04ce166107da15902b1856522201510507014929bc5a08008005b0e7602a867c0c66⟩,
⟨1942,0x358e1f80f403cc1e00d806402e0150078,8,0x1aae4bc88fe948529045204a2d9451⟩,
⟨1830,0xdd5e7441b00c1054028013208804381e00e2061,52,0x2b3437544f587341b0209943c487260c741e58b1e961f0aca158c2b203b81b9831e888805441338266c4cd0a0e00ac048c1f6873b02921c94394071f1a2e31f000814de29d65428b4116692cc259bcb35166315c82aec02d90e510c202a867c0c66⟩,
⟨1946,0x1a807903a81b00c105d02dc1600a90500264110087,12,0x28ae50f473b9598238e49e878f0f031d3439d875b0e66⟩,
⟨1954,0x87435010007c83c81d40d805802a4110087,2,0x9210de6⟩,
⟨1968,0xf907903a81c20da06c03041600a90500264110087,12,0x28824f987338f111d2c3c0cb1c15980f443c9899e8e87⟩,
⟨343,0xdd5e7442020f807083040f0071034018408203c01d80e006e005,13,0xc8b02ae23346bc0d7c267c4cfcb41166f2cd4598c4380d57⟩,
⟨2017,0x1babda767443801a80cc84001f00f207503841b40c105d02c01520a004c822010e078038819809203b,36,0x1326358898813e31cce06dc6be100d24fe3df48c611c526f24c6c78a8f1e1af03adc0c00cb11916381400980102d0459c8b37966a2cc64394acd959a2c7c5660b229599⟩,
⟨343,0x37579d10cc83c81c20da06c03041740a004c822010e08003c01c40c2041,64,0x280242ac9f1108a20e435007c186ae1af83ad475f0e6a0dac513447b0f151d602fa88e381771930218864d87e125605674ace15981c0a53aca8515742d042aec73f90e5107421c00ab8adf19ce3554b39166f2cd4598c02d87b00f121e68743872610c231f03da87de2cd220b441b082a015433e06330010⟩,
⟨343,0xdd5e7444940f206d03601820ba050026411008704001e00e2061,18,0x78a908f1cd43bec7818157286c4b143cd0e8718f8439443080aa19f031983930a0e⟩,
⟨1946,0x7903a81b00c105d02dc1600a90500264110087,5,0x159c2b803c0c3cd0e66⟩,
⟨1954,0x33210007c83c81d40d805802a4110087,4,0x2b7e1e88acd9598⟩,
⟨2017,0x26c0f907903a81c20d806082d81600a9050026411008701f00e006e032,14,0x92415c11a803c5423f108f212c39a82580efb1e061e8899e90e5⟩,
⟨343,0x6eaf3a224a07903601820ba050026411008704001e00e2061,47,0x2ef06458b9a0882014843108bf024e01280bb8adf1592339c6ab8d550fc221c0a1b0789181a055c41687b5106c1f7841d082a141c0040a75950a2d0459a455d805b2ce459bcb351663258a1e683930861015433e06330c7c⟩,
⟨2017,0x1a6ece883e41e40ea06d03601820ba05802a414009b04c822010e040,11,0x27d48e88f241d604908acc0e861b983a1c73f90e5⟩,
⟨2033,0x1a6ece887003320f907903a81820ba05c02c01520a0048822010e040,10,0x4fa8db91e4856fcac815822484566cacc9598⟩,
⟨2033,0xd3767444960f907903a81b00c105d02a4140099044021c0e2031,31,0x458092c95ce1b6056f09940f1513ee27d484790921cd43bec78187f107700ff84cd941f22b4460c3f096612cca598873f90e50f3421848880a5d⟩,
⟨2035,0x1babda76c8b58f9ba12588743801900c604041820b8050022010e080038818409203b01b80c4050018,43,0x6c45b18a9411b419246be038826505340a7f09f529c6537c6dc839b077001440250177159215942ae05540ad223444ce07e50f7631f000980102a1454e8aba1682157621842a2111014ba31e856f9672⟩,
⟨2036,0x1b22d37674445821d0d404041f00f007003681b00c105d02d81600a9050026c132088043810007402c,30,0x85313e822440e6875f0e6a25884580a1a8f151e484ca08e289f50fe01ea43d0078d2cde59a8b318e7f2c6e59506e610e52b9c4ac0b33097b⟩,
⟨2035,0x3757b4ed9167444960f206d03601820ba054828013208804382000e2061,87,0x2cd85a70afc1ac834108b48b5516b011f873384b016d021ec4b59111036e35f00bf937922dc403499409d4193051184fa91c7211e47446830f151e3c2ddc3ec86e50f6c1eb43fa097b0fe627acac815a52b045678acd159c2b365664acc0e862c2657f46e60e870a5c345c009801029d6554cb4116612cc42aec3c28e7f21ca4b14459879a10c2444052e8c7a0fe202a863e167415be59c8b37966a2cc6016c67c0c66⟩,
⟨2036,0x34dda3f0e006641d40c105d02d81600a90500278138099048822010e040,16,0x1dca386092c9160265027dc4fa8db92b205608ae7159a2b365664acc10e5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨343,0x37579d107903601820ba050026411008704001e00e2061,43,0x458092c95ce1b6056f09940f1513ee27d484790921cd43bec78187f407700ff84cd941f22b4460c3f98ce71aae35543f88a5d02ae1e6863e16612cca5988b37966a2cc639fc3930861015433e063310e5⟩,
⟨2035,0x1a6ece887001820bb05c02800e2031,5,0xa0e105a46244cd0861⟩,
⟨2036,0x1bab0e003041700a004081c40c2031,7,0x4c6c6bc09f6108031906c08861⟩,
⟨2053,0x3d81d40d806082e816e0b00548280132087,3,0x49e873b8e76⟩,
⟨2054,0x36ffb2313303cc1e00d806082c01520a004c822010e08003c0184092041,13,0x15c11e2a39a8b1e908f1e0435306a30a15286c29748728d57⟩,
⟨343,0x6eaf3a20d8060828013208804381e00e2061,58,0x5ac0a85163405dc5978acd16ee15c865d091c191006006bc0d7c268a4d186e78c7a22201510507080611664b144028d5719d03340a42948629065208a40941d02ae1fd03f98e7f0e4c345ca338c7c00205428aa995742d0459bcb35166315c82aec02d90e510c202a867c0c66⟩,
⟨1830,0xdeb81e40e206a0308124052005,24,0xade31e82a20b98177c28386420952029205303aa94de2a74349054c0a9517b6318cab00177159e542855d8adc⟩,
⟨170,0x37579d106c0304140099044021c0e2061,62,0x29d0c040ae0191832c882d107427dc5b0931b268e06c46bc14ff1a7021ec4d88c811af825484a008ff12180b4846388b3100a1fcc73f871f0e4c2a5454c0d401a482f6c0bb8adc159e318c6ae815710c202a88728d1718f8004c008150a2a745580b4116652cc459bcb3516631576016c67c0c66⟩,
⟨343,0x6a01e40ea05f02dc1600a90500264110087,8,0x2884471ca2b8f1e1d3439dc73e0eb6⟩,
⟨2054,0x35019907c83c81d40b805802a4110087,8,0x28843adc8e38f1e1d604908ace9598⟩,
⟨2074,0x1a80cc03601600a90500264110087,6,0x78a908f1cd43bec78190e0⟩,
⟨2085,0x1babce883c81b00b0050026411008703c01c40c2030,56,0x27882c6870c880c1dca322c1dc0a9700a2205c0bb804a15be2b246738d571aaa2018acd081a258a055c7439127224c30309851148261a498405d8c7c2a14554cb308abb2ce459bcb35166322204ce051910e00e3e052450580aa2cca5988a6f16820020016c67c0c66⟩,
⟨2122,0x229075036018c0ba05b82c01520a004c8244110087,5,0xe18037439d80098010⟩,
⟨2085,0xdd5e7441e40d8058028013208804381e00e2061,58,0x5cd0bbc191622fc2158862118c22cc4250a9900a405dc093804a15be2b246738d571aaa2018acd881a07703a1c2b285630ac826704cd899a105a10044128c7c29d65428b308abb2ce459bcb3516630a88444099c10e00e3e052450580aa2cca5988a6f16820020016c67c0c66⟩,
⟨2122,0x75036018c0ba05b82c01520a004c8244110087,4,0x2b363c0c4250e66⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<90 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c01140220043074801080208040) else (if page<3 then 0x182030005f80be017a02f005d00b9017002dc05b00b5016802cc05900b1016002bc05700ac015602a405400a7014c029405200a30144028405003e8013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088010e02180428084010602080408080 else (if page<4 then 0x202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c2 else 0x28e05180a28144028605080a0013f027a04ec09d0139027004dc0fc8132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a021204200838106020a04100818102))) else (if page<8 then (if page<6 then 0x30c06140c20183030406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc16480ae815c02b605680ac015602aa05500a9815202a205400a78726029c05340a60734029605280a48148 else (if page<7 then 0x38e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187 else 0x410081c10302050408080c1010201040007fc0ff01fd03f807ec0fd01f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8)) else (if page<9 then 0x49409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0216042a085010982110420083c107020d0418082c1050209 else (if page<10 then 0x5140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b else 0x59a0b3016582ca042e0b2416382c6058a0b1016182bf057c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b)))) else (if page<16 then (if page<13 then (if page<12 then 0x61e0c38186830c06160c281848308060e0c18182830406060c0818082ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a20b4016782ce else 0x69e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310) else (if page<14 then 0x7200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350 else (if page<15 then 0x7a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d183a207420e801cf839e073a0e701cd839907300e5c1cb039507280e4c1c90391 else 0x82610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d3))) else (if page<19 then (if page<17 then 0x8a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414 else (if page<18 then 0x92612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a8454 else 0x9a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494)) else (if page<20 then 0xa26144828885100a1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d4 else (if page<21 then 0xaa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a8514 else 0xb2c16542ca05910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa8554))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xbae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8c17142e205c30b8417042e002c20b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc0597 else 0xc36186830c86180c2e185830a86130c241844308060f0c1a1830305860a0c10181c30306050c08180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e0127e177c2ef05dd0bb817682ec85d8) else (if page<25 then 0xcba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18ec31c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c else (if page<26 then 0xd341a6431e06980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286830d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4338066f0cdc19b4336066b0cd419a433406670ccc199433202c1015a198c4f406620cc2198032f865e else 0xdb41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b))) else (if page<30 then (if page<28 then 0xe361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db else (if page<29 then 0xeb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a301990e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1ccc39907310e601cbc397072d0e581cac39507290e501c9c39287240e4424f839087200e3e1c7838e871c else 0xf2e1e543ca07930f241e4409a07900f1e1e383c6878c0f161e283c487880f0e1e180a087850f081e0c3c107810e461e003bf877e0efa1df03bd877a0ef21de0b440aab0eee1dd82c007750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d)) else (if page<31 then 0xfb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d787ad0f581eac3d507a90f501e9c3d307a50f481e8c3d0863a0f401e7c3cf079d0f381e6c3cc8798 else (if page<32 then 0x1042208040f881e103a207040d88191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43f907f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f007df0fbc1f743ee07db else 0x10b62168160085902661fcc42c01350fe2215c42b085510a8214c42907f40d082144428084f109c2134426084b109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104802ec4118822)))) else (if page<39 then (if page<36 then (if page<34 then 0x1138226c44d08991130225c44b0614112a2250449889211222240447888e111a2230445888a1112222044388861108220c4410881110021fc43e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c else (if page<35 then 0x11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cc1196232846488c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af115c22b43d708ac11560c0045508a91150229c45308a51148228c45108a11140227c44f089d else 0x1238246c48d0593122e245848a8914122624484888910121e0b48487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd)) else (if page<37 then 0x12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d else (if page<38 then 0x1340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d131826284c48988130e26184c28984130626084c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0095f else 0x13c427844f009df13bc1f844ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a1))) else (if page<42 then (if page<40 then 0x144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f389e613ca04f04f209e3 else (if page<41 then 0x14c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23 else 0x15442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a63)) else (if page<43 then 0x15c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aa45540aa70c122a94552005b else (if page<44 then 0x16482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae5 else 0x16c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d184ee0b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b25)))))) else (if page<67 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then 0x17462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b64 else 0x17c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba4) else (if page<48 then 0x1848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be5 else (if page<49 then 0x104a31886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631283070c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c291850309c6130c25 else 0x1942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c66015431946320c63))) else (if page<53 then (if page<51 then 0xb8e33846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca2 else (if page<52 then 0x1a48348c0ac8d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce6 else 0x1ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c2ed87961a9a352c6a50d481a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d270c065a1c6930d25)) else (if page<54 then 0x1b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d65 else (if page<55 then 0x1bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba620683d80dd202ae1bcc6e8079a1b9e37386e68dcc1b9437246e40dc71b8c37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db2109436bc6d70dad1b5836ac6d50da91b50369c6d30da5 else 0x1c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c1638287048e081c0e38187028e041c0638047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de70f4437946f20806)))) else (if page<61 then (if page<58 then (if page<57 then 0x1cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5838ac7150e291c50389c7130e25 else 0x1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d283a4c7488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d043a0473f8e7d1cf839ec73d0e781cee201473b0e750b5639d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e66) else (if page<59 then 0x1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5a3ab07558eaa else (if page<60 then 0x1e543ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe2d063bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb else 0x1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b))) else (if page<64 then (if page<62 then 0x1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b else (if page<63 then 0x1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab else 0x205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb)) else (if page<65 then 0x20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b else (if page<66 then 0x2150429c85310a52148428c85101362142428084f909e10fc427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b else 0x21cc439487210e321c4438487010df21bc43741cd10dc21b6436886c90d821ae435886a90d421a6434816410d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a9))))) else (if page<78 then (if page<72 then (if page<69 then (if page<68 then 0x224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f04c590fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e7 else 0x22ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126) else (if page<70 then 0x234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b39166 else (if page<71 then 0x23ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6 else 0x244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e6))) else (if page<75 then (if page<73 then 0x24ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226 else (if page<74 then 0x254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a09339266 else 0x25ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6)) else (if page<76 then 0x264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e6 else (if page<77 then 0x26ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326 else 0x274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b39366)))) else (if page<84 then (if page<81 then (if page<79 then 0x27ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6 else (if page<80 then 0x284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e6 else 0x28c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dc1091436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426)) else (if page<82 then 0x29465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e604f8a39147128e051bca37146d28d851aca35146928d0519ca331465 else (if page<83 then 0x29c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a4 else 0x2a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e4))) else (if page<87 then (if page<85 then 0x2ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a929524 else (if page<86 then 0x2b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab29564 else 0x2bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a4)) else (if page<88 then 0x2c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e4 else (if page<89 then 0x2cc659881b296612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b129624 else 0x5a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b329664))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 31, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5727) : wantedMask i=outRhs i := by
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
  · by_cases hh67 : i<4288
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
      · by_cases hh61 : i<3904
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
            · by_cases hh60 : i<3840
              · have h := outPg3776 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
        · by_cases hh64 : i<4096
          · by_cases hh62 : i<3968
            · have h := outPg3904 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
            · by_cases hh63 : i<4032
              · have h := outPg3968 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := outPg4032 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
          · by_cases hh65 : i<4160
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
    · by_cases hh78 : i<4992
      · by_cases hh72 : i<4608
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
        · by_cases hh75 : i<4800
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
      · by_cases hh84 : i<5376
        · by_cases hh81 : i<5184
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
          · by_cases hh82 : i<5248
            · have h := outPg5184 ⟨i-5184,by omega⟩
              rw [show 5184+(i-5184)=i by omega] at h
              exact h
            · by_cases hh83 : i<5312
              · have h := outPg5248 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := outPg5312 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
        · by_cases hh87 : i<5568
          · by_cases hh85 : i<5440
            · have h := outPg5376 ⟨i-5376,by omega⟩
              rw [show 5376+(i-5376)=i by omega] at h
              exact h
            · by_cases hh86 : i<5504
              · have h := outPg5440 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := outPg5504 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
          · by_cases hh88 : i<5632
            · have h := outPg5568 ⟨i-5568,by omega⟩
              rw [show 5568+(i-5568)=i by omega] at h
              exact h
            · by_cases hh89 : i<5696
              · have h := outPg5632 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := outPg5696 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5763, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank24962) j)) : ∀ i<5727, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
