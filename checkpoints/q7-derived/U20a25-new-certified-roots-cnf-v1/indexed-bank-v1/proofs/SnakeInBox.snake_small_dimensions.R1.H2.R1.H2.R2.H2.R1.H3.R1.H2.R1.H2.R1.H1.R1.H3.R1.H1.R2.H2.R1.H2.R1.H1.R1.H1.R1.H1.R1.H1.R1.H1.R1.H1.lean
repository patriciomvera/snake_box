import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<100 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2d33d93801a81107071910090402e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a01072d35b911070304251003090a025b33a10401a4040c030306090201ff030c0210010e050c2c0a0336ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,528) else (if page<2 then (0x33fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c030404080911160908032409022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070201b332d36710402911070431bb019848031c09031d18070f031f08090f042d33d901cf020f050601bd01cf020d0210010e080301872f34bb0264071110080501cf140d030501b55a32a550018707100706018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b9021001070706032d33d901d709110a044108022d33d901e0110707053c080236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f80811072106025b2d018830b51b2a042501f8020521031d01232309110e1915045b01b530d02a0402a41f02031407031e032509110e1306091f160201c0300f031e050230a102bb01801f10410603318a018040200404318a0180411f1805032d02a530e61f200801990704019c2f8502bb018004062eea1b02bb166a402010080302bc33a2090f0702172809061a190e190c04181102070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302d3087e02063a07180903050b00,608) else (0x4601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f0603378a09200304180d04081d0b060334901901a137040401c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080303c0042510040301c11f180705030c07012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b083203075b33b001a21b2021010925070201030d1b02020807150305071701060101318a018008391f1816070202a101a916320107100313090230a102a30180372830060301b71808280f05050700,549))) else (if page<4 then (0x3001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070335b207120305018732ff01d709040632ce018901860210010e070301e0100b030401e001100a0405032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f050432cf018870070f0210010e08300b022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040434b37721010e050432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040301e333c620205009112e080331c61b213807180818080301e330fd02cf03090f0702030904070709110106090916090c1c17180301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af123704042d33f901b730040501c02711030401c03002052c5b34c70711070722080535ad04018709111f08070401c1300707040336f22d0803041806025d01e231b601ba3b2b0f16092e04060702160f0201892d35b009110e0821080336ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb019f24030602bb01af14030602bb01c0031d040502e933b40c022c161a0f070a07090f0c050f00,622) else (if page<5 then (0x39538040612030315080104872eea1c03a90188050201b730a102a30180371a3e070231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f04033384502047091728070201f92f8503ea0921050301c0010e12040301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f050336d7071110012e06032d33fb01b73018050302d232e01a1d040433ac097603020211070301c0011f010e050301c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c0011622040301c0011f18040401c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024010050300,591) else (0x33e701f00f0a373c0f0d0f09030714040b0d2006021f01402830050332f003a641071424060331b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e776060417060401ef010801bd2001b608120807120e090201b435a3070a050211070401e130bd0f0187019a040a110702100e1a050723110927130301892d35a107081a0a1d080302a301af30030401da071f030403050202021b060401e330fc02cd020478180e11090401d603050210080719080332c7605e29040432fd2858082705040809030e0a0c060433f8300801a7040501c01f020535b9130e0811050302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f07012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f05030189018730d01b02af081f020f0821070939270f04328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da250335040332a55940241b09180318050a00,600)))) else (if page<9 then (if page<7 then (0x1b52d33d0040194050401e12d33f25a1c090f07022d03ab30ae5710106910080432d3481f0504201807050a220808010e0f0201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c040905030808020201862d30fa02c00903414b08031c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080132a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f08071907023193602067040333c6280f06220811070231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e06022eef02b35d2308392e070232f003e707181805032d5b2d32d3572040390f2024050c00,621) else (if page<8 then (0x334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd410118040201c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306010291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b0107051c060233a34c030c101844050800,579) else (0x34b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d21920070413010181060900,362))) else (if page<10 then (0x1b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f2106032d01cb2f8502bb3f040401990804019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811071f02080a00,625) else (if page<11 then (0x36d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040301af1435030330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a261804035b01b532f608305632070401b1102f030435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e090333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c1421060234ae021c20100102090315130554050a0a17201202318a7b083d201806022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e1011080900,576) else (0x180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e06032d32d901df110305074101233b0b0308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f020231e8470204300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e01071208071928080a00,411))))) else (if page<18 then (if page<15 then (if page<13 then (0x33b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a0900,459) else (if page<14 then (0x18060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0102e9019d2fb0042501fb04050c01210c11030f03230903150f0716170203d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331861f1c04019c050431863b0408019421060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e30b0200,548) else (0x18060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d09380c0900,407))) else (if page<16 then (0x31e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0e0800,404) else (if page<17 then (0x36eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f0905060132e002eb17081011280403070a09170a0d151002018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b7070929060908090232f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e100c00,553) else (0x20200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906022f8502eb204718090f081109024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060232e002eb170810112f070a091f0f0c0234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f090137090233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b2401018130c110800,474)))) else (if page<21 then (if page<19 then (0x32fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b4020110800,491) else (if page<20 then (0x1804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c1007012d33a901ff030e101a0707090436f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37041410140600,452) else (0x30fa5f202009050630b765202003183f0a07180a0130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07051c160900,429))) else (if page<23 then (if page<22 then (0x318a018d330f080a17070202be2e32cb437a16060236ef111f0807090707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df020230a3038a02022505022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b28060102f0435d230401019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f03060818180e00,530) else (0x180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f131628060132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f1031050201b602a3329008511106032d01e232c906774047010b0d0a2e0c025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101c0010e08210502348859104e21200602338c03f301160a1707190800,458)) else (if page<24 then (0x1807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c03091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450840190600,408) else (0x34c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318051b0800,465)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x1b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c030638070234885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e11021d0700,514) else (if page<27 then (0x30a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f30040443040809111609070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701308501f601f1182711070504200a000180010132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a071106014001030210101f0400,503) else (0x18001034008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b070102db271821391717080801133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132bb67070a080602030c1118071207031c0a3712010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f03060b06020180601f060b01022d08012d32c31b01eb5f0808117f09010e0c0201b543319742021c1f1108032d33e9601f030e0729080132ac0180470830050201e430fc1a02b108041a02030c09040209090807090915121f2117010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c4738040301e430e11b1b02b8060117020f09380106211f1111020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060435aa0808317f090810200900,620))) else (if page<29 then (0x2eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f03032020200301019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c210400,385) else (if page<30 then (0x1c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c8487703012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a082f40210500,415) else (0x30c702b30130070a7a070233b80104329b0e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a260700,382)))) else (if page<34 then (if page<32 then (0x19d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030332ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507022e338f202604021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b0e280700,494) else (if page<33 then (0x10010308010301e334dd02043485010433d70186020403970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c1707025b32cf018008018006090a16180a014001020810020133cb04086a06101820080230fc02ea18081011101f09111f0f0c012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f07090402300808030130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40180280300,461) else (0x328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c08000180010102be32f408285f050235b2721d030235d301035b34b3771004022d35b0020331d90187020334dd018202030808020233a75e020334d0010433f601045d34b1020533d701050377020401b633a54f0f040333cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09060140060110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f02070731070134af020c640707020612090235a3070708040e2f070131f102cf07190947070112090235aa2020481111060232cf01800870070906090a090235a3070f12012e06012d35b82020290500,450))) else (if page<35 then (0x2200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e01020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e2c0600,392) else (if page<36 then (0x32f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f062204025b2d31d61b0f047501ae0107110702020119040609150c0116091f1902019c2f8502db57092f18070204872f8502eb2030171809010e0a0231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040230e101a857060a20060201ff030607110f060201f708062204032d5b2d31d601db303f0818214f091f0d0302e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c010110010302083803011020202f0400,616) else (0x1ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac3505051748171008012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101c0771f02030c29070f0316063b0d0101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f10110c0232c53602b71f02030c08071a070f031609083011015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff0302041820300700,487))))) else (if page<43 then (if page<40 then (if page<38 then (0x338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820310400,422) else (if page<39 then (0x32850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b360b00,614) else (0x2f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b0180360400,509))) else (if page<41 then (0x3801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d0a370800,529) else (if page<42 then (0x18002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080135aa20204811050301f807050c040335802d0183030501fb04080911050234a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f050233d401f8071110010e11080101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d370a00,514) else (0x36d701020702191d023c0900348301012f85049002012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490406019d309101c03f09010710055b0a0231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f03310570402404002023808390300,474)))) else (if page<46 then (if page<44 then (0x39a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc03111304193c0700,490) else (if page<45 then (0x2d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09081f0702019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c02019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a71028030233eb101201a20c0f200907090801090609061011022d338c213c24019f23051407020711051a080831120101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a090302b8090f07020215070909080502090927100201ff03020418050201ff03020c1020060133eb101201a20c0f2009070908010906090d0905101c14017132b417030633a50710380f011217400900,678) else (0x318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060234b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0203d930d90180080199050302d32f8502da110c140f5009010e0b0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411100306110707021703020c08024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e1060400700,549))) else (if page<48 then (if page<47 then (0x8020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c1107130a035c2d30fc02e30808030c110718080a0d04018a34a108170702030d0e02180502090906101102020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c120818410700,492) else (0x602060103021c0701368b072807091906010f070161081906023393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100202450400,345)) else (if page<49 then (0x1808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e767190601100601019e2f8502da11200f211718090f0b0101f80712060a05022001030802020202d32f8502da40211721010e09013680361c0d040120010308040c0301028f30e11b02db6f0503072109021b02cc02018c04031b02d10189030332c51b02ca20205006031b03cc020c200502081802021b02d1019903031b03cc021c0403101002022d30eb0196019a0e1107021e1a052a110f0e02100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b32030331c402d60202022e2e0702338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703021c480700,445) else (0x1e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301700103101002020c0202030101f00e020201fc02014b040001800101019d31d9503f04025b01b333c6221d050235d301032d35a8020331e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020335aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb073509570810490900,422))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0xc040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d3f4c0800,453) else (if page<52 then (0x40408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c0401804d0400,417) else (0x60101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f301800301038d04030c15050104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c03010180010320080202020608510400,363))) else (if page<54 then (0x1c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070034f20101018001012f86039a020202f2285a03015b30fc02f10110310602039a1902021807311041050107010441010310311f03022eef02b33d43081722070106022003011c010133d70f0701610819070135aa2020480e140601411f0f130401080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411100502019c2f85038b2827100901570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c0408550400,387) else (if page<55 then (0x8081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f0403081808030101800103200206590400,373) else (0x31e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f070209021308040196019a0e1107020b040f1a050b0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a011f0302043807030e28090101021104070504030c1010220c02071107090305071118190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090233e8071119070315070301a001901f090f19100f08035b33c70718070202092d0905030d0f09030c181107080a0b0202ea09030c0810140409090a021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210105f0400,617)))) else (if page<59 then (if page<57 then (0x39301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b0708210702030319090305141c080206070a070504081818090202cb030c100903050807070a1040600e00,406) else (if page<58 then (0x35aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b01040397080402640500,358) else (0x3481010133d30101019d32e6020132d001010188010135aa200472040133d010205e040130a302da30104605017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a070001800101019d31d930203f050132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b5703020808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf01870701690600,388))) else (if page<60 then (0x23e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d70180030132eb0e122049080601018934b17e030233d70a0272040233ce09074037050233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e36b0200,391) else (if page<61 then (0x33af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c40080134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f3583067508050104020603010404750300,496) else (0x2817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a02030b0402c11602200709080502090a030f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611407c0700,496))))) else (if page<68 then (if page<65 then (if page<63 then (0x31a701e0100b04033e07025f010a019907070a100f113008025b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3008090101870800,520) else (if page<64 then (0x180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f070302d901070289083007080505070104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0202c9100f11080710070333c907210f110117070433d51802020607200705319602bf1802020d110f09070f0b0207180208072907050a09027901e702080e18060307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b0208050401e331ff01e010030507070301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410101870c00,478) else (0x29e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040501913f0a03060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030e0a07050a0a0709050a0a02510291100f30050307070a10030c1818080301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302d90804200c04060402ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090102d2070a080602030507090f090f0d0301e333c70708110602030c090f0b0501d00702030c050702c90707020305070f09160209090d0138010201c03806010523060220200801870400,556))) else (if page<66 then (0x1b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06032b4001b8061709030503040b06011e0e030804240804030f07010408030409030507180d100b020185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a081e0a01870700,466) else (if page<67 then (0x1c31c1108040331c401b60a1f120504070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117071201870c00,490) else (0x801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060331a402a50106050c30070401c0032d03042d32fb01df0305338701d002052e2d32f901c01f1108072201870a00,497)))) else (if page<71 then (if page<69 then (0x1e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050901880900,587) else (if page<70 then (0x2bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a00080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e0100807053c01880700,421) else (0x2021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115018a0800,483))) else (if page<73 then (if page<72 then (0x4001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122018b0200,388) else (0x1e01f0302040806011c0407110303010306090110018c03090319030c0d0b1103090d0202e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2021040401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e030120010310010304080202020638018d0400,406)) else (if page<74 then (0x1f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b050810070a0202c10f0702180f160209090101c0201f09040201c03f0302040801900700,435) else (0x2d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a818040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060102a103090319030d270402070b0101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b1d1f01910800,426)))))) else (if page<87 then (if page<81 then (if page<78 then (if page<76 then (0x8041c030103c0010240010308101003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d438040301950500,391) else (if page<77 then (0x8043c030101f807030528050220010308010333ef010401b53393020402af1801100402020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c019071906050202d7021e11090502070101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140041c01970400,440) else (0x2af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120043c01990400,390))) else (if page<79 then (0x400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d0316050307010202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b05011030019b0300,435) else (if page<80 then (0x35b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806011b135d01c31c07041508042e213c01c0031c0c140907110b014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811019f0800,430) else (0x80602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a40700,400)))) else (if page<84 then (if page<82 then (0x41c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b060102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e02023801030808020238060201a70400,432) else (if page<83 then (0x300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e2001a90400,405) else (0x19d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa020b0109050301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301401001ad0300,440))) else (if page<85 then (0x22002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202041805011a060232ab01ff070a0709060302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c03010201fc01020403053302010a01b10c00,421) else (if page<86 then (0x220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b00711030502b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202a5071f04020b11070102b7180702020d08090801328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e0221070108202001b70400,508) else (0x21e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f8503900201020240030104202001bb0400,459))))) else (if page<93 then (if page<90 then (if page<88 then (0x1e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c020208083001c10400,325) else (if page<89 then (0x33e804070904012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c0301081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c01c80700,326) else (0x101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e01cd0400,316))) else (if page<91 then (0x2080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e01d50200,371) else (if page<92 then (0x4040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a802030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c01df0400,317) else (0x1e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c030102060801f10400,295)))) else (if page<96 then (if page<94 then (0x1c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec029d0200,278) else (if page<95 then (0x1af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca02c70200,278) else (0x19c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed0200,278))) else (if page<98 then (if page<97 then (0x7301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a0038d0200,267) else (0x3f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017803b10200,219)) else (if page<99 then (0x1e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014403dd0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012103ff0200,253)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6392 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6392, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨133,0x24b07c83c01c20c105882400e206a02b8100052021,73,0x144413605338a8d8b4427822714412808502e639b07548ee80bdc03f806b105d011e4d8031d93a71b784ac495c95e31cce5b389f2181930866094b729814302645d0aaa9681212e4b18b3695642aae2110c5f18b2160a56f44ae8d631adc35bc2f00d6c157a5ab0ac10f59003463388da135f10d049402500426319e63443ab07441ada1bd89960d6a⟩,
⟨200,0x6eaf69da6cce8092c36c0fc06081c40d003601800a404e011,13,0x469138a032055e8f5900346338c6798d123684d7cb9c18f7⟩,
⟨6392,0x24b07c03841aa0c806082c414009003881a80ae029,50,0x2d81b3091a305cc6f00c805285e24baf98f71d523c647728825105e032c9f298433028604c824117422ea4b18b40095d1adc35b0b560f5902ac0068c6711b426be494016b034031c0638c6b7932c1ad421482500426319e63446b68d63⟩,
⟨6393,0x1a6c0db03041700b2053027c12c036,3,0x4f044d809c5⟩,
⟨6394,0x69b049623107c03c01c20c10588280120071034015c092029,44,0x1864355076d8f192fb43d18c7b975c2ebe0c5cc7c921326c03f707e90fd8259845e47bd929f303c6120c15095d06806380c718d6f1ad85ab0ac10f59319c46d09af886824a0128021318cf31a235b49960d6a⟩,
⟨6395,0x3753ac607e03e01c20d8060826410e071034015c0a003a01800a4022005,25,0x3d610e20a50123009301b85d7cb95905e1e8463dc4e28f19104a20bc065815609400b581a018e031c635bcc6f18e2⟩,
⟨133,0x12583c01c20c105882400e206a02b8100052021,43,0x52bca5e16432b245638aca95be31f65c14b81966d317c626cc7d048d18326378c71166e31f02148069808512ba358c6b70d6c157a5ab07ac801a319c46d09af8d6a24a0128021318cf31a235b43ab06f6⟩,
⟨3963,0x92c4620f907803801900c1058828012007103501800ae029,46,0x18b975f31f263dc60c98de10a663c0c710d912ce234dc9b00fdc1fb04b3084591791ef64a7cc0f1848303025746b18d381adc0d00c7018e31ade35b0ac10f59319c633cc6891b426be21a09960d6a1b243560b560d6d⟩,
⟨6396,0x7003200e407103501a40c0029,5,0x18e21c2e3064429883e⟩,
⟨83,0x6eaf647a9b125888443a0f906d03601aa0c105d026410e07d03881a80d005702480e806c03001600a4010005,18,0x29905e10d21e4472281c115386380c718d6f1d543ba4b400d6305285d7cc7b8156⟩,
⟨83,0x6eaf53624b11088741f80f907003681b00d5064030417409904381c40d406002b80e806c03001600a4010005,26,0x4870e601dbe39144da105e0f381e444e28871182e014c70b98e231c635bcc218f422fa01eb014a175f31ee0558c7e0d63⟩,
⟨83,0xdd5892c44221d07e03e41c00da06c03541900c105d026410e07103501800ae03a01800a4022005,29,0xedf120426d082f079c091a27144388c1931bc014c3d608250528033406e17d02ebe3d08c7b815605ac0d00c7018e31ade63f06b19843⟩,
⟨6397,0xdebed3b4d99d00e006d81820a004c821c0e206802b8124080030014806c022005,31,0x3d345a2151b12044f04c7c87a90cf23944123905e036402684e287ac00b60c5c14a17d02f125d7cb95815609400b581a018e031c635bc996048d⟩,
⟨53,0x6f5b753b4ed3607e836c12807e03e41b40c105d026410e07103401800ae04902000e8060029010806c022005,37,0x6640bf02b9cbb697eb0f221ea86738cec2f94394466f8904031431d07a30ede2ae826d082f0035138a27183d604da062e0a50066815609400b581a018e031c635bc2468f41⟩,
⟨6398,0x4380e206f033807801e006,3,0x7744608cec⟩,
⟨53,0x67404961fa07e03e41c00d806a832018209904801c40d405702000c0052021,61,0xec412042400c7f0e51048e09180d9009a00b65f30b9497872e3e5d6cbae9759006a3d04c7e848d18326378c710ea91c2e3ba0c7800530bc02af4b561582003a006892804a005ac10981a018e031c635bcc7e07441ac65a008ba12c626586050c21981321161d587ac98ce319e63448da135f⟩,
⟨53,0x92c4600f907003541900c105882400e206a02b8100052021,36,0x2a32545895311832d9c534cb728b442b70570caca95b7006a605cc0a181322e85a0484592c62d0025746b615821eb26338c6798d11ada46d09af8756265835a8c5918b8⟩,
⟨53,0x12583e41e00c105882400e206a02b8100052021,22,0xaaf94502e085c0cb7416df2cda00d4c5918951ef635b86b616ac10d01d583a20d6d0dec4cb06b50085⟩,
⟨83,0x34d99d00e006d81f00f2060828013208703c01c40d406802b8124080030014806c022005,7,0x63f475498f71dca3c646b184a0⟩,
⟨53,0x92c1e00c105882400e206a02b8100052021,56,0x2da2408be6178716185d6cbae975f019630c806c882f00a6610cc0998be209045d08b99175091a4b1860c98de1a6e638870a8d911c2e034c01a98fc010a25746b18d581a7017806b616ac2b043d6400d18ce23684d7c9280426319e63443ab07441ada1bd89960d6a⟩,
⟨133,0x1a9c06401c40d60300148090022006,19,0x7b418b82942eb65d4cbe617ca1200123441f0c171d7e3ab07558e7411860b581a018e0⟩,
⟨2828,0x6c41f20f006d03601ac0c80540280132087,13,0x155f28a05c10b8196e82dbe4230996983d302a6248c57983f⟩,
⟨6397,0x69b42520f807901c40d40570280124010005,11,0x18c61e8ee82f0e63dcbae975f1ac63560c7118de⟩,
⟨53,0x24b07802c412007102b8100052021,46,0x54680cd208c385cc7e92c62e0e59b80698b0c091a20f8c710c1731bc2d409240035010a25746b18d6e1ad85ab0ac10f59003a35a84340156003463388da135f05ac1098c6798d106806380c718d6f0eac1d106b686f6⟩,
⟨435,0x6d3b591a6d11083841b00d5064025008a005,4,0x366305cc6f18e3⟩,
⟨6397,0x92c1e00e106082c412006a02b8100052021,74,0x5a2151b278263e44e281b3004e417404793600c76474c8f412b92d9c5ff4c0c98432dca6050c09917422ec5554b409097258c3a7c3d6082509b459b47748294019a559074798b22aae2c14ade8d6e1ad85ab0ac10f5910d005583ab07440dec5d7cc7b8ed209404cb06b50040006a0b581a018e031c635bc213001a319c633cc688d6d23684d7c6b1895d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6399,0xdebed3b4d99d012588843801b607c83d01820b805002580d00570280124080036018009c022008,34,0xa058ec82de82d1004609b32842546c43893c131f20f5833c86251cac091812381b201342f7002d85e0157a0068c6718cf31a246d09af84a02e565e243d609c5⟩,
⟨6397,0x4960f006082c412006a02b8100052021,74,0xb1f1574256232685ee0cdf004e122c1c618ff193226d082f0036138a27183d618433170136818b82943028604c8ba1175056c2100b40908b258c3a7c60c98de1a6e63a4c710d911c2e63f4020095d1ab034e06b616ac2b043d640ab001a319c46d09af82d606806380c718d6f0eac1d1037b0ed62ebe63dc769003509401098c6798d11ada358c9960d6a⟩,
⟨6397,0x24b078030416209002b8100052021,56,0x2dca3b449a795e33164555c95a9681258c2c14ade963d1e3059b870b817101d0638860b98de1d763afc6358eab31fa4cb04ae8d6e31c635bc6b616ac2b043d6400d18ce23684d7c6b508680eac1d1037b0ed61daa5d7cbcb18f71da400d42500426319e63446b68d63⟩,
⟨53,0x12583c016209002b8100052021,30,0x200ebe16182d5492418fd006a1bd83ab095d1ac635b86b616ac1eb20068c6711b426be35a843402d6084c633cc688d6d06806380c718d6f⟩,
⟨1126,0xd91892c1f20d50648304162071035015c052011,26,0x4e308251214119842998f012ba358c713154d1f283f68ac10f59319c633cc6891b4263e4d7c9960d6a2d5835b46b60d6e⟩,
⟨148,0x12583e41aa0c906082c4120071035015c052020,50,0x4318ea912063ba07a08f4631ee5cac12580941c2e119868c15c32b8854087f193362d024b18b40095d1ac6006892804a005ac10981a018e031c635bc713154d1f283f68ac10f59319c633cc6891b4263e4d7c9960d6a2d5835b46b60d6e⟩,
⟨148,0x92c1f20c906082c4120071035015c052020,36,0x287c511060716e831c43018b36967101283648aa68f211ab035b84340e2618c03e50ac116ac263e4cb0c1898130aba3f687ac98ce319e63448da135f1ada35b02e68d6a⟩,
⟨200,0x92c1c20c906082c4120071035015c052020,60,0x31bc325c0640df51d523cc47728f252e0a0a5014780c32ebe5cacc7b89c61e32209441780cb27ca25746b701560034494016b034031c0638c6b78e2631703e50ac116ac263e4cb0c21981930266148c0b855d1fb43d64c6711b426be35b02e68d6a10a402502500426319e63446b68d63⟩,
⟨1069,0x24b09403e01c00c906082c40e206a02b8100052011,21,0x42d1e32209454504da01a203344ae801a319c633cc6891b426be389898f8d6d1ad421482500d63⟩,
⟨148,0x92c1920c105882400e206a02b8100052020,46,0x95a95d02c7c5a0864c8a5f105e030c78c972931ee5d74baf842d258c34dc6c88e170190214806980941f283f684ae8d631ab034e06b616ac2b043d6400d18ce23684d7c92804a0084c633cc688e26263e35b49960d6a⟩,
⟨200,0x34d81c00db04a02000c105c028013e09603881a00ce04001800a4048008,8,0x1688546c9e098f9138a1eb03ae0294⟩,
⟨200,0x12583e41e00e106082c4120071035015c080029,75,0xd4832917401e825d68baf80c81cd805cc7548ee801ac417407f008f26c018ec6de11d3256247a0af192b92d9c5ff4c0c984327c85b94c0a181322e845d8aaa9681212e4b18b369564317c62c8aab8844160a56f44ae8d631adc35b0b5615821eb221a00ab001a319c46d09af925009400b5821318cf31a20d00c7018e31ade389898f8d6d265835a804a0035⟩,
⟨214,0x1a6d07003200e206a03401800ae0300100044010005,16,0x134092c16417892e562fb0c7b805d31e0385c24698e2182e6378c718d6f⟩,
⟨1069,0x10e87f038019c07e83e41b40d506082e81700b70588280136040,9,0x1360272c4f049b98b442b865654b409819⟩,
⟨1126,0x1a6cce8092c3f81fa0e006702500f906a830416209904801c80e206802000a4040008,34,0x4818f461e825cac147849c2ae810b44da105e138a271841287ac019a0a504ae96ac2b04055800d1250084c4cb0c21981321164c7c7ac98ce319e63448da135f⟩,
⟨1782,0xd366740496129070032012007103000c0040008,17,0xc1931c4123470b804d31e05ca4c7b975d2ebe0068c6711b426be1098c6798d1⟩,
⟨1126,0xd3667404961fc0fd04a01f20d806a830416209904801c80e206802000a4040008,8,0x8cc45d08b992c623684d7c98f932c⟩,
⟨200,0x92c1f20f006082c4120071035015c080029,42,0xaaf94502e085c0cb7416df2cda119837b00d6317c62e0c5918951ef663f0064095d1ac635b86b616ac003463388da135f10d00b5821318cf31a20d00c7018e31ade389898f8d6d265835a804a0035⟩,
⟨1126,0x24b07c03c01c20c806082c4120071035015c052020,47,0x34478a175b31ee5c9cb9595be2cda62c802698fb31f4123460c98de31c459c4c7c0d6e1ad82af47ac925005ac0d00c7018e31ade4c7c9960d6a10a412806cc80d3003463388da135f084c633cc688d6312ba3560b560d6d⟩,
⟨83,0x4960f006082c4120071035015c080029,47,0x610cc098053209045d006892c618321bd869b98e201ac38546c88e1708cc214806980c8012825746b18d581a7017806b616ac1eb20068c6711b426be128016b0426319e63441a018e031c635bc01a8e26263e35b49960d6a⟩,
⟨148,0x4600f906d03601ac0c9060828013208a04381c40d6030,13,0x18f731e05f4070b890f2a9a389899618e231bc3afcb368ebb⟩,
⟨200,0x1b21d646a6c3901c00d806781f80f807803841b00d506483041700b1050027c12c09004381e80e206c034810005201d,9,0x6561e842c0864b8f1921bc21807478868⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨200,0x4960f00708304162090038815c080029,58,0x5650b0d1e3220bc5450a7e1058032082e93600c7637609f28868094038987558eae31c4637875f8fa130c659b475d98253032604cc2018160aba173404a0f941fb456089960085084c055800e801a31c635bc029931f1ad43d64c6718cf31a25ab06b68d6c23684d7c6b7095d⟩,
⟨83,0x24b0780304162090038815c080029,39,0x20bc1510dd11c2e032004a0f9431c43f68c6f00851d823afc029932c263e25746b70d6c2d5856087ac801d02ac0068c6711b426be0b5821318cf31a235b41a018e031c635bc7130d6a⟩,
⟨148,0x1ac7d1f092c3300f906483001620a804801800ae020,29,0x44b1a305cac80318f72c4663c069a8e141c2e3648990911d265a25746ac0d381ad85ab02130fda1eb26338c6798d11ada46d09af8d6a⟩,
⟨148,0xd63e8f84961b10648300162090030015c052020,25,0x10042cdc385c069809412ba358c6b70d6c2d5856087ac801a319c46d09af8d6a10d01098c6798d11ada3af8c0a983f⟩,
⟨83,0x12583c0162090038815c080029,45,0xd11e325d6cc7b8b0c2e4e5cac990844b01ac123441f0c170128638875f18de16aa2d4092400531c4c25746b70d6c2d5856087ac801a319c46d09af8d6a10d0128016b0426319e63446b6834031c0638c6b78035⟩,
⟨148,0x3757b22d4d892c4600f906d03601920c1050026412005701800a4040005,5,0x13362cdc0524c710d6e⟩,
⟨200,0x1f20da06c03541a00c90500264114087,3,0x3f8c9631680⟩,
⟨148,0x6eaf64424b07c83241820b1048015c052020,46,0xa1f1444181c5ba0603166d0190346002698de01283c844ae8d6e003421a016b042606806380c718d6f1b323560b9598f718c03e50ac116ac263e4cb0c1898130aba3f687ac98ce319e63448da135f1ada35b02e68d6a⟩,
⟨148,0x4960f00648304162090038015c052020,41,0xc970182096468c10881d1e034477298de1d763afc020009412ba35b0b560f59003463388da135f05ac0d00c7018e31ade3b5876a972b2ebe63dc76904a0084c633cc688d63263e35b49960d6a⟩,
⟨75,0x34db9a207c83c01b40d8064030414009904802280e00570180090040008,30,0x1d211d204964e8c8b9848c031c4b1864b8e172cdc1b2002598e2182e63786b718e31ade0068c670ed62e5663dc76904a0084c633c6b1932c⟩,
⟨329,0xcd1092c25011c07c83c01c20da06c03581a00c105d02c41400990480100052020,28,0x6a4023c53f04da0c7603349d38dbc2cda3a3c70515642aae62c8c4795bd160a38ec4ae8f59003463388da135f10d01098c67932c⟩,
⟨601,0x1b4ed3665d84961fc0fd070033812808803e41b40d506082e81620a004c82400a204902000a404000a,28,0x2ae826d0216905e193427144e307ac062e0a5066f884009161b204ae81560034128016b04262658610cc09908b1eb263388da135f⟩,
⟨1126,0xdd5ed3b645ac712587e01f20f407403681b00c105c01840a204c01800a4022005,14,0x7361548019454984e304901e8e3d08adb155f2b6e1280baf98f7⟩,
⟨601,0x4960f907803541820b1048015c080029,71,0x55d04da042d20bc12684e289c6104a1eb006682941d1e11980610e1731c4306412c9843317c62e0c590e9f302645d08b991751dd25a0484592c62d003d6476b132c1d7e052468c004d009602500ab02d606806380c718d6f2e560068c6711b426be257498f975f2e8a63dc769005309401098c678d63006a35a8ac116ac31a235b46b60d6e⟩,
⟨329,0x24b07c83c01820b1048015c080029,46,0x60c88ef31c43644b388d3704b2052468c004d0096257469c0d6e1ad856080ab001a319c46d09af82d606806380c718d6f1b323b586ac16ac2e565d14baf98f71da4128021318cf31a2358c98f8d6d1ad402500298035⟩,
⟨148,0x12583c01820b1048015c080029,30,0xb88ee5182e3aec75f8040029202504ae801a319c46d09af82d606806380c718d6f006a3b54baf98f71da4014c2500426319e63446b68d63⟩,
⟨53,0x92c1e00b1048015c080029,50,0x8031622182e123070b9046258c4cb4b83966e1a300100c71044b1d7c6378c210b5516a0492004a172b31ee3b4876b0053006a25746b18d6e1ad85ab0ac10f59003463388da135f1ad421a025002d6084c633cc688d6d06806380c718d6f⟩,
⟨83,0xd63892c1e20c1058815c052011,32,0x1a459b878792c62090605ca52132c23425410a5c14d4263e3ae04ae8d631adc6380c718d6f1ad85ab0ac10f5900346338c6798d11ada46d09af8d6a⟩,
⟨148,0x6b1f3a024b07c83c41b00c90588264120021,23,0x3f2070a15092d86556cc59181430263e5088e87440eac5ab0ac1132d1fb43d64c6718cf31a246d09af961e⟩,
⟨329,0x19d012583e41e20d806482c4140099,22,0x7ca97042e063f20a84955b31646050c098f94223a5ab0ac1132d1fb43d64c6718cf31a246d09af961e⟩,
⟨601,0x3591a9bcbb092c1f20f107003681b00d506483001620a804c8240040008,15,0x63dcb959005009c5424803168012ba3d6400d18ce23684d7cc71161e⟩,
⟨148,0x12583e41920b1048015c080029,51,0x59a0c2f113c1f84436066e0c9709280308225972b31ee63c06c9166e2ce209649908149012858787ed095d1ab035b86b616ac1eb20068c6711b426be21a016b034016aa014cc7118de15242af401a8426319e63446b698e031c635bc9968d6a⟩,
⟨1069,0x364607203501a4092029,3,0x391441c0839⟩,
⟨1126,0x1a9bd1f092c1f20f106a82c414006002b8124052011,58,0x9b989b0283a5084a0715dc192e551c82f0036138813683d60317019a0a50216975f31ee63c070b950e2d86557caad98432ddc62c8c0b9814302645d4b40908b258c5a004ae8d631ad85ab07ac815600346338c6798d11ada46d09af82d606806380c718d6f31c43af89968d6a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1126,0xd4de8f84960f907882c414006002b8124052011,57,0x140a2c8a3a40846153c2e082f704cf8c97004e2710024808f2596138418b863822fe4a78c0c175f1e1e63dcb61842d31e03648b37167108cc25746b18d581adc35b0b5615821eb2055800d18ce319e63446b691b426be0b581a018e031c635bc77118e21d7c3c849968d6a⟩,
⟨2092,0x358fa3ece8092c12006102b8124060029,29,0xea900be639841d18f72e4c5cacbc2844b1862063424607441ac60068c6711b426be21a025002d6084c633cc68834031c0638c6b78ebe⟩,
⟨2116,0x1a3e0f806d82000ff07c83c41d00d0067822410e036,5,0x14c4295059584c889c4⟩,
⟨2116,0x1b23d1f06d82000fb07c83c81e20e806d03601aa0d006783341740b804a022410e036,13,0x16d02c704ae8b23957410886290c5998b0315c62b4ab01681⟩,
⟨2287,0x375610107d83e41e207b,5,0xf2c1e8e3d08b8016ff⟩,
⟨148,0x92c1f20b1048015c080029,68,0x10884424c241818265423bc64d105e091c337066f89c4138c122c68c0c97062e112c364175f2e5663dc963042d31e034d470a0e171b243718990875608cc20b060b8094265a3c844ae8d631ab034e01a00d6c2d5856087ac98ce23684d7c6b508681dc43af85aa805331c463785490abd006a1098c6798d11ada6380c718d6f⟩,
⟨1126,0x7903c41b40d806803241700a004c8250114087,3,0x58748ba9088⟩,
⟨2116,0x1ac707883a419203801800a4022005,7,0x63dcbaf96d2019a5868b0c0e8f⟩,
⟨2314,0x1b22d63e7404960f106c03541920b104c8240052021,23,0x3f208018844151a1198b040e170e881d584ae96ac2b0400682131707258c3f687ac98ce319e63448da135f⟩,
⟨2818,0x358e0f207883841b40d806a83241740b1050026c13209004380a4022005,10,0x7e4100310882a34233160812ba46d09630fda⟩,
⟨3963,0x1ac708883e00e006a01800a4022005,8,0x1a2214478c975b31ee5c9cb9584a0⟩,
⟨5092,0x1b22d646a6c49611007883681b00d506803241740b105002641200870148080022005,21,0xf9926c06078c0c109f1f90325c42200c22ae02a3470b8466160425748da135f2e0e63889630fda⟩,
⟨6392,0x3591a9b07d83c81dc0e806d03601aa0d0066832417409b04c825c10e04e,22,0xb3f9437213e5af89b00cd720ba41887fe181e30c661bcaba133230c262ccc2f113d2ba0436066e0fda⟩,
⟨2314,0xd916b23537a3ece8092c2200f106c03541920c00588264120029,54,0x66b936f245849109d0157020a263e0b2b157409345498999161c316661bc8bb983030c26178c31913d21b0574066e0c970928030870b932127c8112c027090a1fb42574b5615821eb20068c6711b426be21a016b0426319e63441a018e031c65c1cc7112c6⟩,
⟨5092,0x1a9bce8092c2200f107083440d405702480c0052011,30,0x164083d2f0863dc01e00490c4a091c04881b017be325c66e163b2c9a34602f0015600346338c6798d123684d7c16b034031c0638c6b798e2⟩,
⟨5660,0xd90e9b73f80f8079032016206a034815c080029,8,0x1d523b944200b011ac6305cc718d6f⟩,
⟨6392,0x37afa6d12588841f00e106c035419009403501a00ae0300148084022005,24,0x718009c02d81b31d52136877280cd02e25e24baf815609400b581a018e02e0e034c6b198e231bc305cc718d6f⟩,
⟨51,0x1a6d12588841f00e106c035419009403501a00ae0300148084022005,27,0xcc1c6006700c45f68bc3975c2eba06cc0b8882f1d5230f478c98e631ee63e06ac04a005ac0d00c7018e231bc305cc718d6f⟩,
⟨51,0x69b747d9d012583e01e20d806402e0132090034015c060029,55,0xc5c4e3175f18e863dcaba016e2d8a5b107a68df719be325c24586c8089600ccc0c9814302662e082411751ab00d00c7015821eb221a0b8392c62cdc35b8b56132127c8385c41600d31ac6305cc718d6f1ef66388771001a319c46d09af8ebe31bc1098c6798d1⟩,
⟨51,0x4960b1048015c080029,72,0x31164ae47050e562c7a3d345290c9714123aa403300ea187a3c64c7317da2f0e63dcbae175d2eb25d7c4e200cd265055c054680332c384f909908e171058305c4850f7b258c5c1cb3700d30128636475f0b5500a66388c6f0a921dc400d44ae8d631ab035b86b60abd2d580068c6711b426be35a825002d6084c633cc688d6d06806380c718d6f⟩,
⟨53,0x1b107c83681b00d506482e81620a8050826c132087,22,0xa09941d254c4d94a8a9360228a417882e906422125a04963183e30806064c1e981530c060fc7ed132d⟩,
⟨83,0xd63892c1e00e006d0350132057,7,0x389c76b0d922cdc59c46ac0d6e⟩,
⟨53,0xce8092c3620f906c03581920b104c8104052011,28,0x19c5d7c74798f72abe4ffcb8217032cd000d488e932d12ba5ab0ac1001a10d060f4c0a98af307e3f687ac98ce319e63448da135f⟩,
⟨148,0x3645ac7ce8092c1f00f007002d813205702080c0052011,24,0xd5c5de05c6098831ee3b3c0200ed21c4e385c6b1801a319c633cc6891b426be128016b034031c0638c6b78454⟩,
⟨195,0x1ba9d63092c4500f807803601aa0c904c815c0820300148080022005,20,0x1863264b9493322eba032c067085200803afcc6f18e21ac6128016b034031c0638c6b7882e⟩,
⟨148,0x12583c01aa0c905882400ae029,44,0x22124178994009401860a887749004258c5a004ae8d632d5856080ab001a24a00b581a018e031c635bc22a082e30806054c1f8fda1eb263388da135f006a49204340bb900661098c6798d11ad435b46b60d6e⟩,
⟨53,0x92c1e00c905882400ae029,49,0x1321222236448320e26228c034c02014541d765ba0b6f96681a6e025001a8fda12ba358c6ac0d381adc35b0b560f59003463388da135f1ad40b5821318cf31a235b41a018e031c635bcc1e981530ac6180c49183f249021a05dc8033⟩,
⟨148,0xdd5e7404961b107c83d01b00b802080c0052011,29,0x6250d2619447a386b40d8a5c4c7a6955f2ab63a3c06717782ebe63dcb56001a319c633cc6891b426be2ee422a082e307a60f8c57983f⟩,
⟨195,0x33a024b0d883e41e00d806a832013209002b8104060029,36,0xdec035806798fc1d5202147130ee81da40250b4096801ac600740ab001a09400b581a018e031c635bc22a0426265a4c8458608681eb26338c6798d123684d7cb560d6e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨148,0x19d012586c41f20f006c032013209002b8104060029,18,0x4a13ff2e0659a00618b0c265a35b8b560f59319c46d09af8868084c633cc68983d⟩,
⟨133,0x1ac707c03c01900c0038815c0820300148080022005,19,0x2b505b886c31e325f68bba18f72eb85d6cbaf80ce10b002146b198e31ade00740ab04a0⟩,
⟨133,0xd63892c1f00f0064015c0820300148080022005,17,0x171182e5d7c75f98f71d9e010076900851ac6128016b034031c0638c6b78bb9⟩,
⟨53,0x4960f005882400ae029,34,0x12d048d2e4e010015c8ebf18326378c710085012800d4924095d1ac635b000d18ce23684d7c6b5086805ac0d00c7018e31ade2ee422a0033084c633cc688d6d⟩,
⟨64,0x12583e41aa0c905882400ae029,64,0x78e0eb40f38cde0cf20a4c802905d1cb25d6cba3175331ee442414e97272e4a5cac4e20fbd1f260968c650ebf2c0a542468c18de200c0964963168012ba358cb56001d10d0055800d02d606806380c718d6f17721150213082e00664cb47ed0f59319c633cc6891b426be58789908149006a35b06b50d6d⟩,
⟨133,0xd9183c81d00e406d03601ac0d40680324110087,5,0x114321b46178b681668⟩,
⟨148,0xdd5e6883f819808003e41e60e806c03241320870308104022005,9,0x63b016c4b10967110920c844f09968fda⟩,
⟨133,0xd9183c81e20e807203681b00d606a0324110087,9,0x15d8227e580c86d00852da06150c2f1668⟩,
⟨148,0x6b1f3440f907883801b40d806a0324180099043815c0820380180080022005,20,0x2ab80214c569668012862ecc0c154e1e1e1b00c780d922cdc59c46ac0d6e1e424cb47ed161e⟩,
⟨195,0x3757a6c12587e01f20f1074036017006102080e0060020,9,0xf42171a5c4435f95602ef01b00c7b8bb9⟩,
⟨203,0x6b1b3a024b0e404401d00d8064824011006102080c0052008,16,0x1f84343c64c825a01843d6400d18ce23684d7c22a0426319e6344c6f18e2⟩,
⟨207,0xd63674049621c07c83a01b00c905c024011006102080c0052008,20,0x2e223d04ab00b8d1e9a1afcbbb17292e56032c9280454084c633cc68882e31bc6388c2f18ad⟩,
⟨207,0x1ac6ce8092c1f20f207883801b00d406482e012008802b8104060029,29,0x155c0d800214c780d91019e62b4b340d581adc5ab07ac98ce23684d7c16b034031c0638c6b78bb908a81098c6798d1105c587869b8d38⟩,
⟨64,0x92c1f20c905882400ae029,33,0x10b8180e44f006798de31c402500201321029258787ed0c6012ba35b0b560f59003463388da135f1772115021318cf31a235b44170033006a3c849968d6a⟩,
⟨148,0x33a00f907883841b40d806a82e8136099,13,0x16ee20964a78b6193211eb26338c6798d123684cb4b4012c6⟩,
⟨207,0x67404960e004802000c20570248104070030,19,0x5dd8b9486b4031c19443308625017830c4246001a319c46d09af8bb908a81098c6798d1⟩,
⟨366,0x67404960f907883601aa0c8050026412006102b8104060029,56,0x2a4c55202480e6c04b4030815017282eb63d187a097752ee85de035f8c1a182e033c36017002dfe3d34aaf955b2ddc62c8c0a181322ea422c7ac8156003463388da125009400b581a018e031c635bc5dc8454084c633cc68882e265a5a00963168101285608b56135f⟩,
⟨601,0x1babcd108842000f407883601aa0c8050826c12809003e0184092030,9,0x18e25445cac7a118f700346338c6791b4⟩,
⟨601,0x6f5f58fa9bcd1092c45222110e84001f20f107403601aa0c8050825012007e03e01840ae04902080c0052020,51,0x551ca1d96d42a4c2fccb2b15dc18f00b1c79d92b11d5c1eb004d12a226cc325c66e0cdf107a0a4c125818e0184031818197892ebe5cac0ab001a319c46d092804a005ac0d00c7018e31ade20b82460426319e30c477402592d024d7c6b19680⟩,
⟨601,0xd63e9b73a024b07c83c41d00e006c03541900b8050825012006102b8104060029,42,0xb1f12b1192e2f7005080222e4e5c9807f008f031c18ec9510f4104b262c0c5718ad2ac02e385c68f4d019e305cc6f0156003463388da135f24a00b581a018e031c635bc22a0426319e63444171681⟩,
⟨195,0xdd5eb23537a6cce8092c1f20f1074036017006102080c0052011,34,0xb2b96472cac3d1c7a10cdc171c2e3424a0d18192e629035f825a018462c0bbc172b01861b00c7b801a319c633cc6891b426be0b581a018e031c62ee422a082e⟩,
⟨1782,0x6f5f755b4ed646b1f537a6cce8092c3e010007883a01620610240104052011,34,0xa5e08872c70032466e0e6c106a125064b82a0019c0968061175f2e5625740ab001a319c633cc6891b426be128016b034031c0638c22a082e1dc43afcc6c98ca⟩,
⟨2314,0x3f20f406d03601aa0ba05c02c41500a104d826412e087,15,0x504ca14141d25624aa89b313652a2e4d8082f105d258c62b8c0f18b2⟩,
⟨2828,0xdeb6ea43e010007883a01a00cf06682040c2041,7,0x595cb2b16471e8c3d045c70b8d⟩,
⟨2828,0xdeb6ea769da9bd3667404962290ef073822010007c83c41d00e005082240c205702080c0052011,39,0x4ee49b796e919ac3f7cb2a0e6c05405d6cbba06bf1618337024a0d18192e09680610d6e2d58055800d04a005ac0d00c7018e31ade115041718a41fa43f787ac98ce319e63448da135f⟩,
⟨1782,0x6b1c49610007c83a01aa0b104801840ae029,67,0x4a8831d8f4100782e345eb86bf019c5dd8bad829d2e525c9cb930b0c2212242837b18a4310a61bcc0c18b0315c62b4c5915601ac63d644340156003463388da125005ac0d00c7018e308a820b8b408ebf1834030c60c8426319e63446b7882c319409640b700942b045ab09af92c600804cb46b50035006635b06b6895d⟩,
⟨366,0x358e24b07c83a01aa0b104801840ae029,69,0x50803e614783d58cff092812405c40e5a04b4030860002a0052603386ac97282f785d6cbbe8f461e825dd4bba17732ee45de035f97002dfe3d3437b082c31943afc12c8d63003a055800d18ce2368494016b034031c0638c6b78454084c633cc68882e1dc43c8499692c601285608b56135f02dc010001a80331ad435b46b6095d⟩,
⟨601,0x1ac707c83c41d204101800a4022005,7,0x63dcbaf96d2019c5b90b6d8e8f⟩,
⟨1782,0x37579d012588842000f407883601aa0c805082500a004101c00c0022008,22,0x5678f420d664a881e8863b0c4a023c04f024b0bc00068c6718cf31a246d09af8bb908a85cacbbc18f7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2092,0x6c8f4db9d012587381e20c806302380ae05102080c0052011,45,0x6892cac189466b06511b861acc28587a40a3c1eaca9309c619b812385f10c2209163ab87560167182e63785dc84542ef00338149975f31ee63c00ab001a319c633cc6891b426be0b581a018e031c635bc4170d18⟩,
⟨366,0xd63892c1f20d505882400ae029,81,0x99215b01acc4e296e72dcc1e6c14b94c410e2221c0648e6d31b2391475518ca1d7e20b068c06f61fbc3f4888498a430de6134c241818121462c0c5718ad31640a80149956020965de0baf86c031ee63c070b816e04b2257455e8f5910d0055800d18ce23680b581a018e031c635bc5dc8454084c633cc68882e00664cb402012c62d023ba4b400d63012800d46b515822d5835b46b6135f⟩,
⟨1782,0x4001fc0fb07c83c41d00da06c03541900ba04e826c132087,10,0xaba12a2316662b8c56956020964cb49631681⟩,
⟨366,0x92c1f20d505882400ae029,74,0xbc3975d0592033874786f618e8271829405290a2e02681d482440d343d201e28dc810e22b3c44806b3006e337c31d862509163d3402406c804b41afc0c697f32e425d20b93977405723afc60c98de31c405b84ae8d630bc035b055e96ac2b043d6400d18ce23684d7c6b502d606806380c718d6f1772115021318cf31a235b441700331dc400d47908040⟩,
⟨1782,0x6b1f3a024b07c83c41b00d4064026412006002b8104060029,49,0x345105861bcb90824b315a3f787e90048011e1944270908d1f2818e094f18182ef05cac78798f72d864c84c780d9204b259b8b388d581adc5ab0ac10f59003463388da135f05ac0d00c7018e31ade115021318cf31a220b8790932d⟩,
⟨1782,0x33a024b07c83c41b00d4064026412006002b8104060029,43,0x3828c4780e60c70326468c16c326420120364025a1b225c84b9397412ee8059c15c8ebf18326378c7106f61ac63560b56001a319c46d09af82d606806380c718d6f08a81098c6798d1105c4cb469b8d38⟩,
⟨2092,0x1b2312583c41a80b1030815c092041,5,0xb5b186235b45dc8e3b⟩,
⟨195,0x6b1c4960f905882400ae029,28,0x186305c60c882c31e00964b370d6e31c635bcb56001a319c46d09af8426319e634499686f602dc010001a80331ad435b46b6095d⟩,
⟨64,0x4960f905882400ae029,29,0x18d05723afc60c98de31c4030c37b016e008025746b18d6c003463388da135f1ad40b5821318cf31a235b41a018e031c635bc0198035⟩,
⟨195,0x358f9d007883841b40d806a83241740b104d8264120029,10,0x58113211eb20068c6711b4084c633cc689680⟩,
⟨366,0x37af9d006002d813209704382040ec04101c00dc060020,8,0xd661a2c282067920ba14b8bb61778⟩,
⟨601,0xdd5eb2353797612583c41d00da06c035419209903c81ac0c004101800a4040011,31,0x337c24880c11e50325c99918611bac280c4c4152622ee3f20027001a05ac0d00c7018e32d004b187ed0f59319c46d09af86c717723ab8b9598f7⟩,
⟨601,0x6eaf59197612583c41d00da06c035419209903c81ac0c004101800a4040011,3,0x637875f8259⟩,
⟨195,0x1ac712583541920b104801800ae029,29,0x25901a663c06e88d9101862110c72095d1ac635606b78d6c2d58560800d18ce23684d7c6b50454084c633cc688d6d105c00cc01a8040⟩,
⟨601,0xe807083681b00d506803241740b104d8264120087,4,0x1f90400cb400fda⟩,
⟨1782,0x1e40f107483240e404101800a4022005,7,0x63dcbaf8ee8019c588474784a0⟩,
⟨2314,0xf107403841b40d806a83241740b104d8264120087,2,0x12c9608⟩,
⟨2818,0x6f5f4d99d012583a01b00d506482640e404101800a4022008,40,0x2e42077401b8e410488092835980c9012022404388297138a45dc7e40d1805400968bbc175f2e56178055e96ac003a055800d0bb908a820b8b4012c61fb43d64c6718cf31a246d09af8ebf⟩,
⟨2828,0x11103c81c80d403801800a4048008,4,0x5745d6c14e9727⟩,
⟨2907,0xdd504a01c007903901a80c003801800a4048008,3,0x371015d02a0⟩,
⟨195,0x12583541920b104801800ae029,61,0x5040d66145c01b862500901afcbba171f2ecc5d6cbac8b5b142827148bb8fc81a3009685860f1931ee2c0875f98de31c4030c2f0015609400b581a018e031c635bc5dc8454105c01009630fda12141bd8b400033084c00686b1895d006a35a87ac98ce319e63448da15822d5835b46b6135f⟩,
⟨2907,0x1babd646a6f2ec24b07883a01b00d506482640c204101800a4040011,24,0x171a3d0835e933230c24500ae80c97009c0308b9598f700340b581a018e031c62ee44170fda1eb263388da135f⟩,
⟨204,0x3755b7cd6382000f207003501840b403801800a4022005,4,0x1983aa442898f0⟩,
⟨4038,0x6eab591ac7d4de74049611007883a01b00d5064826412007a03080c0052020,31,0x12680260f252a4c4cc8c59917730c261787e40fc6192e013806116ac2b04006816b042606806380c719680258c3f687ac98ce319e63448da135f⟩,
⟨2907,0xd63ea6f3a024b07c03c41b00d5064826412006102b8104060029,38,0xf788c805265dd8bad97532e525c9cb928fc61d5c03305c60ee81e322d6c6ac001d02ac128016b034031c0638c6b78454105c3b8837b1680084c0068c6718cf31a246d09af8d63⟩,
⟨2907,0x6b1f3a024b07c03c41b00d5064826412006102b8104060029,28,0x1982e307740f1931ee2c0875f98de16b6356025002d606806380c718d6f105c3b8837b1680084c0068c6718cf31a246d09af8d63⟩,
⟨195,0x92c1aa0c905882400ae029,48,0x22ee2714c3182b301965dd07548b0c171821307740f1931ee2c0875f98de31c42d6c06186f61fb425746b18d6c1eb2055800d18ce23684d7c25002d6084c633cc688d6d06806380c718d6f177220b8019803500805a009630d6a⟩,
⟨203,0x674049611008003c41c20dc06c03541a00c804c82400f406002480c0040008,22,0x26048e2a4c4ca079298b3253c45f4c45188f1c145ab0ac1001a319c46d09af8426319e63449631321⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1782,0xdd5e9b73a024b07c03c41b00d5064026412006002b8104060029,40,0xd7a5b107a680cb1d5c3aa4073163b1ba23b944200c9702e20338364175f2e8a5cacc7b8d63003463388da135f09400b581a018e01772115021318cf31a220b8b400c1731c635bcc7118de⟩,
⟨1782,0x69b73a024b07c03c41b00d5064026412006002b8104060029,39,0x3828b1d917d2cfa5b1064b8b7901d45f68bc3975c2eba5d7c990883f0546385c61e8f1931e01bd86ac0156003463388da135f09400b5821318cf31a20d00c700c1731c635bcc7118de⟩,
⟨2818,0xd36892c1d00d505882400ae029,52,0x31746288ac696572c8e5958b1b939f2750325c66e018e01840318b95968231ee3d1c7a10f19171c2e347a68c34019e30c471d86f6182e63784ae98e031c635bc6b6001a319c46d09af8d6a09402ee422a0426319e63446b6882e006600d402000c3⟩,
⟨2907,0xd4de9b33f99a209404401c20da06a828013208a02b810407403001600a4040011,29,0x12a3192e45d831d80912650027012209c507ac0a5c44388711ac65a009630ebf05260a800ab001a319c633c16b034031c0638c6b7882e⟩,
⟨4038,0x37afa6c08803000e404101800b405202000d8044010005,16,0x3a85c8001b8e400d66032404808901112007475f977805405d7c0ab082e⟩,
⟨2907,0x6f5f4d99a212584401f00e106d03541900a004c815c08203a01800a4040011,27,0x3aa4772884002e230645ad8fc6019c5d7c6b185e000346338c6791b426be128016b034031c0638c6b78bb92d003afcc6c98ca⟩,
⟨2907,0xd63e9b33a024b07c03c41b00d5064026412006002b8104060029,43,0x45f470513a717503d3431d86bf00905dd0b8f975b2eb203384288f1931ee2d6c68c132104b4385c7bd8abd2d58128016b034031c0638c6b78454105c3b880698ebf003463388da135f084c633cc688d63⟩,
⟨4099,0x9403e01e407203501240820300148044010005,7,0x3aa47728840054603380ab04a0⟩,
⟨4099,0x69b33a024b07c03c81200570248104060029,42,0x330a7018643c64bed1787107463dcbae175d2eb45d64baf900315a81acc01b862500905c84b9397740572358c2f0001a319c46d09af84a005ac0d00c7018e31ade2ee422a0426319e63444170ebf⟩,
⟨4101,0x6eaf4d827e12584400e406102080e80600290100044010005,17,0xc79138c2e385c6879010e21afc1498fc62ef05d7cc7b85e002ac2ee441700c2⟩,
⟨204,0x34d99d012583e01e20d806a832013209002b8104060029,34,0x660b8c1dd03c648028cdf092809685ad8f7b31c430648018ebf1ac6356055e801a319c46d09af84a005ac0d00c7018e31ade115021318cf31a220b87711680⟩,
⟨195,0x4960d505882400ae029,30,0xc7b8f19060630d07478c31091838ec58106f6182e0330061895d06806380c718d6f1ad835a82500bb908a800cc21318cf31a235b401a8040⟩,
⟨133,0x1a9bcbb03e01e20da06c0350192088043815c0700300148080022005,26,0x488c970494574466e11401f8a617802700852cd05cac75d98f701a663c0b37084431c4358c6b702d606806380c718d6f⟩,
⟨204,0x6eac4960c905882400ae029,66,0x7a0166d317c45dc9620c99159e18ec04886b3138a027012214b70f363d343c803d6110e21c435f82a005263f18bbc175f2e5663dc2f00abd02ac0b581a018e031c635bc5dc98d9319459b80698ebf31bc02147ed0d6a006a20b822a00331eb235b0020001a319c46d09af8426319e63446b1895d1adc030cb560d6d⟩,
⟨698,0x6eab64212803c81c80d403801800a4048008,8,0x1d523ba07288e5005740a8075518f6⟩,
⟨133,0x4960c905882400ae029,70,0xa6298ba22fe221cc45988f1120382835993af264200dc6c88ba81e9a18ec312884c0d7e0120bba171f2eb65d64baf82ba1a3009685860f190198636406998ca1d7e63780428fda12ba358c6ac05e01ad85ab07ac8d6a02ac0068c6711b426be128016b034031c0638c6b78bb908a81098c6798d11ada20b80198035008034dc0618d38⟩,
⟨204,0x1b23ce8092c1e20b104801e40ae049,2,0x6190c30⟩,
⟨1782,0x1a6d12583e01e20d406402c4120057,11,0x33078d166e31c4305cc6f0d6e31c635bcb560d6d⟩,
⟨51,0x24b05882400ae029,61,0x129e2650623ca930e0a18e84b100730cdf0c7632642458d181e9a4c8402406c804b41afc70a9705031a5c84b9397412ee8400c15c8c1931c459b80698ebf0dec02140618040006a20b822a003305ac10984ae8d631adc0d00c7018e31ade35b0b56158200346338c6798d11ada46d09af8d6a⟩,
⟨53,0x36460f003901a80d2029,2,0x4298ed6⟩,
⟨64,0x68f84fc24b11808742020fd07c83dc1b00d50660324132036,7,0x4cd4b5b15472c6827104e31681⟩,
⟨133,0x36460f004001fc0e406a0280134060029,3,0x23d401a8ed6⟩,
⟨195,0x1ac712588c033819a07e83dc1e80f006e03681b00d506883241740a004c823811808804381c00ae040,15,0x474059913601ef25134ae48ed1256a4cd46b198e031c635bc9af92c6⟩,
⟨195,0x1bab12583e41aa0c9058815c080029,79,0x534c457121220c822e09b0113f19f64ea0af08dbc0186389c70b808519ce5fc4bdc8f4731ee25746b18ebe31c445cc68c11ef2452609cc0d9863192e3370c6f0b502b043d34b240d6e310e0100ad69713251c63187d18fd325145928946954f2c444128b40928c1fc65a00b56181321163d64c6718cf31a245d499692c624b835b48da135f16aa497801998e031c635bc6b50d6c⟩,
⟨195,0x12583e41aa0c9058815c080029,33,0xe261c2e3b48c7800c3251c3f8c6b18d6c2d583d64c6718cf31a246d09af925c2d004b189450b5531c0638c6b798e531c463785a815821ada49780198d6a⟩,
⟨2116,0x6b1c4960f807903a01b40d806482801320910438180072029,5,0x128e1ba242204178a8d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2818,0x6eaf5379fc12583e01e00e807083541920b105302440c0057,51,0x5b206ec9523314e3d08a1b985e0308535464b9106110e529087b136020c841388fe91e320d64444a11917f22ee3fb4c0f180d303042207e4128e12ba35b86b78d6c2d58560800d125c1fa63d64c6718cf31a235b48da135f2d004b186b518f7⟩,
⟨2828,0xdd5ec8f5360fd068832412207903881a80d006002b80c0052005,18,0xaa8e451cd01d6c4e30e1211f03370b250c97251a4a3068c0d631ade0558baf98f7⟩,
⟨2116,0x375624b07403541920b1030015c080029,67,0x6b87228e68112c325c3ad8887266427108fe986122ee3fb47e50fc816183d0852f0ed61b24385c6e88b020f5801dc0af82a1108825746ac0d6c2d58055800d125c1fa63d64c6718cf31a246d09af92c631b23aa8774968010b0030c9450ebe16aa6380c718d6f31c463785a815821ada49780198d6a1ac65d7cbee98f7⟩,
⟨2818,0x6f5f69dac8d4de8f84620e106d03601920ba058828013609904a024410e07103400a4018005,28,0x15a805541b50e51112c325c3ad888721ec4d804e211fd23c641ac8bb8fed303c6034c0c095d236805587e998d931ca6388baf928e⟩,
⟨2907,0xdd5892c1c20d506482c40f006002b8100070029,65,0x87a0f380da84870ad41962055464b95d01e9a44f46ec90da1e845b383b60e6705e8618c5810ea91dca3a506b616ac24b83f4c7ac9680258c6394be8084402be01dc03582a12ebe63dc0ab085801864a2875f0b5531c0638c6b798e231bc2d40ac1125e1ad4358c4ae801a319c633cc688d6d23684d7c9470033⟩,
⟨3120,0x6eaf537a3e12588c41c20d506482c412207903401800ae038,50,0x27e868c12f03d1c53016c81e9a37647a10184192e285044390f626c019e429709c423fa478c835911122ee3fb4c0f180d303025746b78d6c2d58560800d125c1fa63d64c6718cf31a235b48da135f258c35a8c6c928a2ed85f74c7b928e⟩,
⟨3963,0x6c031814c0a004f8264122087,3,0x3de47fb8fd3⟩,
⟨4038,0x375624b11803c01d20e106a83241620a604881e40e2068030015c09a038,40,0x11f032746698ffb1bfc3decb1416e32b965740b6712b5266a5b20b3e96821bb23d0852f095d1ad85ab07ac98ce319e63448da135f24b835b4b4012c61ad45f74c7b928e30d061d0c44988f⟩,
⟨4038,0xdd5892c1c20d506482c40c00570268100070029,52,0x1bb23d347a10a600392399017a0e9f1f8c35b092e0fd31eb23ba4b4018e52fba211015081560f58057c00d18ce319e63448da135f12ba5d7cc7b928e30c630c05ad885801864a2875f18e21ac663785a815821ada2d5492f0d6a31c0638c6b78033⟩,
⟨2907,0x6eac4960e106a832416206002b8100070029,34,0x7820a60256a3d34b1e8de92ba0325c7e3188f18602d6c6b6125c258c2160061928a1d7c2d54c7018e31ade6388c6f0b502b0435b492f00331ad4358cbee98f7⟩,
⟨3120,0xdebec8f537a3e12588c41fa0d006482c4128079034015c088029,41,0x76a1c8a39a044b0c970eb6221c92b89c423fa4d807cc91771fda6090c0f181812ba358c6b78d6c2d5856080ab001a24b83f4c7ac98ce319e63446b691b426be35a875f18d92ebe3b589450033⟩,
⟨4038,0x6c8c3900e906c03541a00c9044021c0e406a03200a404e009,8,0x227a0bd4aea0e571c8a3aa87749680⟩,
⟨2116,0x375624b06a832416206002b8100070029,55,0x574089e8c9721b40554b670e641cce3f18c318c3016183d0852f0ed61c2e37445ad807702be0a844ae8d6c02ac00687e98f59319c633cc6891b426be5a00963085801864a2875f0b5531c0638c6b798e231bc2d40ac10d6d24bc00cc6b50d632ebe5f74c7b8844⟩,
⟨2828,0x1ac8d4d87b03980f007083601aa0d006503241700b1050026410e04c,12,0x296452f0b3f8c90210e4adcb1e95d0192e605082412c6⟩,
⟨2116,0x1bab12583541920b1030015c080029,67,0x3d08762108712002408aea0cec1cac394464e8155161858b066e0f7e20bc4a38754989b30dc61a04e20dd11dca3a508241175104a20bc5468a8a108825746b616ac02ac006892e0fd31eb26338c6798d123684d7cb4012c631ca2160061928a1d7c2d54c7018e31ade6388c6f0b502b0435b492f00331ad4358cbe818f7⟩,
⟨1265,0x6d3b6422670bc01e40d005801800a404e024,6,0x27887a40f561478a9309c6⟩,
⟨2828,0x9984960ff07e8344192091,4,0x2c9458d4946928c⟩,
⟨2907,0xda76c842f012803c81a00b005701b80c0052024,5,0xa671ca228503ad882f⟩,
⟨1265,0xdd5892c1aa0c9058815c080029,60,0x222058f8b1a964a1efc420c82f09c416b613c4b410f471e8438a471401621af621087678e9f1dac389c71d88442fba5d7cc7b895d1ab035b00ab001a24b83f4c7ac98ce319e63448da135f1dd25a00c72885801864a2875f0b5531c0638c6b798e231bc2d40ac10d6d24bc00cc6b50d63⟩,
⟨2114,0xdeb892c1aa0c9058815c080029,59,0x37a464b8f4d02aa298073202f41f90623cc318b0200d6058815d17dd2ebe25746b616ac02ac006892e0fd31eb26338c6798d123684d7cb4012c610b020bc78c80c31d52639875f128e1c2e3898769128a16aa6380c718d6f31ca358cc7804f131c463785a815821ada49786b50033⟩,
⟨2116,0x1b4ed4de8f849623109403841920b104a01e40e206802b811005200c,50,0x1c0063414bc5e38bca17ad02cc1da044c0e64192e39448f606480eb6221c9b00679138847f483591771fda6078c0c095d1ab034e06b78d6c2d5856087ac815600346338c6798d123684d7c92e0d6d31b26394c710e261ad420bc9470033⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2116,0x12584a01aa0c9058815c080029,65,0xa6002cc3d346588e0a192e5784ae8113d21b45b387320e6705e83f20c479863108801ac03b8162057425746b616ac02ac006892e0fd31eb26338c6798d123684d7cb4012c610b020bc78c80c31d52639875f128e1c2e3898769128a16aa6380c718d6f31ca358cc7804f131c463785a815821ada49786b50033⟩,
⟨195,0x92c1aa0c9058815c080029,63,0x27103c991770f0a4cd473a8e561ca22fb07320d6414c829807a30f4d2d9059f4b410dd92fb4297cbae17591088210870b8ea9105e3898c730f191da463c0278885801863ba8c7298e225143af8c6f0b5516a0358c6ac18e031c635bc6b615821eb26338c6798d123684d7c92e0d6d24bc00cc9630d6a⟩,
⟨1265,0xdd5892c1e00e106a832416206a03481800ae029,61,0x16c81c14548c7a1188d314e50dc0c2186130bc221ca6a8c99220c6364a5111ec274e419083118ca209c47f49b0106b22226378a11917f22ee3fb4c0f181831c442207e408581d1e25746b18d6e2b0400687e99680258c63dc064128e24b800cc6b50f59319c633cc6896ac1ada35b08da135f⟩,
⟨2114,0x6f5f53624b11883841920b104a01c40d4068030015c082029,60,0x70018d065888d41c821d6c345978e2f5a0c94434832706e0231464b94a423d8198433c91fd26c041ac8bb8fed303c60606b18d581a700d006b616ac1538560855e98e031c635bc7ac925c24bc35a8bbc1796251c00cc03b806b054220b80ab175f12ba0068c6718cf31a235b48da135f⟩,
⟨2116,0x1babd4d892c1e00e106a832416207803501800ae029,60,0x15a805544688c970d26574033c8f471e9a44f47bd96c81bb243687a116ce0ed8399c17a0fc830c6210876798e531c435bc92f0fd3258c5de003b82a102ac1eb00af84f100342574baf98f7105c030c7548ee52d00358c064128e24b800cc6b50f59319c633cc6896ac1ada35b08da135f⟩,
⟨2818,0x37afb4ed90e9b33f823106c03401920b10500264128091045021c0e206802080a404800c,10,0x728836b0eb6221c4e291fd22ee3fb44ae975f⟩,
⟨2907,0xdd5ed3b58fa6ccfe03c01c20da06c03541920b1050026412208a04381e00e4068030011008203a014809c04800c,37,0xfa021d24ca07fd89c51bfc3dec8fe87902cfa436844388711e845b381b5876c1cce0bd07e4188f3112618c5810ecf31ca3f4cb4012c601904a38150882e2ebe63dc4ae87ac⟩,
⟨4038,0x6f5f58d9fc11883841b40d806482e81620a004d8264122087038810404800c,11,0xdc064c888723d847f49b0106b1fda6078c0c128e⟩,
⟨4099,0x6eaf4d99fc0f007781c20da06c03541920b1050026412208a04381c40c004101d00b0052027,31,0x402c6ff11d01efc605482911731f4059f4b41108520bc4ca07a109c511a852dc8fe87900f36221c438895d24bc3f4cb4012c6105c5de0c7b928e⟩,
⟨4099,0xdd5eb1b4d99fc07083681b00d506482e81620a004d8264122087038818008203a014809c04800c,16,0x256a5a08b1e95d01e8432641b703702006623cc448fc612ba46d096318f7⟩,
⟨4101,0x6f5f699ac6d3667f04620e106d03601920ba058828013609904a024410e06802080a404800c,20,0x112a0da8729889019321d6c44391ec138a47f49b0106b22ee3fb4c0f181812ba46d0baf928e⟩,
⟨4102,0x6f5f699a6c03e81a009a03a01800a404e005,5,0x79110e2394c0c201c9⟩,
⟨4174,0x37579fcce8092c4600fd07803841b00d506482c414c0990488180082038,40,0x110e47f444810e6273e234431d8ffb0d2619206ff06791ef6572c7a392b51e9a5b20b3e96821bb2257492e125e258c5de0c7b9889311e3f2094716802d583f4c7ac98ce319e63448da135f⟩,
⟨2116,0xdd5892c1e00e106a832416207803501800ae029,54,0xb5c8e092b5e58f46f48c99200c3d0882718c8311e401474f100316b66364c6518de10883aa47728d63157a560892f1680258c0320947125c006635a87ac96ac1ad801dc03582a102ac1eb00af84f100346338c6798d11ada46d09af895d2ebe63dc41700c3⟩,
⟨1265,0x6eac4960f007083541920b103501800ae029,44,0x3016402cc0a981622203e6482e86610cf218942fc08d10d682b505300f4d2cfa5a086ec8f42149e2110278928e12ba17806b6125c24bc3f4c0198f59319c633cc688d6d23684d7c6b5082e01865de0bee98f7⟩,
⟨2116,0x3757b21d63092c1e00e006a832416207103501a40ae029,48,0x13b6278067700401e8e56b4b898cde2c943d347ca98c6251a4a30c099175202c5a047d18fe321164cb44290d631ad85ab0ac1125c24bc3f4c0198f59319c633cc688d6d23684d7cb4012c61ad4030cbf898f71d1e6328c6f18e2⟩,
⟨2116,0x6eac4960f006a832416206a03481800ae029,62,0x4388890118023444ed89e000803d1cad6971319bc59287a68f95318c4a34946181322ea4058b408fa31fc6422c9968e9410886328c6f18e21c2e00d442e0e8f12ba35b055e96ac2b04497092f0fd300663d64c6718cf31a235b48da135f258c35a877496801ac620b806197782fe263dc70d84f1⟩,
⟨2907,0xdd5eb1c4960f006a832416207803501800ae029,51,0x31c004288f91e8e5c4c946928c1a302e707ca90161fc64cb43b716231dac374470b8d6f1ad8560892e0fd300663d649630d6a1d543ba4b400d631b2413c46ac16ac00ee0a84422082e01860558baf98f712ba0068c6718cf31a235b48da135f⟩,
⟨2972,0xdd5eb184960d106483001220710340104074030014809c04800c,21,0xf4717342c307a10902138c23503ce07900f3621c41b80c992518346041717782fa063dcc6f18e2⟩,
⟨4099,0x6eaf643ac612583c01c00da06c03541920b1050026412208703c01c80e206a034011008203a014809c04800c,41,0x17162b585630ac695e1227a52dca5e168221b4221c7a116ce06d61db073382f41f906320c5f186316043aa477280c8173846d09af925e1fa65a0096302a1105c5d7cc7b895d31b26328c6f18e2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2907,0x6eac4960f006a832416207803501800ae029,66,0x448087111a21e404f000401e8e56b4b89964a1e9a3e54c63128d2518604c8ba90162d023e8c7f1908b265a589474a0e9f20066328c6f18e216b635b055e96ac2b04497092f0fd300663d649630d6a1dd25a006b197781c3613c40af807700d60a84422082e01860558baf98f712ba0068c6718cf31a235b48da135f⟩,
⟨4099,0x37afb23ce8092c1fa0f006c035418009904881e40d406802b8104060029,42,0x805980b25746054c0b18141f32198433c86250bf0346072b88d10d6824247320ad402e82dc45cc0ed60bc0006892e0fd31eb26338c6798d123684d7c963082e2ef05f40bee8eaa1dd25a006b19682⟩,
⟨4101,0x6f5f58d9d007e83541920c0050026411008703c81c40d005702080e8070030013809003600c,19,0x4440b1f0c9906e0417443886790f3617e04688ad40dc02dc45cc17782fba5a08c6f18e2⟩,
⟨4102,0x11883f41b40d806a82e814009b04c8230110087,11,0x47409d413602ad43e648ba9824303c60608da12c6⟩,
⟨4174,0x1b4ed90e9b01b00c9050026411c08804380bc052027,8,0x30263de0841905e1cd827143c88790⟩,
⟨4178,0x37afb4ed90eb184960fd07c03681b00d606a83441920ba058828013209104381a008203a014809c04800c,33,0x18431366604cb43108320bc2c304e289c60eb639ec728889529a60da844808ae10e24138c56100619324a3091491ef12ba4d7c7e9975f0f586328c6f18e2⟩,
⟨4770,0x37afb4ed90e9b33f823106c03401920b10500264128091045021c0d004d02080a404800c,12,0x112a39441b508900eb6221c4e291fd22ee3fb44ae975f⟩,
⟨4770,0x6f5f69db21d36092c1fa0d50680324162079034015c09a029,48,0x2b1a52dcaf08887227a22547640f4d21b406b853016ce1cc8399c17a0fc8317c618c9510d6c2d5849707e980331eb25a009630d6a2fba057c03b806b054220b806181562ebe257400d18ce319e63446b691b426be5a08c6c98ca⟩,
⟨1265,0x375624b07803541920b103501800ae029,56,0x227a4190c309110266458f8ae80c992544414874f900531bc638870b90032d043d085278f2116b601ac0af82a11088386c278895d1adc17806b60abd2d5856080ab001a24b849787e980331eb26338c6798d11ada46d09af8d6a1dd25a006b1882e01865d7cbee98f7⟩,
⟨2116,0x1e40f106d03601920ba0588244114087,2,0x8221171⟩,
⟨2907,0x37579d012583c01d00e106c03541920c004c82440f006b02b8104070030,48,0x2d903c8c7a1188d11a861849d386890d1644189b0067920c82620a93106b222245dc7f6981e30303b3c7e400c8251c358cc7018e31ade5ab0ac1125c1fa63d64c6718cf31a246d09af9680258c5de0c7b8eac1d5c6388c6f0ebf⟩,
⟨2319,0x37579d012583c01d00d806a832418009904881e00d606002b8104070030,21,0x1175121e4cb476b0dd11c2e2d6cb560f59319c633cc6891b426be497096317d031ee6388c6f0ebf⟩,
⟨2319,0x1bab12583541920b103481800ae029,42,0x4f689882d903d348bb8dd91baa385c5c90864121e3a3c4ae98e031c635bc92e125e1fa64b186b50ee91ac620b806198e231bc3afc27888442d0000cc7ac98ce319e6344ac116ac1ada35b08da135f⟩,
⟨2907,0xd63892c2e00f807803601aa0c9058828013209104381e00e406e03601a00c0041,8,0x1bb22e7c7a6890e1d9e37444ae98e5⟩,
⟨4101,0x6eac4960fd07083541920b104881e80f206e03401800ae041,23,0x35546aa0b6f1e8e5b207a68dd924b835a842216801eb26338c6798d12b045ab06b68d6c23684d7cbee98f7⟩,
⟨1265,0xdd5892c1aa0c905881800ae029,47,0x24385cc0ed61c2e40145c90b5b01900dec03580770542243cc7118de1d7e31ac7570eac1d5613c44ae8d631ade055800d125c1ad420b806188442d0000cc7ac98ce319e6344ac116ac1ada35b08da135f2ebe5e58be818f7⟩,
⟨2319,0x37579d012583e41d00d806a83241620990488184082038,27,0x189432886931e8e1ad046f17131e9a3e5480b168112ba5ab0ac1125c24bc3f4c7ac98ce319e63448da135f2d005de0c7b8714⟩,
⟨2907,0xd63668849611c07f83f41b00d506883241620a004c82440c2041,18,0x8e8139f275045cc31d93280286549864c8b0c251847bc00d18ce319e46d09af92c6⟩,
⟨4101,0x6eaf3a024b06c03541920b104c82440e406a0348184082029,45,0x6b311201a2c4438679138a47f47cc91771fda60607e40b5b1e8e3d085c70b8d31b21afcc6518de31c421604878e8f12ba497092f0fd3258c20b842216801eb26338c6798d12b045ab08da135f2e8a5de0c7b8714⟩,
⟨4178,0x1babd63892c1aa0c905881a80ae029,28,0x121e589441818e5105c030cbee98f71dac3a7c42200331eb26338c6798d12b045ab06b68d6c23684d7c71384f11ad43ba4b400d63⟩,
⟨4770,0x37afa6ccfe67404620d8068032416209904a024411408102080e004e020,20,0xd6622403d1888702dc27148fe911122ee3fb4c0c095d24b849787e98f59319c633cc689778⟩,
⟨867,0x37579fc0fe04001aa0c005882740f804101c009004000c,9,0x14bc110e56341b1939f27502574b410f42⟩,
⟨867,0xdd5892c1aa0c905881a80ae029,57,0x111020ba36f064c867906a4050c32886480c760d8cc5f12a216b65a087a38f42171c2e347a698d90d7e6328c6f18e220a401bc035815f054240144ae8d631ad8055800d125c24bc3f4c0198f59319c633cc6891b426be4b186b5082e2e8a5d7cbbc18f70e2813c46b680c3⟩,
⟨2319,0xdd5892c1d00d506482c412206b030815c082038,50,0x84103c316181bc44c409c607a217f031288c811bc35703278d5617182e48767890f12ba358cc7018e31ade178092e08442d003d64c6718cf31a25608b560d6c23684d7cbbc179d2f7263dc71d8e271ad41c506b68eac1d5c6388c6f0ebf⟩,
⟨867,0x6eac4960d506482c40ae029,49,0xad40d6829805c60ecf01900dec035807705423a3c48798e231bc3afc6358eab06c61c5071384f12fba5e58bbc175f31ee25746b18d6f02ac006892e125e1ad420b806188442d0000cc7ac98ce319e6344ac116ac1ada35b08da135f⟩,
⟨1265,0x3755b4ed6383c00d2029,3,0x218c76a18e5⟩,
⟨2319,0x36f9b4ed9083c00d2029,2,0x4318ed5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2907,0xdd56df01e00da06c03541920a004c824411408703501a40c0029,10,0x78d88651d423a7842a00c8251c386c4878ea9⟩,
⟨2907,0xdd56df01e00da06c03541920ba050026c13209104381a40c0029,18,0x996929e1e32375470b98e510c0638876c18de1d803afc5ad8e8f23683f4c96318f0⟩,
⟨2114,0xdebeb1f53624b09403541920b103501800ae029,43,0xbd07320fc830c62dc442117dd1fa64b187548ed405743c64064128e1c2e63c0c72815602be00684ae8b5b1dd0358c1b188442d0049700198d6a1eb26338c6798d123685608b560d6d1ad84d7c41700c3⟩,
⟨117,0x1baadbd83e01e407d03c81c40d406802b8104074030014809c012005,16,0xf2012f019197d82fae01d452f0f02159e0d00c7018e31ade0558417006f⟩,
⟨4101,0x358e24b07e03541920b103501800ae029,54,0x17a0fc830c62c08c6c98ca1cc863785b888422fba3d0403a806b02be0ae852f895d157a055800d0fd3258c20b80618b5b1d523ba07750d631da82110b4015821d4e3c64064128e1c2e63c092e00331ad43d64c6718cf31a25ab06b68d6c23684d7c1b198e5⟩,
⟨2114,0x6f5f58fa9b12583541920b103501800ae029,2,0x421175f⟩,
⟨4178,0x369db21d4d892c46212807a03841aa0c905882000fe071034015c05200c,52,0x6ca225844817ec10d21e983ae0e5102d4325c46292650d261a68a5213600cf247f483591771fda6078c0c0a9c2b042af4c7018e31ade05589630f1901904a3892e00331ad43d64b560d6c06c6057c00d18ce319e63446b691b426be257441700c3⟩,
⟨4178,0x1b21d4d892c2500f407083701aa0c905882000fe07103501a00ae029,39,0x325c0b515d005e84ad47e4186320a401ac0af82ba12ba35bc0ab001a1fa64b1841700c31d523ba06b196801e320320947125c006635a87ac98ce319e6344b560d6d1ad846d09af8363⟩,
⟨4770,0x6d3b6439d009483d01b80d806a83241800a004c822010e08003c81c40d005702080e006001b,15,0x3e64c0c0679266a17e072b08d10d86399056a0b712fb45dd0bae175b⟩,
⟨2114,0x358fa9b12583541920b103501800ae029,44,0x1e8c41484210eea2d903764951167d2d0440145d38f1901904a3870b98f01da863947548b5b1dd0358c1b188442d005608b56082e01863f4c92f125c006635a87ac98ce319e63448da135f1ada35b02f0095d⟩,
⟨2818,0x6f5f69db21d36092c1aa0d006482c40e206802b80a404e009,31,0xbd07320fc830c62dc458117dd02ac3f4cb4012c601863c64064125c006635a87ac96ac1ad80d8c035801a319c633cc688d6d23684d7cc6c98ca⟩,
⟨4178,0x1b4ed90e8fb3a023109403841b00c9058826412809104502000f20710340110082029,29,0x7692eee226073208d11ca22240345875b110e19e44e211fd20d645dc7f6981812ba3d640ab001a319c633cc68925c24bc20b894718d9⟩,
⟨2114,0x1ac712583541920b103501800ae029,82,0x56d17eb19a63fec34997d71bfc19e45b88f7b2c505b8c7320dc32b965740b6702f41c124ad499a8fc8311e6224c3a186830c641486b20f4616046328c6f08420f5801dc0af82ba25445b20b3e8dd92d0440145d38f1901904a3876a0e171dd463944ae85e002ac006892f0fd3258c20b806198f016b6211092e00331ad43d64c6718cf31a246d0ac116ac1ada35b09af8ea91dd00d8c6b19680⟩,
⟨4101,0x6f5f7540e004001c80e206a03401800a004d01b80c0052024,5,0xdc411e81d6cbe8175f⟩,
⟨64,0x92c1f20d5068832416207103501800ae029,64,0x2f9a5fb84810ae813c033b86738f46200a0100ad697131e0c3d347ca98c6302645d480b16252d023e8c845932d12ba055800d125e1fa64b180618b5b108849706b50f59319c633cc6891b42b045ab06b68d6c26be3aa477403631ac65a00c6518de31c4346064c928c2c943378946884231da386c9470033⟩,
⟨64,0x4960d5068832416207103501800ae029,63,0xd9444b006b06540c8c15d104e2eb61e14be617cb2f9424086760be81abc39440b50b981e32010066f0c991c364a349461229251c34604ae834031c0638c6b78abd02ac00687e9882e01862d6c422125c006635a87ac98ce319e63448da15822d5835b46b6135f1d523ba01b18d632d006378c710842⟩,
⟨4101,0xdd4e7404961e007083601aa0d006482c413209104081c40c0041,23,0x192033c863b27a44e9c79d8e0b1c1437645cd0b991e9a497042216801eb26338c6798d12b045ab08da135f⟩,
⟨4174,0x1b4c0e403a41b00d5068032411008703200a404e009,5,0x113d05ea57507298e58⟩,
⟨4178,0x6f5f753b4cd6367404960e106c03541a00c905882641220710340180082029,43,0x326465195d0121c240889e879c21b421c4b67036b1cce41388028fc8311e618c7e3006b02be0a84be8175f12ba2af4b56158202ac006892e0fd31eb26338c6798d123684d7cb40082e31b26328c6f18e2⟩,
⟨5092,0xd63092c4620e106a83401920b103881800ae029,66,0x1c000770c680a8446a17942f5a5d68bb9978a06d00dc81b608961120231464c868b110e528893286610cf227108fe83a426c041ac8bf91771fda6078c0c095d1ab034e055e815600344978963082e01862d6c7740d6306c62110b40125c006635a87ac98ce319e63448da15822d5835b46b6135f31b26328c6f18e2⟩,
⟨5317,0x6d3358d9d012588c02500f007083601aa0d0064830013209104001c40d006002b80e0060029,58,0x31a03802f225ea8bc517cb2f943d1448095af193a5ae46698ffb196238247050dfe2c50326432415e12ba019e489e8f7b2dc64368b670e67209c1eb0035807702be0a846ac0d3802ac0068064125c30c661a0c3a1889311e63207e416802d583f4c7ac98ce319e63448da135f⟩,
⟨5660,0x1b4cce8092c46017c0a003841b00d5068032418009904882000fa07102080e0060021,26,0xb1e93352cfe402cc058e58302a60585618f990bde198433c86250bf0235056785e024b83f4c7ac98ce319e63448da135f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4101,0x92c1c20d506482c40f007103501800ae029,69,0xcd31ff632746ff08f41ef658a064c96e32896572cae80e582d9c4ad499a967d2d043d04b0e06bf2f985dd0bf2975b2eb4531480290521d503c786ca895d1ab04978963082e01862d6c7740d6306c62110ac118de31c4032092e186830e86224c478fc827c8210802016802d5835b07e980331eb26338c6798d11ada46d09af8d6a⟩,
⟨4178,0xdebeb1b3a00e106c03541920c0050026411008703c81c40d005702080e8070030013809003600c,20,0x256e3264c0a03701f3221c433c879b0bf023447820ad416e21b80bee9778258c6378c710b98⟩,
⟨4178,0x92c2500e106a832416207103501800ae029,77,0xada2fd8334c7fd86931c8037f833c816a1ef658a064c96e31cf635906e195cb2ba05b387a30e09256a4cd4b64167d1bb25a087a0905200ea3aa0c7887ac00d653140af82a112ba178055e815600344978963082e16b63ba06b1836310885608064125c30d061d0c44988f1f904f9042100402d005ab06b60fd300663d64c6718cf31a235b48da135f1ad42e6080280c3⟩,
⟨4101,0x4960e106a832416207103501800ae029,62,0x805980b2c7a6054c0b13351f321984a2a06790c4a39ec2fc0e3f11a239907820ad416e21b80bed17742eb85d6cbac9052173040147e4189527c825742f0086824bc3f4c41700c316b63ba06b1836310885a00ac118de31c42108064004024b800cc6b50f59319c633cc6896ac1ada35b08da135f⟩,
⟨4178,0x6eab58da3e11884a01e80e006d03601aa0c905d0280136099048821c0f207103501a00c005702080c0052005,16,0x2d4371064c875d24ca27109b00f9922ee6078c0c0d63236805587e992c6⟩,
⟨756,0x49612806a832416207103501800ae029,55,0x44f4ae810da19325b380b50e6705e83f20c3190522d043d04581007502be0a844ae8abd02ac00687e9882e01862d6c42215821d523ba06b1968031946378c71084231da3a9c78c8e1b200a0d8c064004024b800cc6b50f59319c633cc6896ac1ada35b08da135f⟩,
⟨64,0x24b06a832416207103501800ae029,57,0x100b30166054c0b0f990cf217e046893a82c7c2b509510b710dc05a08bed177414be5d70bad82f417303c64c768e1b200a0320020095d0bc049787e9882e01862d6c422125c006635a87ac98ce319e63448da15822d5835b46b6135f1d523ba01b18d632d006378c710842⟩,
⟨756,0xda66b1b47c23109403841b40d806a83241740b1050026c13209104381e40d004402080a404800c,24,0xecc0d9844a8e641932394c44812650eba221c9b009c423fa41ac8bf91771fda6078c0c095d23684b18c6c928e⟩,
⟨756,0x24b09403541920b103501800ae029,78,0x8fe888721cc22549cf81662b5e2980b5c8f4d1ff618ec7048e0a1bfc326432415e12ba019e489e8f7b21b45b387320e67209c3f20c64188f3112618c17a07ac00d601dc0af82a112ba055800d125e1fa64b1841700c316b66364c6518de31c4210874f0ee81e3603209470e1b1da4358c92e0d6a06c63a8402008442d0000cc7ac98ce319e6344ac116ac1ada35b08da135f⟩,
⟨64,0x12583541920b103501800ae029,59,0x45dc4e2933513c039604688e6415a829807a30f4d2d9059f46ec96821e82293cbed17742eb85d6cbaf82f41e36032094718f41c363a8474f0ed200806378c71084212ba4978963082e01862d6c7740d6306c62110b40125c006635a87ac98ce319e63448da15822d5835b46b6135f⟩,
⟨64,0x92c1aa0c905881800ae029,68,0x13c03d1846896c81bb22b500f68f4116e2057c5ca97772fb25d6cbf297532f9e5f30be597ca2fa0243878d8ba701904a3870b98e231e23b60c7918de1ca63b0075f8eae1d583aac73a0e5f118601005ad895d003a006892e125e1ad420b8061884400663d64c6718cf31a25608b560d6d1ad846d09af98f01dd00d8c6b19680⟩,
⟨756,0x92c1aa0c905881a40ae029,66,0x8e8139f1b7818ec37401432f6e5d00bbb17732b5a1afcb898c991e9a3e54c63128c23de34608b990162d023e8c7f1932d1b2a2194747895d1ab0006892e125e1fa64b184170e3b0e28030cc6f18e21da83a787508ec01db03ba01b18d6310885a000198f59319c633cc6895822d5835b46b611b426be389c0200d6a⟩,
⟨2114,0xda669b334424b07c83c01b40d806a83241800ba0500264118088030815c0a004d02080e0060020,32,0x23a04e7c6de063b0dd0050cbdb97402eec5dccad686bf2e263d347ca98c61f7a45ccb1316811f46422c9968f5900346338c6791b426be5a009630e3b⟩,
⟨2818,0x3699a6c12583000f2068030815c082029,7,0x5f6452d97741aac2e30426082e⟩,
⟨64,0x4960d506482c40ae029,44,0x1932210894611ef1a303f8c6ca8b0205e83a8474f18de1d80638876c0ed40e28389c0200ee806c6211041700c312ba358c6ac0d6c2d58560892e125e1fa600cc7ac98ce319e63446b691b426be5a009630d6a⟩,
⟨195,0x1a9b125887438c14806883201620a604b02440d4068030015c092008,29,0xe7b1c8a57a070b92922526325c0d901b005902fcc0fb92291a30358c6b70d6f003a00687e98f59319c633cc688d6d23684d7c6b518e2⟩,
⟨756,0x6eaf5360fe07083601aa0b8050026411408704081c40d006002b8124010005,8,0xd03b7c7a6978931ee623c8ba92c6⟩,
⟨867,0x375626612587e81fc0fc06d02e81000710340180092030,5,0x8fb185055d07a10f47⟩,
⟨756,0x6eaf53626612583e41c20da06c03541740b805b828013208703881a00c005702480c0010005,15,0x1a0b63036305e8550cb40978931ee623cc5918b822ea4b188da135f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨756,0xdd5e9b44cc24b07083681b00d506803201740b805b828013209104381e00e206a03401800ae0300120050010005,26,0x7fd8cdc21d230801d2005b004e06cc7548ee505e8358c60b98e31ade6394c7118de2f1263dc7d0168030283e449630fd3⟩,
⟨84,0x3757b50d91ea6c4cc24b11088743f010007c83681b00d505c02dc12807803881a00ae049018009c010005,4,0x2a963c4002a0d6e⟩,
⟨2114,0x1babd91e8f84001b608083f01f20f0070030016209603901c40d404901b00a404e005,11,0x22b83c894d31c8a26cc0e097131e8456b44e207ac⟩,
⟨2818,0x6c8c1e008003f81c80e206a0268124060029,2,0x428c1e⟩,
⟨84,0x6eac4960d505881e00e206a030015c080029,78,0xafc8f7b2abe4d80aa396ce24ae4ae864b8b021e8e5c544210f4d00a8070c6e88e1705e85ab07550ee92d00358c4e304da22e66050c5918c830866064061985d22ea2a3415081561ad8604c7c8925c258c3f4c82f09c406303d643d601612ebe0068c6718cf31a246d09af895d2f1263dc41d98e225142d5416d834031c0305cc718d6f31bc2d40ac10d6d24bc35a80200033⟩,
⟨84,0x375624b06a82c40f006a030015c080029,75,0x4e9c7049360276c3fec7fb90e90748009caa196810366385c7678e9f1dac015006198193164623cc44985d3028604c8ba8fa01f22417854684da0f582710150816106305e24baf98f712ba35b86b616ac02ac006892e0fd31eb26338c6798d123684d7c9630ee92d00358c16d83401076305c02018e231bc2d40ac10d6d25142d5492f0d6a31c0638c6b78033⟩,
⟨105,0x6d3849621d0fc07181f20e10688320162071035015c080029,47,0x7dc82f15e70f5827107a6816106302408be7175e02e05e1cbc4129500d248a468c095d1adc35b000e801a1fa63d64c6718cf31a246d09af82db068020ec60b98e231bc2d40ac10d6d25142d5492f0d6a31c0638c6b78033⟩,
⟨195,0xda76a6c4602210cd04a41f20e106d03601aa0ba050026c12807103401800ae0490220090010005,22,0x73007651cca3d0472b16c62572308c64b805b00b85e1cbae975a2ebe35bcb4018e51dd463886b19681⟩,
⟨371,0x6d3b4da230110878033410007083681b00d506803201740a004d82500e206002b80c0052005,4,0x2cfa05cc7051680⟩,
⟨84,0x24b06a82c40f006a030015c080029,71,0x2408be701702f0e016c61515742d8c3d340b995431388271818c00c300d206ccc59185d316a6230c0d9814302645d4b408fa321164cb47548e171e323b5077418f000a825746b18d6c2d58055800d125c1fa63d64c6718cf31a246d09af9680258c0b6c1a0083b182e01009450b5531c0638c6b798e531c463785a815821ada49780198d6a⟩,
⟨84,0x125835416206a030015c080029,61,0x132803785498b3e8f4d1858297c6b98a5e00cc018c76a0ee82fb45e1cc7b8e172eb85d74bac975f055830c80b8882f1e420150775083b05b663889450c1731bc2d545a8095d1ab00d00c7018e31ade35b0ac1015600346338c6798d123684d7c92e0d6d24bc00cc9630d6a1dd25a006b18040⟩,
⟨105,0xdd5eb1c4960f0070835416206a034815c082029,56,0x278e3e60a2212121fee552082f08ae0cf2271445d05f815fa23307a388d630ba5b1cb6306c21f2a609c8ba98ca20965a047d1932d182e216041d895d1ac6638c6b785e01ad85ab0ac1125c24bc3f4c0198f59319c633cc688d6d23684d7cb4012c61ad401004170e8f⟩,
⟨105,0x6eaf58e24b070835416206a034815c082029,34,0x7548ee510800a8c16d8c1731940250945006912ba358c1a018e031c635bc6b616ac2b0435a80ab001a319c633cc688d6d23684d7c019968000806394baf98f7⟩,
⟨195,0x3757a9bd36092c43a1f80e303e41c20d106402c40e205702080a404e00c,33,0x9c520bc1e400fb88712bce0dc04798c9719b84a4c94a922912ba35b86b78d6c157a00740ab001a1fa600cc7ac98ce319e63446b691b426be35a8c7b87ac⟩,
⟨371,0xdebe9b018007d0388104074038018009c04800c,5,0x8710f360db846a1778⟩,
⟨195,0x6eaf537a6c12583e41c20d505881c40c005702080a404e00c,37,0xe0a2cfa5b187a101730186257455e815600344978020082e31ee604c845988c1f465ab0b400fd31eb26338c6798d130ba62c88ba932d1ad84b1892e00331ada35a88da135f⟩,
⟨684,0xdebed3b643a6c03e81a009a03a01800a404e005,5,0x79110e239440c201c9⟩,
⟨684,0x1babda76c87591a9bd3607101f20e106a83301900a004c821c0d003a01800a404e005,11,0x578cae6904b210e5b187a102ac192e4b18c7b932d⟩,
⟨195,0xdd5ec844960f9070835416206a03401800ae029,61,0x87111321e6c3b50e6511ac3d0872b16c72d8c4ae46f482ac1d3e030cc2c988c302845d4b408fa321164cb46b60abd2d58497092f0fd31eb24b186b50ee92d00358c0af8c1900ee01ac150882e02ac4a28c650c1702d0257402a001a319c633cc688d6d23684d7cbaf98f70080638c6b78033⟩,
⟨684,0x37afac8d4de9b33f80fd07083681b00d506883201740b1050026c13209104381c40d004101d009c04800c,24,0x1e9a563448114b70f38221c43895e42b9a0dc095a98be30b2325c803129323de34604ae8fd3258c5f40b41167d⟩,
⟨756,0x1bd7d646a6f3f823107083681b00d005d02c414009b04c8250122087038810404800c,14,0x64b837024a4221c9b0156a23fa3e6494f0fed30486078c0c0fd3⟩,
⟨2114,0x1bd7da76c87591a9bd3607101980c806281c408203a014809c04800c,7,0x1e4472888711cce0dc0ae68c97⟩,
⟨2818,0x1bd7da76c87591a9bd3666884421c40ce03f41c20d806a832018a0c005002641220800388104074030014809c04800c,14,0x3cd88d110e219441b5863b1cac495c95c8842258c20b8bbc1682⟩,
⟨2818,0x37afb21ce807d83880fe07e83e01c20d806a832018a0c005c026412208a04001fc0e206a034015c08203a01800a404201b,43,0x57f04d98f7b20ba271433c89e00bf02bf44688ad416e23b947548b0230866050c0991732090358c7ac925c2d004b18bbc17dd1832305c0b418e31ade01ac15081560f58057c00d18ce319e6344baf882e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨684,0xdd5ec844960e106a82c40e206a03401800ae029,60,0x1120234443889e00f2027109940b021e8e1afcb640f4d1c144ad4c56188f30b20bd0156167d2d043d080b985e01ad82af4b5615821eb2497092f0033258c35a8bbc015f183201ac150882e02ac6364c650c1702d0257402a001a319c633cc688d6d23684d7cbaf98f70080638c6b780c3⟩,
⟨2818,0xda76c874d812807e83841b40d806b03541a20c805d02c414c0a004d826412208703400a4048006,24,0x302c07e87c8905e138a1d6caf40e512db2399cae692b530ba61648031293252a48a48f7895d1fa64b18b41167d⟩,
⟨2907,0xdebed3b643ac8d4de8f84620e106d03601a00ba058828013609904a024410e06802080a404800c,23,0x2254728836a1120325c3ad888724a42710ab511fd26c03e647c8929e1fda6090c0f181812ba3f4cbaf98d9⟩,
⟨105,0x3757ac712583841aa0b103501800ae029,69,0x13c71ef619e4b6c85f81cac23447320ad414c01afc7a68e091c14623cc2e8b5b160459f47a10a4f1d283a7c15600c3251463283d6006b182e30640af82a102d001a44ae8d6e31c635bc2f00d6c2d5856087ac801d02ac0068c6718cf31a246d09af925c1ada497801992c61ad43ba4b400d63008020b802a18e52ebe5de0bee98f7⟩,
⟨195,0xdebed43647ac8d4de9b03f01e808003f41f20f006c03541900a004c821c08203a014809c04800c,17,0x37010e2325c3c892ba1cda5140b729565209621a09630ed62d044cb4c0a108b⟩,
⟨133,0xdebec8f4d80f004001fc0e406a0268104074030014809c04800c,9,0x90e0f38328c438808506e05f4001a8ed6⟩,
⟨105,0x1babd63892c1aa0b103501800ae029,69,0x79b11a221c4328836b0c76395c92b92ba192e02147a397151e9a030cc591895302845cc8ba908b265a3b9480196821e8405cc035815f05423b5801a928a3194305c60c816731de385c03497782ebe63dc4ae98e31ade35b055e8f5902ac0068c6718cf31a246d09af925c1ada497801992c61ad401007550ee92d00358c4170054⟩,
⟨133,0x6eab69dac7d4e092c1900b104881a80d2029,5,0x18ca2514305c278883d⟩,
⟨195,0xdeb6ea769db22d63892c2e014007c83681b00d60668300140099048821c0e20680300124082030,4,0x1bb42388c728e17⟩,
⟨371,0xdeb6eab6f7b4ed63ea6c4961780b805202800da06c0300140099048821c0e2068030015c09204101c00c0010005,15,0x299061e8f1b174e030c64b805c1dc435606b70d6f31ca3ba86b198f0⟩,
⟨371,0x1ac7d36892c1aa0b103501800ae029,66,0xac58e562cfa5b10ab50a6700cc2de48240c3d1e366054c5f009422e045c476901732fb45f30bba17872eb85d6cbae97592ebe05a016d8c1731bc25746ac034031c035b0b5615821eb20068c6718cf31a246d09af925c1ada49789630d6a105c015075398e51c2e63c00428ea91dd0358cb400069008000ccc718d6f⟩,
⟨684,0x1bd7da76c87591a9bd3607e03c010007c83841b00d50500264122087038818008203a014809c04800c,12,0x10e21e441b80e6c192e5b946f4956520964b189969681⟩,
⟨2114,0x6f5f69db21d646a6f4d810107c83841b40d806a83301900ba050026c13209104381c408203a014809c04800c,17,0x100b26c059709d392b510845a047d0181b1f465a007e9985922ea4cb496311b4⟩,
⟨684,0x6f5f69db21d646a6f4d99fccd103e41c20da06c03541900c005d028013609904881c40d006002080e8060029,37,0x6510c762344951879b110e21c41b58e56257221087a682ac00d6057c15097782ebe055800d082e2d0245ccc0a108b31183e8cb400fd31eb26338c6798b222ea4cb496311b4⟩,
⟨2114,0x1ba9da76c87591a9bd3607e03c010007e03e41c20d806a828013209104382000fa0710340180074030014809c04800c,15,0xdbc48708710f521e446598e6c192e5b946f4956520964b189969681⟩,
⟨2907,0x1ba9d3603f018007f03e81c40d806802080e806002e0138090018006,9,0x1f011922438bb9975406de0dc84388b99⟩,
⟨2907,0x1ba9d3603f018007f03e81c40d806802080e80700300138090018006,8,0x2f9a5dd448708d40f381e6c5ad8b99⟩,
⟨3107,0x1b4ed90eb2353622107a03841b00d504a01f40e206d,5,0x12b91cac325c7300cb3⟩,
⟨2114,0xdeb6ea769db21d646a6f4d81f80f004a01f80f907083601aa0c0050026412208703881a00c004101d00c0052005,17,0xf462d8e2d6c421006b02be0a8400e8156105c2e646118f413028422cb4092c6⟩,
⟨2114,0x6f5b753b4ed90eb23537a6cce8092c1f80f907083601aa0c004c82440e20680300104060029,41,0x39106e4189445d85f8121c1ad046a17cc2ee85d6cbad084218462e645678f410bc02af40ab001a105c5a04c0a108b31183e8cb5616801fa63d64c6718cf31a262c88ba932d258c49708da135f⟩,
⟨684,0x3753b4ed90eb23537a6cce8092c1f20e106c03541900c004c82440e20680300104060029,28,0x2bc657346f4904b210e5b1842102ac30b262308ba8fa3265a2af4b56158224b83f4c7ac98ce319e63448da135f2d004b18c6c98ca⟩,
⟨370,0x1bd7dd56c875379fc12583841aa0b104001e40e206a034015c082029,38,0xaee12b51cac0bd0b1e92931cc83c100358c9714c00ae80b917dd2ebe25746b78d6c2d5856087ac815600346338c6798d123684d7c92e00331ada4b186b5082e1d523ba06b19680⟩,
⟨756,0xda76c874d808003c81c40d00570268104074030014809c018005,11,0x5f3c4870369112c224043887a90f2239440b50156⟩,
⟨2114,0x4001fa0e106d03601aa0d006682e814009b04c824410e060,14,0xac6956a240662e8959129e1fd8622cc46188f1bd24b18b41167d⟩,
⟨2907,0x8c41fa0da06c03341740a004d8264122087,7,0x4d8092b8f9930486078c0c0fd3⟩,
⟨117,0x358fa9b12584a01aa0b103501800ae029,82,0x3cc0ae811300cb0bf5975302cc5f5c5b88e641cf63958b670dc32bb8382495a988f16b635907a316c81084325c17a0b022cfa5a087a080750f5801ac0af82ba1adc0d00c700abd2d5856087ac801d02ac0068c6718cf31a246d09af925c258c20b80b90f1b1d4e2e9c1560eea24bc35a86b68d6c12ba3b5094518d9319405cc0428ea91dd0358cb4000400066638c6b78e1731e001a4c728054⟩,
⟨117,0x1ac7d4d892c1aa0b103501800ae029,91,0xcb03c28f4607000bd09e90bdc192e484895892b9304a6050c098ff71f3241742f783910cf218942fc0afd1ca239584688e6415a8355c5f60a6014c81afcb3e96822fb45dd0bc8978a14be5d70bad975a2eb201d40b90f1b174e0ab04ae8d58068063802f00d6c157a006892e125e1fa63d64c6718cf31a235b48da135f258c35a841700541dd43a9cc728e1731e002147548ee81ac65a0002018e31ade636476a128a319405cc0198069⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨195,0x1bd6dd4ed3b645ac712585c02800f907803681b00d606a83201800ba054028013209104381c40d00600248104070030,34,0xb2d921220163fdc82e8afd26c023509d38f41256a421caf194502dca62547cb104b3036609c8ba8fa011c4030cb408fa3265a46d09af8fd32d004b18c728e17⟩,
⟨105,0xd63892c1aa0b103501800ae029,55,0x299061e8f1b174e030cbed175c2ebe5f30bba016805720b6c60c80751da84a28c650173010a3aa477418f000d23a9c77518e512ba358c6ac0d6e06806380c718d6f1ad85ab0ac10f5900346338c6798d123684d7c434125c1ada49780198d6a2d0001004170054⟩,
⟨117,0xdd583c01aa0c0050026410e072035018009204101800a4010005,27,0x7b43cd88cc11ac5b1cb63104b02d2386cbaa0e511d3e20e841c0e8f05260a800bd01682ebe63dc00e8156258c3ba4b40082e⟩,
⟨133,0x36f80f003501a4092029,5,0xe531d3c20e041c883e⟩,
⟨92,0x1bd6da76c8758c24b0f005c029014007c83841b00d5060028012207103401800ae04902080c0010005,5,0xde91932238802e18ed⟩,
⟨195,0xa401c40d00570268124010005,5,0xbec05900b300d80c1e⟩,
⟨361,0x33a024b0a0030010004101c00c0042015,12,0xbf0189446880fe09b6178000d18ce319e63448da135f⟩,
⟨92,0x4960f9070835416207103501800ae029,75,0x528895192330c7643a41c883a4049e05a435f8e7b1e9a5b386f492b9252601702f0158202ac20b8bba17cc05723aa4baf8c9901865e1cbae8168010a3ba003a805424bc25746b1928a3194637816d834031c0638c6b78c1931c4010000d00692d023e808ba9173265a4b18c0a108b31183e8cb56125c2d003f4c0198f59319c633cc688d6d23684d7c6b60d6a⟩,
⟨370,0x1bd6da76c8449617008003e41e00da06c035419a0c806002e81620a8050026411008703881a0092041,36,0x120830a87a31574138c552c523151626444e345cc93a31e824ad495d142a2bc65140b728f9620962574b409814302e422cc5a8fa32d0062548ba932d258c46d09af98ed⟩,
⟨371,0x1bd6da76c8758d9d0125880033c17c0a705002020fc078038018009904881c40ae04a0248104070030,34,0x6760bdd18402f7c7288cde1b862b0c9e592121fee41742f786790c4a17e057e88d4159e3d04ad685e01eb26338c6798d123684d7c92e18ed0d7e3d34c6f18e2⟩,
⟨92,0x24b07c835416207103501800ae029,76,0x4a0e445ee063b256a495cb1f017302d21afc7a681721c360170c63182722e645d4b408fa3265a17806b616ac2b0421a00ab0fd3258c20b8bba17e62f985e64754975f1932318806197872eba05a00428ee800ea497892e0d6a1eb25a0094518ca00660068c6718cf31a235b48da135f2f180ae416d8c1900800d00c7018e31ade6378c7100691ac6257402a0d58⟩,
⟨370,0x10285e029007903881a80d00570248104010005,4,0x1ae601986190b98⟩,
⟨371,0x1bd6dd483841b40d806a83341740a004d826412208704081c40c0041,5,0xf4110842e647a69293⟩,
⟨591,0x8243c20dc06c03541a00a004c82441140870120050010005,9,0x2217b80e90959117f1fd86230c4792c6⟩,
⟨684,0x1bd6dd4e9b028010107f03f01f00f00600280132094044021c082030,8,0x1f222714c0c08c931903d04ad78f46⟩,
⟨371,0x37adba9d36674049621510485002180f807803841b00d50668300132091038818009804101c00c0048008,35,0x234444805f8071018941c8802517b84ad45ad968205585ae47048de9049e05a435f81732c7a4a4c2f016ac2b04006824f925c1fa63d64c6718cf31a246d09af92c6⟩,
⟨92,0x125835416207103501800ae029,53,0xe1b02e63c7878c817200b832640618d6c02ac20b8bba171c05725d7cbac975a2f0e5d74bed175c02d00214774007505b60d00c7018e31ade497892e0d6a1eb2358cb40128a31946378019895d00a80068c6718cf31a235b48da135f183263880348040⟩,
⟨371,0x6d3029010007c83c01c20da06c03541980c805d02a014009b04c824410e06802b8124088008,24,0x26c0402c9d38d18256a0b20af18be328a039b8b728f9620965a047d0181b1f465a007e9989522ea4cb496311b4⟩,
⟨371,0x37adba9da66b1b3a024b10a85001f20f007083601aa0cc064030015009904881a00ae04101c00c0048008,31,0x21c445d009911a2009456781691e8c3d0436096c72d8c3d340b981b019322af4b5615821eb20068c6718cf31a246d09af925c31bc3064c711787⟩,
⟨361,0x6f5b753b4cd63674049621510485001f20f007083601aa0c806002a013209103401800ae04101c00c0048008,36,0x97823247328acf02d23d187a086c12d8e5b187a68e581bee4ae49498173303660508ba96811f46422c9968abd2d58560892e0fd31eb26338c6798d123684d7cb4012c6⟩,
⟨84,0x92c1aa0b103501800ae029,68,0x1c14093cb3e84de1e9a3d04538006600b229585278c321e3605a4c7a0e1b1b303a787508ed200b85f68bc3975c2eba5d68bac975f02d0021477400752ee84a2815c82db31943064c6f18e200d220b802a095d1ac635601a018e031c635bc6b616ac1eb221a00ab001a319c633cc6891b426be49706b6925e006635a8b400040⟩,
⟨92,0x1ac7ce8092c1e00d5060028013207a03901b00d20600248104060029,27,0x18942fc05ef11ac36b4b6396c60d843d348258e171d9e3b4876b083f107c3a3c2f00f59319c633cc6891b426be4b1841718e5⟩,
⟨84,0x4960d505881800ae029,63,0x210868c0c971c2e3d0448000c331e02e647a697cc2f0e63dc0c3975b2eba5d7c0b5816800b80b6cc7118f1182e6378729887516aa3afc7570eac1d5639d072f88c311363af802a095d1ac60d006b616ac1538560855e98e031c635bc7ac801a319c633cc6891b426be21a092e0d6d24bc00cc6b50040⟩,
⟨92,0x6b1f5380c806002e816209103501a4080029,6,0x41d928a182e2d545a818e0⟩,
⟨105,0xd6383c81b40d805d02c4140099048822810e07203501a4092029,9,0xfa31dca45c0754883b108020fc7e998e5⟩,
⟨92,0xd63892c1aa0b103501a40ae029,38,0x35f8f4d2ef0412cc7b88581da84a28c650c1700d21c50417005c12ba358cc718d6f1ad85ab0ac10f59319c633cc6891b426be49706b6925e00665a0096300401c4e01506b50e8f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨92,0x6b1c4960d505881a40ae029,54,0x31286510d281ad0b898f4d2ef03e54825968131ee3b9441f8ed40e2820b876c0c1710ea2d547600ebf1186226c75f005c12ba358c6b616ac1538560855e98e031c635bc92e125e1fa600cc7ac98ce319e63446b691b426be5a0096300401c4e01506b50e8f⟩,
⟨92,0x4960d505881a40ae029,46,0x8258f4d1dca1afc74f0e532ee81c50417128a107020fc41c82b905b62d40c650ebf18326378c71005c1d1e25746b1834031c0638c6b795821eb26338c6798d123684d7c92e0d6d24bc00ccb4012c60080389c02a0d6a⟩,
⟨105,0x1ac7d36e8f84960d505881a80ae029,84,0x2ae85af895d09b320a63b449b994a821b847f49b001f721d2610c87b8ffb3036609cc0a18133170325c66e16811f46417882411751f40309860e8c1f1a301eb076789c4138c2a3402f816102e20c6015097892ebe63dc74f8ed4251425746b616ac2b0400740ab001a24b83f4c0198f59319c633cc688d6d23684d7c9630ee92d00358c7138d6a00b86394c6f02db068063806188c170080638c6b78054⟩,
⟨105,0xd63e9b44960d505881a80ae029,47,0x29905c60ea91e323ba0bed18f71f465d70baf917002d0059c0b5882e16aa01a46188c1712ba358c6ac18e031c635bc6b616ac2b04006892e125e1fa600cc7ac98ce319e63446b691b426be5a000200e2700a835a802e18e5⟩,
⟨105,0x6b1c4960d505881a80ae029,52,0xeb62710736154b2dca3d1c7cb104b2d022e387a688300d7e5f74bbc175f31ee3a7c76a0ed60e2820b89450b50319401a44ae8d6c2d5856080ab001a24b849787e980331eb26338c6798d11ada46d09af92c61dd25a006b18e2700a835a802e18e5⟩,
⟨117,0x69bb4800c806002c412207003581a0052005,8,0x2d621d45aa8ebf1186226c75f095d⟩,
⟨64,0x24b06a82c40ae029,73,0x16ce25745b9464c8f96302845d460e968121164cb41690f41209636547690b8d1e9a63d0bc398f710981afc750975d2eb45d7cbba0714105c4a280b40c3105720b6c5a818ca18326378c71006900ea0170713805400804b18b40095d1ac635601a00d6c2d582a70ac10abd31c0638c6b7801a24b849787e980331eb26338c6798d11ada46d09af8d6a⟩,
⟨84,0x6c8c4960b103501a40ae029,16,0x182e0524c650f1a2514215c01a842d1ac6638c6b78d6c24b800cc6b50d6d⟩,
⟨84,0x364624b05881a40ae029,32,0x265a3c687ca08642cda21d47608ebb1186226c02a0d6e1ad85ab054e1582157a6380c718d6f24b83f4c0198f59319c633cc688d6d23684d7c6b50040⟩,
⟨92,0x7c83a01b40d806b03501740a004d8264110087,6,0x7ca97042e0659b47ca132d⟩,
⟨84,0x24b05881a40ae029,32,0x1dd2216842e0e9410a4017094518ca1d7e6378c71166e00a83a3c6b18d6c2b0449707e980331eb26338c6798d123684d7c6b5167000805ab06b68d6e⟩,
⟨105,0xdebeb1f47c0f303e81c40d406801c00c0052005,11,0x1e4443d0e4906dc1db003580770542057c0ab175f⟩,
⟨117,0x10e86401fc0d006002fc1740b1050026c122088,7,0x47f48749373245a4ec8a699849⟩,
⟨361,0xdd5e9bb48024b0db03f81f80f606002f81700b204381c40d004101d00c0052005,14,0x1b7086900d6269445d02a11198235841701562ebe63dc7a10f47⟩,
⟨105,0x6b1c4960f905881a80ae029,60,0x134a2710412806916aa05a403a8f42251c5b1cb63145000a63b58c0598432a3a5ba0b6f96f42a186058c09966d312a3c3c88e8f9400b84cb4790895d1ad82a70ac10abd31c0638c6b7801a10d0497092f0fd300663d64c6718cf31a246d09af8d6a00a863dcc78166e1adc0100b560d6d⟩,
⟨117,0x1b23d36e7404960d806a030013209103c81c40d406802b8104060029,51,0x3268b25170521b059b47bd8b5b0cf2325c4e305f819461d6c46886c3120424387340ad402e82dc45cc0d6e0bc05ab0ac10f5902ac4970bbc17d00f580588c6f0c1702e20068c6718cf31a246d09af975f31c635bc7a10a5e105e5f74c7b98f0⟩,
⟨361,0x6c8f4dba3e12588c41fa0d005881e40ae029,32,0x259a30c07ca0d6c2d58560892e0fd300663d646b50077054220bc0ab005431bc305c0b8801a319c633cc688d6d23684d7cbaf98f731e02574c718d6f⟩,
⟨117,0xd63e9b44960f005881a80ae029,72,0x138c1d6c64d0e68196c29808748f4d30163828c0b164322225760b25100220c845007e28c0d28a85c14b7416df2cda6254c47986330b205a45aa80751e844a3852f0e2600a63b58c700d6c10d0055892e125e1fa600cc7ac8d6a00a85f744178c1702e23c68034801a319c633cc6891b426be5d7cc7b98f02cdc35b802016ac1ada2574c718d6f⟩,
⟨117,0x6b1f4da24b05881a80ae029,55,0x4d8092b8f422bb03e64c0e981f149e5b7c845181530b246648ca8b55108845c08b8927b24fc4a2803a8c1731c0638c6b78d6c2b04497092f0fd300663d646b500542fba20bc0b88f1a00d20068c6718cf31a246d09af975f31ee63c0b370d6e00805ab06b6895d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨105,0x358e24b05881a80ae029,54,0xc0992df1f3241789940679138a17e057e875b11a239a056a0b710dc02e6076b128a16a0632803a87ac02c420bc78d006912ba17806b6158202ac006892e125e1fa600cc7ac98ce319e63448da135f1ad40150baf97782fba63dcc78166e1adc0100b560d6d⟩,
⟨105,0x1ac712582c40ae029,44,0x1e342e60996890e1f283b58b36887516aa3aec7560eab1186226c75f00692fa063dcc78166e12ba35b86b616ac1538560855e98e031c635bc92e125e1fa600cc7ac98ce319e63446b691b426be35a80200054⟩,
⟨117,0x1a6cce8092c1f20f006c03581a80b10540280132088,25,0x143e288830286038c6028a060c4b7416df302659b4c4a911d1f2801709968f212d5856087ac98ce319e63448da135f⟩,
⟨354,0xdbdebcf58d9fc11883e01b40d806482e81620a004d826412208703c01c40b4024,13,0x3a41fda3f1894718f71b223c6c78d0b5031bc638892f0e26⟩,
⟨361,0xdd589f84cc0cc04001e40e2068030013c09a030,4,0x1c2423d847c0c9d⟩,
⟨361,0x92c1e40c905881c40ae029,72,0x2bc644f472b1106251c3aa46c88ee831e005a40b50b9802c43378b250c99208443d84ae8d631ab0055800d0d371a7001505a8125e1d4e3afcb3818d900ea4a28c6518de31c401a4434180830a861787fe106422224d807cc98132cd0606cb35152626503e50b3680401adc35b0ac116ac1fa63d64c6718cf31a246d092e00331ada4d7c7130d6a⟩,
⟨361,0x4960f205881c40ae029,55,0x30c64c978724a45d746c8816802ce0b6c60c81691c4c25746ac034031c0638c6b7801a1a6e34e002a0ebf16a06378c71006924bc607cab512cd1f2859b49b00f99302659a06b6125c1fa600cc7ac98ce319e63448da0d6a2b044d7cc0d966a2d5835b40200d6e⟩,
⟨361,0x24b07902c40ae029,75,0x326444a90f610e21da803b8c1912f01e4072882a102d013f427c84fb2ed85d7c50a18f71d283a7c76901690d162710a9313600cf23ff029713281f3244447ca181b30266020b36966a2cd03ba44ae8d63157a055800d16702d58015075f882e16a0560892f007525146328c6f18e200d201007e98f59319c633cc6891b426be497001988681ad435b46b60d6e⟩,
⟨354,0x36f7af3d6367f01f00f307803681b00c905d02c41500a004d826412208703c01c40b4024,16,0x28a8441885c189530c6385460381621e343f4cc6f18e22dbe5ba07130c60⟩,
⟨362,0x358d9d012588c41f40d806482c413209104001c4070024,41,0x177506ce234444b0890110e47f41d20c991fda43d8345929026c019e47fe09c42a4c3e64888917c303c6034c0c095d2d5849707e98f59319c633cc6891b426be2d40ac1125e31b26328c6f18e2⟩,
⟨371,0xdd5eb184fc24b0e407103200fa07403901b00d4064830014009104702200f207103401800ae04101d00c0052005,25,0x7a42a4c271863a0cb62bb0450087488d117382b500358b7105421e00bee97782ebe63dc434015631bc63884170b98⟩,
⟨354,0x4960c905881c40ae029,74,0x96f93282a4c31d09b98cb62bb047f48a010e9251c3854c78017330166058c099111200442e0832164a228c410ca2a189530c661640b50b9802c425746ac0abd02ac006869b8d3800a83a9c75f96702d5863644170b502b04497803a928a31946378c71006900803f4c7ac98ce319e63448da135f24b800cc4340d6d1ad835b8b6f96e82e0a05a47130d6a⟩,
⟨354,0x24b05881c40ae029,47,0x5c878e17da2f0e63dcbae175d2eb25d7c0b402db183205884ae834031c0638c6b7801a00a83afc5a8158224bc01d494518ca31bc638803480401fa63d64c6718cf31a246d09af925c006621a06b50d6d1ad835b8b870169⟩,
⟨362,0x1bd7da86b1849623107e83cc1b40d806803241740b1050026412208703c80a404800c,26,0x1b508951120394044384fb0a5c47f464c89c42a4c44447f68b5b22f860604ae91b426be3f4c5a8125e31b26328c6f18e2⟩,
⟨51,0x12582c40ae029,83,0x271863a09e0196c3d1c2a010e92d903d34c058e0a302c590c88895d820044190b251140228c410ca2a1895311e618cc2c816a251c3d0870a806b1832293c42602a102d05f74bbc175f31ee3a507690ea01dac0588b8296e82dbe05a403a882e25142d40c650ebf31bc638803480542ce001007e9925e24b800cc0ab086812ba358c6b70d6c2d5856087ac801a319c633cc688d6d23684d7c2e68d6a⟩,
⟨64,0x1af312588c045822110e86c02020f907a02c412809003881a40ae040,47,0x5458a0412a6297850743dc00dc182e3d08c7b8c4d31e03644ade95022b6e49203ee8b0e0f86358c6ac16ac31b42a70ac10abd31c0638c6b7801a319c46d09af8033084c633cc688d6d1dc43898aaf8e8f316435b09968d6a⟩,
⟨105,0x72033818c07403601aa0c906302f01620a004e8250120088,5,0x11d023d05784ae8113f⟩,
⟨117,0x1ac707f030010007203881a80d204902080c004001f,7,0x1a4c3628f472ee431546260ee2⟩,
⟨117,0xd63e7404960fe06402d810007803881a80d206602b810406002e014009003e011,23,0x5dd41b3809011201ab872d0871138a1f3c60b80751ac6638c6b78abd00346338c6798d123684d7c5dc8454⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨64,0x358e24b07c83541620a004801c40d2057,72,0x2f9a5dd448306ae09362620757007500d24d8033c8f98118a4654a0e877e284844a0afd90b31cf65488a930fb91fb2492022a0bb900805c4c7a6904b2abe3a3c4ae8d6e31c0638c6b796ac2b0400cc21318e41e425a048b9981730c662b0c591175258c35b0996981930265ff4c0a183a308060588458d6a1eb26338c6798d11ada46d09af8ee2⟩,
⟨117,0x1af312587e03901b008083f81f20e806482c4120071034015c0a0040,33,0xfc2192e337047b08f931e03644ade95b72490637858707c312ba35606b78d6c157a5ab0ac100331dc438987ed0f59319c633cc688d6d23684d7c6b50f4d⟩,
⟨117,0x6bcc4960f906a83241620a004801c40d0057,55,0x3e609b0119523a05074a1211e822505784ae810b3227e54887dd0fb924902ee403a97131a30553cb11133601903f686b716ac2b045a00b40917330c662b0c591175258c35b0996981930265ff4c0a183a308060588458d6a1eb26338c6798d11ada46d09af8ee2⟩,
⟨200,0x1af30fc03e41d00da06c03541820a004c821c0e206a034015c0a0030,21,0xe7512043914be808fc1e8e63dcc780d912b7a5c4c7a695b72096557c6b18d58265a4b18b408e26⟩,
⟨354,0xdd5ebcc46022107c83a41b40d806a83341700a804a02040e2068030015c0a003a01800a0022005,27,0x230448007af1d8803707368f421b224ae895c96ce2dca55947a68d582d0262c875507dd31c0638c6b78ee92d00358cbe818f7⟩,
⟨361,0xdd5ebcc46022107a03981b40d806a833415009403881bc0c005701d00a0022005,19,0x1ebc46080dc1cda3d086c892ba25725b386ac0eaa0fba6380c718d6f1dd25a006b198f7⟩,
⟨362,0x6eab58e24b07c83541620a004801c40ae040,73,0xdbc06fe024495a8c971846578c95c97911e825b48bc217892dca016c9a793e5036656f47548e171dd063c06b18d6e0034494025016802d0245d0c0998141c4c637816b83400190123460b87c3157a560803a842624906100c0b108b1dc41f74587003331c0638c6b78040316445d4963132d31c835a87ac98ce319e63448da135f2d5835b46b6095d⟩,
⟨200,0x358e24b07c83541620a004801c40ae040,63,0x56f470b95651cd25b9473d8169120424040b10c9701865f40bc498f702d40320755048d05ae49203ee8c1731bc2c383e1895d06806380c718d6f157a5ab0ac1001a00661098b408ee92d00358cc0a18b222ea4b186b6132d308060588458f59319c633cc688d6d23684d7c7710e261ad401d402018e4⟩,
⟨214,0xdd4e9b4496230110887435010107c83681b00d506402e81700a904a022010e07103501a00c00570180080022005,32,0x1d523ba047803632ae85b1806b02d7182e358c1a018e031c635bc25018b81e9a5498a891424225042cca911713315835b87dc948f2d0262c8a4e1680⟩,
⟨214,0xce8092c46022110e86a02020f906c03541900b8054825012008803881a80d006002b810406002e,40,0x113038fc1b297732ee4024044806ae10e2271406b0d63157a5ab0ac1001a24a011502130f4d1cf61df889410b32a445c4cc560d6e1f72523cb4098b21eb26338c6798d123684d7ca4e1680⟩,
⟨64,0x1ac712583e41aa0b105002400e2057,59,0x5ddcbe786ae121c26207560eab01ac23148ca941d225042cca9117131e9a3ee4825948f29383f6492404541772032003a80401c4c3b884ae8d6e31c0638c6b79582084c6390b40168130266050c5618b222ea4b186b6132d30746100c0b108b1ad43d64c6718cf31a235b48da135f⟩,
⟨117,0xdd5ec8b5e7a9bce8092c1f20e806c03541920c10500264120057,24,0xde01d107a10d912b6e55346ac0d6e2d585a00c591175265a3d348258f59319c633cc6891b426be4b18bdc98f7⟩,
⟨117,0x3757b22d79ea6c4960f907803a01aa0c90588280120057,46,0x7cc1360232a01a4a0e9424225042cca910fb91f74492003a8fda1adc5ab0ac1168022e6618cc56181930265ff4c0a183a30806058845971320963d64c6718cf31a235b4aaf9681316445d496311b426be35b09968d6a⟩,
⟨200,0x6eaf645ac7ce807e02020f907403681b00c103f815c092011,11,0x30c42478d911e8456f4adb8d5831c83d34bdc98f7⟩,
⟨214,0x358e24b07c83541620a004801a40ae040,69,0x36a0120224c4439195283a39680ae11281cac42ccb6c8e9a2a44636475f0fb91fb22d5492400c8182e01d47a398f731bc3b5876a07c30f9a25746b718e031c635bc55e96ac2b04006801984a0084c6390b401813315860e8c20181621160100b89904b1eb26338c6798d11ada557c7479681316445d496311b426be35b09968d6a⟩,
⟨354,0x358e24b07c83541920b105002400d2057,46,0x4e286ae31bc5ddc7dc80752f7e492076b0ed40fa405247ed0c6012ba00ccc720f21302660e8c20181621160100aaf9681316445d46b6132d1e9a412c7478f59319c46d09af92c61ad42ee422a00d6084c633cc688d6d⟩,
⟨361,0x358fa40ce8092c43a1f60d806a01fc0f907b83c01d00d806b02c414009904802000e0041,27,0x3e6033c88a311741a4cafd90b30d5c1b14a9117781f723f647a398f724903b504ae8f59319c46d09af8bb908a81098c6798d1⟩,
⟨362,0xdd5e74049610107d03e41e20900248104060008,17,0xcdf0916326802606c8138c5cac46698f7003463388da135f08a81098c6798d1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨207,0x1ac712583e41aa0b105002400d2057,67,0x5ed837197282e5601304e309cf186212300678d9131e005a816b8c172ae82004b7f9462012805a40b1045401ac5c4c7a6904b2abe3a3c4ae8d581adc0d00b560a9c2b042af4c7018e31ade00680199250084c6390b409813315862c8c5c1175258c35b0996983a308060588458d6a1eb26338c6798d11ada46d09af8040⟩,
⟨117,0x1babd916bcf53624b07c83c01aa0c90588280120057,10,0x3a96222d0045d49630d6c265a35a88da135f⟩,
⟨91,0x358e24b07c83a01aa0b105002400ae040,71,0x326879a0cdf1c2e1238245048b0918016c0d90e562db25488a930e9a1f723f6475f124816aa03207a397132096557c6b716ac00341280b401681302662b0c591175258c35b0996983a308060588458d6a1eb263388da135f019e5e24c7b82d7182e01d4c6f0ed61da801003e698e40f8600cc55e958206806380c718d6f084c633cc688d6d⟩,
⟨200,0xd63ea6f34423007a03c01d20e606c035412809003c01c00d406802b8124060005,21,0xdc6031c58f49d18c97256a03a4af18e6c1da2358c6b784a0084c633cb95978931ee3b5074d1680⟩,
⟨75,0x1ac712583e41aa0b105002400ae040,58,0x3a20dc6009656f40ae15651cac5b94b6c80c81d3449203ee8ed000b60b5c60b807531bc3b5876a07c30f9a25746b1834031c0638c6b78abd2d58560800d003309401098c720f212d005a04c591175258c35b09969840302c422c6b50f59319c633cc688d6d23684d7c02000cf⟩,
⟨64,0x1ac712583e41e00d50588280120057,38,0xb497131e9a412ca478ed02490358c6b70a9c2b042af4c7018e31ade5a04c0998ac316445d49630d6c265a60e8c201816211635a87ac98ce319e63446b691b426be01005dc804b⟩,
⟨64,0xd63892c1f20d50588280120057,57,0x178500c40634618848c1d52364477418f002d40b5caba0c172dfe5c4c400904b2abe518804a07e02dda0524020004b019e62e0c59181322ea5a0484592c62d0025746b18d5806806380c718d6f1ad85ab0ac10f59003463388da135f00661098c6798d11ada63909968d6a⟩,
⟨75,0xd63892c1f20b105002400ae040,31,0x3c3cade8b0516aa63644000b0e1c763b5802987cd31c0638c6b78d6c2b043d64c6718cf31a246d09af80331e424cb46b5166e008035b8b560d6d⟩,
⟨91,0x1ac712583e41a80b104801c40ae041,37,0x8fb0938271874786ae2abe5b1cb630f4d2e0a5c10b818f0f2cda62c892100531c4c3b884ae935f1ad83c849968d6a2ef063dcc78166e1adc5ab05dc8454084c633cc688d6d⟩,
⟨92,0xd91ebd44960f907883a01a80b105002400ae041,39,0x38288bf00e62c765b0c64b8d920d9020b060b98de10023f6402e095d1ab035b8c718d6f2d5856087ac801a319c46d09af80332e565d14c7b98f008a81098c6798d1029235a86b68d6c⟩,
⟨64,0x6b1c4960f90588280120057,51,0x3987050c971b246238364082c3162305cc6f156410025418748150c28ca01703f001491dac016c22a004b2e8a5cacc7b98f02cdc59c4020132d1e4225746b18d581adc6380c718d6f1ad85ab000d18ce23684d7c6b50033084c633cc688d6d⟩,
⟨75,0x1bab12584001d00e106a83241620a004801c40ae040,56,0x117e1ebc4790b0d20ba037066e0c9726c03d0884d0df51bb04f944ae8d6e00341098b4007cd31bc1f0c55e8e2622e8618c94f96ac2b046094c0c981330806058824132c16aa63644000b0e00666380c718d6f1ad84b186b50f59319c633cc688d6d23684d7cbe818f7⟩,
⟨91,0x1ac712583e01c007203881a80d2060,3,0x39fc70b8dd1⟩,
⟨92,0x6b1c4960e806a82c414009003881a40ae040,53,0xcee1e8e23c8adf8f4d19b8325c7a1004b213443789f2805b2fa0305cc7b8c4e1d0025746b18d6e008063783e18abd1c4c1f748ba1863253e5ab0ac1181320904cb05aa98d910002c3801998e031c635bc6b612c61ad43d64c6718cf31a235b48da135f⟩,
⟨117,0x3757b2307e02a0100071034015c0a003a01800a0022005,14,0x46087af1c8a037047e0f421ac61f74c7018e31ade2408be818f7⟩,
⟨200,0x375621d0fe070033810006d03541820ba05c02c414009b04081e40e2040,12,0x272c4d809b993c416885a08aca8f421e8e3b6876d9819⟩,
⟨75,0x1babd63892c2000e806a83241620a004801c40ae040,57,0x10d8249e44fcb1f15e12b745a0876400751202032070b8dd12fa0012cc7b895d157a006821300400f9a38988b9917430c661e0c5f129f2b04604c82412c600b83f6868c10881ad84cb05aa98d910002c3801998e031c635bcb560d6a2d003d64c6718cf31a235b48da135f⟩,
⟨207,0x69b838019e08003fc1c20ba05c02a014009f04b021c080028,9,0x14be0ff22d1082993c427a42d54c6c8800⟩,
⟨75,0xd63892c2000e806a83241620a004801c40ae040,58,0xafe10901f3051103fc94be2a362d109e095262c1255d0067905d26c037609f28d9131e0012c8440fda1ab035b8c7200402d0038988ba18ac31704a7cb561582304a610cc0c981320904cb05aa98d910002c3801998e031c635bc6b612c61ad43d64c6718cf31a235b48da135f⟩,
⟨214,0x358fa6d11085202000f807083601aa0cd06402e014009904501a80d006002b8140010005,14,0x75481b31dcc0b206190bec037858f46b192c631bc305cc718d6f⟩,
⟨222,0x6b1c4960f807803800c005702480c0022005,5,0xc3501bc385c6e88d58⟩,
⟨214,0x1ac7d36888429010007c03841b00d506402e014009904501c40d406802b8140010005,8,0x192e035806198de1c4c305cc718d6f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨75,0x6b1c49610007403541620a004801c40ae040,67,0x39000aa015b03123b687548f02187a3c6477417db1e8263dcbc397842f1203589f280de091a0b5c60b804b12ba358c6ac0d6e0680006892800402d001f343e18abd1c4c3a9c3ee84a0084c4a7cb56158222e8604cc0a104826582d54c6c8800161c00ccc7018e31ade35b09630d6a1eb26338c6798d11ada46d09af805c⟩,
⟨354,0x3757a9b12583a01c20d506483041620a004001c40d0057,28,0x192e23d886f13e512ba35b86b7917430c64a7cac1181320904b1868c10881ad84cb0b560d6a2d003d64c6718cf31a235b48da135f⟩,
⟨354,0x1babd63ea6c49610107c03a01aa0c906082c41500a003881a00ae011,41,0xc971f8423d466e0f4711f0571403a8e171ba205884ae8d63157a006871307dd00666380c718d6f30c64a7c96315821e9a3f6868c10881ad84cb0b560d6a2d003d64c6718cf31a235b48da135f⟩,
⟨354,0x6b1f53624b08083a01aa0c906082c41500a004801c40d0057,61,0x15d4227e395880101c72424071482e8cdc192e4d80b2e95bf213443786ec0ea91b223c6477418f002c434608440fda1ac6356000d125009401098c7200402d0038983ee803331c0638c6b79863253e5ab0ac118253032604c824132c1ad84b186b50f59319c633cc688d6d23684d7c7a69503⟩,
⟨361,0x3757a6e07f03f015008003881a00a003a01800a0022005,8,0x11881ebc48100dc2fa03d1c7a118f7⟩,
⟨75,0x358e24b07403541620a004801c40ae040,61,0x17891e8c018c6aa00eb187a3c6477401692b7e4f9406f048d05ae305c0b10f4d009601704ae8d631ab035b81a0001a24a0128021300402d001f34c6f07c3157a38983ee929f2d5856088ba181320904cb05aa98d910002c3801998e031c635bc6b612c61ad43d64c6718cf31a235b48da135f⟩,
⟨92,0x1bab12584001c20d506482c414009003881a00ae040,47,0x23d82498b0d20ba325c9b00df51bb04f944ae8d6e084c5a003e698de0f862af4713129f2d5856088ba18253032604cc20181620904cb05aa98d910002c3801998e031c635bc6b612c61ad43d64c6718cf31a235b48da135f⟩,
⟨99,0xdd5ec8f53624b07e03541920c105882a010007903881a00ae011,32,0x20a2417886c07c0192e33704e80493092a346052f00751e842574c7018e31ade2af4ac10f5900346338c6798d11ada46d09af8033265835a8bee98f7⟩,
⟨222,0x11608743f81c00ce04001fa0da06a83041740b1050026c132040,12,0x278254589b01323272c50749b98b442d0456549961819⟩,
⟨92,0x6eaf58e24b08003541620a004801c40ae040,45,0x630190385c6e8805c084c63783e18abd1c4c3a3ca29804b0f9a0100c4a80de302e604c8240f59319c633cc6898be253e45d08b9932c23684b186b60b5531b22000587003331c0638c6b78d6a2b045ab06b6935f⟩,
⟨200,0x37520fe07e02040f2071,3,0x3cec76d0edb⟩,
⟨354,0xdd4ed3b64217007f03f00f2071034014009a030,7,0x3cec47e8cb31ca2240447a00c8⟩,
⟨92,0x358e24b08003541620a004801c40ae040,76,0x158c32cc32906561e045f947a097cb2fa0058806400cf0926417464b93600c7637d46ec0ea91b223c6477418f000b803784ae8d631ab04940c72168031bc1f0c55e8e261d4e1f74250042622e645d0c5f1817304a6064c09904826583d64c6718cf31a246d0747945300961f340201895253e2d54c6c8800161c00ccc7018e31ade4b18b5615821ada35a86b6135f⟩,
⟨361,0xdd5ea6c49610107c03841aa0c906082c41500a004801c40d0057,47,0x414064b95260926346024e105d02d255d09b015bf1bb04f944ae8d6e31c0638c6b78abd003400cc2130e2622e862b0c5c129f2d585608c0a18433032604c824132c1ad84b186b50f59319c633cc688d6d23684d7c7a69503⟩,
⟨362,0x6dfb647a400b8030416208003f81e40e407103501a00a0028,8,0x11301ed072288c411fa2404484895d⟩,
⟨370,0x6b235361c806c035419208804381c40a2011,8,0x227a574086c0c9719b8124c24a8d18⟩,
⟨99,0x6eaf58fa9b12584041aa0c906082c41500a004801c40d0057,39,0x3d1cae2816a00c6385c6e897d002d263dc54e0abd00803ba4b400d631c4c1f7401998e031c63d340b90fda30c64a7c96316ac2b0435a82130f59319c633cc688d6d23684d7c6b60d6f⟩,
⟨354,0x6ea769db21d646a6c45217007f03f01c20da06a832417009904b021c10007903881a00a0030,11,0x436064a11142c0458f4ae80c971d9005884808fda⟩,
⟨75,0x1ac712583541620a004801c40ae040,90,0x5630cb30cac325c82816090f8027184e80a5e0ca43c08bec97e51e825f30be597d002c44174aba13600c7656fc6ec13e51d52364478c8ee831e0018c0b915031e9a01707ed14531d1e012cc0c9843302c6050c0998b831586254c31917420904a7c9960b5531b23a9c40007dd161c38984ae8d631ab035b86b616ac1eb263388da135f24a0128021318cf31a263900201680258c35a83e698e031c635bcc6f07c300662af4ac10d6d⟩,
⟨92,0x6f5f591a9bcff092c2000fc07083681b00d506483041740b1050026412008703e8100050005,35,0x5824705952626e24f045a214be2ae81ee0067818420ba325c9b00df51bb02574c7018e32d0038ec8ba188f31704a7cc12981930264640c0a904826584b188da135f⟩,
⟨92,0xdd5892c2000e106a83041620a004801e40ae040,43,0x325cb1e80ea037830c85800c1700b83d089f2981322e8412094f932c0fbe35b86b616ac31b42a70c7018e31ade3d6400d18ce23684d7c21318cf31a24b186b518de0f8600cc55e95821ada5e24c7b8e3b⟩,
⟨99,0x1b7ed9088c01b40d806a83241740b10548280136099048021c0e006a,26,0x7cc1360232a01a4a0e9424225042ccb6715d4227e3ee874a98631fb241f48b9932723684b18c0c98132ffa605083e1680⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨92,0xdd5892c2000e106a82c414009003c81c00ae040,44,0x192e58f407501bc18642c0460b8063264e2000c6c8ebe24842d5402e0e3b1ad85ab07ac801a319c46d09af84a0084c633cc6892c61ad43ba4b400d630f9a6380c718d6f31bc1f0c0198abd2b0435b4bc498f7⟩,
⟨207,0x375624b08003801aa0c1058828012007903081600ae040,40,0xde21a646de062523a438a005b81ce1e8447f406f1373302e604c5a218be22e845cc82401cf253e4cb06b616ac2b043d6400d18ce23684d7c21318cf31a24b186b517452f7263dc3a20d6d⟩,
⟨92,0x1ac712584001aa0b105002400ae040,45,0x631fc84c9c4000c1731b23af84770b55019e35ec70b805c12ba35606b70d6c2d583d64c6711b426be35a82500426319e634477496800f862af4ac10d6d1d9e01006b18ed631ee3b5002587cd00666380c718d6f⟩,
⟨207,0x3757a9b12584041d00e106a83241820b105402400f2057,41,0x8b814421ebc4e301842c12337064b8259213443784ae98e031c635bc55e8f5900346338c6798d1236800ccbf898f71e9a618caba18b8253e4b18b5615821ada35a86b6135f1e8e56fc7a115be⟩,
⟨207,0x3757a9b12584041f00e106a83241820b105002400f2057,49,0x13ca20d459287a210502c121f004e30a2a1d1e033c82e93601bb06380c718d6f00663d3471d9503315855d0c5c129f2d583d1cadf8f422b7c6050c21981930264640c0a9048265835b09630d6a1eb26338c6798d123684d7cac10d6d⟩,
⟨207,0x1bab12584041f00e106a83041620a004801e40ae040,22,0x6a98c321600305c0678f421e8e56f8adf87df15386380c718d6f31bc1f0c0198abd2b0435b4bee98f7⟩,
⟨207,0x1ac712583841aa0b105002400ae040,48,0x1ae6019c61902d71602305c03188001d34636475f124216aa033c1a00d6c2d583d6400d18ce23684d7c6b504a0084c633cc688ee92d001f0c55e95821ada3b3c0200d632f125f74c7b8ed400961f3401998e031c635bc7a6805c⟩,
⟨222,0xdd5ec8b58fa9b0e404041e40e807003681b00cf064830414009904381600ae020,15,0x32a03768c970de434607e110881ab035bcbdc98f71e9a385c9960fda⟩,
⟨354,0x1babda76c844961b606082c410007903401840b0057,24,0x133239b082f0f471abc1f006aa0d7314246380c718d6f2b043d64c6718cf31a235b48da135f1ad400ccbee98f7⟩,
⟨222,0x6c8758e24b08083801aa0cf06082c4140079038015c080020,40,0x1bc2c0074781623086604cc3190481d344a7c99607df1ad85ab054e0f59319c633cc6891b426be5a009630d6a31bc1f0c55e95821ada3b507a68e171af63b583e6803331c0638c6b78d58⟩,
⟨75,0xd63892c1aa0b105002400ae040,51,0x18c7f213271000305cc6c8ebe11dc2d5406f044e0e8835ec70b80cf1e9a0170bdc98f71da83b58767804b31bc1f0c3e6895d1ab035b8c7018e31ade35b055e96ac2b043d64c6711b426be35a801984a0084c633cc688d6d00803ba4b400d63⟩,
⟨92,0xd6384401e00e106d03601ac0d506483001740b1050026c1320900438080022005,32,0xd24d80a120f79225042ccb6703e82ba80278bfe9819227e3460c0a18131f7445cca420fe520f841f4993924820083f684ae91b42d004b18c319242⟩,
⟨105,0x353824b0cc83e01b00c805f02c415209904381c40d2036,9,0xc4e182e2620c65098c13163a3cc700fd9⟩,
⟨63,0x6f5f6f824b0cc83a01900be05882a40e206802b80d8040011,28,0x7e123416b8ea9182e2620c65098c131625741a018e031c635bc6b6001a09405cacbc48fd91eb26338c6798d11ada46d09af8d6a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<99 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x860108020803e007a00f001d803a007200e001b8036006800c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x11402240440087010c021004180820102020003f807e00fa01f003d807a00f201e003b807600e801cc039007100e001bc037006d00d801ac03500d600d0019c033006500c80188030806000be017802e80c300b4016402c005700ac0154029005100a0013c027004d009801280248048008e01180228044 else 0x19a0328064807500b8031c06300c50188030806080c0017e02f805e80bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a809301240244048008f011c0234046008b)) else (if page<4 then 0x220043c087010d0218042c08501090210041c08301050208040c0810101020003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06e80dc01b6036806c80d801ae035406a00d301a4034406800ce else (if page<5 then 0x2a205400a7814e029a05300a5814a0290051c0a301450288050c0a10141028004fc09f013d027804ec09d0139027004dc09b0135026804cc0990131026004bc097012d025804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c0890111 else 0x33406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406200c301850308060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb017502e205c00b7816d02d805ac0b4016702cc05940b2016302c205800af815e02ba05700ad815a02b205600ab815602aa05500a98152))) else (if page<9 then (if page<7 then 0x3b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bb037406e40d981b8036e06d80da81b4036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b else (if page<8 then 0x434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc63f80ee81dc else 0x4b8096c12d025804ae095812a825404a609481288250049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b)) else (if page<10 then 0x5360a6814c8298052e0a5814a829405260a481488290051e032c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d else (if page<11 then 0x5ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82b905700adc15b02b505680acc15902b105600abc15702ad05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c else 0x63c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417982f205e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de)))) else (if page<18 then (if page<15 then (if page<13 then 0x6bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f else (if page<14 then 0x73e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c40d841b0035f else 0x7be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0)) else (if page<16 then 0x83e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e0 else (if page<17 then 0x8be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c007e112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042c085610a82148428084e10982128424084610882108420 else 0x940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c232846408c611882308460))) else (if page<21 then (if page<19 then 0x9c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a1 else (if page<20 then 0xa42148028f851e0a3a147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e1 else 0xac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e0a9a15302a5854a0a9215202a385460a8a15102a185420a82150029f853e0a7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a029385260a4a14902918522)) else (if page<22 then 0xb4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e0afa15f02bd857a0af215e02bb85760aea15d02b985720ae215c02b7856e0ada15b02b5856a0ad215a02b385660aca15902b18562 else (if page<23 then 0xbc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a2 else 0xc42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e2))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xcc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a18903118622 else (if page<26 then 0xd421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca19903318662 else 0xdc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a902dc1aa035386a60d4a1a9035186a2)) else (if page<28 then 0xe461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd437a06f30de41bc437786ee0dda1bb037586ea0dd21ba037386e60dca1b9037106e1 else (if page<29 then 0xec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c983928724 else 0xf461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b28764))) else (if page<33 then (if page<31 then 0xfc81f8c3f107e10fc01f783ee87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a4 else (if page<32 then 0x1048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e5 else 0x10c62188430886010be217842e885c10b6216842c803510b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c4230845006601504218841108020fc41f083d1078021441d842d107420e441c0837106c20d441a0833106420c4417882e105a20ac41508291050209c4130825)) else (if page<34 then 0x11442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434090f09e2219c4330865 else (if page<35 then 0x11c6238447008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a3 else 0x1250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c489091112202438486890c121624244840907120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447688ec11d623a847488e811ce239847288e4)))) else (if page<42 then (if page<39 then (if page<37 then 0x12d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac4950929 else (if page<38 then 0x134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e01a44c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b50969 else 0x13cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d618f9135626a84d489a8)) else (if page<40 then 0x144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e7 else (if page<41 then 0x14ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a45140a27 else 0x154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a68))) else (if page<45 then (if page<43 then 0x15ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8 else (if page<44 then 0x16582cac5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0b16142c245840b07160c2c10581804b15fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae8 else 0x16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b820b05ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d)) else (if page<47 then (if page<46 then 0x175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d else 0x17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae) else (if page<48 then 0x185c30b46160c2b185430a46140c27184c30946120c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee else 0x18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37186c30d461a00cc186630c86188c2f)))))) else (if page<74 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then 0x195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f else (if page<51 then 0x19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf else 0x1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef)) else (if page<53 then 0xa635ac6b50d690dec01006b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f else (if page<54 then 0x1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c else 0x1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc71b8c016c6e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac))) else (if page<58 then (if page<56 then 0x1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d06f98df21be237c06f78dee else (if page<57 then 0x1cde39b87368e6c1cd639a87348e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f else 0x1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a540318e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e70)) else (if page<59 then 0x1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba032076e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf else (if page<60 then 0x1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee else 0x1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f3511de3cd07998f321e623cc07978f2e)))) else (if page<67 then (if page<64 then (if page<62 then 0x1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d else (if page<63 then 0x1fde3fb87f68fec1fd63fa87f48fe81fce3f987f284661fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae else 0x206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80a9014202640488089010201e3dec807100d2018402c5ad900a2012402080390041214400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff0)) else (if page<65 then 0x20e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a64144827904d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031 else (if page<66 then 0x216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a9074 else 0x21e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4))) else (if page<70 then (if page<68 then 0x226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b1115222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f4 else (if page<69 then 0x22e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135 else 0x236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb1175)) else (if page<72 then (if page<71 then 0x23e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5 else 0x246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f5) else (if page<73 then 0x24ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235 else 0x256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129116184a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b9276))))) else (if page<86 then (if page<80 then (if page<77 then (if page<75 then 0x25ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6 else (if page<76 then 0x26664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c2636052498d131926304c5c98b131526280250989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f6 else 0x26e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a9334)) else (if page<78 then 0x27664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba9374 else (if page<79 then 0x27e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b4 else 0x286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f5))) else (if page<83 then (if page<81 then 0x28e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435 else (if page<82 then 0x296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b1475 else 0x29ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c62988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5)) else (if page<84 then 0x2a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f6 else (if page<85 then 0x2aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c1537 else 0x2b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc1577)))) else (if page<92 then (if page<89 then (if page<87 then 0x2bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b7 else (if page<88 then 0x2c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f7 else 0x2cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c9638)) else (if page<90 then 0x2d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c9678 else (if page<91 then 0x2df05bdcb7b16f52de85bccb7916f12de05bbcb7716ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b8 else 0x2e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f9))) else (if page<95 then (if page<93 then 0x2ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d1739 else (if page<94 then 0x2f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd1779 else 0x2ff25fe0bfb97f62fea5fd0bf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b9)) else (if page<97 then (if page<96 then 0x307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa else 0x30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a) else (if page<98 then 0x317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a else 0xc7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 62, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6334) : wantedMask i=outRhs i := by
  by_cases hh49 : i<3136
  · by_cases hh24 : i<1536
    · by_cases hh12 : i<768
      · by_cases hh6 : i<384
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
          · by_cases hh4 : i<256
            · have h := outPg192 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · by_cases hh5 : i<320
              · have h := outPg256 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := outPg320 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
        · by_cases hh9 : i<576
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
          · by_cases hh10 : i<640
            · have h := outPg576 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · by_cases hh11 : i<704
              · have h := outPg640 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := outPg704 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
      · by_cases hh18 : i<1152
        · by_cases hh15 : i<960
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
        · by_cases hh21 : i<1344
          · by_cases hh19 : i<1216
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
    · by_cases hh36 : i<2304
      · by_cases hh30 : i<1920
        · by_cases hh27 : i<1728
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
      · by_cases hh42 : i<2688
        · by_cases hh39 : i<2496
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
  · by_cases hh74 : i<4736
    · by_cases hh61 : i<3904
      · by_cases hh55 : i<3520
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
        · by_cases hh58 : i<3712
          · by_cases hh56 : i<3584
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
      · by_cases hh67 : i<4288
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
        · by_cases hh70 : i<4480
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
              · have h := outPg4672 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
    · by_cases hh86 : i<5504
      · by_cases hh80 : i<5120
        · by_cases hh77 : i<4928
          · by_cases hh75 : i<4800
            · have h := outPg4736 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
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
        · by_cases hh83 : i<5312
          · by_cases hh81 : i<5184
            · have h := outPg5120 ⟨i-5120,by omega⟩
              rw [show 5120+(i-5120)=i by omega] at h
              exact h
            · by_cases hh82 : i<5248
              · have h := outPg5184 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := outPg5248 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
          · by_cases hh84 : i<5376
            · have h := outPg5312 ⟨i-5312,by omega⟩
              rw [show 5312+(i-5312)=i by omega] at h
              exact h
            · by_cases hh85 : i<5440
              · have h := outPg5376 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := outPg5440 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
      · by_cases hh92 : i<5888
        · by_cases hh89 : i<5696
          · by_cases hh87 : i<5568
            · have h := outPg5504 ⟨i-5504,by omega⟩
              rw [show 5504+(i-5504)=i by omega] at h
              exact h
            · by_cases hh88 : i<5632
              · have h := outPg5568 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg5632 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
          · by_cases hh90 : i<5760
            · have h := outPg5696 ⟨i-5696,by omega⟩
              rw [show 5696+(i-5696)=i by omega] at h
              exact h
            · by_cases hh91 : i<5824
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := outPg5824 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
        · by_cases hh95 : i<6080
          · by_cases hh93 : i<5952
            · have h := outPg5888 ⟨i-5888,by omega⟩
              rw [show 5888+(i-5888)=i by omega] at h
              exact h
            · by_cases hh94 : i<6016
              · have h := outPg5952 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
          · by_cases hh97 : i<6208
            · by_cases hh96 : i<6144
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases hh98 : i<6272
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6392, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.u25Bank44935) j)) : ∀ i<6334, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
