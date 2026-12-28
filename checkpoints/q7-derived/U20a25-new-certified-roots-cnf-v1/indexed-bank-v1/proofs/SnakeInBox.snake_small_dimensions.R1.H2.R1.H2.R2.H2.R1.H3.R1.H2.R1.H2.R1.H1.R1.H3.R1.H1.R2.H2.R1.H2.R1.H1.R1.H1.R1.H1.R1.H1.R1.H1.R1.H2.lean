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
    let pair : Nat × Nat := if page<99 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,521) else (if page<2 then (0x1b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090230a102a30180372830060301b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c046007095007025a30cc01d948081709030d1018070f190702110748130231bb019848031c09031d18070f031f08090f042d33d901cf020f050601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301d709110a0441060236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c0300f031e050230a102bb01801f10410603318a018040200404318a0180411f1805032d02a530e61f200801990704019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c02019061106022f32ff55018b100807320f03050b00,568) else (0x1c03008030401c1300707040336f22d080304180602018834a754280f091107160a08170c0233b7200f070202010c090609110502090967110301892d35b009110e0821080336ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f0603378a09200304180d04081d0b060334901901a137040401c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080303c0042510040301c11f180705030c07012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e01008073c0502380102202002021801023001031010020208010233e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807050900,553))) else (if page<4 then (0x1c0011622040301c0011f18040401c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070335b207120305018732ff01d709040632ce018901860210010e070301e0100b030401e001100a0405032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f050432cf018870070f0210010e08300b022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040301e333c620205009112e080331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c0271107180c050700,597) else (if page<5 then (0x36fa081904060e1f07012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050201b730a102a30180371a3e070231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f04033384502047091728070201f92f8503ea0921050301c0010e12040301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f050336d7071110012e06032d33fb01b73018050302d232e01a1d040433ac097603020211070301c0011f010e050301c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f85049412050714050a00,607) else (0x31b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c09031507190702319360206711050231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e06022eef02b35d2308392e070232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2006021f01402830050332f003a641071424060331b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e776060417060401ef010801bd2001b608120807120e090202a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f020535b9130e0811050302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da281904060e1f050800,560)))) else (if page<9 then (if page<7 then (0x1c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306010291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b0107051c060233a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f07022d03ab30ae5710106910010e0a0201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101865b30cc02c009030d344f090201e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080132a4200180410f0f050c08022fac6401a8183f18110e32180833050d00,639) else (if page<8 then (0x180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e0109060600,426) else (0x1d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b027f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d06013808070300,500))) else (if page<10 then (0x301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c1421060234ae021c20100102090315130554050a0a17201202318a7b083d201806022eea1b02bb166a1f4107032f8502bb100f1005040305082f09161a171910110235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e10070201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c080700,622) else (if page<11 then (0x20204030131b108473f0402201f020231e8470204300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e090333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa110807051c080900,508) else (0x300403050222060101c0011e020f0f060201b7091f080a0e06020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d0502400103200404090400,450))))) else (if page<18 then (if page<15 then (if page<13 then (0x48931e1020604872d31b6045c41060304872d31b604702d060331861f1c04019c050431863b0408019421060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b06784204030902220a0c00,449) else (if page<14 then (0xc044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0102e9019d2fb0042501fb04050c01210c11030f03230903150f0716170203d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309180601348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b15080c0900,437) else (0x180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c04400d0400,430))) else (if page<16 then (0x2eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b7070929060908090232f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c0f0400,498) else (if page<17 then (0x32910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f090137090233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f025b32b101b201b1200a0d0838091121160d026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb01961931280177100a00,523) else (0x368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906022f8502eb204718090f081109024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e090818110700,419)))) else (if page<21 then (if page<19 then (0x31d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700,459) else (if page<20 then (0x180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180150200,470) else (0x2ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b28060102f0435d230401019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a0130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d90661040240400202780103380820170400,505))) else (if page<22 then (0x3b252410302400102082002012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f1031050201b602a3329008511106032d01e232c906774047010b0d0a2e0c025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101c0010e08210502348859104e21200602338c03f301160404318a018d330f080a17070202be2e32cb437a16060236ef111f0807090707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df020230a3038a02022505022eef02ea20200905022eef01052eac03ad02040180180600,492) else (if page<23 then (0x10200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c03091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f131628060132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f20190600,430) else (0x30a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b0600,406)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x18001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c030638070234885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182021c0a00,476) else (if page<26 then (0x180010132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700,501) else (0x32ac0180470830050201e430fc1a02b108041a02030c09040209090807090915121f2117010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c4738040301e430e11b1b02b8060117020f09380106211f1111020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060435aa0808317f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f30040443040809111609070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f06040403048732900a1d0210060b35090a0432e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701308501f601f1182711070504200a00,629))) else (if page<28 then (0x328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f03032020200301019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018001034008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729200900,427) else (if page<29 then (0x39d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c8487703012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2065720210500,453) else (0x380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120240700,353)))) else (if page<33 then (if page<31 then (0x338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507022e338f202604021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780810270400,454) else (if page<32 then (0x34af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f07090402300808030130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717125f280800,455) else (0x2d35b0020331d90187020334dd018202030808020233a75e020334d0010433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09060140060110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f02070731070134af020c640707020612090235a3070708040e2f0701039a5a0202039a4812030235aa2020481111060235a3070f12012e06012d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a0702020e290300,424))) else (if page<34 then (0x32c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e01020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d31040290400,416) else (if page<35 then (0x1f7080622040302e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a0878082e0500,497) else (0x38b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040230e101a857060a20060201ff030607110f11300800,520))))) else (if page<42 then (if page<39 then (if page<37 then (0x3cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac3505051748171008012eac038b1837310f310700,452) else (if page<38 then (0x101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b35040130d101b201a120100a0d0810121608330d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d30403330400,560) else (0x35a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100e52360a00,512))) else (if page<40 then (0x210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611080a370a00,548) else (if page<41 then (0x1ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080135aa20204811050301f807050c040335802d0183030501fb04080911050234a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f050233d401f8071110010e11080101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235aa10304107050335ad01810411310501081030370400,519) else (0x1fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490406019d309101c03f09010710055b0a0231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e20380800,482)))) else (if page<45 then (if page<43 then (0x1ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f85049002012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209093b0b00,505) else (if page<44 then (0x19d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09081f0702019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c02019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c1020060130fc02f624111039170701039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe01090810203e0700,610) else (0x32f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0203d930d90180080199050331d802da1d23500a0e070201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411100306110707021703020c08024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0859400600,527))) else (if page<47 then (if page<46 then (0x41c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c1107130a03018a34a108170702030d0e02180502090906101102020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060234b3010601e332cf018602770f120116410a00,524) else (0x80102021002016020020270010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e60410400,323)) else (if page<48 then (0x20010308040c0301028f30e11b02db6f0503072109021b02cc02018c04031b02d10189030332c51b02ca20205006031b03cc020c200502081802021b02d1019903031b03cc021c040310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b32030331c402d60202022e2e0702338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906010f070161081906023393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a01802012010470300,448) else (0x31fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301700103101002020c0202030101f00e020201fc02014b040001800101019d31d9503f04025b01b333c6221d050235d301032d35a8020331e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020335aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e767190601100601019e2f8502da11200f211718090f0b0102d32f8502da40211722070201f80712060a050220010308020e03013680361c0d490500,377))))))) else (if page<74 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then (0x1010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c0500,520) else (if page<51 then (0xe022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016010104d0400,406) else (0x388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f41374f0600,368))) else (if page<53 then (0x30fc02db1006063b4207015b30fc02f10110310602039a1902021807311041050130a202d3071d0c1721070230fc02d248111039060107010441010310311f03022eef02b33d43081722070106022003011c010133d70f0701610819070135aa2020480e140601411f0f130401080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411100502019c2f85038b2827100901570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f301800301038d04030c15050104030b0103120601039801050394010503910105038d04031110540600,388) else (if page<54 then (0x35af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070034f20101018001012f86039a020202f2285a570400,382) else (0x338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a011f0302043807030e28090101021104070504030c1010220c02071107090305071118190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0a09021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a070130fc02d3186e010701090801045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e105c0600,526)))) else (if page<58 then (if page<56 then (0x838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b0708210702030319090305141c080206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da190215111739600900,494) else (if page<57 then (0x1e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c40610400,348) else (0x100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b820203905025d31f102d602030c0f09080905020909170f0234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a070001800101019d31d930203f050132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b5703020808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030335aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb660300,393))) else (if page<59 then (0x801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d70180030132eb0e122049080601018934b17e030233d70a0272040233ce09074037050233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e040130a302da30104605017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b6b0400,396) else (if page<60 then (0x18319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c40080134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed8039146730500,455) else (0x2eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d604027c047b0700,470))))) else (if page<67 then (if page<64 then (if page<62 then (0x19d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014101860600,527) else (if page<63 then (0x1e120e01090606041c140c0309040f070302d901070289083007080505070104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0202c9100f11080710070333c907210f110117070433d518020206072009070f0a020117020807111807050a0a027901e702080e18060307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f113008025b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807210101870900,510) else (0x1c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040501913f0a03060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030e0a07050a0a0709050a0a02510291100f30050301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106041220060106050301d70a1a04040302d90804200c04060402ca460307110505019401c0042c010303070302b423020b131a050208031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090101d0010b09070702030c0f09160209090c0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af1819100f050501870800,506))) else (if page<65 then (0x2e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f19100f0a01870a00,492) else (if page<66 then (0x3e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee070709071201870700,474) else (0x4019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060331a402a50106050c30070401c0032d03042d32fb01df0305338701d002052e2d32f901c01f050501c31c1108040331c401b60a1f120504070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308082001870400,485)))) else (if page<70 then (if page<68 then (0x19d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab02020829100b030601880b00,584) else (if page<69 then (0x1e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a00080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f080719072101880900,434) else (0x1001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9201807050a018a0700,489))) else (if page<72 then (if page<71 then (0x2b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e010212018b0700,416) else (0x1001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2021040401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320020e018d0400,381)) else (if page<73 then (0x71101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d04024001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b050810070a0202c10f0702180f160209090101c0201f09040201c03f020501e01f0302040806011c0407110303010306090110018c03090319030c0d0b1103090d0202e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014020018f0300,450) else (0x2bc010602b9010602b4010602b1010602ad010602a818040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709081801910600,406)))))) else (if page<86 then (if page<80 then (if page<77 then (if page<75 then (0x20404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a020202123001940a00,418) else (if page<76 then (0x2a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e030809012f8502d208190f1811070801400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11090502070101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b50103200103081808030140010320040401970400,440) else (0x2de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010333ef010401b53393020402af1801100402020e020204010302b00721030402bc0f0904030c060202af1d0708043001990700,372))) else (if page<78 then (0x1c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d0316050307010202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818019b0300,433) else (if page<79 then (0x8083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806011b135d01c31c0704150907110b014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a0604021620019e0c00,453) else (0x2ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3001a10400,378)))) else (if page<83 then (if page<81 then (0x191071011040301fd07130e040331d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e1201a60b00,423) else (if page<82 then (0x703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b060102d90110180803021308012e30c1028a02280f11070133b30102400102081001a90300,424) else (0x1f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c1507190301ad0800,418))) else (if page<84 then (0x83802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa020b0109050301f00f0306040301f00f0504182001b00700,427) else (if page<85 then (0x4e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b00711030502b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202a5071f04020b11070102b7180702020d08090801328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202041805011a060232ab01ff070a0709060302b7070a070702170a01b70900,510) else (0x5b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb0800,465))))) else (if page<92 then (if page<89 then (if page<87 then (0x210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb0411101701c10600,330) else (if page<88 then (0x20010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c0301081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102081001c70300,334) else (0x2b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408080301041c020210100202100103040c04030101f00f050401180201cd0800,326))) else (if page<90 then (0x31cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011801021c040803010601011c010218080202040402010201d50200,354) else (if page<91 then (0x4020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a802030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de0700,320) else (0x35be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef0400,299)))) else (if page<95 then (if page<93 then (0x3596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b0200,276) else (if page<94 then (0x1b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c50200,278) else (0x1a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f602e10200,280))) else (if page<97 then (if page<96 then (0x7c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a403890200,270) else (0x4303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018003a90200,222)) else (if page<98 then (0x1f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014703d90200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012403fd0200,273)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6334 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6334, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨96,0x1bd7d916b1f4da23011084001f00e907083601aa0c805c02a414009904502000e206802b80c0022005,11,0x18023608ca05722f9c19098a63152350cba81797⟩,
⟨96,0x1babd63892c2000e106a82e01620a004801e00e2057,67,0x21819d8c6824fe4a0cad6169617d65ab4a7380ba097226304c4902a1cf41a784cf0e9000c05034215895e15aa602434686a424265f68bec8b6e202a405c49a18a91a8611fcb2412902e185cfc90680bb2de462f475a043417162b602030d3d00343cb0c4a1895312e45fcaa596741a8235009958d421dd83ae069a0d3a⟩,
⟨96,0xdd5eb1c49610007083541620a004801e00e2057,38,0x5d0c1c17d239e83ee07b925e6018075c0d34314c62a46a1881f08fe34e8b2400bb2de462f475a043417162b602030d3d00343cb0c4a1895312e45fcaa596741a8235009958d42⟩,
⟨96,0x6eaf58e24b08003841aa0b105002400e2057,37,0xd21804308c4650be90d7e2dac03000bb126834d06a118a91a863500b3a154b1e580068c4a117f265634f4b240b8b08682b602031895312e350475a16f22e7e5e5cbd218bd⟩,
⟨96,0x3757ac712584001aa0b105002400e2057,28,0x8f4237873f8d9a1688267c556068d0d442dac6d300602f485e5cb9f98bd126834d069d0b8b08682b602031895312e35046fb8d3d⟩,
⟨186,0x3755ac712583541920b105002400e2057,44,0x1688394055608df0d4433a4bca973d2f403ed4b7816ee242602ec7ea09341a843500aa58f2c003462508bf932b2c902e2c21a0eeb08fe1018c4a989716f234e875a0ad81aca62d8b3a0d411bee34f469498aa⟩,
⟨210,0xdd56b1f5380f806401e40e2069,4,0x17d23a406138e50⟩,
⟨218,0xdd56b1c1e40f003c81a80d00570248104022005,3,0x2d0006d0c02⟩,
⟨1067,0x1baad63892c46010006d03601aa0c8050026412008704001e40e206a034015c0820300140080022005,40,0x2506485c71396131c6a37786ed8a382c8a5928bd00f142fb45cecb9f90480d3c1f705f480da1cf462a46a1921b08fe4a4075a0eba1a6859206b298b61bee34a4c55183e30aa1a6452c0b8b⟩,
⟨95,0x1ac712584001aa0b105002400e2057,54,0x2f974c1e280ae4bc9979725e62fa4c5208e60f723a4073e8e7c08561a6406900ba30aa483452c0d6516f23bacc5b0060126834a419098a63152350c6a016741e580068c4a117f2656207c90d847f315434e85c5843415b01018c4a98971a823ad06fb8d3d⟩,
⟨96,0x6b1c4cc24b0bc05c02800f807001c40c005702080c0040011,10,0x23d08de1cfe36685a20aac0d44369869a0b8b⟩,
⟨1067,0xd3603a01b00be04c821c06c028,4,0x12c83ea84cf07dc⟩,
⟨2398,0x353817007c03601900be04c821c10007103480d8060028,5,0xc1f11942fa42158e5f⟩,
⟨2398,0x375624b11804041f00e106d03601aa0c8050026410e07102b812008203f01b00c0050011,36,0x119e11ec63416902db64a0cb2716962d5a539c4c6098930125f68bec902a20904bcc215899e15981f705f58be91a845920948099f30e4257856a9797317a3c80c548d43⟩,
⟨96,0x1babd63892c1aa0b105002400e2057,48,0xc060ec40420237046011b015c895e01764834030099f0d1a1a90bd217972e7e5bc8c5e89341a840c84c5318a91a8616f86a016742a963cb000d189422fe4cac40f8d3a171610d056c0406312a625c6a08eb41bee34f4790005f⟩,
⟨218,0x1ac712583541620a004801c40d4057,67,0x258c4ec95ac1c44389c6930e351e322d0051c10532d205e80bd90f142e765ce4b9f904825e63ea834f07dc31202fa406d0e7a1e580068c4a117f103e486c790005f1d7434d0b24120d1aca62d86fb8d29315459d075a0d3d1a804cac34c8a5808680348775847f080c6254c4b8d410174018069d18a91a862e2c56c0934⟩,
⟨95,0xd63892c1aa0b105002400e2057,39,0x23c11816f02e98303823602b92f2a5e4c5f488e61d2039f473e00da01a402e877580601e40017c49a0d2906426298c548d43003462508bf932b08fe34e821a0ad8080c6254c4b8d41⟩,
⟨96,0xd6383c01c20da06c03581aa0c906002e81620a004d82641200870380080022005,4,0x2de462f405d8ea5⟩,
⟨96,0x1ac712583841aa0c90588280120057,36,0xd7c5354a99914a1d743ed0af295e9289857447e980601c1834d06a10d402ce8552c796001a312845fc995847f1a7459209480d3d171610d056c0406312a625c6a0805f⟩,
⟨186,0x1ac7ce8092c2800f807803a01c00d804c82200e005702080c0050020,33,0x9640f16211832f086d15aa180c34988a5117618b45af8d6514b03a9c7500d341a5259d053a154b152a6298c548d431e586250c4a989722fe4cacc550b8b⟩,
⟨187,0x8c42000fd07883681b00d506482e81620a004d8264120087,12,0x24104cb0a998f6b1ecc5f1cbf517e42fbc4a407d5964a⟩,
⟨218,0x6b235379d0125847019c0cc030810402200f,11,0x180c09903a718d032b400d1894312a625c8bf932b⟩,
⟨1689,0xdd5edfb5919d012584001e20e806c03541920b105002641200810380184082028,32,0x31481f7006d00932b9857386748f991cca02ec78a8b60126859d0aa5801a08fe1018b240fab1e586250c4a989722fe4cacb79170c317a1eecc5318a9⟩,
⟨73,0x3757b7ed646b1f3a024b08003e01e20e807003601aa0c9058828013209004081c0082028,57,0xd9006664c0443696960c061e2c7a580662fb202181d383a907900124827902a18d032b404918a429de5730ae70ce90fb81a947cc8e65017659283530da60d3224d054a96742a96006823f9648171610d02030fab1e586250c4a989722fe4cacb79170c317a1eecc5318a9⟩,
⟨218,0xdebeb235379d012583c41a20c90308104060011,13,0xda01265730ae70ce900346250c4a989722fe4cacb79170c⟩,
⟨1689,0x358e0f207403681b00d0064828013208a043815c06c028,9,0x79a228e3ed47cc8d42314c62a46a18fab⟩,
⟨73,0x6eaf58e24b08003a01aa0c90588280120057,51,0x1a4c2ea0a581df40ee41d88da62c24024806d15cc2b9c33a434c98a40856267c56a868d0d48012405d09341a8616f86a016740034207c69d0ebb2c9034d05c5843415b0101802f8fab1e586250c4a98971a8245fc9958d3d00c05bc8b9f98bd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨218,0x1bd7d6383e01e00e006d03000e006802b8104060020,14,0x556069314922d7c6a78d6514b03a9c7500d341a5262a8b9f97a4⟩,
⟨73,0x3757ac712584001aa0c90588280120057,31,0x1a9805d8eb72bca57a406d0e5f009224d069a0d402ce8552c796189422fe4cac69e847f1a7459205c5843415b01018c4a98971a82017c03018bd⟩,
⟨186,0xdebeb1f3a024b07c03c01c00d804c82200e005702080c0050020,6,0x72f80da017459d05c5973f⟩,
⟨73,0x1babd63892c1aa0c90588280120057,29,0x69929a4535405d068d1e400124b9f98bd12683500b3a081f1a74592021a0ad8080c017c7d58f2c31286254c4b8d4122fe4cac69e8060⟩,
⟨186,0x6b1f3a024b0a003c81d00e006c032414009903c81840b005702080c0050011,16,0x19d202c034c8603114a18b4b3a0f2c00346250c4a989722fe4cac5c58b5f⟩,
⟨187,0x674049616008e03c41c00d106482000c205802b8104060011,18,0x990c410c0632dc05806cb2b9857386748d4300346250c4a989722fe4cac5c58434⟩,
⟨73,0xd63892c1aa0c90588280120057,56,0xa18138486e91472fbc1a647cc80bb2efc5e80b83972d2e7c5cf4b9d973a2e7202e873d0b5f14b01eecaf48d4f1aca3bac7528eba316c01240300fab126834d069498a63152350c6a016741e5862508bf932b1a7a207c23f8406312a625c6a098aa1a74592056c005f⟩,
⟨96,0x6eaf3a01fc0f007401e80f007083701b00c8062830014009004081e40c00410180080036005,24,0x155e1a48aab03b12b48195c90b8092273c584c6748f1a1bbc376c5ba0f20080c6254c4b8a580d4c5bc8b9f98bd⟩,
⟨96,0x1ac712583c01c20d50588280120057,54,0x6250cb01a6a02e452606a71804267c5560be90d1a1a4c34f006024fe5e90b9f96f22c8a592878c188430aa60f8c5e86a614b048347528ea0126834d0c548d430b7c3500b3a001a312845fc9958d3a252034f45c5843415b01018c4a98971a82017c0248e0c⟩,
⟨186,0x3757b4ed6469b73a024b07883841b00d506402801320900408104060028,50,0x301866900721a480a5079a1b1e2a9c71392f414ca3c54941819d2280452896d914830a261546ed82722c0a580c63406a705722fa4c520321314c62a4b3a154b003462508bf932b08fe4a405c58434080c6254c4b8e0c2de45cfcc5e8f20⟩,
⟨187,0x1a6c12583c4162028,3,0x50c83ee1890⟩,
⟨186,0x6eaf4db9d012583e01e20e106c03541900a004c824010206a02b8104060028,27,0x1a9875b91481cf4376c05d0f201a6859205c58e0c2c06581463406a717d262a48bf932b08681018b7918bd312a625cc520d43⟩,
⟨218,0x375610007883841b80d806a83401900c005002641140800300104060020,7,0x299434e1140229061546ed9290⟩,
⟨186,0x3757a6dce8092c1f00f107083601aa0c8050026412006a02b8104060028,41,0x153d00fe61f804211400c062994338869c1e345a30b4680da133e1a3435200ba2c0a580c63406a72e7e5bc8c5e96742a960068c4a117f26564a405c58434080c6254c4b8e0c31482fa4c548d43⟩,
⟨218,0x369da9bcbb03c41c20d104802280d005802b8124060020,11,0x5bc4353974f18d00684b018d430034625023f8406⟩,
⟨94,0x1bd7da76a6f2ec10007083601aa0d0050025012008a03c81800b005702480e0060020,24,0x30a24a0c6ed8e271dac581451f8a4818d0017835397a42ea05bc800d189405720c84c5318a91a8630b423f8406⟩,
⟨94,0x369da9bcbb03e01e20e106c03541900a004c824011408103c81800b00570248104060020,12,0x2290376cb228b7a00bc3c809480a5801b430b423f8406⟩,
⟨94,0xd63892c1c20d50588280120057,55,0x197818586030d261a90022173e2dde5b98bd197a12f3e5e7851e005e185a296073d0eeb1d7462d860700ba05722fa4c5200bb0f76018070609341a6834a419098a63152350c6a0001a312845fc9958d3d103e11fc69d1648171610d056c0406312a625c6a08049⟩,
⟨96,0xd63e7404960f8078038019007002b8104060011,20,0x17d21a78b9f844f16be62f46a78d6514b03a947538ea01a6834a4c548d432ce862a85c58434⟩,
⟨186,0x358e24b07c03c41c00b104801800ae049,4,0x180837a06d30d41⟩,
⟨218,0x6f5f3a024b07002400d406102b8124082030,35,0x5dd030783080d902d8005706770160180c042863f046005cc35397802de434a46848a95003462508bf932b171610d015c8321314c62a46a18c0108d61018c4a9897⟩,
⟨73,0x6b1c4960d50588280120057,27,0x62f477680da180a300405d0be91cf002ec3dd806000bc012402f8b8b15b024d0c5318a91a86207c23f8406312a625c6a08d3a⟩,
⟨94,0x358e24b07c03501920b1050015c080011,55,0x11d005e0cad1d56419878a941f27605ac0b5398182c6a616cc1497dd2fb23d9829d92f81650627c72787db0f722b84c520ea71a7e1e7c3d489341a686298c548d431a802a54aa5801a0b56207cc5b0eec2c6c3508b3a0fab1e586250c4a98971a8245fc9958d3d⟩,
⟨95,0x1ac7ce803c81b40d806a03401920c0050026411408103c81c00d405702080c0050020,20,0xd0e43744f691472fb21a6473096352c6034d0c5e98b62c6c35087d58f2c31286254c4b8a58⟩,
⟨96,0x37af9d011883681b00c906002e814009b04c82040f205702080c0050020,17,0x9ed0d0e1e6886e914725b65f78c5318a91a863eac7961894312a625c8bf8a58⟩,
⟨95,0xd63e74049610007083601a80d0064828013208103c81c00d405702080c0050020,25,0x6260cae18649cf0f111bb86210c2a806000be3c685ba117f2656625caa598bd1e301a98c5b16361a8459d05c58e0c⟩,
⟨96,0x33a024b0bc05001b009904402000f205702080c0050020,28,0x12c821183c5865e1cbe180c51c062f10da2ab056a86930d1a1a9053a154b152a6298c548d431e586250c4a989722fe4cac5c58a58⟩,
⟨94,0x1ac712583e01a80c905882800ae011,36,0xbe57443dd8d661d4e2d7c5b58f2000c010d002f0fab126834a4c5318a91a8635007961894312a625c8bf932b1a7a207cb1c8eec2e7e5e90c5e98b62c6c3508b3a0d41⟩,
⟨95,0x1b230f803fc1fa0f207883a01a00b0,5,0x16a52d4052fca6096c8⟩,
⟨96,0x1b2307801e40d2029,2,0x753883c⟩,
⟨186,0xda76c8449417803f81e40b0029,5,0xe22105620a45a50b2b⟩,
⟨188,0x37560fe07e01e40d0037,2,0x5008f15⟩,
⟨218,0x6f5c0fe07d03c816c07c037,11,0x17d02df0b2b154e2b0854b97b81aec3bc47690a06⟩,
⟨413,0x375624a07f01e40d601f,4,0x133e277033f0b2b⟩,
⟨417,0x3340da05d0284132091,6,0x996132b2af248949119224⟩,
⟨626,0x4001fa0f107283701780ba05802b811808a,9,0x11a6229c4594c41187f31085558b5296a9⟩,
⟨1103,0x6c8c0f206701800bc052024,7,0x1cd8b9318bd316c1db44158809⟩,
⟨1492,0x1e60bc05c02b01500a004c8258128088,3,0x5f7493b10d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1662,0x34d819806c0264110040,7,0x14ec536154b152a2cacc4f05ab⟩,
⟨1671,0x3200da06683241740b0050026c122087,12,0x26585f888b191b723723f1c7e48fc1218e3e987dd9256⟩,
⟨1689,0x6d303f010007c83d81b00c9,2,0xb2e15ee⟩,
⟨1701,0x8c81d00d404401e00e80700300148074010005,13,0x3040ed8022813b802209365c8cb7e16fa2df203b40a2007a⟩,
⟨1726,0x1bd703a00f006e032010007c032005,7,0x126803482402dfe13ac0760578⟩,
⟨2398,0x92828010107f80ec060020,7,0x1a204cf968a2b1055e45958f20⟩,
⟨2776,0x1babd646a6f3f810007c83c01d00da06c03541920b1054826410e005,32,0x1e2a55580b5886428f031a09f413ef2b5456648799110221440b8c13988030ba3dec86a987630e84bdc9810f8f2a5224d0b2412901f564bccc5e9649⟩,
⟨2160,0x6f5f69db2105882bc1520a502680b404800c,6,0x439034a1c4e21c09f38934⟩,
⟨2160,0x1babda76a6f47c24b08083e41d00e006a8324162090030815c0a0020,54,0xaf80c9f30545ffcbfe90f310e04290a4f8cad10ae1e5c44596dc074e02b833f80691e2a180c11a8c7d0c66021863410640790364004906c61a84350c49a1674003411fc2030fab1e586250c4a98971a8245fc99592f30fb6627c40f8d3d2de45e00c5e8f20⟩,
⟨2160,0xdd5ed3b537a3e12583e41e00e807003541920b104801840ae020,34,0x996102920d64078bf20c6821483e64238847819d221c056c16491a863500aa5967400341018b240fab1e586250c4a98971a8245fc99592f30fb6627c40f8d3d⟩,
⟨2776,0xd646a6f3a024b07f83f41a20c904c825c02200f,12,0x195a0e9cae50657075840a47961894312a625c8bf932b⟩,
⟨2776,0x1ac8d4de74049611007f83f41d00d806a83441920a904c80c0040011,28,0x2d2c41fcace81dc22143e30c1398002fbc5f70bec90d515b00f200490ce9003a0068b2412901f563cb0c4a1895312e45fc99592f3⟩,
⟨2776,0x3757ac8d4de7404960f007403601aa0c905882a414209904081e40c2011,43,0x51e099993e727d04bf8c40185d265843ccc139825205240b888710d51ef66008bf217de1f322b60b250f1a1e2a37e86fc8f201268552cb3a164825201cc87d58f2c31286254c4b917f26564bccb7918bd⟩,
⟨2926,0x1a9bce8092c2c00e0068833c19208003081600ae020,9,0x6030c6619dc63406cb0d8c57286748d43⟩,
⟨2160,0xd63892c1aa0c905882400ae040,65,0xe271c6a4f9c52610f3135227b4817099d21aa4508bef11041f322db8852042e15b0353c75c08702f485e006b298bd1ccc3aa07530e6b1d4a2b8497987db313e3a3cc5207a916002c0469498a63152350c40f8d402ce811fc20318aa25203aecb240d340e644bb40248fab1e586250c4a98971a8245fc9958d3d⟩,
⟨2776,0x6eaf3a024b07c83a01b00d5064826410207102080c0040011,29,0x3ac01244a08233987721aa53bc78a8f1a2a523e3c7b28b6c16da3c8000d164825203eac7961894312a625c8bf932b25f25924b7918bd⟩,
⟨3076,0xdebeb235379d012583e41e00e806c03541920c00588264120080038810404000f,50,0x42303501f16484c6341518300c600083217de2fb85f643a98d9021aa1a4c1999029010818bc07686570c060ee41d885be2ce829d0aa598a631522a5400d04062c904a407d58f2c31286254c4b917f26564be4b24970c0d481a3449a173f⟩,
⟨2776,0x1babd646b1f3a024b07c83c01b00d506482c414209904801c4082028,43,0x40a4996101e20d64290bf20c68195a3e64239047419d2024860218a408561a344610ad82bd637a06fb89342a9659d000d04062c901cc897692eb1f563cb0c4a1895312e45fc99592f92c925bc8b9f98bd⟩,
⟨3076,0xdd5eb1c1f20f006d03601aa0c906002e8162099048022810e08103901c00c2041,30,0xb589403293e3a888b0987430e64f9c9f40f0d21e65144818102e24264354c0418022fbc3c689810b6016c23c809480fab25f23aa075d9648⟩,
⟨3077,0x6a6c49616008e04401f20e807003541920b104001840ae05002080fc040011,20,0x26431a030190640762364004906c60b7c350c49a0d3d00343cb0c4a1895312e35048bf932b⟩,
⟨3077,0x6a6c49616008e04401f20f007403801aa0c905882000c205702080fc040011,28,0x20524cb080f106b2fc831a08520f9908e211e06748c051a863500aa596742c903eac7961894312a625c6a0917f26564be469e9649⟩,
⟨3482,0x1ac707c83c01d20d806a832413208a038015c06c028,10,0x3cd11421d4257a869a18a63152350cb241290⟩,
⟨2776,0x3757ac712583e41e00d506482c4120057,41,0x18a4180a10ac6cd08a5118422ec6020d651d502b60bc0173f2e185bc8c5e8d291a8624d040f8d402a9659d0796189422fe4cac2031895312e62a875d96481a681cc897692eb009234f46a08870⟩,
⟨3076,0xdd56c875e60f00700368132057,6,0x6fb8d651d4662d869a0d29⟩,
⟨3077,0xd63892c2f01700a003e01620a1038815c082011,21,0x47a11be39fc7278a38133e2ab034686a216d629606d30de81bee34d049a073225da4bac69e8d41⟩,
⟨2776,0xd63892c1e00d506482c4120057,55,0x31a08358e5f0d862db851c0677085c2ab030c860331485928349862d11ca2d7c3530d4f14b035947500ea8180a5e90bcb97802e7e2b60c5e8c041a52350c49a0d402ce83cb0c4a117f265611fc2031895312e62a875d96481a681cc897692eb009234f46a08870⟩,
⟨3482,0x10007c83c41b40d806a83241740b1050826c132087,25,0x13e127d049d099891102658609ca169029206061d8c3990d529c05f90a948f8f1eca4c08b2412901f564be4b2495e6⟩,
⟨3482,0x7c83c41b40d806a83241740b1050826c132087,29,0x13e127d04450939942d26644cc4c14182426584438814903029c043548a117e42fbc3e64a6914d71b345798b2492f922fe59209480fab⟩,
⟨3685,0x9984960ff07e83c41a20c9,4,0x2c2457f4ae715cc⟩,
⟨961,0xdebeb2353626612584001fe0fd07883a01b00d5064826410e0600180080022005,23,0xd6074c83c12c3e0248036961e08e008bcb090cb0010c57f463412fe30d6609cc140dab1cca3eacb79175d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨3499,0x1babd63892c1e20d506482c4142081030015c082011,68,0x26023640b4c03330c5e01987a58619045e02181e41333195a31a004914d02b9c573067497d91f32621086a914220544bd0a7783c11e3459285ba06a61cc236986f40d3412680068b2412900e644bb49758fab1d681eecc5318a91a86629005d881f1b343cb0c4a1895312e45fcb3a154b1a82350069e932b2de45c30c5e8f20⟩,
⟨4020,0x37afac8d4de7404cc24b07f83f419806102080c0040011,16,0x74e180c0490cb0026411c4afe8c6800346250c4a989722fe4cacb79170c⟩,
⟨4020,0x6f5f591a9bce809984960ff07e83c41d00d806a832413206102080c0040011,12,0x304e428897f15991f6839947961894312a625c8bf932b⟩,
⟨3499,0xdd5eb1c4960f106a83241620a1040815c082011,46,0x30c8132266631a0a6815cc1f3262108a114ef1f6857a4b250eea1e2a3c685af8b6016c236ac7900d431268006823f964825201cc87d598a40176207c6cd0f2c31286254c4b917f2ce8552c6a08d401a7a4cacb8618bd⟩,
⟨961,0xdd5eb1c4960f807883801aa0c906002c410006002b8104040011,38,0x1e096c81e3419c4301862f0d261a9852c0e611b4c37a069a0d3d1a8000687961894312a625c8bf932b2c903ad03dd98a63152350cc5200bb103e1a904cf868d12683504b9f98bd⟩,
⟨4020,0xd3708c41e20d806482e816209904a022806c028,5,0x1165284450903cd1142⟩,
⟨4021,0x6b235379d012584702200f106883240c204101f80c0040011,14,0x3018132076231a004915cc19d216f800d1894312a625c8bf932b⟩,
⟨961,0x6eaf58e24b07883541920b1050815c082011,37,0xf992bca3ed47da03c10d1a1a906d5973f2e185bc8c5e98a63152350c49a164825201cc897692eb1f56629005d881f1b343cb0c4a1895312e45fcb3a154b1a82350069e932b⟩,
⟨3499,0x6f5f5919d012583c81e20e806c03241800b104c825010006102080a0040011,22,0x7cc8fb41f6a1a34352173f2e185bc8c5318a91268552cb3a0fab1e586250c4a989722fe4cacc5200bb⟩,
⟨4020,0x1bd6da7092c4620f107403801920b104a02400f206102c015c082020,57,0xf7d0f5e31a097993ee2d4a1748361860321aa389c28404f50a183c5071a8ed609c2279c4f3177e2f405cb4b9f173d2e765ce43468fb422845f782df0d291a126298c548d4312683500aa5921b08fe10187d58f2c31286254c4b8d4122fe4cac69e98a40176207c52c0b5f⟩,
⟨961,0x6b1c4960d506482c4120057,56,0x2e7a5c2831681320c0631a005815cc19d23e647da0dab16be39e8af48d4f1aca62b06b498b60782366873c18a40f7602ec56c08701f5634a4c5318a91a8624d040f8d402a9659d000d0f2c312845fc995847f080c6254c4b98aa2c904a4039912ed25d6012469e8d41⟩,
⟨2160,0x36fdaf312583c01900b105082400ae040,40,0x10ae0e940428603046a024831f846b019c35947540ae10fb60194c4f8be916002c0469498a63152350c49a081f003462508bf932b0e645bc8c5e8c0425da11fc2031895312e59d06a08d3d⟩,
⟨2776,0x10007f83e41e80f207803a01b40d806002e816209904a0240114087,21,0x16b12806527cb48916127ce4fa0879902e21aa3dec7d5121330105f78c3a187330f04bdca9492f9⟩,
⟨3482,0x1b23d63892c1e00d50588240102057,55,0xaa80470bbe046411b006e006517d21ee43ee146a1cbe2b6078d164916da301475398a63152350c40f8d402a960068796189422fe4cac948073225d65bc8b9f97502f2e5e90c5e8c0425da11fc2031895312e59d06a08d3d10e00f0475d96481a680124c550f20⟩,
⟨3482,0xd63892c1e00d50588240102057,52,0xb411ac60080651cd62fa43dc87dc1d42397c56c16491e343a805b08b5f1bf035946cd0f201a526298c548d43103e3500aa5801a1e5862508bf932b25204bacba818bd18084bb423f8406312a625cb3a0d411a7a21c01e08ebb2c9034d002498aa⟩,
⟨3499,0x1b230b80520220080038815c0920410180080022005,10,0x155008e177c08c82360c1e01b823280328d34⟩,
⟨4020,0x1b230b805202200f207803601900be04c821c10007802b810406c0300140080022005,10,0x739842b0fb83a405f48dab1d4e34d0c548d43⟩,
⟨4021,0x496110058828410006102b8124082011,17,0x6030c7e02c023580ce180224d000d1894312a625c8bf932b25da4bac69e8d41⟩,
⟨4020,0xd63892c1f20f207803201620a1040015c082011,38,0x750842b0fb82fa47da8df51aca3ed07798d341a5262a46a1881f1a8000687961894312a625c8bf932b2de45d40bcb88c20d1a24d0399173f317a301097698aa08fe59d06a08d3d⟩,
⟨2160,0x6b1c4960f006a82c4120057,35,0x2fa47da88e51aca3a807540c051f68366843817a42f2e5cfcb7918bd180834a4c548d43126859d023f8406312a625cc550ebb2c9034d097692eb009234f46a083c1⟩,
⟨3077,0x69bb3a024b08802a012005001800a0040008,15,0xe94301878b0108021411a8092152a0068c4a117f26561018c4a9897⟩,
⟨3482,0xcff67404622210a003d01b40c005d02e01620a8050826c13209704a010406e028,21,0x79427d021b49380692266219a4a70132c0cae40a881489341e586250c4a989722fe1cc8bf209a8⟩,
⟨4020,0x1ac8d4de7f73a024b0e705001a00c606002c414208e027010406e01e,18,0x444149f112632a0349133b0c5e195c301932b126829d0aa598a631522a5439909a8⟩,
⟨3482,0x3757ac8ce8092c4622210fe07382000f407883601a00b805882a014209904a013806e028,40,0x2666525078a8794154e21b4349132c0cd219fc7da0fa31f5e43546cd09a8126859d0c500a742a962a547961894312a625c8bf932b0e644bac3d498a63152629005d973f317a5f78bf207db⟩,
⟨4020,0x33a024b110887436c11c07c83601aa0cd05b829814209402080d803c011,20,0x2b4a49eca880d9012f40ccc042062f01da195c301801a1e586250c4a989722fe4cac3991649⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨3482,0x36fdb23d7a6b2358f9d012584001f20f106c03541620a104c8240092028,62,0xb0e14002d225440ad2927b26644cb033f8fb41f5e3eb486a902a0f343668656846a19d23014a1698352fc86038bef187430e661e0771952c2d70592497c8ef32a9659d0796164825201ea473d87bb314c62a4032840600346250b860c680d4e5bc8c5e98b60e6445fc9958934312a625cc5200bb⟩,
⟨4020,0xd63892c1aa0b104802040c0057,85,0xfaf195047dc86a8d970cae60d8bed04e90a0219a49420bb50d2438a070b0aac1454292081512f413da53bc4cf8ce92c3c31b06568cb000aa3c68b2500b918482dd03530c0614b036986cd0c680d4e5e90b9f96f2317a62d86b30de81a5224d06a016741e584a4039912ed25d6012469e87a9314839ec3dd98a61d76592069a006517d202ec438081f078262a46a1840600346250c4a98971a8245fc9958f20⟩,
⟨4051,0x3757ac8ce8092c2000f106a82c414209003e0184092028,30,0xc3f95562c1e50b4999133118d0301406706a72c945bc878a98bd314c62a449a154b0e64629005d8065003462508bf932b08d61018c4a9897⟩,
⟨4052,0x22110483d01b00d504a010404802000e8044010005,9,0x127b175c364001d0333010818bc0769707⟩,
⟨4020,0x6b1c4960d50588240102057,61,0x160f24dc4ccc30c8fd41e285bb4b790c05310050b4c3a18732a520520b5b8e7a2c924be4c560d691fa65d302358c0102e42d805af8fb41e4034a449a0d402a9659d090d92901a7a1cc802487a91cf01eecc53047f00ca2fa405d8870103e0f04c548d43080c0068c4a1895312e35048bf932b⟩,
⟨3482,0xdd5edfb647af4d646b1f3a026612583e41e20d806a82c4142099048012407e028,25,0xf0708da01fc11a80840c0619c478d16c71b3424d039907a9314c62a4032840600346250c4a989722fe4cacb7918bd⟩,
⟨3482,0x6eaf58e24b06a82c4120057,44,0x155828e03498c2414b036986cd099f1acc37a034686a41f6a5e90b9f96f2317a34a449a0d402ce81018c4a98971d76592069a073225da4bac0248d3d1a821ea43dd98a617d202ec438081f078262a46a18fb4⟩,
⟨73,0x358e24b06a82c4120057,54,0x6360cb01e323c5065b8d2a133e029c09906cb0d1a180cbbe973d2e0e02c0b7796f02dda5bc82358c011f6a3594c5b0d9a1f682fa405d87a910e00f0497592ed0e64012469498a63152350c49a081f1a7a59d000d189422fe4cac90d8406312a625c6a098aa⟩,
⟨961,0x36479d006402e816209903c81c40ae04001d00a0022005,9,0xc0201b81ee45f48ae10f3e6298c548d43⟩,
⟨961,0x358e24b07802c4120057,38,0x5f48dab0d7e2dac21a0b8b07823bb002f0d3a25da3a9c69f98a91a8624d040f8d3d152a552c00d189422fe4cac2031895312e5bc8b9f97502f2e62f4c5b1636009259d06a08d42⟩,
⟨94,0x358e24b0588280120057,11,0x34ec02f0d3a080c6254c4b8d41009202ec1e0881f⟩,
⟨2160,0xd63e6881f20e806d03601ac0d406482841360990408184082011,28,0x253002a886a861920604cd0883963030e654a4b6c18812fbc3c54a8b8ee116c03c8000d18b62c6c3eac7961894312a45fc77992f9⟩,
⟨3386,0xd91892c1f20f10700350162080030815c0a0011,51,0x58c0b6618732c143b8ca9496c62db03c5463400a70264180c6c803b10d8c02482df0d421a8059d000d1894312a625c8bf932b2de45c30bc018a41de64be469e95e617d22cb805d86a4171610d06a087a9103e6298c548d432e7e62f4c5b0934⟩,
⟨2160,0x1ac712583e41e20d405882840ae011,46,0xc1396331f285b306568c6808f211cc2388d3a133e1a3443815e612683500b9f98bd316c10d0c520fab17d22cb86b312ed1a0c342469496362ce835083d498a60176207cc548d431e586250c4a98971a8245fc9958d3d⟩,
⟨73,0x1ac712582c4120057,50,0x6580c4a08e61b0c4cf8671016019dc78c068d0d48180c3530b5f0c5a349c77608701acc4bb402f043417161ea41e097802e7e62f4c5b16361a0c01246948d091a846298c548d431268207c69e9674003462508bf932b080c6254c4b8d41⟩,
⟨94,0x8843340da06c03541920ba05c02c41520a004d8264120087,25,0xf6a265845848d113e827de43cc83f91b32d2c56a8acc959d22143e30a278faa2092592089f117f252060a496d97c3⟩,
⟨961,0x34d99d012585041e00900390124060020,16,0x8d8012075196ef317a5cf0b9f847f00ca101800d1894312a625c8bf932b⟩,
⟨2160,0x46022110e84001f20f206d03601700a9,3,0x5490a341878⟩,
⟨2862,0xdd5892c1aa0b10500240102057,66,0x51f89ed1c4e267c9420c4a2c942dd05b98c020d4c29606168e641ce032c0635046c08d41a9c02417a42de462f449a047f1d2002ec3ef84340f3e2a549480ebb1a6801945f5805e2fbe101800d08701e405f68bec90e81f543cb0c4a1895312e45fc96d932b2a9634f4b2414420fb86290c540049103e59d06a08d40⟩,
⟨2862,0x92c1aa0b10500240102057,42,0x35f8eeb1d462cb84380f2008fe1f7cb2412db07822fac02f17df2fb25f688740faa28841f70796189422fe59d06a00d3d265610d03cf954b152a1018c4a98970176207cc5218a80092350449a0d34⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨94,0x4960d50588280120057,52,0x2de408f4c5e846c1ad23990a338a5812c61a783468b2e078201945f5805e2fbe5f68bec90e81a6834a449a0d402ce8006805d8a731cf03a4023f94421f541f70796189422fe4cac69e84340f3e6290c5400492a962a5440f8406312a625c6a09648⟩,
⟨2862,0x1a3ece803e41e00da06c03541920c005d02e01620a9050826c13209004081c8082020,51,0x3ac0b9f8ea30d2422a4436933310c851e0acc866927d04440885132c0cae43ccc13988030ba26a0814902e30ec61d04ce90d52a522b607bd914230045f90bef1451260424d090d847f080c3ea87961894312a625c8bf989f2c904a407901649⟩,
⟨3386,0x3757a3e0a003e41e00e806d03601aa0c005d02e01620a904c8240114087040815c082020,22,0x34904e213dc26a0286099d21aa3de8bef0aca30f03c68a948ad812683ea8b2412901e405924b9998bd⟩,
⟨3386,0xdd5892c1f20d50588240102057,45,0x169b28c2517c69d0e7008d80120b7918bd1e5811fc7480ebb2c90019400d189422fe0f045f58b2e00bc51083ef8a730fb859d06a00d3d265610d03cf954b152a1018c4a98970176207cc5218a80092350449a0d34⟩,
⟨2776,0x92c1f20d50588240102057,46,0xb790f19047a2b605b6846c1dbc3a8c69d006517d62cb8b248ef31a683500b3a001a1e5862508bf932b243611fc05d8a730fbe51083ee04340f3e6290c5400492a962a5440f8406312a625c6a09648252034f402f0f20⟩,
⟨2862,0x33a024b11883fc1fa0e806c03541920b8054826402200f,16,0x304e442897f1599075843547bd97de1f543cb0c4a1895312e45fc9959290⟩,
⟨3386,0x33a024b0e403fc1fa0e806c035419209904b822002200f,10,0xacc910a075840c07961894312a625c8bf932b⟩,
⟨3387,0x6eaf3a024b07c03c01d00d806a83241700a904c82040f0072035010402200f,31,0x5a70ace907f221407707c618002fb85f6486a8d3a30522cb878d0b7116da3adc732001d003411fc7d50f2c31286254c4b917f2656592094803c8⟩,
⟨2862,0xdd5e7404960f807803a01b00d506483001700a904c82040e406a02080c002200f,34,0xb4d959d20fe44280ee0f8c30005f70bec90d51a7460a45970f1a1ce02dd03530b6b1a760f2000e801a08fe3ea87961894312a625c8bf932b08684a4075d9648⟩,
⟨2862,0xdd5e8fb3a024b07c03c01d00d806a83241800b805882a413208103901a8082011,36,0x10da1a48432066927d0195c87989a8205240b84ce90d522846008bef0f9919d2024859709342ce800687d50f2c31286254c4b917f2656627c21a164825205bc8b9f98bd⟩,
⟨2862,0x1babd3667404960f807803601aa0c906002c415209904081c8082011,18,0x75b86bf2d383998a25944a165c11fc7480a73152a552ca2104341d765920b9f98bd⟩,
⟨2862,0x6eac4960d50588240102057,63,0x4a10bed0e2721aa28fc81509ed29de267c625164a16e82dcc60106a614b030b47320e70196011b02350c6a00901a9c0328beb165c5e90b7918bd1268350000d047f1d2002ec3ef94421f541f70796189422fe4cac21a079f314862a0024954b152a207c2031895312e35049480d3d1d76592069a0ad8⟩,
⟨2776,0x4960d50588240102057,19,0x2dac7758ea3165c2b6069a047f080c6254c4b80bb0f3e6290c5400492a962a546a0881f⟩,
⟨2862,0x69b33a024b0a003e41e40d8050826412808002080c0050020,17,0x17d921aa519c815042b133c1a3446114421f541f707961894312a625c8bf932b⟩,
⟨3386,0x6b1b34424b10483e41d00d5064828413207102080e806002400f804401e00c,16,0x18d44190439933206a4213830c83a50c4c3cb0c4a189522fe4cacc5218a8⟩,
⟨3386,0x6b1b3a024b10484401f20e806c03541920c005482841320710280104060011,40,0x20fe0770b4b159226023e6493d97de2fb45f6486a90291b20195c0560d3a079001a40310092047a2a54b3a001d00345108c5218a81f543cb0c4a1895312e45fc99584342c904a40b249707⟩,
⟨2862,0xd6367404960f907803601aa0c005082641200800390104060028,41,0x10292658435483597e42fbc31a87cc847219d234e876f0ea317d65bbcc5e83c12e785ce8b9f8b2e2c923bccaa5967408fe51087d507dc314862a0796189422fe4cac21a0406312a625cb241290⟩,
⟨3386,0xdebea6b3a024b07c03c81e00d805082641200800390104060028,28,0x9011b00328beb28a639e875b8e6414b010ac34f068d11845cfcb79001a1e5862508bf932b08fe3a403ee18a408681018c4a9897⟩,
⟨3387,0x68fb3a017809b049813209704382000f205702080a001e006,13,0xa380386253c26b84db13da19a44ce8657205440a42860a58⟩,
⟨3482,0xd1f67402f013609303a01b00d506482e015209904382000f205702080a001e006,17,0x169620fe56740ee110a1f18609cc0017de2fb85f6486a8d3b07903ea8b241290⟩,
⟨94,0x24b06a82c4120057,69,0xb6a25fc27b4c13899d1f2e45086350caf1f3211c823a0ce901243668a298beb2dde5e80b96971a07825cf0b9d97390d7e39e87758ea31d7462f469d0b2e15b0017894816481a6824d06a01674003a006890d847f1d2002ec53987df28843ea83ee0f2c312845fc9958d3d08681e7cc5218a80092552c54a881f080c6254c4b8d41⟩,
⟨2776,0x11804001f20da06c03581a80b8,3,0x54b4b1a9878⟩,
⟨2862,0x2000f907803801b40d806b03501920b80548264120087,18,0xad095ca2a4a432c885110e303461d0c1296302c62441c7bd983b2a2e51447d50ad8⟩,
⟨2862,0x92c22010007c82c4120057,41,0xea708d83594024013a00ca2fac59712ed1ecc2b606948d4212683500b3a001a017651087d507dc1e5862508bf932b1a7a10d03cf98a431500124aa58a95103e1018c4a98971a82342002f0d09⟩,
⟨2862,0x37ae24b07c82c4120057,50,0x753846c1aca012009d006517d64bb4a28897e12c840a85660ad5133c1a903468f20165c5cfcb790d2912683500b3a001a01761f7c7d507dc1e5862508bf932b1a7a10d03cf98a431500124aa58a95103e1018c4a98971a82342002f0d09⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2862,0x24b07c82c4120057,54,0x2408dc08d8019478a0f191cbe2fb0a24968e2d1e5164b6a16cb2d942b60b1a987825b64bb46020ea3317a2cb869a0d42126834f46a01674003462508bf932b243611fc05d94420fb810d03cf98a431500124aa58a95103e1018c4a98971a82342002f0d09⟩,
⟨3386,0x3757af3cd107f03340f307803681b00c005d028013609904402040f205a02080c0040011,25,0xdb4067840a49cf008401da4cb030c8f111aca3c687538b7416e61a985b58b5f00343cb0c4a189522fe5c30c5e8f20⟩,
⟨3386,0x6eac4960b10500240102057,61,0xdb4067840a49cf008401da4cb030c8f111e3435945b88b6c16da37dc7760e641a745f7cbec9635310843a096d8d291a8424d06a01674003411fc74800bb0fbe51087d507dc1e5862508bf932b1a7a10d03cf98a431500124aa58a95103e1018c4a98971a82342002f0d09165c5c30c5e8f20⟩,
⟨3482,0x6c875e60f807803801b408103801a80b4041,4,0x16be35947320ea7⟩,
⟨3386,0x375624b0588240102057,28,0x1dd835945b58df71b344bb469d0d291a7a59d023f8406312a625c74800bb0f3e6290c5400492a962a546a0881f1a1001786848b2e⟩,
⟨3386,0x1bab12582c4120057,52,0x25da43a06b297d91bee4aa47760e6420542b3056a8a58133c1a9034f068d1a745cfcc5e8d291a8424d06a0167408fe3a4005d87df28843ea83ee0f2c312845fc9958d3d08681e7cc5218a80092552c54a881f080c6254c4b8d411a1001786848b2e⟩,
⟨3499,0x358d9d012588242200e807083601ac0d406483001620a904c81c4082011,48,0x29de3630954835201584cfc1d483a700c44fa03ad0092047a43cc23a1084206032bcb09111120cc24d054a801a08685c1cc0f98292fb25b30b1a92db2a9659d0c0017dc21d04bb47d50f2c31286254c4b917f26565108c5218a8⟩,
⟨3387,0x1a6cd1f674036c1780b804d824c11008703cc1740a604c821c0f207603881a00ce05702801040600280100058022005,15,0x1340334898e0f0a070869d88db01240074a2107dc129e28e05b58a58⟩,
⟨73,0x12582c4120057,97,0xf192d2027646e3899f18d432bc23d047208e834ec71085071a4c358071a8a6f1e282d2c51c0a27281a397c6d597df30125b30bec963530aa2facb7797942f405e94b73172d2f645c6887412db07825cf0b9d973a2e725cfc97686bf16d629606fb8d6d1cf630107758ea3316c62f069d0b2e1a10017821a0faa28841f7c3cf8a7301761f7074818a43150012423f8406243634d06948d091a8424d040f8d3d1a802a54aa5967400343cb0c4a1895312e35048bf932b⟩,
⟨94,0xdd5eb235379fe125888443a0f907b83941b00d505d02e01500a404a02040e205c0248104050005,18,0x3ca148b02d806549380bfc18d0536ca7792842a283c5478d0b6c16da5d74c5e9649⟩,
⟨961,0x375624b07c8354162081030015c07c038,65,0x14db25dc54509ac88b326e636bc6cd8ea700bc364093f93f52b585a44b56946817d25f68bec8f681ecc40647ba901a20ae592497c8ef31a68350849a0d402ce8628000d07cf0f9c1e983da0a742a962a54c5318a91a863e907961894312a625c8bf932b081211f86a098a831481f40024881f2c904a4069e8f20⟩,
⟨2862,0x358e24b07c03c01b40d806a83241740b1050026412208704081c40c0041,26,0xa3c15562b3a54cc8e4188030ba49f07ec8f661f786144c2918551bb6591492c164a1b4c2dc45b5932b1f4862ac9480f20⟩,
⟨2862,0xdd5eb1c4960f807803681b00d506482e81620a004c824410e08103501800b4041,29,0x14782aac5674a9991c83100617493e0fd91ecc3ef0c28985230aa376cb22964a1e2a49605b98d9a1cc82cb89958fa4315462ac9480f20⟩,
⟨3386,0x19d012584001fe0fd07083601aa0c805c0264122060,29,0x136b2aac4cb0ad6939e2b2c5f7c6ef0dbb2fb26210c2a981f20a643a07b3154b2ce83e907961894312a625c8bf932b081211f8b251645⟩,
⟨3387,0xdebe7f84620fd06e03681b00bc05d02c41500a004d826412809104381c40d00570248104050005,19,0x1e501a811c800d201888cd8054265831a07b58fd92fd45f90bef0d431f4862903e81750⟩,
⟨3387,0x375624b07c03541620a804081c40c0057,53,0x16262bfa37786ed8dbb30aa34eca7792f42a6634e8b228f1a1b4c30805b88b6d16d6628000d18ab252062f47900be9165c62a0c52040908fc1ed03d307cf14e8629854a8f2c31286254c4b917f265659d0aa58d411a8034f469487d00092207cc548d43⟩,
⟨961,0x375624b06a82c4150081030015c07c038,63,0x4e7832b8db409ea1430270094f149027b43cd12f41a74591478d0f1516e82dcc6060c2d1b3439907358ea71a761f6c7d218aa31565920b9997a4317a3c805f48b2e078262a0c52040908fc1ed03d307cf14e8629854a8f2c31286254c4b917f265659d0aa58d411a8034f469487d00092207cc548d43⟩,
⟨3499,0x67404960d805882a4132091,16,0x2fb64588874123d24784bccaa58fa41e586250c4a989722fe4cac204847e⟩,
⟨1754,0x6eac4960d505882040ae021,17,0x3c10dbe1b6837807a614e8552c54a98a63152350c40f8dab009235006a08d3d⟩,
⟨4020,0x1babd646a6f34424b0f004001f20e106e83541880a004c8244082020,21,0x8b066603b4553861918d03c549b98dbc20a6383000d0f2c312862548bf932b2e1862f497c8d90⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨94,0x6eac4960f906a82c4102057,72,0x18d04a105f78f15033e2d806008d651f682ed471e0e6b1d4e01786c8127f2b584fd4b4896ad17d2614872f97da2fb23da07b310191eea406882b964925f234a4b3a18a000341f3c3d307b414e8552c54a98a63152350c7d20f2c31286254c4b917f2656102423f18aa315662a0c5207d0103e36ac0248d401a8259209480d3d2ea062f479006da⟩,
⟨3576,0xd90ebcc4960f8078036813208103501840b4041,3,0x36686fc0e0c⟩,
⟨94,0x375624b06a82c4102057,55,0x36d09cf10290cae19a43cd12f41a743c68b2283c116e81a9852c0d9a1cc834ec5970df800bc1b687900d29126859d03e787ce0f4c1ed053a154b152a6298c548d431f483cb0c4a1895312e45fc995840908fc62a8c5598a831481f4040f8dab009235006a08d3d⟩,
⟨961,0x1babd4d88c01f20f006d03601aa0c9054028013209104382000c005702080e8060028,35,0x1e2c439889711c02b0065c0cbf18d03c686568ea724ac33a4b6d0ed8202436a882a1528203257a8c5318a91a863e90c54164825205e5cbdc18bd25f25924c149878⟩,
⟨1754,0xdd5eb2353610007c83841b40d806a82e814009b04c824410e0800388180092030,20,0x20a656b04678bf02d2231a0b568e5f1b783da080d129025f25924bec905730a43dd4b240fa4⟩,
⟨1754,0x6eaf591a9b12583e41c20da06c03541800ba054028013209104382000e20600248104060028,34,0x65808cc1e2e31a094195102a50397c46a0bf90f34267ca9e8f1511523c68b47168f0db46298c5492902c925f64bed105730f63dd4b2418781ecc4be47d2132b⟩,
⟨2862,0xdd583f01000710340134092030,2,0x4678bf0⟩,
⟨3387,0x6eaf591a9b12588b044822107e03e41ee0dd06d03541800ba058829013208003881a00c0049,17,0xbf911a854f478d099f2a282878a6f92ee26b24dbc6340b2e1e2a24d097c987b⟩,
⟨3387,0x6eaf6a1b23d646a6c49610007c83681b00d506002e81620a8050026411008704001c40d006002480e8050005,35,0x1e2c44f016c11b62fc00ca8c682c0c34ec6c8127f2b584fd471e96912d5a3da080d18a6315224d0948175d2f2e62f4b248f752c903d9897c932b2fb25f68bee9057⟩,
⟨2862,0xdd5ec8c49610107e03e41c00d506402c40e2057,76,0x1432267c7a60c6b2b625848b4413971f8a4e38a6f92ee1f8e4d64996136f24fe4fd4b5095a51c503d9c63401a52db42cb878a95761a8424d000d07cf0f9c62909480e7b1d760178b2497da2fba415cbf697e131183dd4b2418231ecc4be4b3a0d401f48102423f0d3d1e586250c4a989722fe4cac60f0be90fa01ed00248a742a962a546a098a63152350c40f8d34⟩,
⟨3576,0x1b2304001fc0e40710350134092030,3,0x23385f80c1e⟩,
⟨4020,0x7b839c1b00a004f8264122087,3,0x3f78ae21418⟩,
⟨1754,0xdd5892c1f20d505881c40c0057,68,0x1fbc5708a0b0f671f684cb0b489222250831a06fc0f1a2db82cb869d8c1e1aca1b68694801a0f9c62a8c540e7b1d7634d03da1649227c4a40bec97da20ae5f847ba964817d20f047b312f91f4801786d598a4081211f83d307cf14e8552cc530f2c31286254c4b917f265659d054a8d411a8034f449a07d00092207cc548d43⟩,
⟨2862,0x1bd7d6467f82000f907083681b00d505d02c41500a004d826412208703e8180050005,39,0x588c7e28fda1f8e5388a6f932c25dc4dcca41127f0f2856b09fa816b2d2231a0b568dbc1ed0406849a18a40fa04a40b248f661ee44be4bec97da2fba415cbf697e130a43dd4b240fa4⟩,
⟨3387,0x37afac8cff099849619006803301620a8050024411008703f81f4050005,11,0x42d48e40fcb0f2858480b58f1718d024d0c5207d0⟩,
⟨2862,0x1babd6467f84960fc07c83841b40d806a82e81620a805002641220870300104050005,41,0x137e267a52744c610821bb45440b489605250634ec81512650f34267ca9e88a91e345a3c5970f15265624d03e718a631524a40c5e96491ee44be4bed181030a461ec7ba96481f486024bec9057⟩,
⟨961,0x6eac4960f906a82c40c0057,49,0x15ac2b2c36f080d10532d1c2cb86f40ea70db40f0449a18a000341f3c3d30a74152a6298c548d43315062903e8081f1b564a4002f18521eea5920c0f8f6625f259d06a00fa4081211f80248d3d1e586250c4a989722fe552c6a0932b⟩,
⟨1754,0x23010003f01f20f007003601aa0c90600280132087,10,0xb6d15762a504064af5164825204be4b249878⟩,
⟨2862,0xdd5892c2000fc07c8354162057,69,0x19f17ec2ed478d0e3c1cbe4130814101a003462ac948175030f06024bec90571cd637d43da18a831482b5445d899f20541e68452973f317a24d03d3005e1b563c546008be90db43830c460f752c903d9897c96741f48102423f07ce0f9e29d0aa598a6152a3cb0c4a1895312e35048bf932b1a8034f43e80049103e62a46a183c1⟩,
⟨1754,0x6eac4960fc07c8354162057,74,0x85a8ce92390067c8b00bb52100397c71e098c12d83d9c4b816da2aec2cb86008be90db400683e718ab2ea059247b30f7225f262307ba96741f486024bec9057081211f87060e6b1bea1f3c3da18a831481f40b240ad5117640a83cd08a507825cfcc5e89340f4c29d0aa58a9500bc207cc5318a91a8636ac0248d401e586250c4a98971a8245fc9958d3d⟩,
⟨2862,0x1babd3684001fa0f907003681b00d505f02e816e0a004d826411008704001840ae020,24,0xd8631a0695128418023c68a880be920983da080c98a91a866290b2412902f0062f4b248f6625f25f64bed1057⟩,
⟨961,0x375624b07c8354162057,60,0x25085440634098c0264420030188880ce2225c78d16dc165c1b68815079a15aa229445d86f01c180f04c0497da2fb2415cb2489342ce800683d30a742a962a54c5318a91a863e907961894312a625c8bf932b081211f8c5207d00fb636ac0248d401a82207c9480d3d2e185cfcc5e805e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1754,0x3c01c80c804001c20d806a8324140091046022010e060,6,0x8840fd22b5442d46ed9258⟩,
⟨2862,0x3757ac707e03e01000710350134092030,3,0x233c5f80c20⟩,
⟨1754,0x37579fe08003f01f00f007083681b00d505d02e01620a8050026c13209104382000d406002b8104050005,29,0xa2714b030b47320e6b165c2fa436d11c80f2805ac6340dbb30aa60a47b90f663152350c49a0fa4315662a0c5207d02c905e90c5e8f15⟩,
⟨3387,0x1babd3767401f80e106c03001720a804c824410e08002080c005001b,23,0x5fac8ee97d9273c3dac8148fc70cae22a42eb0ad50f3422b834992f414ca3e90204847e2e7e62f45538f15⟩,
⟨4021,0x2240f006683200e106f03681b00d506802e814009b04c824410e060,5,0xfda265858149b98dda⟩,
⟨1754,0xdd5892c1f80e106a82c40c0057,63,0x289c52c0c2d1cc839ac5970c6817d2497892c0fb52d025f7cabc17db2fb26238c2a86da1ee443a07b30d3b0b7c24d0b3a18a000341f3c3e707a60f6829d0aa58a95314c62a46a18fa41e586250c4a989722fe4cac204847e315662a0c5207d0103e36ac0248d401a8234f4b2417a4317a01781e08f15⟩,
⟨1754,0x6eac4960fc06a82c40c0057,30,0x5138e4f1d4e29606b28da60db43c5469a0d292ce81f3c3d307b414e8552c54a8d41314c62a46a198aa315062903e80049103e5e90c5e83c1⟩,
⟨3386,0x24b08003f41c20d505c02c40c0057,47,0x1f50a07948b1e9855589c995ad2d424e08acb0d3a23e8498092c0dde1bb636ecc421855309e608cc0f90531ecc3508c5318a91a86207caa596741f483cb0c4a1895312e45fc995840908fc36ac0248d401a8234f4b251645⟩,
⟨4021,0x10007e83c01c20da06c03541920bc05d02c414009b04c824410e060,17,0x14782aac56748e4188030ba49f07ec8fbc30a26148c2a8ddb24b04a40b251645⟩,
⟨4051,0xcff67404962310a003701b00c005e02c41500a004c825011008002080e0050021,22,0x3ca086d239022b88cd85d62658195c7b597ea2fc85f782df09342a9659d07961894312a625c8bf932b⟩,
⟨4051,0xdd5892c2000e106a82c40c0057,50,0xad695962aac36ec93f988430aa607c7e98fb50d1a1e6897a153314ca34e849a167431401f3c3e707a614e8552c54a98a63152350c40f8fa41e586250c4a989722fe4cac204847e1b5601246a00d41252034f4b9f98bd00bc5928b2286da⟩,
⟨4616,0xcc83f41c20da06c03541920ba05c02a014009b04c824410e060,28,0x29be40a89778f5026d6373c9960fde282c5650867169120a84c0492c164a2c8a3dc8b241053309e61547b30fa42fb45f74bef97d9⟩,
⟨4621,0x358fa6e0b803e015008003f81c40d404d02480e8060028,7,0x1e2c43988a111b4236c5f80c20⟩,
⟨5040,0x6b1c2f00f807903c01000700350168092041,8,0x181828f052c0c2d1cc839ac75398ab⟩,
⟨4616,0xdd5892c1c20d505c02c40c0057,62,0x5f908d2195a4e589960dda24444978634120d18404ec05f492082fbe5f64c2a913e21d03d9869489342ce81f3c3d307b414e8552c54a98a63152350c7d20f2c31286254c4b917f2656102423f18a831481f4040f8dab009235006a09648252034f4bcb97a4317a01781e096451e345a407e986da⟩,
⟨4051,0x6eac4960e106a82c40c0057,38,0x27a860309c017304a688ae13dc26e4346879a25e829949040f1a2d203f4c2df09340f9c1e9853a154b152a6298c548d430fb636ac0248d401a8234f440f97332e7e62f402f06da⟩,
⟨1754,0x375624b06a82c40c0057,74,0x63708db18d032f49420cad2fb43d407b590290cae175870b0e280d2622b871a8aac17d2294c6940c021c9e3a9c5a08a581aca36987e9964a0db416f869489341a8059d03e787ce0f4c3e907961894312a625c8bf932b081211f8c5518a831481f409480d3d1cf63aecb240d340f68012453a154b152a3504c5318a91a86207cb9f97972f4862f402f03c1⟩,
⟨94,0x1bab1258354162057,37,0x78b0cbc21b430186930c5a296073208bb0de037d436d03c100bc5cfcc5e89340f9e1f383d307b414e8552c54a98a63152350cc5598a831481f4040f8dab009235006a08d3d⟩,
⟨961,0x37520fc07c83841b40d806a83001740b1050026c13208804382040e2041,25,0x135926e649cc93f93f52b58536cb4895142d5a3c387b4101a16d82db479012902c923dd4b240f6625f25f64bee9057⟩,
⟨1754,0x8003f01f20e106d03601aa0c005d02c414009b04c824410e060,34,0x8ee94e229be588c93810291f8e3f689ac932c26e649fc9fa95ac2d225ab47b40dbc20344a40b248f661ee44be4bec97da2fba415cbf697e130a43dd4b240fa4⟩,
⟨3573,0x6eab58e23007c8368192091044021c0c0028,3,0x36a83f098b6⟩,
⟨4051,0x37520fe07e02000fc071034014009a030,5,0x8da19085e5c7870f19⟩,
⟨4616,0x6ea41f80c004001fc0e2068033815c0a004902080c0050005,20,0x156a225c0cf81ce114c5cf8ba607612f645c6878a17962f265e44bcb88db1a6039145da801d⟩,
⟨4621,0xdd4ed3b6420fe07e0300100071034015c09a04902080c0050005,8,0x1e285e5c0b788c61c4448207e98bf0⟩,
⟨5335,0x1ba907f03f00fc0710340194088024,3,0x1d207870f19⟩,
⟨6288,0xd3705c015008003f81c40d006502800e8060028,5,0x78b10ea228446d08db⟩,
⟨6334,0x1ac8d4d892c43a0fa07382641220870388144092006,10,0xee1082205442a07e594ef195a2fec5f90fa4⟩,
⟨961,0x4960fc07c8354162057,72,0x2f2e3c50c48016f317c535c0cb814a1c4e5a449418c68241a30985f48df52a7a5a3c36d03c130f65f68bec8f661eea415cb2492f91268007400d07ce0f4c3e907961894312a625c8bf932b081211f875e0dab1a8059209480c04315459d073d18ac0f6837dc751805e315662a0c5207d01a681f3c024881f14e8552cc5318a91a862a546a08d3d⟩,
⟨1754,0xda767fb3a023107e03601a00c906002c41500990488228100079038815c082028,31,0x22b84368b6a0cd21e504f6865723901e687b58fbd228e5f78c5318a91a8624d07d20f2c31286254c4b840908fc62ac75e18a831481f4069a0a58⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3573,0x92c2000fc06a8324162057,60,0x1b763f68be897db2fb8195c86e86262060186488413732b54376cc2a98290db44960c5007ce1f483cb0c4a1895312e45fc995840908fc36ac6a00c04315459d073d18ac0f6837dc7518d341a7a2de43e787a614e8552c54a98a63152350c6a08eeb07820178c5598a831481f40024881f⟩,
⟨3573,0x49610007e0354162057,70,0x6e4125e2fbe31a0bef17d916763dac2e686570c06175835108b1154e5cf8bd60f142f465e7cbd20b4018182fa46fa85be1a5224d06a007ce0f683e907961894312a625c8bf932b081211f875e1648316c3010c5516741bee3a8c69a0d3d16f21f3c52c0eeb07820178c5598a831481f403d3004914e8552c54a98a63152350c40f8d41⟩,
⟨1754,0x4960fc06a8324162057,64,0x2fa23f68bed97dc0cae437431310300c324420b0293732b543768b409578311c6154c1486da24b062803e70fa41e586250c4a989722fe4cac204847e1b56350060218aa2ce839e8c5607b41bee3a8c69a0d3d16f21f3c3d30a742a962a54c5318a91a86350477583c100bc62acc5418a40fa0012440f8df5⟩,
⟨961,0x24b07e0354162057,72,0x2506591c7138c682fb42a6c59d8f6b0b9a195c30185d60d4422c4553973e2f583c50bd1979f2f482d006060be90db429607758b79078216f869489341a801f383d30fa41e586250c4a989722fe4cac204847e1d78592094818b61d4634d060207cf315462acb3a0d3d1cf462b002f18a831481f403da004914e8552c54a8d41314c62a46a1881f⟩,
⟨1754,0x24b07c8354162057,26,0x69d168e25f23010c5516741bee3a8c02f18ab315062903e80d340f9e012440f8a742a966298c548d43152a350469e83c1⟩,
⟨3386,0x69bb3fd9d011883601a00c906002c415009904882281000710268104070028,25,0x173c068e22b8439886d028a19a43ca065723900e103cd0f6b1f7a451cbef093400343e907961894312a625c204847e⟩,
⟨3386,0x6d3b3fd9d007a03701b00d506803241800b1054026412208a04001e40e206802b8134082028,24,0x2f421d0c51c0c82029438d47138bae260249fc69d18a63152350c00d1894312a625cc5598a831481f409480a58⟩,
⟨3386,0x369d9fece803f41c20da06c03541920ba05882a013609904882000f2071034015c082028,22,0x93f8fd92b3231a069d12581e586250c4a989722fe1f38c5318a91a86102423f18a40fa04a40b251645⟩,
⟨3573,0xda76c842e014804001c40d00580268124060005,6,0x5e18e2211b606784630bf0⟩,
⟨94,0x1258354162057,85,0x8970f162b0043a8ce50e86624069a814a1c6a3c647138d972d2056945d70dda1b7649fcc2a8fd924bc31a06fa974d2f285ec8bd0979e2f482d006060be91a7439407758b790db45914b2503c11bee39e86020ea3315862d802f12902c9034a449a1674314000687961894312a625c8bf932b0f9e1e983da0a742a962a54c5318a91a86102423f18aa31563af0c5418a40fa0207c69a0dab009235006a08d3d⟩,
⟨961,0x21d0c803f01f20f007083681b00d405d02e01620a8050026c132091043815c082028,35,0x42d48e40fcf267e26284be902a0f344960454941b2d1e3d9c56c09340f9c6298c548d43316c58d8c5418a40fa0616cb5396b02d945b2ca7316351ecc3e906a11809⟩,
⟨961,0x12583f0162057,52,0x146c296072c0eec07825f44bee17d92c6a43a07b30d3b16d83c542df09340f9c1e987d20f2c31286254c4b917f2656102423f0dab1a8034fc69e8ea70f9e29d0aa598a63152350c54a97a4317a62d8b1b005e315062903e80049103e59d06a08d42⟩,
⟨1754,0x358e0fd07c83841b40d806b03501740a004d8264110087,5,0xee11ecc5a3897c8ef3⟩,
⟨73,0x92c162057,85,0x98c0f3442102719111273c507cb6596a723ba6164c13981b2c606024bf597dc2fb45f647b590291f8e195c7258ad50bac385845706a21c6a2ab05f48a380a0e34a06010d261c9e2d045b58a581dd81b681e097a42e7e62f475398b61a7e58d802f0dab315062902048fa40f681e983e707d00f9e11f80248f2c312829d0c4a96742a962a54c4b8d401a8234f440f89340b7c45fc9958d341a846298c548d43⟩,
⟨94,0x1babce8892c1f80f907083601aa0ba050026012007102b8100052005,48,0x1e2c2350c3f0eb11e3411b0585950c133e101814d8be91000151028895e2050a01c8b498e5f2d5a54a4a8f1875161a5618a9a0b2726560c502df00492c885920706189e2c920510035989831363c54b9318bd0ff26298c548d43⟩,
⟨94,0xdd5e7444960fc07c83841b00d505d0280130090038815c052005,14,0x35e0b6c154e1bd85c5805e31366298c548d43108a3c54b9f98bd⟩,
⟨602,0x37af9d112584001e80ec07083601aa0c405d0280130090034019c0ae04902000c0052005,39,0x581462e0dce18d051f8c0c1815006822205348a74080c1db4288825a02e809e0039132b062816f802496441c186274c52189e108a2c9c4cc828c2e4c01acc4c189b02886298c548d43⟩,
⟨961,0x1ac8d4d899849614806601fc0fa0680248118010005,6,0x5f702aa1960065478b8c68⟩,
⟨2079,0xdd5ed3b3a224b07c83841b00d505d02800fa05702000a4010005,46,0x6358195055458986748dde1bb658141e08f1630fc615478d0b0b2a1826644cf8bb505182fa471e15ed1cbe5ab4a94951e30ea2c34ac31534164e6298c548d430092591070618ab31506290c4f164902885c98ba818bd⟩,
⟨3386,0x37afa6ece8830013009003e81340820300148080036005,12,0x109a1ddc0b5814e0d241774c4c189b2e4c5cfc4040aa7⟩,
⟨3387,0x4600ae0290100064014005,2,0x17380ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨94,0xdd5e7444960fc07c83c01c20d806a82e8140098048015c052005,45,0x31010a2f4417e084d0eee05383490284050a101829205440a2234ec55388080dec2e2c40f8e6b00bc5cfcb9316ff1e2a62f499583140b7c34d0b240e8e31506290c4f0ef3108a0510035989831366298c548d43⟩,
⟨2733,0x6f5b753b4ece8892c1f80f907a03601740a004081d80e2068033815c09204001800a4010005,40,0x68a213455684d3189202382838cb00554016802a0cbd19ce2278ba7172d0ec25c90b9097200ede200039b899729de2c287580e951a520124c5418a4313c051059398a63152350c5da8f14⟩,
⟨3389,0x2000fa071034019c0ae04d02480c0010005,6,0xbca974e11ae01506420bf0⟩,
⟨602,0x37559d112583f01f20e106c03541740a004c024010e071034015c080029,74,0x3b097910f10236c0ee0cbd27264b048fc8c4219d237789960dc830a85f7cc0c981830282c4094a129824f858146340d3d155a3c5012d0bb52d4456b088d0be91c785a68af616ad1db054a4a8f187530445ef858695862a682c9c99580492c885920706121b313e6274c55801d2c92211403598983136006473d18ac31506290c4f0e8e0ff26298c548d43⟩,
⟨94,0x67444960fc07c83c01c20d806a82e8140098048021c0ae029,33,0x69316d82a9cb9d8f142e445c9814288080dec2e2c12d08430ff239e875198ac00bc01ac0a20d343130626c90d8e8e314c62a46a198ab31506290c4f0019⟩,
⟨602,0x67444960f907083601aa0ba05482800ae040,19,0x5a4ca309458229861d4a2a8b0d2b0c2c9c8bf932b1a846298c548d4300925910b241441⟩,
⟨3389,0x37579d112583f01f20e106a82a413009004381c40ae041,42,0xc07098c28aa40b0a8a168f0caa3c6832f0897109a032c203107e0a88151856a89990afa1a9034605df0d342db048405be26563508c4c16442c9000645c586f631366298c548d432e7e62f45538f15⟩,
⟨3392,0x6eaf4dd9d107c83c01c20d806b03541740b0054822810e08103e81c80e0041,24,0x29583ec0b5891651d444f94c3b108f1efe453478d15292a5e51545bb0f202c885920b2494411d4262a0c52189e⟩,
⟨3393,0x69bb3a210007c83a01c20d806b035417c0ba05802a410e036,14,0xa88096a30e6423c7bf980e2a5254bca2a96442c905924a208999⟩,
⟨6334,0x6eaf69d9d112583f01f20e807083601aa0ba0548260120087040015c082030,48,0x2b4a455071388761d3231a01a680a90108213428708970ce23c68b478d41080c15102be875315aa1a70352068c22fe3508c4c0049315662a0c52189e00325924a208f152e18177c2df132b17161bd8c4d98a63152350cb9f98bd⟩,
⟨3389,0xdd5e7444960fc07c83c01c20d806a82e8130090043815c082028,56,0x133e1ac0ae90f1a2a7a5a3cc3c90772a5e5ff45f490f80f2c01a01700685049a15f40760544080c114cc5f0a740bbe35007508e6b1a7a2a9cb9f96ff1e2a62f42df117f265634d06a1189800925910b240e8e31506290c4f001928821f685c586f631366298c548d43⟩,
⟨3392,0x3755ba9d3767441f80f907083601ac0d505d02c015208a04382040e2041,27,0x52b07d816b122ca5a689f29876211e3dfc8a68f0e2a5254bca2a8b6c16da3c80b22164928823b787799648315662a0c52189e⟩,
⟨6334,0x7802000e106c028010007d03881940c004902080c0048005,12,0x1b202a6c6ed97ae19d21d0c0b78e361c622a9c60c0197⟩,
⟨3393,0x1ba9dbe6a733a210007e03e41d00e106c03581aa0c005d02c01520a0045021c1000710300104060020,30,0x56a8d410d481a30b9f8f14317c61505f48e270eb461dc846108f229a54a4a9794552c885920c5598a83148627800c9649288239e874718a6⟩,
⟨5335,0x3753b7cce8892c4620fe07e03e41d00a904382000fa07102b8104060020,32,0xd18267cb9d0bf9028405bca6b8e36032e30605f48e270eb44230847914d300445fc9958049315662a0c52189e003251045c58e7a1d1c6298c548d43⟩,
⟨6334,0x1b4ece8892c3900fa07c83dc1d00e106c03541920a904382000fa07102b8104060020,24,0x11ae5e5071e173c2a221a3064214ef133e31a0ae90ce921544248c5318a91a860124b2218ab31506290c4f0b8b⟩,
⟨6335,0xfb07b81fc0f707a03c01d00e507083601ac0d506682e81700b00548280136087,24,0x2c224e588f191dd27123f34816116226585230bef97eb20fc4db08aa17ff30005ff4a7595a5211e5a848bf9644⟩,
⟨5335,0x3755ba9ce8892c1f80f907803841b00d505d028010e07d02b80c0050020,50,0x5fd94ef02de5444713969a317e31a09068c2617d262f8a9e952830fc61e0c3918663052535cb2200192c92510473d0e8e2d1e35046a00ede1de6592075198ab1a6862b0c5418a4313c2e2c12d07da314c383002498a91a8635088bf932b⟩,
⟨94,0x33a224b07e03e41e00e106c03541740a004c024010e057,62,0xad2915418d0389c74c83500696032804504060a1c15102be869310da051442688970ce21a902ef973f1e1c3c50a6b968f1a8235004840e7a1dbc3a8cc560d3d0dec2e2c12d14410fb401782df117f265634d06a1189831360124b240e0c24363a38c5318a91a8662acc5418a4313c00647799649⟩,
⟨3392,0x19d112583c0176098048015c052005,30,0x4220e7a00e462b0b9198bd2df85bfc221016906283a38c5598a83148627854985410bf0626c2fd132b0b7c1018a381488294a6298c548d43⟩,
⟨3393,0x67442300f9079038417c0bc05802a414008702b8080032011,11,0x41d04cc95860af02c9c04d009b314c62a46a18019⟩,
⟨2849,0x69bb3a20f907403841b40d805f02f0160040,2,0x5908b27⟩,
⟨94,0x19d112583f01f20f007083601aa0a004c024010e057,42,0x5b6069b0afa2e2c59089271dbc3a8c78a18bd2dfe35043ed0d40080c1504a38072b268417e09a085fa2910529402f0ef30b7c4cac69a189b314c62a46a180492c88592090d98ab31506290c4f0019⟩,
⟨3393,0x1bd7ce8892c1f00e106c035414009804801f40e206802b8100052005,50,0xc2a8ddb161658146748f2018d0236447301ad1c6238883bc076d1cf4213477500cb080c0a6c4048a560a881444142827800e41fe499583140b7c0124b2216481c183a38c5598a8314862780a2006b3130626cb931797164e6298c548d43⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5335,0xd37674449609804800c4052018,8,0x80c11082a205110b7c4cacc4c189b⟩,
⟨6334,0x19d112585e025011804c02400fa079034015c052005,16,0xa122920121059501d8535c1428ed210120510035989831366298c548d43⟩,
⟨3393,0x6eaf3a224b07e03e01e00e106c0354140098048015c052005,24,0x10100a146a087f91d4062f8bd217262dfe3c54c5e814400d66260c4d883331506290c4f0e8e314c62a46a18d34⟩,
⟨3393,0x33a224b07e03e01e00e106c0354140098048015c052005,22,0x1428a3710121fe47758ea31a8220cc03581441a686260c4d921b1d1c6298c548d43315662a0c52189e⟩,
⟨6335,0x1b7cd4e67443500f807902e01600a904381c80e2069,11,0x2fa48460c1c1cbe62acc5418a4313c39e874718a6⟩,
⟨6336,0x37afb7cda76a734da1a807402e01600a904381f40e2068,12,0xe90065c7138be90eb4423c8461075315662a0c520019⟩,
⟨6337,0x34dd9d10e004001fe0ba05c02c0140040,8,0x28d85224a530b101626627cc4e8b27⟩,
⟨6338,0x45a19a08003fc1e80e106c035419a0c105d0280136060,7,0x4e789960dde1b9c5814b221854⟩,
⟨216,0xce888b433414808003fc1f00e507083601aa0c105d028013609804801e00e2068030015c092005,17,0x544080c01a006c005418d0630870e96471c706260c4d98a63152350cc52189e⟩,
⟨6335,0xdd5e7441f80f807083601aa0ba05802a414009b04c024010e08103881800ae040,37,0x1970e90052871380d82fbe6060c0a18c117d239d4c6018bf1cf45ffc7750b0d1d623aac7900d342c88592074718ab31506290c4f00191e2a5d40c5e9440164e6298c548d43⟩,
⟨6339,0x35399d108003e01aa0ba05802a414008703901c40d2040,13,0xfae17d22b9c60e0e5f2c88592074718a6315662a0c52189e⟩,
⟨6340,0x6f5c0fa0710340194092005,3,0x65c3a4014a⟩,
⟨216,0x37579d112588942000fc07803841b00d506082e8140098048021c10007803881a00ae030,47,0x23746748f1a1b900360bef9819303060509d3929824f856b0b238e27318858146340b2e17d239d4c600e7a1dd44cac02496442c90383074718ab31506290c4f0f152ea05e5cc5e94400fb4350402f0019314c62a46a197ff⟩,
⟨216,0x37579d112584001f80f007083601aa0ba0500260120087038815c080030,43,0x2f000cf8d4708d830085f4915514d210184cc85440a2226a42bf0a3601b0630c58685be22fe34d0c4c189b2c885920c4f0f152ea05e90c5e9440164e62fc3ed0d4100326298c548d4300bc3830024932b⟩,
⟨6341,0x6b233a217007c03841b00d505d02e01600a904382000fe07d03901c40d2030,24,0x119632fc6568c682b9a42a87cc9828300460047bf8fae17d2307072f96442c903a38c5318a9315662a0c52189e⟩,
⟨6342,0x11803a01b00d50680324152087,4,0x1f323eb8b221648⟩,
⟨290,0x23005702480dc032005,2,0x2c50122⟩,
⟨6343,0xdd5892c2020e1060826012007102b8144092005,13,0x1220a88267c2030bfa08d86260c4d98a63152350cb7f98bd⟩,
⟨6344,0xdd5e74449610107c03841b00d506082a413009004382000fa07803881a00ae030,26,0xc0118c6211839d45f498c719d2237473d0eea0092592074718a63152350cc5598a83148627800c9797317a510078d1588⟩,
⟨216,0x1babce8892c1f80f007083601aa0ba0500260120087038815c080030,46,0x56a8ab5161c228442e884d019845542030be90a881444601057e1a4a28d8c6418c51e34562006c18bf0b7c45fc9958d343130626c02496481c18627878a97972f485ee0c5e9440164e1f686a0805e00326298c548d43⟩,
⟨216,0xdd5e7444960fc07803841b00d50500260120087038815c080030,36,0x21e16282360c2017d210188aa854128e04e8c39585f80bf45220a5280d80b7c45fc995989b0092592074718a831486278c5e9440164e1f686a0805e00326298c548d43⟩,
⟨6341,0x1babce8892c1f80f007083601aa0ba054828010e079034815c080030,48,0x109a17a444a89ea197005ac4cf8cad18d05748ae690aa2a7a34d4c63182830f23c68c0118012ffa56207900aef15ce45547d70be91858397c2df117f26560124b2216483148627800c8f152f485ee0c5e9440164e6298c548d43⟩,
⟨6344,0x1babce8892c1f80e106c03541920ba054828010e07903801a00ae040,32,0x2ba454f44cf98c630f22804c0117fd2b102bbc5738e6622aa3eb88bf932b0092591075d96481a683a38c5598a83148627878a9440164e6298c548d43⟩,
⟨6345,0x1bd703c81d00d005802b8124032005,8,0xa12292012100680afc03b0b7f97a4⟩,
⟨6341,0xdd5e7444960fc07803841b00d505d0280130090043815c080030,51,0x33a46e4005a18d0019406c84060a886324bef981930286304ac40f1a1a4830305f498c8318a4cac694989831360124b220e0c2ea05e90c5e9440164e1f686a080191d4e39acb240ed21cc8036074718a63152350c02f18ab31506290c4f0f15⟩,
⟨216,0x6eaf3a224b07e03c01c20d806a8280130090043815c080030,30,0x4a057e080c150407814700e5617e02fd1488294a631473200d80b7c4cacc4c189b1d1c6298c548d43315662a0c52189e00320178b7f98bd⟩,
⟨6339,0x37579d112583f01f00e106c03541740a9050021c100071034815c080031,57,0x102c203e4cb09b50888161c29d044a0ad50bd226ec4da0cb829de267c65695d22b9a5894a9e98c630f25f7cbf598022ffa2bbc78d11551f5c56205f4891e3186307072f85be22fe4cac69a00492c885920c4e8e8e315662a0c52189e1e2a5ee0c5e9440164e6298c548d43⟩,
⟨6341,0xd3767442000d506482e81600a9050022810e040,10,0xb49944a22b42b9c58696442c9051005938fae⟩,
⟨6336,0x37afac8ce883e01c20d806a83241700b0054821c10007f03e81e00e2068,24,0x199c32fc6420cad18d0573467490aa318c60a0c011801318039e873a8eea2c903a38c5318a931506290c4f1797⟩,
⟨6346,0x5e00fa07903881a00ae019,2,0x51b057e⟩,
⟨6347,0xdd5eb233a20f807083601aa0c905d02c01520a0045021c10007d03c01c40d0040,9,0xf1a2b106300c6298bd28802c9cc5318a9⟩,
⟨6335,0x6eaf3a224b07e03c01c20d806a828013009004381c40ae040,47,0x376cc2a96051616631c6748c681332015c02a01220b1401a05f498cb1cf43ba8c6518c3317e147c493917f26560124b2216481c183a38c5598a8314862783ed0d4100bc006478a96ff2ea05e90c5e8b27314c62a46a180d8⟩,
⟨6339,0x37579d112583f01e00e106c03541740a9050026010e079034815c080031,63,0x14689b50634161c2a78a50086910ce22204268a74112a16542f489ea197053bc4cf8cad18d05748ae690aa2a7a34d4c63182830f23c68c0118012ffa56207900aef318a45547d70be91858397c2df117f26566260c4d80492c885920c4e98a4313c5e90bd897b8317a510059398a63152350c7690f15⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨6339,0x6eaf3a224b07e03c01c20d806a82e8140098048021c0ae040,52,0x19d23720634005a2fbe0364032981930281018c6095880a883c68c648d2418182fa4c6418c3265634a4c4c189b0092591070617502f4862f4a200b270fb4350400c80d81d4e39acb240ed21cc862fc74718a63152350c02f18ab31506290c4f0f15⟩,
⟨216,0x37579d112583f01e00e106c0354140098048021c0ae040,29,0x57e049a150407802df122a1cac2fc05fa31863990c5f80d80b7c4cacc4c189b1d1c6298c548d43315662a0c52189e00320178b7f98bd⟩,
⟨6335,0x1babce8892c1f80d806a82a413009004381c40ae041,41,0x10771cea2fa42360ce901240ee442680cc080c41f82a209990afa1a3035205df0d441a685b609080b7c4cacc4c00492c885920c4f0e8e00325bc8b9f98bd17161bd8c4d98a63152350c5538f15⟩,
⟨216,0x1babce8892c1f80f007083601aa0a004c024010e057,58,0x2e2063401fe31a02ca95cb0a8841dc5ae04060f2c2fa44348a741cbe114c48a068527601a102ef0a270d4c2dcc7690a581cc862fc55386f617160360bd897a42e7e5bfc78a98bd0b7c4cac694989831360124b2216481d1c62acc5418a4313c1f686a0805e00326298c548d43⟩,
⟨6339,0x6ea769d9d112583f01c20d806a83241740a9050021c0f2071034015c080030,44,0x146c5e8078a17932f2e236c4d48cbf133e32b47e98c682ba4573467490aa2a7a6318c14187930046004bfe95881e402bbc8aa9453318a3eb88bf932b00925910b2418ab31506290c4f1440164e6298c548d43⟩,
⟨6343,0x1bd7da76b1c13009003c81d00e206802c015c092005,10,0x203054401b66324ba8189831366298c548d43⟩,
⟨6344,0x1b4ece8892c2000e106c030412008703e81e40e206802c015c092019,29,0xdb10caa32b4c4a899917e433a420300410240016806d96fd2e9a5e88bd08068319415f8694989b314c62a46a18e0c31506290c4f0019⟩,
⟨6347,0xda767440fa07903881a00b005702480c0022005,17,0xd2f1a8e3850bd1016f2e9c11b006d8d341d1c6298c548d4331506290c4f0eab⟩,
⟨6347,0xdd567444960f807903841b00c104c024010e07d038815c092030,39,0x2fe4159899f1e325d3428301202b105e840788a34319001a0c65057e0a881018c6598c71da86260c4d921b1cf0006477598ab1ca039e8c560e8e314c62a46a18c0e31506290c4f0d29⟩,
⟨6339,0x67444960fc07803841b00d505d0280130090043815c080030,51,0x6308bef8c68303060500cf18c1176a3ab87900e22147838d476b0a62318e5e90ba80f14319630385f498c3265634a402496481c18486cc5b0eeb1ca03a8cc558d341cf462b006c18a8314862787471440164e1f686a0805e00326298c548d43⟩,
⟨6347,0x6ea76f9b22d6467441f80e106c03541920ba05802a414008a04381e40e206802d0160080038,33,0xcce197e32106568c682b9a33a485517941e323c50c6318282f425e90c01180114764230ac40f2028a66314c5598a83148627873d0e8e28802c9cc5318a9⟩,
⟨6343,0xdd567444960f807903841b00c104c024010e07d038815c092019,32,0x17f2267c02d01202e9a3c6451a15882f42631cc6418ca1da834a490d8e781ca039e8c560e8e314c62a46a185950afc3bacc5598a8314862780340019⟩,
⟨6339,0x33a224b07e03c01c20d806a82e8140098048021c0ae040,41,0x91a14780168bd217501e28631c0340be9319615f82ca851f318645fc9958d290092592090d87da1a820064c5b0eeb1ca03a8cc558d3400bc39e8c5600d831506290c4f0e8e164e6298c548d43⟩,
⟨3393,0x19d112583f01e00e106c0354140098048021c0ae040,44,0xb011b004d006317d215f82ca840622aa1504a3813a30e5617e02fd1488294a630ca200b270b7c45fc9958d2931360124b2407da1a8200647758e501d460360c5598a83148627869a0e8e314c62a46a1805e⟩,
⟨6339,0x18008003e81e40e206802b8104060020,6,0xb9f06932f462a9c51b0a58⟩,
⟨94,0xce8892c1f80f007083601aa0a004c024010e057,29,0xaac14701a88bd2173f1e28630c52c090816f21bd85c58d411ca03bac75180d800bc34d0c4d921b1d1c6298c548d43315662a0c52189e⟩,
⟨216,0x92c2000f907403841b00d506082800ae040,11,0x2c44c3a98192a52547c6a100492c885920b249534⟩,
⟨3393,0x4960f907883841b00d506082800ae040,12,0x16226064b4996b52d465ab006c153400925910b241585⟩,
⟨6343,0x1bd7d64674439010007403841b00d506803241600a004381f40c004001d00c0052027,16,0x161661543b50ddb02d656a863410a221545910c52189e00322c9cc5318a9⟩,
⟨6344,0x6eaf3a224b07e03841b00d505d02a0140098048021c0f006902b8100060019,57,0x147910f645a4a5e876a30d661745859828304a6090c1498c7091438d8b508bd11c78053808b856d01d816f88bf932b1a686260c4d80492c883830c558eb42b0a3c54b9318bd1cbe39e877518a831486278b240e8e186005103ed00192ba239786a08b27314c62a46a1805e⟩,
⟨6347,0xdebeb233a210007083601aa0d006482c0140098048021c0fa07803901c00d2060024010007403801800a4022008,19,0x1da858580bd30522f44c638284029c6260c4d96441d1c2c9cc5318a92e4c397c0a20019⟩,
⟨6344,0x37579d112583f01c20d806a82e81500a004c024010e078034815c080030,40,0x1bb656a8c2a90a2161660984cc8b0d10002994c6584060a881444c6415d100d6397861807da0b7c4cac69a189831360124b220e0c00323ad0ac28d41164e6298c548d4300bc62f478a8e5f⟩,
⟨6344,0x1babce8892c1f80e106c03541740a004c024010e078034815c080030,29,0x147929725318a55946c27f2423c9fd97ff1f5a61b0c308b0d15ce4530a2018c822fe4cac02496442c90561459398a63152350c02f0e5f⟩,
⟨6347,0x1bd7ce8892c1e40f10708304176098048015c060005,33,0xcb018d6267c05c858a0d4e15e05f4809a288810183ed054128e005a439593420bf04d109a085fa291052942df117f2656626cc5318a91a866278b7916ff⟩,
⟨6348,0x37af9d108003a01c20d806a83401920b0050021c0fa079030015c080030014809c036019,18,0x58598291332631c08c048a0b2a03b0b220b27314c62a46a196ff1da4051000c8809⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨6348,0x37af9d112583c41c20d806a82a0140098048021c0fa079034815c080030,39,0x2220a53876c2982265c589986b16166064c141829318e29d028898cc029c57444048e5e0fb416f8995989831360124b220e0c313a56146a097261cbe632c59398a63152350c00c9648⟩,
⟨6344,0x6eaf3a224b07e03841b00d50500260120087034815c080030,34,0xa3c94b9298c52aca3613f9211e4fecbff8fad30d861845868ae722985100c6618c8319645fc99580492c88592000c9585164e6298c548d4300bc62f478a8e5f⟩,
⟨6348,0x6f5f3a223108003681740b0050015c0800380148098032005,15,0x135c69404ef02302b544cb8b131616606459398a63152350cb7f9733⟩,
⟨2031,0xdebe7444960f107083601aa0a80500260120087034815c080031,26,0xad50ddb21446154c1498cc2ba2535c3f7876e02d239783ed189b0092591070600192b0a350459398a63152350cb7f8e5f⟩,
⟨6348,0x69bb3a21f00f604001f80f107403541740b0054828010e040,16,0x28f252e4a6314ab28d84fe484793fb2ffe3eb45868ae72c885920a200b27⟩,
⟨2031,0x37579d112583f01c20d806a828013009004381a40ae040,42,0x286098920fc09044cc98090b140488c0a00680a8203c09d189150e564d082fc13400bf46330c361861229851003f798c81cbe16f88bf932b3130626c02480192b0a2c9cc5318a91a860178b7f98bd⟩,
⟨6343,0xdebedf35919d10e403c41c20d806a83241600a004381f40c004001d00c0052027,11,0x631cae895e9315662a0c52189e2b0a2c9cc5318a9⟩,
⟨6343,0x1bd7ce8892c1e20e106c0354140098048021c0fa06802b8100060029,48,0x2c063720634003417d2631cbef9814304c29a45858b0d080c0a6c7750a650972151028898be050a09e0039006b02884cac18a05be3130626c02496441c1862a0c52189e2b0a3504b7f97262f48632c59398a63152350c00c9648⟩,
⟨6344,0x19d112584001f80f107403541740a9050021c0ae040,11,0x6330c361861229845fc9958049164e6298c548d43⟩,
⟨6343,0x37579d112583f01c20d806a8280130090043815c080030,22,0xb49945e28c0632058694400fb4631cc6580492c88592000c9585164e6298c548d4300bc62f478a87ef⟩,
⟨6347,0xdebe7442000f807883a01c20d806a828010e07d03c01a00c005701b80a4032008,20,0x30a6609c6ed90aa2c0a31a0ae881ad17d23874091028c3152350cc52189e2dfe5c980a20019⟩,
⟨6349,0xf007202000f107403841b00d5064828010e060,4,0x2b54376c85115d1⟩,
⟨6347,0x6f5f3a20f807883a01c20d806a82e81600a004d821c0fa07803401800ae0400148084032008,37,0xc68032a37201558ce90a0c015c078858a17d26334bef981430aa60a43718b0b1332632cb2218ab0032561459396ff2ea015b473d0eea31506290c4f16481d1c6298c548d43⟩,
⟨6347,0x1bd7ce8892c1e20e106c0354140098048021c0fa06802b8100062029,50,0x6341605032a376cc2a82ab19d22c2c2830057133203c42c5012217d257a4c658e7a1dd415b469d98be29ae05a4035932b062816f8c4c189b00925910b240e0c1d1c62acc5418a4313c0064ac28d41164e6298c548d432dfe5c98ba817a4⟩,
⟨6344,0xce8892c2000fc07883541740a9050021c0ae040,13,0x169328bc518058698c800925910b241440164e6298c548d43⟩,
⟨2031,0x1babce8892c1f80e106c0354140098048021c0ae040,46,0x4c0850c20fc41d4120899928c45ffcc04858a02446064c0a98163028150407802df2746245439585f80bf46320a2007da3196631c3f796ff1e2a62f42df117f26566260c4d80492c900064ac28b27314c62a46a1805e⟩,
⟨6343,0x1baace8892c1e20e106c03541820a004381e40d2057,23,0x6318ae8914c17d21f68616882c1cbe45fc995804931563ad0ac28e7a315862a0c52189e1d1c6298c548d43⟩,
⟨6347,0x37559d112588c42f013608003fc1b40ba05002600f2074034015c080029,28,0x9ae1da8283887b14901444a3609ed0ae6529856a899731822c4c58598190b7c4cacc4d8049164e6298c548d431ada62d86948809⟩,
⟨6350,0x1baace888142f014807c01d00d005702480e0010005,13,0x5d149030386948e8e314c62a46a18eeb315662a0c52189e⟩,
⟨6347,0x33a224b09483f01c20d806a8280130090043815c080029,47,0x6334af48be9319c6154c1498cb1e323bc451c01691da85e84ba716fd2e5a3c50b9197242e405c98b2216481c18486c73c0e8e2b0a62b0c63806b3130626c00c88091dd61fbc6a08b27314c62a46a1805e315662a0c52189e⟩,
⟨6351,0x6d3b4da23010e872029010007883a01c20d806a82e81600a0045021c0d006002c015c08c008,16,0x18d045a80ca8ce90556015c5f498cd3152350cb2418ab3150629000c9855⟩,
⟨6352,0xdebedf33a224b0e403c41c20d806a82e814008703401600ae04001c00a4032008,40,0x18d037200ca8ce90556015c5f495e9319e5f7cc0a06e3161614184cc8070023034ecba816ff062816f88bf932b00925910b240e0c315662a0c52189e003256145938e7a1d1c6298c548d43⟩,
⟨6353,0x69bb3a223108003681740b80580280136040,11,0x4cb09c4136a29122c4058998192fc8627cc4e8b27⟩,
⟨6351,0x6d3b3a224b118072025011807883a01c20d806a82e8140098048021c0fa079034015c080029,32,0x3028633c371974d0a0c2664bd08070023034ecc5f03140b7c45fc99580491c186278ac28b270b2a535c1428144101201acc4c189b00326298c548d43⟩,
⟨6351,0x37559d112584a01e20e807083601aa0ba050026012008703e815c080029,47,0x6338bd1174d2dfa5bf0b7c98cf17d263347060e7a315860985868ed42c9039e0747185531a215cca6b828502882024035989831360064c638eeb1a8262acc5418a4313c35b4c5b0d292b0a2c9cb220049314c62a46a1932b⟩,
⟨6354,0x19d112588c025011808003841b00d505d028013009003e81e40d00570248100052005,38,0x6340dc82fbe0654674981405560acc371974d0a0c2664bd08070023034ecc5f132b062816f802496442c903830c52189e164e1654a6b828502882024035989831366298c548d43⟩,
⟨6351,0x33a224b07e03841b00d505d0280130090043815c080029,52,0x319c5e88ba696fd2df85be4c690be92bd2633cc688ed41e286340c130b0d26560124b24121b1cf03a38ac298ac0ae635b4c5b0d292c881654a6b82853196051040498c700d66260c4d80191dd61fbc6a08b27314c62a46a1805e315662a0c52189e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6347,0x19d112583f01c20d806a8280130090043815c080029,28,0x80c51c02211488294a2a4cc6782853196202403581443130626c00c98c71dd63504c5598a8314862783f78b27314c62a46a1805e⟩,
⟨2031,0xce8892c1f80e106c0354140098048021c0ae040,61,0x7411c66065c71a8f141c4e5a683ad16fa2dfe423c83a809a2ffe2fa42bf0406302c51102a0947030d84e8c39593420bf04d042fd1488294a4530a3318c828801f68c6598c71cf43bacc5607ef1a82561459385be22fe4cacc4d80492c90486c74718a63152350cc5598a83148627800c805e⟩,
⟨3386,0xdd5e74449610007e03a01c20d806a82e81500a004c024010e057,46,0xc3514b930a652b46ed88882c0658143bb8c681e341a4869d014e14e82dd829205110d7834ec553973f2e4c5bfc78a98bd26560c502df189800923830c4e98a4313c006402f0b8b0dec626c40407da314c62a46a187ef⟩,
⟨5188,0x1bd7dd567444960a804c02400e006902b810406e005,31,0x203805e8284080c213429205440a2209ec69d97262dfe4cac18a05be17161bd80a2006b3130626c404081831506290c4f0e8e0fb46298c548d43⟩,
⟨6343,0x1bd6da76c841f20f107403601a00c005802400fa05702080dc05202000c8028010005,20,0xfe009701420e3c29743c64358173d2e465bf4b7e04ef05ce03b0c5318a91a86486c0a20808⟩,
⟨6347,0x37adbaadd4e9bb3a212807c83c41b00d006002c00fa06902080e806e0300148044010005,25,0x8a62e783c641a394ba10ec021471e080e109a0a1013d98ab1d68397c0a20808103039e8c5618a8314862787470aa7⟩,
⟨2455,0x674449610007e03841b00d505d02a0140098048021c0d2057,59,0x19a4287069200885cecb7816e62e445c90b9018cb080c14902a20511318e2a9c78a1444132e53c86d915d11ad22fa473d082c103062b069d080800d61f6899583140b7c34a4c4c00492c88383090d8e78315662a0c52189e1d1c006475a005e17161bd83f7989b314c62a46a18e5f⟩,
⟨3386,0x69bb3a210007883a01c20d806a83241740b0054822810e078,17,0x149028d85a7077514c020fa41fc849115920ee5744b221648315662a0c52189e⟩,
⟨6351,0x2300570248104040019,2,0x2b0058a⟩,
⟨6354,0x8003c41d00e106c035419a0ba0580280114060,12,0x2d2658348b494c030d4614cc2918501bb6580cb029648⟩,
⟨6355,0x1bd7ce8892c13009002b8134092041,17,0x4530d4e10182a20511319e16f88bf932b31301bd8c4d98a63152350cb7916ff⟩,
⟨6356,0x37579d112584001f80f107403841b00d505d02a4130090043815c09a041,27,0x21eca36068420fa2dcc52c10771a7457445f498d3154e5cfc78a98bd22fe4cac02496442c9062785c586f631366298c548d43⟩,
⟨6357,0x6eab4dd9d108003c41d00e106c03541920ba05802a4114087,13,0x148028d85a6883e907f22b241dcae896442c9062a0c52189e⟩,
⟨2455,0x33a224b08003f01c20d806a82e8140098048021c0d2057,45,0x14c628f252acc2e969a22ca61d084790852a5254bca981455288259246b48c2d17d2635473d18ac31a831a0c69099722fe4cac6948d4200925910b240e0c1cf062acc5418a4313c3a38c5318a91a8601783f78e5f⟩,
⟨6358,0x19d112583f0176098048015c082005,38,0x428229109a0ec432f06020d240110553973d2dde5b9878a16fd2df85be4b7f809b00c615f4203054128e024502fc05fa2910529454985be2656486c5c586f631366298c548d43⟩,
⟨6359,0x6eaf3a224b07e026012008002b8104052005,14,0x69d94d72dfe1a70c5e83140b7c2e2c37b189b314c62a46a18808⟩,
⟨6359,0x19d112583f01f009804802000e006902b8104052005,11,0x20b077598d71d1c6298c548d43315662a0c52189e⟩,
⟨6360,0xdd5e7444960fe07e03601aa0d0054826012008704001a40ae041,43,0x2e680138235010814383a984b90ce21a70352006508a610182a218cf17d241dc83f09990bbe1ab8553973f2dfe5bc878d0f15317a16f8995989800925910b24189e00322e2c37b189b314c62a46a18e5f⟩,
⟨2455,0xce8892c1f80e106c0354140098048021c0d2057,47,0x4f64a48159d2c8e60a09f2969a221c459483e907f2108631883b8fae17d230b473d0eeb315863603ed18d72d1a58a0b458f20132e397c8bf932b00925910b240e8e314c62a46a198ab31506290c4f0eb400bc63583f78019⟩,
⟨6359,0xdebe7441800a804c01a00ae0380100028010005,10,0x29202851a765c98b7f81440fb46298c548d43⟩,
⟨6360,0x34dc24b0480104062029,9,0x5c4080c17642e804430fe016f8995989b⟩,
⟨6361,0x33a224b07e02a0130090034015c082005,46,0x428229109a0ec432f050e008810182a205dd0d2434ecb9d96f02dfa5b98b9117242e400a64c6c0e7a154e62b078a18bd31ae202003587da26560c502df189824363a38c5598a8314862785c586f631366298c548d43⟩,
⟨6362,0x37579d112584001f80e807083601aa0a004c024010e057,16,0x18d06350c69117f2656350c0248e0c3148627802f18d631b2265c3f78019⟩,
⟨6362,0x1babce8892c2000fc07083601aa0a004c024010e057,22,0x5138a581cec5198a3298da2f483c54c5e8e8e314c62a46a198ab31506290c4f005e31b2265c3f78019⟩,
⟨6363,0x1baada76b1c2000fc07c83c41c20d806b03541980ba05802a4114087,20,0x298c51e4a55985d2d344594c3a108f210a54c0a94952f28aa5104b2496442c905198c5618ab⟩,
⟨6364,0x5e413009003401600ae04d0248104040005,13,0x544080c633c06c96fd2e9a5e88bd0989831366298c548d43⟩,
⟨6362,0xce8892c2000fc07083601aa0a004c024010e057,39,0x289c52c18dc181c3bacc6d8f1431a62fa463418d531a4519873d18ac31b445fc9958d291a840124706121b1d1c62acc5418a4313c017837b189b314c62a46a198d631b2265c3f78019⟩,
⟨6363,0xdd5e7444960fc04c024010007f02b8124082005,38,0x2368d8a046a10781998084109a143844b86710ea612e4352069c00ca114c2030544319e6260b7916ff2e18177c2df132b133e1ab85538f152e7e62f45c586f631366298c548d43⟩,
⟨6364,0xdd5e7444960fe07e03601aa0d0054826012008704001c00ae041,29,0x10771ccc2fa4c6d907e13321ab8553973f1e343c54c5e80492c883aecb240d341d1c62acc5418a4313c00645c586f631366298c548d43⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6365,0x1bd7d9167444960fe07e026012008003c81a00ae041,25,0x453080c1a4c2a20aac0b2a28e051d85df2f485cfc2df132b1a526260c5418a4313c2e2c37b189b314c62a46a18a58⟩,
⟨94,0x67444960fc07083601aa0a004c024010e057,48,0xb8004c4338814512861ad034206ae0bbe5cf8b8017a32f3e5e785138aa71e323c50c6e8a581dd662d8c6e168d2c505a2c79018da31b2265c37b0b8b0fde3ad002f00190b7c4cac694989b314c62a46a1921b315662a0c52189e⟩,
⟨2031,0x37af9d1cbb892c3380e106a83041400570148080032011,25,0x384045211088d1137326d407e42ec86170b8812bc00002e71a765bfcb79132b3130626cc5318a91a860adc18a05be⟩,
⟨2455,0x1baad7a67441820b9043015c052019,3,0x21042b99534⟩,
⟨6362,0xce8892c1c20d505002180ae0400148080032011,35,0x28d017685951dd62104ac30b11132e35b4c5b18bd0fde15b418a05be1a520124b2218ab31506290c4f0f28302a3c9cbf40f2931283cb08bf932b164e6298c548d43⟩,
⟨6365,0xcdd65dc49603b,5,0x5c40bb217402df132b⟩,
⟨6366,0xd3767472ee24b08803e81f00f001c8080032011,17,0x23c08f611604cf8e640af015f874718ab31506290c4f02b7062816f8c6e989b⟩,
⟨6366,0xdebe7472ee24b0ce03e81f00f007083541820a002b8080032011,34,0x1c2022908b046889b9936a03f2399030b85c40b2a0000257822201340934c6f16ff2de44cacc4c0e8e315662a0c52189e056e0c502df18dd31366298c548d43⟩,
⟨6362,0x19d112583f01c20d806a828010c0570200080032011,43,0x28d01110e500b2a15f87518eeb317a6378a9e95852b10096858893a328801f68c6d0b271a680124b220e8e314c62a46a198ab31506290c4f0f28302a3c9cbf4187c1e526250796117f26560adc18a05be⟩,
⟨6366,0x37af9d1cbb892c3c01c808003841b00d505002200ae0410148080032011,23,0x56a88858ddb17d233a472f98cf0478156cb7f96f21c18627815b83140b7c114cc6e989b314c62a46a1857d⟩,
⟨6367,0x6eab5399d111807e03ec1f00f004001c20d806b03541600a004301a40c0029,21,0x14e91bb85304ae88be92cb8542842208181082397cb221648315639e8c5618a83148627874718a6⟩,
⟨6366,0xce8892c2000fc07083601aa0a80500260120057,58,0x9b98ddb0c2e33a4257823c04805bc0b7e82072e48000014c98d931be39e8c5618bd31bc35080248e0c1d1c62acc5418a4313c3cacc12985130d061b8c3a02b7062816f822998dd312815f4c6d072c080a3cb0c4b1898313614dc3de18a63152350c79117bd1e4e01788bf932b⟩,
⟨6366,0x67444960fc07083601aa0a80500260120057,49,0x29910865c88b45973b1ad21af02ca84ba1cf40bb417398ac0d361a7079018de0f7834a4b22121b1cf062acc5418a4313c3a3815b83140b7c114cc6e9894171615f4c6d072c080a3cb08bf932b312c6260c4d853700bc6298c548d43⟩,
⟨6368,0xdebe7472ee24b0f004001c20d806a82800ae0380180080032011,19,0x4dcc30b8ddb095e33a4126823c2dfe5bc8c4c0e0c056e0c502df18dd31366298c548d43⟩,
⟨6369,0x37539d1cbb892c4601e008003f01c20d806a82a41400570208080032011,26,0x11105950d363bac5bd18bd31c051546a116442c9062acc5418a4313c0adc18a05be08a66374c4d98a63152350c5c5857d⟩,
⟨94,0x33a224b07e03841b00d50500260120057,59,0x19c478c838a2e1a5a3c0fc97392e7e35a42e206930a0e34982ca84af09740000111024d01361a6c34e0f2031c263782be8b8b08a66368c6e82b70e581014c4a18510a6e3cac7960f2700bc0c502df117f265634a4c4b18983136591090d8e78315662a0c52189e1d1c6298c548d43⟩,
⟨6362,0x19d107083601aa0c1043815c074029010006402200a,41,0x10aa304e31a0c3b00862af400906b48ba910582fa4407083f1088206072f8e7a022e01c8c561723317a5bf0b7f84421a76051069496441cf062acc5418a4313c3a38c5318a91a8603b000c82b7⟩,
⟨6366,0x7c83841ac0d506082dc1600a9050826c10e040,9,0x133e16085f9084414552c8859209de1440⟩,
⟨6369,0x1a907083681820b80580284136040,7,0x2c1099f18172fbe6000bfe93bc⟩,
⟨6370,0x37af9d107083541600a9050826c10e0570200064022008,47,0x3a9806d945e1cbe423c7138197004e021030c865509d809042c50be920f639e877518de20fc26642bc057e0ea60934ba816ff1a84626cb240e8e315662a0c52189e0e644e1c9b200ec00326384a200b27314c62a46a19644⟩,
⟨2849,0x6eab5399d107083601ac0d505802a414209b04381a40b4040,27,0x4cf89a117e4164251546b48c2d27de2fa483a908c1cbe592073c18ab27786384a200b272c8839e8c5618a83148627874718a6⟩,
⟨6371,0x23107083681820b80580284136040,5,0xb04267c6064bf213bc⟩,
⟨2849,0x67444960fc07083601aa098048021c0ae040,57,0x108c17ce2fa4c6717a22e9a5bf4b7e16f9013415f876a0eeb28aa638c5908e7a315862d878a18bd31c46384a2007da31b40adc548040626c84ef49de13870a842c9c99583140b7c34a46a1189b00925910b24121b1cf062acc5418a4313c3a38c5318a91a861cc802f0019⟩,
⟨6372,0xdd5e7444960fc070828413009002b8104052005,39,0x7041d896e7045208bc7088085017a21343bb83d70d241774142014e1a762a9cb9f97262dfe5bc878a98bd062816f869a0e8e0e6400745c5806b3130626c40418d8314c62a46a18144⟩,
⟨5188,0x1bd7dd5674449610007083601aa0ba054028413009004381a40ae041,59,0x37189c1185430964cb04bd14b430ee61ccbf2180e2a6054a4a5d150a2a2253c871e078813320a100a714442e4c4cac6a100492c903830035989831362020c6c01440032397cae8884417d22060b248d69105820fc73d18ac0fb439e0c5598a83148627874718a63152350c6949644⟩,
⟨6343,0x37adb4ed9083e41e20e806c03401800b004801f40d405702080c005202000d8064010005,14,0x49f05e301d00a20b7d16f9318e34ec07603141a6820200a20aa7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨6373,0x1baad6384001f20f107403841b00d606a83241700b0050826c10e060,20,0x270452d0a5d133b2d343790ace95aa21446150c13984b30ee61d8c3995302a525910ae89649⟩,
⟨6343,0xce8892c2000fc07083601aa0a804c024010e057,62,0x334850e0d240110b9d96f02dcc5c88b92172031962664a7918e507ae151028898c7154e3c50a2205be265635080248e0c24361cc85c598d600d66260c4d880831b0397cae8884417d220606b4882c107e39e8c5618d91cf062acc5418a4313c3a3869498e40fb46298c548d431642006402f1644⟩,
⟨6343,0x67444960fc07083601aa0a804c024010e057,25,0x168b318e35a4416083f108839e8c5618e431b21f6869496441cf062acc5418a4313c3a38c5318a91a86017800c8b21⟩,
⟨3389,0x1babce8892c2000fc07c83841b00d504c024010e057,29,0x11692d22580cc398c682a6054a484798d428ca600869e9455288259248bf932b1a84350c02496442c906290c4f18d61642006442298c7⟩,
⟨6347,0x17808c01f40f20570208080032014,7,0x14242400a4c1da416545b9857d⟩,
⟨6361,0xce885e023010007c03a01c20d806a82e81600a9045021c0fa07002b8104040019,15,0x34e873218cb17d2633c0760e8e314c62a46a198ab31506290c4f0019⟩,
⟨6372,0x1babd3767444960fc04c01040700370100060022005,22,0x6c5833301da0d3404281450a1c216833486920d382e2cb86173f317a2a9c78a84530a2216f8995989b⟩,
⟨6361,0x67442f011808003e01c20d806a82e81600a9045021c0fa07002b8104040019,11,0x2f4cc6598d9319e03b069a0e8e314c62a46a18019⟩,
⟨6374,0xdd5ed3b3fd9d112586a02000fc07883a01c20a904c021c0ae04101c0080030011,39,0xd340428e3330ce218c713969b0eb4421c842908f20ea3c68a1a8ad516ec2664349069c31c80124c5598a83148627800c8b8b2e7e62f45538f1508a614442df132b31366298c548d43⟩,
⟨3389,0xdd5e74449610007e03841b00d504c024010e057,51,0xd34042887610c6389c842908f14ca1d4cc73116b18d06350a330e7a1cc83ba8c5006a614e8114c1eb851131b234f42df117f2656626c02496481d1c6298c548d43315662a0c52189e0e6401785c598d600323c54c5f8b21318e5bfcbd218bd⟩,
⟨3389,0x6eaf3a224b07e03841b00d504c024010e057,47,0x1e5883b8e660d0a2fa452c13b01d405a34b478a7431b8177c9e10f201a7a2a9cbd2173f317e3c54c5e85be265634a4c4d80492c883aecb240d341d1c6298c548d43315662a0c52189e0e6401785c598d61642006442298c7⟩,
⟨6335,0x6f5f3a224b0708284130057024811008202e0120050010005,14,0x42884d07ae1444c6780272dfe16f8995989b314c62a46a18732⟩,
⟨6356,0xce8892c12007402b812408804101e00b804802000c8050010005,25,0x6690b881018349008a010a0de4426893e0bc65cf424a80222dfa5be8b7c98cf0afa16f8995989b314c62a46a18b8b⟩,
⟨6335,0x6eab3a224b08003f01f20e106a82a4142098048021c0ae041,50,0x1a3002310ec0214229884d07ae1444c6a0e36154e3c50c5f88a2032e51b05f48e27097c4f943ad02e02118423c83a8f7f2a5e3b78a208ef30b7c4cacc4d80492c88592090d98ab0e64635800c8e7a315862a0c52189e1d1c6298c548d43⟩,
⟨6356,0x1bd7dd567442000e106c03541740b0054822810e07902b8104040019,19,0x6354a298b4017d21654c679648315639e8c5618a83148627874718a63152350cb7f97a4⟩,
⟨6361,0x69bb3a224b0a0026010004101c00c0040018,8,0xa1c18bc32c06930b7c4cacc4d8b8b⟩,
⟨6364,0x1bd7dd5674449610007f83c41d00e106c03541740a904c024010e07902b8104040011,30,0xc35185329823790b0f161b2c0a31086568c680172634c6010be931aa3830c52189e0032114c28898d4009245fc2df132b31366298c548d43⟩,
⟨6356,0xdebe74449610007e03841b00d504c024010e057,36,0x28cc63707870b7316e82de4c6c845307ae1444c6a173f0b7c45fc995989b314c62a46a1804924361cc8c6b00193158296077598bf318e017869e98ab31506290c4f0b21⟩,
⟨6364,0x6eab3a224b07c024010007d038815c082020,13,0x18c31210394074718a63152350c5c58eeb315662a0c52189e⟩,
⟨6375,0x37adb2107e01e40d00570248104040019,5,0x17a32dfc2d30c678595⟩,
⟨6335,0x674449610007e03841b00d504c024010e057,44,0x31b25cf822997a307ae14445a60c0231ce30b45f498d528cc3a94c6e0b7a1e28635052c0eeb317e16f88bf932b3136012490d98ab0e640178c6b0b210032631c73d18ac1a7a62a0c52189e1d1c6298c548d43⟩,
⟨6356,0xdebeeab4da24b08083e41c20d806a82a414209804381a80ae041,34,0x155008e177c11b0119006501b60f5c61318cf17d242487530ede2d163bccc4d98a63152350c02496442c9062ac39900191cf462b0c5418a427845bc8b7f9750⟩,
⟨6376,0x6f5f5e99d106c03541a00b0054821c10007902b8104040019,19,0x41f883b899917d2397c08518cf090a03b0c5318a91a865910b2418a83148627800c96ff⟩,
⟨6356,0x37afbaace8892c2020e106c03541520a104c021c0ae041,29,0x45331b20f5cc740a581dd663502ef973f0b7c4cacc4d80491d1c6298c548d43315662a0c52189e0e642e2c6b698b61a52591079013c2⟩,
⟨6377,0x37520fc06002000ae04902080c0040019,3,0x1a6cc67857d⟩,
⟨4616,0x67444960fc07c83841b00d504c024010e057,44,0x1c4405bc904046c07ae63a46130be91210424878c8ea61dbc5a3cb458ef331360124b22164831561cc800c8b8b108a39e8c5618a83148627874718a63152350c79013c21e286350c5f8d3d318e2c8402f121b⟩,
⟨6378,0x1b2107c02000fa07903b01d00ae041010006c032005,15,0x4284a185e32dfa125403497a32f445e7c1288b4e0b2a03b05538a58⟩,
⟨2849,0x33a224b07e03841b00d504c024010e057,65,0x4d4112e26643cb107e0f1041dc5f48507185a2d3851397a02e5a5cecb9c869308a629d01eb851131d434d478c94662d1a3a9452c18dc1da83bac9040aa71e2863509e10f20317e39e8c560d3d108a631cc6b0b8b164200642df132b31360124b221648243639e0c5598a83148627874718a63152350c399005e⟩,
⟨3389,0x6f5f3a223008003e41b00d502b8104060029010006402200a,14,0x4cc950a000c397c69d855b2e4c5bfcc5318a91a865910b24057d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2216,0x1baad6383f01f20f706001a80ae04101b80c005202000c8044010005,9,0x169a1c705ac414408a80288026c69a18ab⟩,
⟨4616,0x1baad3767444960f006002a00fa03801800a4040008,16,0x2e761af0b910b6c05323a9842198ab154e2c9c73d18ac31506290c4f0e8e⟩,
⟨6335,0x8c02d80ec05702080dc05202000c8044014004,11,0x5cb42691720096e001812682b70afa13bc1090000⟩,
⟨2216,0x19d111807e02000fc07c83a01b00d5060015c060029010006402200a,30,0x3a902e509a45c8cb9696fc2df262fc1090000115013bc76c09992cb85428b2216481d1c62a0c52189e056e15f4c5e8d3d164e6298c548d43⟩,
⟨2216,0x37539d112588c03f010007e03e41b00d506002a00ae0300148080032011,21,0x16b71150482073d18ac1e2862f469e8e8e315662a0c52189e056e0c502df057d164e6298c548d43⟩,
⟨3389,0x6eaf3a224b08003f01f00d806002a011008602b8080032011,45,0x161e1e8653048870ce91e34397872f823c16ec39902ad96f20d381a9834d0f15317a35080248e8e315662a0c52189e30426094c340f27056e0c502df057d08a62c9cc6e98941e5845fc995989b0f786298c548d43⟩,
⟨2216,0x6ea73a224b08003f01b00d506002a011008602b8080032011,31,0x1a6c1768b7a0b2a156c77588411a7a22a018a05be315662a0c52189e1e5661d0793857d08a62c9cc6e98941e5845fc995989b0f786298c548d43⟩,
⟨2216,0x33a224b07e03841b00d50540260120057,50,0x9040f142d165cfc6b486bc0b2a12e8133824d0d361a7079008a81e441ef06949644243639e0c5598a83148627874707322f7a3c9c15b83140b7c15f429b8453164e4ef402f18dd312810147960b2122fe4cacc4b189831366298c548d43⟩,
⟨3389,0xdd5e7472ee24b11807c02000fc07c03c81800a902b8080032011,44,0x1110154ca5685c80b8853042578ce91e34093411e0b761cc8398c553973f2dfe5bc834e06a60d343c54c5e932b00923aec69a189d1d1c62acc5418a4313c0adc18a05be0afa114c59398dd31366298c548d43⟩,
⟨3389,0xdd4e7472ee24b11807c02000fc07083541800a902b8080032011,26,0x5bd069b2dfe08882ca8eeb1a7a51546a116442c9062acc5418a4313c0adc18a05be0afa114c59398dd31366298c548d43⟩,
⟨94,0x19d112583f01c20d806a8260120057,60,0xce23c641c5170d2d1e07e4b9c973f1ad2171034985071a4c165425784ba0000099c126809b0d361a707900d3d1150114c2be8b27056e63749de8405312861a029b8f2b1e583c9c590873200bc39e0c5598a831483a38c4f03140b7c45fc9958d29312c6260c4d98a63152350cb22121b⟩,
⟨2216,0x6f5f34410007083601aa0c805802a014009804801a00c00570200080014005,28,0x1bb65814c2a8ce918d02c2c087858a00681e685f498a40af01d4c3ee00791a765bfcb2202b7080c6254076054615e86298c548d43⟩,
⟨2849,0x6a733a024b108832015009003881a0040019,22,0x2360be9180a1f7003916ef2e460068c4a117f26560adc18a05be08c21018c4a989714e8552cc530a95⟩,
⟨2216,0xce8092c2000f907083601aa0a804c02400ae040,56,0x2de25d3c60280db08d81628c540e7a17d262903dc87dc1a765bf059084611d463ae8c5e88a82a345a4cb56951e30ea397c5868d4101b054d069a00492c885920706072d14e8552c54a801a312845fc995847f056e1018c4a8546312e0c502df13be15e86298c548d43⟩,
⟨3389,0x334411c07083741aa03c0100050022005,5,0x333010818649b98d90⟩,
⟨3433,0xdebe74049610007083601aa0a804c02400ae040,54,0x1a0be918d05744b018ea608c230146748ddb1a7a6154585879a1d6e62902bc057e0ea629583ee00791a765c30b7f8d3400925910b240e0c14e8552c54a82b7062816f807613be15e86298c548d43013822a000d189422fe4cac2a3047f080c6254c4b872d⟩,
⟨6343,0x10285e015007d03c81c40ae019,14,0x3dc8e101c5820f052198ca1d5634d0c5318a91a8615f82ca8ed2⟩,
⟨6356,0x92c40a128088033013009003c815c0600290100064022005,36,0x9c80ec80ec01b8045211c005a808618d013bc4f698a403a83a404500e101052056c08b814e017e34d0c4c189b314c62a46a182b7062816f800e857e0b2a5c68b731744⟩,
⟨6358,0x4001fe0f107403841b00d006782c0140060,6,0xc35185329823770b0f161b⟩,
⟨6364,0x5e00fe07d03c81600ae038,4,0x149834d47788ed2⟩,
⟨6378,0x19d012584402000ff07883a01c20d806a82a014009804801e40ae030,33,0xcad08e063586340ce9314830143ee18d431a46298c548d4300923830aa596f92e465bf0025057e056e10182a303140b7c1cb400d1894312a625c8bf932b⟩,
⟨6378,0x36f99d012584402000ff07883841b00d5054028013009003c81d00ae030,34,0x5f4805d0f721f7052400722bd2397cc7518a63152350c23f85952df25c8cba696fc2f445bf4025057e056e10182a303140b7c1cb400d1894312a625c8bf932b⟩,
⟨6379,0xd36892c41820908003fc1e20e807083681b00cc060828010e05702000e806202900a0044010005,26,0xa778efa16165848c1498d6214457445f48e7f032a2eb81830022087a10f80a203140b7c62a40248e0c010c31a06a198a4⟩,
⟨6380,0xda76c874da14807883841a207902c015c010005,10,0x2d0c2d17d257446748d293152350cc5418a4⟩,
⟨6381,0x36f99d0125883041214808804001fe0f107403841b00d506082a00fa07902c015c0800310100050022008,38,0x31a033310ce180c3c583a7075208a82380cad31ac63b073d07b931d6021863418d2314c62a46a180492c88383054a954b00343cb0c4a1895312e45fc995847f277c5c1cc520466⟩,
⟨6378,0x92c2000fc07083601aa0a804c02400ae040,59,0x11b473f899f056601744f68bc017d22920af48e5f31da1198c750f1931b83a8cc6397a22e9a5becb7e96fc2df45be40250ed20b2a15f87758eba1e2862f46b4809c115034d0b24121b0e5a11fc15b8406062816f8076001a312862548bf932b0a8c625c9df0af4314c62a46a1805e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨6381,0x6eaf3a024b07f03f01f00f00540260120057,36,0x8f43bf8602827308c2267c73205780afc1ee403c8d3b2dfe3c6878a98bd14e8552cc5318a91a862a5415b83140b7c027000d189422fe4cac2a3047f080c6254c4b872d⟩,
⟨6343,0x4960fc07083601aa0a804c02400ae040,35,0x631cbd10f142dfa5be4b7f804a0afc3a8c77598ed2b0a5620ac318ea15e834d0c5318a91a86486c396801a312845fc995847f056e1018c4a8546312e017818a05be⟩,
⟨6378,0x12588c42000f906a83041740b805802a4140040,9,0x169328c2517c586914c22fe4cacb221648⟩,
⟨6381,0x1babcbb099849619e07082dc14009f04b02400fa0490180080018008,15,0x3c6877f11db08da0f2003f82350452101800d189422fe4cacb7918bd⟩,
⟨6381,0x37579d012584001f20e106a82e01520a004801f40ae04001b0090040019,54,0x713908f1cd63a8423198ed032e009c04206570c0613b028602410b142fa483d107e212c62a04ce8e8f31482ca059198ea1a686298c548d430092552c796047f056e101818a05be01d80068c4a1895312e45fc99596ff317a267cbf8180228aa5910b240d42⟩,
⟨6381,0x6eaf3a024b08003e41c20dc06c03541700a904801f40ae04001b0090040019,50,0xa33927a229a4a589f60bae1312009c99d00840cae180c276050c048216285f4907a20fc26745940b23277c63b4c01180e28aa59246a118a63152350c02496442c90552c79602b7080c0c502df00ec00346250c4a989722fe4cacb7f98bd⟩,
⟨6382,0x6df3645b21d4e69b42000e906d03041600a90500120080036,7,0x39e84b0145316162fa45f398a6⟩,
⟨6383,0x1bd703881a00ae0490100064022005,3,0x43c236058a⟩,
⟨6384,0x34d99d012584402000e106e03681b00c1058028012004001b00c0040008,13,0x18551bb62c2c674899e0090383000d1894312a625c8bf932b⟩,
⟨6385,0x1bd7d36892c44a10007403841b80d806a83041700a9050021c0ae0300100064022005,26,0x5c858a17d23108646159622b4376c93e169630aa4a549fb908f229841d48bf932b3152350c02496481c185ffcc0e18a4⟩,
⟨6385,0x1bd7dbe6c8b3a024b08003841b80d806a83041700a905002400ae04001b00c0040019,28,0x21e11b02c50ea631dc519872f98f131e062a46a1801a1e5862508bf932b08fe0adc2031895312e0c502df16f2161a0124aa59644⟩,
⟨6386,0xce8099849622508003f01d00e106e03601aa0c105c02c01520a0,35,0x54f463598c22fbe58986461596303060508ad0dde1bb649f09d3969630fc615494a93ef27ee423c8a610752c885920706154b1e586250c4a989722fe4cacbff981c⟩,
⟨6382,0x1bd7dbe6c8b3a024b08003f01c20dc06c03541820b8054828012005702000d8040019,24,0x31dc1164c778ea628cc397cc7918f1161a62a46a180492c882a54aa5801a312845fc995847f080c6254c4b899f⟩,
⟨6385,0xdebea6f47d9d012584001d00e106c03541700a905001f40e20570180080032011,33,0x3a9046e31086748dc82fbe6008bfe907527ca219042b8c68019810586a180492c885920706154b00343cb0c4a1895312e45fc99582b7062816f8b79189f⟩,
⟨6386,0x37afac8d3684001e20e807083601aa0ba05802a414c0a0045021c0c002400a0044010005,12,0x1f3257448a80fae17d200d063418d231525910b2418a4⟩,
⟨6385,0x37afb7cd36e8fb3a024b08003a01c20d806a83001700a905302800fa0570120080032011,23,0x63c42318ea631e46298c548d4300923830aa58f2c08fe0adc18a05be01d80068c4a1895312e45fc99598a4⟩,
⟨6385,0x37afb7cd91674049610007e03841b80d806a82e01520a004801f40ae04001b0090040019,27,0x63bc5f48ea628a6519872f98f120fc39e84ce8e8f16502c8cc7718a63152350caa5801a1e5862508bf932b08fe1018c4a9897⟩,
⟨6387,0xdebe9b73f99d012583e01d00e106c03541700a903e81c40d40570180080032011,29,0x10f08d830702c50be9215460a0c00907527ca219063400cc082c34d0c548d430092592000d0f2c31286254c4b917f265611fcb7918a4⟩,
⟨6388,0x3c41d00e106c03541920b00548298114087,6,0x7cc95d122a03eb8b221648⟩,
⟨6389,0x6f5f6f9a6dcfe674049610007c03a01c20d806a82e01520a603e81a80ae0300120080032011,38,0x1a68876010821907138603210a423c276116b048231a02c5003417d263d075318f33152350c02496482a963cb023f82b7062816f8076001a31286254c4b917f26565bfcc520e7a⟩,
⟨6389,0x6f5f6f9a6dcfe674049610007c03a01c20d806a83001700a905301f40d40570120080032011,38,0x1381970108389c301908f09d845ac1208c680b1400d05f498f41d4c118cc7a98a63152350c02496482a963cb023f82b7062816f8076001a31286254c4b917f26565bfcc520e7a⟩,
⟨6381,0x6eac49610007e03841b00d504c02400ae040,52,0x31de2fa4753145328cc397cc7a907e1cf42674c4f8e8f16502c8c9df18f11d6e3bb0c768d3d0af015f8532875314ac01e4b8616ff1e2a62f418a05be1a686298c548d432c90552c3968f2c08fe1018076001a312862548bf932b0a8c625c02f18c7⟩,
⟨6382,0xdeb892c2000fc07083601aa0c104c02400ae040,28,0x31dc34f42bc0a5600f25c30b7f83140b7c1cb420300ec00346250c4a917f26561518c4b98b61d7463b469a1648277c0178a2018c7⟩,
⟨6378,0x92c2000f907083541820ba05482800ae040,7,0x63a8a2a8d4200925910b241440⟩,
⟨6385,0x67404961a808003fc1e40e806082c01520a0,23,0x478ca5614a622c03e8cc0a10f8274e41fc9f293ef2d2c423c83a914c2a963cb0c4a1895312e45fc9959440⟩,
⟨6385,0x6f5b753b7cd90e7404961a808003c81820a905002600fa07902b80e0040008,19,0x3a9851b14661cbe63c478c98dc2f445bf4025004900346250c4a917f265616542a31897⟩,
⟨6382,0x92c2000fc07083601aa0c104c02400ae040,29,0x57e31e23bacc750f1431dc5ffc5869440277c0124b22121b2a961cb423f82b7080c62542a3189700bc0c502df18c71d7463b469a1648⟩,
⟨6385,0x3755b4ed90eb1f47c10007083581aa0b0054821c072019,20,0x131454447d4969a27d8603883f10fe211e41d4a979455133a3b7877585780afc2994b221648⟩,
⟨6389,0xdd56df369da9cd36e7f041210007c83841ac0d505802a411408700a0044010005,19,0x88042819710c82fa471393e50eb44230847914d30043b78a2a94411de65910b24047f⟩,
⟨6390,0x3755ac70bc03e00fa07903881a80ae038,2,0x7280a36⟩,
⟨6391,0xdbe6d3b6420e806c03541a00c905c02c0152087,3,0x6008c63108c⟩,
⟨6392,0x369db2110285e029007903a01a80b005702480e0010005,3,0x1745240c2d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨6381,0x49610007e03841b00d504c02400ae040,68,0x292051ccb4d14bf20fa41fc8ac907717d263e0c7614661d4663d878c98dc0b2a3b5077598f52f445d3478a16fd2df85be8b7c96ff009463c473d0e783150627c74798a416502c8cc770eba31da34d06a118a63152350c02496442c90486caa5872d1e5811fc15b8406062816f8076001a312862548bf932b0a8c625c02f18c7⟩,
⟨6382,0xdd4ec873440fe07e03e013005701c0080010005,11,0x63702ca8eeb2f443c6478a18bd2dfa5bfc0250546⟩,
⟨6389,0xdbe6d3b64226612583a01c20d806a83241700b0054821c0fe07d,5,0x16121e2e5734ae598f7⟩,
⟨6389,0x37afb7cd3689984960f807403841b00d505c02a410e07f03e81c40d40570100064022005,11,0x63bc60e0be931ea39e869a18a91a860124b24047f⟩,
⟨6393,0x2f808003e81d00d603c,3,0x2a8473f8e7c⟩,
⟨6394,0x1babd3667404cc24b08804041c20c104801c4040008,13,0xf0308f409cc0240459152a101800d1894312a625c8bf932b⟩,
⟨6389,0x4960fc07083601aa0c104c02400ae040,49,0xbe931de514c72f98f531f439e8c7c97b11d4c3c6878a98bd133e3adc77585780afc298852b18ee01385614ac41586288034d0c548d432c90486c396801a1e5862508bf932b08fe0adc20318950a8c625c02f03140b7c631c79018ed⟩,
⟨6395,0x1f20e807083681b00cd06482c0152087,2,0xae59092⟩,
⟨6396,0x6d3b4db9d012584642020f907083601aa0c0054815c032011,34,0x6d8c2b0b342fa4c7d8c68082c118c7528ede2d163bcc69498a63152350c02496442c9000687961894312a625c8bf932b08fe62a0c5218bd2dfe5d34b7796fc⟩,
⟨6396,0x4960fc07083601aa098048015c080038,43,0x3a94c7b168d1dd663b8c7e0e7a1d745e8878a18bd2dfa5bfc0250d342c90486c396801a312845fc995847f056e1018c4a8546312e0c502df18c731da3a3c59418a63152350cc5418a4164663d4aa5805e⟩,
⟨6397,0x1babcfe67404cc24b07f03f01f20e806d0300152090038815c040008,23,0x4534c3f13e52a7a219013980cc08c66298c548d430092552c203001a31286254c4b917f26563c54b7918bd⟩,
⟨6398,0x26612583e41d00e106d03601920b0054821c0fe07d,5,0x16121e2e5734c7d9092⟩,
⟨6397,0x1babd36e7f33a024b07f03f01f20f007403841b80d806a83001700b705482400d405701b0090040019,57,0x98927124a588b0180924fe5230bfe914d22a8423c9f38e27032e2eb801380840cae180c276050c048231a02c5003417d263f873598fd3152350c02496442c90552c23f82b7080c0c502df00ec003462a0c52099f20fc3cb0c4a1895312e45fc9958f152dfe62f4b248f1a⟩,
⟨6397,0x6eaf4db9fcce8092c2020fc07c83841b80d806a83001700b705482400d405701b0090040019,21,0xbe931de3a84a288e5f31fa5a3cb458d343152350c203001a31286254c4b917f265662a0c5218bd⟩,
⟨6387,0xdebe9b73f99d012583e01d00e106c03541800b805481f40e206a02b8080032011,5,0x18f308c66298c548d43⟩,
⟨6387,0x37afb7cd36e7f33a024b07c03a01c20d806a83001700a905301f40d40570120080032011,36,0x22a85834b238e27032e2eb801380840c0613b01208c680b1400d05f498f41d4c63ccc548d4300923cb023f82b7062816f8076001a31286254c4b917f26566290b7f8e7a⟩,
⟨6387,0x6eaf4db9fcce8092c2020fc07083601aa0c005c02dc15209003c01a80ae03c01b0090040019,30,0xc778be91cc8514ca330e5f31e639e877518fd1a7a5c3078a98bd3152350cb24047f080c03b000d18a8314841f87961894312a625c8bf932b⟩,
⟨6397,0x1bd7da769b73a024b07c83a01c20da06c02a40e20570180080032011,19,0x63bc6158be931f631a020b16f23152350c024801a1e586250c4a989722fe4cac23f98a4⟩,
⟨6343,0x24b07e03841b00d504c02400ae040,60,0x2f2a5d3846e80db08d830ac2c50be931fc3c6478a18fd08c63a94b47968b1cf43b787758eba31e626744cf85780afc29943a98a5631f862a0c4f8e8f31482ca059198f51e4063b4c638d34314c62a46a180492c88592090d954b0e5a151800d0f2c312845fc995847f080c6254c4b805e⟩,
⟨6381,0xd3767404962050a004a02200a804c024008203c,33,0x1d4029c0c103c58085045219a42a983b10c061a4802208f13130626c54a872d056e101818a05be003a0068c4a189522fe4cac5c5857d0a8c625cb8d16e6⟩,
⟨6387,0x92c2000f907083701b00d505d02a412008703e815c08203a0100064022005,64,0x295652e47518b6c1b0039fc73e03040c1c021404e802217d256585d70fae0b52228893d8fd41e92606cb48916027ca1d6894a908f30e861cca98114d300454a476f145528825924779917f265634d06948d091a8462a46a180492c885920706047f056e0c502df00ec17165be4c5e96ff2ee25eb0b7d009b⟩,
⟨6389,0x6ea42320fc07c030008203a01c008002200a,18,0x182044931f21a1434d8ed216f43bac23f96f9317a5eb0b7d173d2dfa2a9c78a16ff⟩,
⟨94,0x12583f01c20d806a8260120057,46,0x75184632d161a80c7998f531da34f4553973d2dde5c8cb838f14317a5bf4b7e16fa2df25bfc04d857d1716631c076047f1e58006820318940a8c6254396954b152a625c02f121b062816f88bf932b1a686298c548d43⟩,
⟨6343,0x37579d112584001f20e106c03541820a804881f40ae019,41,0x5418d02fa46de151630aa39acc68881f0db262a00390d3b00ce62903ed0e8e313c4cac18a05be1a845910b240e0c2dfe5c98ba818bd1a820058a9a189b314c62a46a180491cbe036091b8b8b⟩,
⟨6387,0x1bd7d36833019006802b80e0032005,13,0x2ab0a0c0654078858a00d031a05f498a43152350cb7f9750⟩,
⟨6396,0x6eaf4d824b0fd07b83c010007e03e41e80f007303841b40d806603041740b00578298122036,25,0xcca1bb832c0b0892651e2e478ca9e8f1a302852805850b0c133c267c7060f151f923ca05869534171648dc8bf932b⟩,
⟨6396,0x375624b08003f01f20e106c03541820a8048815c070019,57,0xe3c09880a3027798fc1ce01e2044587fb009a01c4039014400ce29cc3ee0e9031e60c502df0d291d7634d0b9318bd2c92350400b189b314c62a46a18e5f152a552cc33187e2a2c59106a10dbc30aa383071c16962d5a5478c3c00d8246e592057d98c71e2a2e2ca9a0049⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6343,0x1bab12584001f80f907083601aa0c105402440ae019,40,0x55816280340cb01e2e065478d0c6816142fa4c52099f0f341f702bc056d31f836f0a8b185515f6631c72f801601b054d0b248d4231366298c548d43009259107060b8b246e3c54ba818bd⟩,
⟨6396,0x11803a01c20d806a8324122087,5,0xf9924b03e98b221648⟩,
⟨6397,0x1bd7ce884001f00e807083601aa0c105d02e01600a804d82440c005702000e0032005,15,0x63cc72f18fc1b76615479418d1161a45fcc5318a91a86591091b989e⟩,
⟨6398,0x34dd9d109403e00e203a0148064014005,3,0x1c841f07f4⟩,
⟨6399,0x37579d112584001f00e807083601aa0c105d02a012207d02b80e0032005,63,0xd78658019a011a3c5c63418d21cc863f855f8f1a10ec529870e88880ed429d03b7876c0bc6135c1298ad5162648ac5f48d281a4c1654091011809de2664a7794f131fa0c502df117f26560124b220e0c171648dcb7f97262e665d74bdc18bd01d8627474700670fb46298c548d43315662a0c52189e⟩,
⟨6400,0x674449612808003e01c20d806082ec15009102b8084032005,20,0x1cbc2b6c0390f3f0db24d08a4414a526560c502df189b009238305c592370fb46298c548d43⟩,
⟨595,0x674449613609404602000f807483841aa0c906082e812205701c00a4032005,32,0x2bd23a98c7f0eb70bc61654129811815aa266458986e324564cac69a18a63152350c02496442c902e2c91b80ec00ce34ec18a05be315662a0c52189e⟩,
⟨595,0xdd5e74449610007c03841b00d506082a012207d02b80e0032005,28,0x161661544cc8dbb024463cc5f482531cbe63fcc800d3b0fb4627818a05be314c62a46a180492c8838305c592372dfe5c98b9998bd⟩,
⟨6399,0x33a024b07403841b00d506482c0140091,11,0x3d7cc7e040324b011f87961894312a625c8bf932b⟩,
⟨6401,0xa401c40b004d0248118010005,3,0xaa40ca8bf0⟩,
⟨6402,0x674049610007083601aa0cd06082c013e091,20,0x28de4e288dc8b13232c6064be998551b7649787060b8b246e3f1c7961894312a625c8bf932b⟩,
⟨1937,0xdebe9b73a024b08003841b00d5064030415009102b80e0032005,36,0x1b6232b43c88bee19d205100a282a9008a065463419020cae180c283004101e21628091006817d26290c5318a91a86012470616ff2ea0552c7961894312a625c8bf932b⟩,
⟨6403,0x34d824b09403e01900a803901c4032005,11,0x62a04198beb00e401dc4968eb4062816f874807dc⟩,
⟨6404,0x1bd7da76c873a024b11804001e20e807083601aa0c1058024409a0240108050010005,36,0x232c470cbe917c329206060c0a8e271626066899e8fc7004e195c1b886260c324dcca600ddc1bb661b0c2a85be17163cb0c4a1895312e4990c69154b246e38308bf932b⟩,
⟨6405,0x3c01c80e006a0348190090027,2,0x5e88784⟩,
⟨6404,0xdebea6f3a024b08003e01d00e106c035418209103801a80ae03801b80a4032005,48,0x1c441dbc0cd04d7004e2b541c20b131f822c2cc0c97d3320831a0c6912641cf4399075b8d280b2a04602778d341a860124b2216481c182e2c91b973301d8552c7961894312a625c8bf932b00ce051069d96ff062816f8c5598a8⟩,
⟨6406,0x358e17808c03e01e007d03801a80ae0380148064028008,9,0x5090484292076905951066399069a18ab⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7400e47ea0038006e00d801a98eb31e400d00198032006200c0017802e005a00b0015802a005200a00138026004a009001180220042008000f801e31ae007400e001b0034006400c0017002c005400a001300240044008000f001c0034006000b001400240040007000c62fc0028004000600080008000 else (if page<2 then 0xe801cc03900711a7601c0037806e00da01b0035806a00d201a0033806600ca0190031806200c263b002e805c00b6016802c805800ae015802a805407826404c6718f800a6014840f805100a0013c0270aad009a0130025804a31dc012002386a5008c0114022004300840104020003f007c00f401e003b else 0x15e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c31de026c04d18d40132026004b98e4012c025469e8094012602480488090011e0238046808c011602280448088010e0218042808401060208040808000fe01f803e807c00f601e803c807800ee01d803a98fe)) else (if page<4 then 0x1ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80d901ae035806a80d401a6034406800cf019c033406600cb0194032406400c7018c031406200c30184030406000bf017c02f405c80b8016e02d805a80b4016602c805880b0 else (if page<5 then 0x320604b0095812a025204a0c648127024c0494092079104a663ccc7e812302440484090011f023c047408e011b02340464c820118022e045808a811402260448c8001110220043c087010d0218042c08501090210041c08301050208040c0810101020003fc07f00fd0d7c03f007d80fa01f203e007b80f6 else 0x2d23500c5f016802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a605480a8920d02a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141028004fc09f013d027804ec09d0139027004dc09b0135026804cc0990131026004bc097012d))) else (if page<9 then (if page<7 then 0x350069c0d301a5318806900d181a20340067c0cf019c033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606280c48188030e0618c6d81850308060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc6fa816e02da05b00b5816a else (if page<8 then 0x3d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1038006fc0df01bd037806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a9 else 0x450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c10302050408080c1010201040007fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e9)) else (if page<10 then 0x4ce099813298d004c8098c131026104c0097c12f025d04b8096c12c825804ae095812a8254320c09481288250049e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c98e2047008dc11b0235046808cc1190231046008bc117022d045808ac1150229 else (if page<11 then 0x5480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dcc7d027604ea09d013998f024103014138827004de09b8136826c04d609a81348268 else 0x5c6636817102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05580aac15502a905500a9c15302a5)))) else (if page<18 then (if page<15 then (if page<13 then 0x6440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b94c7a82e4 else (if page<14 then 0x6c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c941920323 else 0x7440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b20363)) else (if page<16 then 0x7c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a3 else (if page<17 then 0x840107c20f041d0838106c20d04190830105c20b04150828104cc7007ef08241044208040f081c6398206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e4 else 0x8c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e085a10b021504290850109c21304250848108c2110421))) else (if page<21 then (if page<19 then 0x942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a632c242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc11942320463 else (if page<20 then 0x9c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a2 else 0xa3e147828e851c29ae146cc6c851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a027384e609ca139027184e2)) else (if page<23 then (if page<22 then 0xabc15742ae18e90ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a4614882908520 else 0xb2c631cc6505950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0063c42bf857e0afa15f02bd857a0af215e02bb85760aea15d04cb85730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac4158459098e8319e639c2b0055f) else (if page<24 then 0xbae17582ea85d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc0597 else 0xc2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d8))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xcae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c8618 else (if page<27 then 0xd301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1834286840d061a0834086800cfe067433e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c8658 else 0xdb01b5c36b06d50da81b4c36906d10da01b3c3670b6e0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35318c30d481a8c351095e0d421a8034f869e0d3a1a7034d869a)) else (if page<29 then 0xe321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86d9 else (if page<30 then 0xeb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc22787360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a else 0xf301e5c3cb07950f281e4c3c907900f1e1e383c6878c0f161e283c487880f0e1e183c28784320a1e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad0759))) else (if page<34 then (if page<32 then 0xfac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e642159890 else (if page<33 then 0x102a2050409881210222040407880e101a2030405880a101220204038806100a20104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe0c6c07f70fec1fd43fa07f30fe41fc43f807ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc202ec3f007df0fbc1f743ee07db0fb41f643ec07d7 else 0x10a621484288850109e2138426884c109621284248848108e2118422884410862108420884000c020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209cc6f8826104a2090411882201742084410081e103a207040d881a1032206040b8816)) else (if page<35 then 0x1128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a8854 else (if page<36 then 0x11a4234446808cf1fa6233846688cc1196232846488c8118e2cb86fc08c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa1152229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b0895 else 0x12242444488090f121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447808ef11dc23b447608eb11d423a447408e711cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d3)))) else (if page<43 then (if page<40 then (if page<38 then 0x12a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933126424c4498092f125c24b4496092b125424a44940927124c2494492092312442484490091f123c247448e091b1234246448c0917122c245448a0913 else (if page<39 then 0x132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25744ae095b12b425644ac095712ac25544aa0953 else 0x13a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc89b8136e03684db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd0999133026584ca8994)) else (if page<41 then 0x142428445080a0f141c28345060a0b141428245040a07140c28145020a03017828085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d4 else (if page<42 then 0x14a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d18f6147228e051b8a3631b828d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13 else 0x15202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a51))) else (if page<46 then (if page<44 then 0x159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab05558aaa15522aa05538aa6154a2a905518aa2154263e45500a9f153c2a7454e0a9b15342a6454c18ed152e2a5854a98dd15282a4c5490a91 else (if page<45 then 0x31a22c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac33f0aea15d26330c6f0ae8318a2b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad91a82036012d18ea1ad222a0c640ad715ac2b5456a0ad315a42b445680acf else 0x16802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516684ec05998b3216622cc05978b2d31a62cb05958b2a16522ca05938b26164a2c905918b2216402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c58718c1161a2c305858b0a16122c205838b06160a2c10c7198e1)) else (if page<48 then (if page<47 then 0x16fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac36685aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a2944416882d0c5a10b41 else 0x177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b80) else (if page<49 then 0x17fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0 else 0x1882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180630086008c00)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x1902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c42 else (if page<52 then 0x1982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c82 else 0x1a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc2)) else (if page<54 then 0x1a8635080248c041a7e34f869e005e1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d02 else (if page<55 then 0x1b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d44 else 0x1b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d4c690db41b6663346d90db131ca36c06d78dae1b5a3ed46d60daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d85))) else (if page<59 then (if page<57 then 0x1c0438047000dff1bfc37f46fe0dfb1bf437e46fb8df61be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e918d61ba237406e78dce1b9a37306e58dca1b9237206e398c21b8c37146e20dc3 else (if page<58 then 0x1c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e03 else 0x1d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c0690e561caa39507298e521ca239407278e4e1c9a63007260e4b1c9439247240e471c8c39147220e43)) else (if page<60 then 0x1d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e82 else (if page<61 then 0x1e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91a743b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec2 else 0x1e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f01)))) else (if page<68 then (if page<65 then (if page<63 then 0x1efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece1b687b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f41 else (if page<64 then 0x1f7e3ef87de8fbc1f763ee8c6a8fb91f7063d07db8fb61f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f80 else 0x1ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe80d0e3f9c7f30fe51fc83f8c7f10fe11fc03f7c7da0fde1fba3f707ed8fda1fb23f607eb8fd61faa3f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc0)) else (if page<66 then 0x207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101331f840488089010201e4038806900c201640288049008200e40188029004200640088009000 else (if page<67 then 0x20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f else 0x217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c318c426c84d10992130425c84b10952128424c84918fb21224240847908e211a423084598f7211442248441087210c4214842108321044204840107f))) else (if page<71 then (if page<69 then 0x21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a05d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc else (if page<70 then 0x227244e089b9136226a44d01391133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff21fc43f487e10fb else 0x22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a)) else (if page<73 then (if page<72 then 0x237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a else 0x23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba) else (if page<74 then 0x246e48d891a98ff320448d09199232246248c0917922e245a48b0915922a245248a06d59227244c48940d09224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906120b241448249039206240a48109019202240248008ff91fe23fa47f08fd91fa else 0x24ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then 0x256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c9278 else (if page<77 then 0x25ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8 else 0x266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f8)) else (if page<79 then 0x26ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338 else (if page<80 then 0x27704edc9db13b527684ecc9d913b1275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc9378 else 0x27f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b9))) else (if page<84 then (if page<82 then 0x287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f9 else (if page<83 then 0x28f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca23144528865108a209440287e50f8438143d287850eca1d1439 else 0x297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d1479)) else (if page<86 then (if page<85 then 0x29f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b05358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c42986530802f94c1298052fca5f14bd297852eca5d14b9 else 0x2a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e547856c151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f9) else (if page<87 then 0x2aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c9538 else 0x2b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc9578)))) else (if page<94 then (if page<91 then (if page<89 then 0x2bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb2576034c95d72bac5754aea0e652ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b8 else (if page<90 then 0x2c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f6 else 0x2cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b9636)) else (if page<92 then 0x2d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b9676 else (if page<93 then 0x2dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b6 else 0x2e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f6))) else (if page<97 then (if page<95 then 0x2eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b9736 else (if page<96 then 0x2f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb9776 else 0x2fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b6)) else (if page<99 then (if page<98 then 0x306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f6 else 0x30ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836) else (if page<100 then 0x316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b9876 else 0x62f4c5e18bb317462e4c5c18b7))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 7, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6407) : wantedMask i=outRhs i := by
  by_cases hh50 : i<3200
  · by_cases hh25 : i<1600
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
          · by_cases hh23 : i<1472
            · by_cases hh22 : i<1408
              · have h := outPg1344 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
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
    · by_cases hh37 : i<2368
      · by_cases hh31 : i<1984
        · by_cases hh28 : i<1792
          · by_cases hh26 : i<1664
            · have h := outPg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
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
            · by_cases hh30 : i<1920
              · have h := outPg1856 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := outPg1920 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
        · by_cases hh34 : i<2176
          · by_cases hh32 : i<2048
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · by_cases hh33 : i<2112
              · have h := outPg2048 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := outPg2112 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
          · by_cases hh35 : i<2240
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
      · by_cases hh43 : i<2752
        · by_cases hh40 : i<2560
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
          · by_cases hh41 : i<2624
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
        · by_cases hh46 : i<2944
          · by_cases hh44 : i<2816
            · have h := outPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · by_cases hh45 : i<2880
              · have h := outPg2816 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := outPg2880 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
          · by_cases hh48 : i<3072
            · by_cases hh47 : i<3008
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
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
  · by_cases hh75 : i<4800
    · by_cases hh62 : i<3968
      · by_cases hh56 : i<3584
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
      · by_cases hh68 : i<4352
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
        · by_cases hh71 : i<4544
          · by_cases hh69 : i<4416
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · by_cases hh70 : i<4480
              · have h := outPg4416 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := outPg4480 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
          · by_cases hh73 : i<4672
            · by_cases hh72 : i<4608
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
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
    · by_cases hh88 : i<5632
      · by_cases hh81 : i<5184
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
        · by_cases hh84 : i<5376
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
          · by_cases hh86 : i<5504
            · by_cases hh85 : i<5440
              · have h := outPg5376 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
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
      · by_cases hh94 : i<6016
        · by_cases hh91 : i<5824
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
          · by_cases hh92 : i<5888
            · have h := outPg5824 ⟨i-5824,by omega⟩
              rw [show 5824+(i-5824)=i by omega] at h
              exact h
            · by_cases hh93 : i<5952
              · have h := outPg5888 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg5952 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
        · by_cases hh97 : i<6208
          · by_cases hh95 : i<6080
            · have h := outPg6016 ⟨i-6016,by omega⟩
              rw [show 6016+(i-6016)=i by omega] at h
              exact h
            · by_cases hh96 : i<6144
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
          · by_cases hh99 : i<6336
            · by_cases hh98 : i<6272
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases hh100 : i<6400
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6334, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45419) j)) : ∀ i<6407, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
