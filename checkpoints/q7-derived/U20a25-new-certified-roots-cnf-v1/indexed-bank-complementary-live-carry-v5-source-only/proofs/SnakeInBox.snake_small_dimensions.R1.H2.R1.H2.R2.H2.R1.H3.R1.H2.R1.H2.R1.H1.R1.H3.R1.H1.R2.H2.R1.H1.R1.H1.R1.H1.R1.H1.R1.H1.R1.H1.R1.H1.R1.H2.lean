import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def writes : Nat → Store4 → List Step → Store4
  | _, s, [] => s
  | depth, s, t::ts => writes depth (put4 depth s t.slot (val t.word)) ts

theorem run_writes (depth : Nat) (s : Store4) (ts : List Step)
    (ok : (run depth s ts).1 = true) : (run depth s ts).2 = writes depth s ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    by_cases he : rup t.count s (val t.word) t.code = true
    · simp only [run, he, if_true] at ok ⊢
      change _ = writes depth (put4 depth s t.slot (val t.word)) ts
      exact ih _ ok
    · simp [run, he] at ok

theorem writes_good {f : Nat → Bool} (depth : Nat) (s : Store4) (h : Good4 f s)
    (ts : List Step) (ok : (run depth s ts).1 = true) :
    Good4 f (writes depth s ts) := by
  rw [← run_writes depth s ts ok]
  exact run_good depth s h ts ok

def fitsCarry (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i,w)::t => (get4 s i == val w) && fitsCarry s t

def carry (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i,w)::t => put4 depth (carry depth s t) i (val w)

def checkCarry (depth : Nat) (s : Store4) (ts : List Step) (a : List (Nat × Nat)) : Bool :=
  let z := run depth s ts
  z.1 && fitsCarry z.2 a

theorem carrySound {f : Nat → Bool} {depth : Nat} {s r : Store4}
    (hs : Good4 f s) (hr : Good4 f r) {a : List (Nat × Nat)}
    (ok : fitsCarry r a = true) : Good4 f (carry depth s a) := by
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i,w⟩
    simp only [fitsCarry, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact hr i

theorem checkedCarry {f : Nat → Bool} (depth : Nat) (s : Store4) (hs : Good4 f s)
    (ts : List Step) (a : List (Nat × Nat)) (ok : checkCarry depth s ts a = true) :
    Good4 f (carry depth s a) := by
  simp only [checkCarry, Bool.and_eq_true] at ok
  exact carrySound hs (run_good depth s hs ts ok.1) ok.2

end Q7RupNew

namespace U25CarryPilot
open Replay ReplayFast
def bankIn : Nat → Nat := (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x80804030101804020100804030508000183010104b0018002010180601008070503018070080403033e0701018040380403031e0701018040380403030e070101804020100f0503018040201c0303060701018040201008070507010185010201890103201008040242201008040a02018040201807030204080008080202018419d40203018419d302030c0103040401800301101040030138082003011070020220200202380802023c0402023e02100301087802022020020210100202700802021c0402021e020803012020020230010310100202700c020238010318010308080202780402023e01031e01030e01030602040301221ab60203221ab5020320200202121ac60203121ac5020330100202700e02023801031801030808020278060202061ad20203061ad102033c01031c01030c0103040402027c0202030400020100,325) else (if page<2 then (0x80802023e01030e0103060220030120200202380103180802023e01031e01030602100301300103101002023e01031e01030e0208030120200202300103101002023801031801030808020301018040201008060107080001c020100806010181070104b0018002010180601008070503018060100e0404018060180305018070080601053c07010180403008070503018040300e0404018040380305018070080601051c07010180402018070503018040201e0404018040380305018060180601050c070101804020100f0503018040201e0404018040300305018060100e0105040701018040201008070306080010100202180103080802021c01030c0103040440030130100202080802020c0420030120200202180802021c0410030120200202300103101002023c01031c01030c040803012020020230010310100202380103180804050400,330) else (0x10043c030138082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020220100202380103180810030140010308020e03014004020202020c0301083802022020020220180202300103101002023001031008080301061ad00203061acf020340010320020603014001032004020202020409040004b00180020101c02010080705060201c020100f040401c02018030501c030020601e010080703027c0701018060100807033e0701018060100807050602018060100f0404018060180305018070080703023c0701018040300807031e0701018040300807050602018040300f0404018040380305018070080703021c0701018040201807030e0701018040201807050602018040201f0404018040380305018060180703020c070101804020100f0306070101804020100f050602018040201f0404018040300305018060100f03020408080010100202180802021e01030e0103060240030130100202380820070400,373))) else (if page<4 then (0x40010310010304021e0301020618030110300202201002023c0410030140010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c0403014001032001031002020d040001c020100f040401c0201c030501c030020601e0100c030306780701018060100c03033e0701018060100c03090602018060100f04040180601c0305018070020601e0100c030306380701018040300c0309180701018040201c03030e0701018040201c03090602018040201f04040180601c03030608070101804020100f03020c080040400202701002027c0402027e02200b040004b001800201018060100c030503018060100e04040180601c020109380701300c020a1820300c020a0a0201c0300c020109180701018040201c030503018040201e04040180403c0305018060020601c0201c02010908070101804020100e0105070101804020100c03030a080003af018002011010020218010308084003013e1a9802033e1a97020320010308023e030120043c090400,390) else (if page<5 then (0x60200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803011c1ab802031c1ab7020340010310010302041c030104041803011030020220200202201002023e0210030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100103020e020f040001c020100e01057c070101c020100f040401c0201e030501c030020601e0100e010504780701018060100e01053c0701018060100e01090602018060100f04040180601e0305018070020601e0100e010504380701018040300e0109180701018040201e01050c0701018040201e010906020180403e03050180601e010504080e080003af01800201700103101002027c01031c01030c044003010180010320023e03012001031001030408380d0400,323) else (0x18040201807030214080060200202780802027c0402027e024013040004b001800201180402123020180402120a0201e01804020111300701018040380403111012080003af01800201101040030120010310023e03012001031004020202023c03012001031008020202060202040438030120200202301020030140010310021e030140010310041c0301400103100802020206020204041803011030020220200202200103101010030140010320020e030140010320040c0301400103200802020206020204040811040004b00180020101c020100f03027c070101c020100f0306060201c020100f05050301c0201f030501c030020601e0100f030204780701018060100f03023c0701018060100f0505030180601f03050180700f030204380701018040300f03021c0701018040300f03060602018040300f0505030180403f03050180700f030204180701018040201f03020c0701018040201f03060602018040201f0505030180403f03050180601f0302040810080003af01800f0300,387)))) else (if page<9 then (if page<7 then (0x18040201f03020418080003af0180020120010308010302043c0301040c3003014040020278010338082003010180010340010308041c03010180010340010308100202040c100301200103081802023e020803014001032001030204040301201e02023808020238010318010302060217040001c020180601057c070101c0201807040401c0201e030501c038020601e0180601050c70070101806018060111300701018040380601051c0701018040380601110602018040380704040180403e0305018078020601c0380601050c100701018040201e01050416080003af0180020108010304023e0301020e30030101a019b8020301a019b70180030240400202780802027c042003010180021e0301018010100301201802023c040803014001030402060301201c020238080202180404030140020215040004b00180020101c0380403030e7007010180601804031130070101c0380403030e100701018040201c030306140800,363) else (if page<8 then (0x4020200301400103040103021002020808100301403c020220200202600103201c02023e01031e02040301400103023e020220200202600103201e02023c01031c0402027c01033c01031c02021b040004b1010104b00180020101c0201c03040401c0201e030501c03c020601e01c020109087007010180601c0201113007010180403c020109181a080003af01800201180840030120010308023e030120010308043c030120010308100202020e0202040c3003014001030804020202021c0301040c1003010838020220200202201808030140010320020603014001032004020202020419040004b00180020101c020180703027c070101c0201807030e060201c020180705050301c0201f030501c038020601e0180703020c700701018060180703023c07010180601807030e060201806018070505030180601f03050180780703020c3007010180403807030e10180800,341) else (0x3e0220030102041c0301400103020818030140010302100202080810030120200202021e021f040004b00180020101c0201e01050478070101c0201e01050c060201c0201e0109050301c0201f030501c03e020601e01e010504087007010180601e0105043807010180601f030501807e010504083007010180403e0105041807010180403e01050c06020180403f030501807e01050408101e080003af018002011c0440030120010304023e0301200103040838030120010304100202020e02020808300301400103040802020206180301080810030120200403014001032002021d040004b00180020101c0201c03030678070101c0201c03030e060201c0201c0309050301c0201f030501c03c020601e01c030306087007010180601c0303063807010180601c03030e06020180601c030905030180601f030501807c030306083007010180403c03030e101c080003af0102202002023c01031c0402023e01031e010302020180030120010304010302083803010808301b0400,382))) else (if page<10 then (0x1807008040321200701018040300807030224080004b001800201080402222030080402220a0201f00804020121200701018040300806010522080003af018002010180010320023e0301018001032004020202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014040020220202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040004b00180020101c0201f03020478070101c0201f03020c060201c0201f0306050301c0201f05040401c03f020601e01f030204087007010180601f0302043807010180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007010180403f0302041807010180403f03020c06020180403f030605030180403f05040401807f020601c03f030204081020080003af018002011e0240030120010302043c0301200103020838030120010302100202040c02020808301f0400,386) else (if page<11 then (0x1c030080703027c070101c0300807031e060201c030080705050301c0300f030501c038020601f0080703021c600701018070080703023c07010180700807031e060201807008070505030180700f03050180780703021c200701018040300f03020428080003af018002013c1a9802033c1a97020310010308010302043c0301041c2003014040020278010338081003010180010340010308040c03013008080301041ad00203041acf02034001031001030204040301421a960203421a9540030230100202300e02023808020238010308060227040004b00180020101c030080601057c070101c0300807040401c0300e030501c038020601f0080601051c60070101807008060121200701018040380601050c26080008010304023e0301021e200301019019c80203019019c7018003021070020240400202780802027c041003010180020e030130080803014001030402060301300c020238080202080404030140020225040001c0380403031e60240800,374) else (0x1807c03030618202c080030100202018419d40203018419d302033c01030c040202018219d60203018219d502033e01030e0103020201800301400103100103040103022060030140404003011001030401030208380301081820030110700202403002023c041003014001030408080301047c0202403c020230100202700c02023e01030e020403017e19da02037e19d90203027e0202403e0202121ac60203121ac5020330100202700e02023c01030c0402027c02022b04002a010003af01800201080840030110010308023e030110010308043c030110010308200202021e0202041c2003014001030804020202020c030108380202301002023008080301400103100206030140010310040429040004b00180280300,282))))) else (if page<18 then (if page<15 then (if page<13 then (0x2023c03011008020202060202040438030110200202021e0202041c020208182003014040020210301003010180010340020e0301018001034004020202020c03010180010340080831040001c0300f03020478070101c0300f03021c060201c0300f0306050301c0300f05040401c03f020601f00f030204186007010180700f0302043807010180700f03021c06020180700f030605030180700f05040401807f030204182007010180403f030204083008000e0240030110010302083803011001030220020208182003013e0210030140010302080803013010022f040004b00180020101c0300e0109186007010180700e0105043807010180700e01051c06020180700f030501807e010504182007010180403e010504082e08000c0440030110010304083803011001030420020208182003014001030408080301441a940203441a93400302141ac40203141ac302033010042d040004b00180020101c0300c0309186007010180700c0303063807010180700c03031e06020180700f030618202c0800,392) else (if page<14 then (0x20404030178060237040004b1010104b00180020101c0380601050c70070101c0380601051c060201c038060111050301c03807030501c03e020601f80601050c106007010180780601050c3007010180780601051c060201807807030501807e01050c1020360800380802023c010304040180030140010308010304027e030140010308010304100202020e70030140010308010304200202021e02021010600301401a980203401a97020340400202040440030108010304103003010801030420020210102003017819e002037819df780302403802023c040803010402060301047c0202403c020238080202780404030140010308020235040034010003af01800201101020030140400202780103380804030140400202780802027c04020204020233040004b00180020101c038040311106032080003af0180020110023e030110043c310400,331) else (0x1807e01050418060201807e01050c050301807e0109040401807f05040810203e080003af0180020104023e0301020e30030110102003014040040301018001034002023d040001c03c03030e1060070101807c0303060830070101807c03030618060201807c03030e050301807c0309040401807f03060810203c08007c0402027e0103020240030104010302202003013e02043b040004b00180020101c03c0201091860070101807c0201090830070101807c03030501807e020601fc0201090810203a080008100202020e30030108200202021e20030140400803010180020639040004b00180020101c03807030e106007010180780703020c3007010180780703021c060201807807030e05030180780705040401807f03020c102038080003af01023808020206020180030140010308047c030140010308100202040c70030140010308010302200202041c0202101060030106024003010801030210300301080103022002021010200301400103083802023e0208370400,382))) else (if page<16 then (0x1e018020601f0080403033e400701018060100c0303060701018060100807030244080004b00180020101806010080601050701018060100804030342080003af0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030102023c0301020602020404380301020e0202040c02020808300301021e0202041c02020818020210102041040004b1010104b00180020101c03f0302040870070101c03f03020418060201c03f03020c050301c03f0306040401c03f05030501ff030204081060070101807f0302040830070101807f03020418060201807f03020c050301807f0306040401807f050408102040080003af0180020102043c03010404380301040c02020808300301041c0202081802021010200301404002023e1a9a02033e1a990203023e023f040004b00180020101c03e0105040870070101c03e01050418060201c03e01050c050301c03f020601fe010504081060070101807e01050408303e0800,397) else (if page<17 then (0x1e010080705050301e0100f030501e018020601f0080703023c400701018070080703021c0701018060180703020c0701018060100f03020448080003af018002011c1ab802031c1ab7020310010308010302041c030120010308010302040c03016020020270010310100202100802027e01030e0208030101800103200103100404030110100202100e02021801030808020218010308010302060247040001e010080601057c070101e0100807040401e0100e030501f0080601053c400701018060100e01050446080003af0180020110010308010304021e030120010308010304020e03016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030120010310010308020245040001e0100807040401e0100c03033e40440800,320) else (0x1001030408180301600103101002021c0410030120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d040004b1010104b00180020101e0100c03030678070101e0100c03033e060201e0100c0309050301e0100f030501e01c020601f00c030306384007010180700c0303061807010180601c030306084c080003af018002012001030401030208080301602004030160200202700103101002020c01030202024b040001e0100c03040401e0100e030501e01c02010938404a080003af01800201080820030110010308021e030110010308041c030110100202180810030120010308020e030120010308040c03010818020210100202100103080808030120010310020603012001031004020202020449040004b00180020101e010080703027c070101e0100807033e40480800,328)))) else (if page<21 then (if page<19 then (0x1800103200802020206020204040851040001e0100f03020478070101e0100f03023c060201e0100f0306050301e0100f05040401e01f020601f00f030204384007010180700f0302041807010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010104b00180020101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e010504384007010180700e0105041807010180601e010504084e080003af0102101002021c01030c040180030120010310027e030120010310010304087803012001031001030440020208384003010c04204d0400,335) else (if page<20 then (0x60220030108010302101003011e0208030118080257040004b00180020101e018060111304007010180780601050c105608001c04080301241ab40203241ab320030218080455040004b00180020101e018040311304007010180780403030e10540800180802021c0103040402021e010306010302020180030120010308010304010302404003012060200301080103040103021010030108780202601802021c0402021e01030202080301047c0202601c020218080202780402021e010306020403017e19da02037e19d90203027e0202601e020218080202780602021c0103040402027c020253040052010003af0180020110021e03011004020202021c0301100802020206020204041803016020020210101003010180010320020e0301018001032004020202020c510400,304) else (0x1807f030204081060080003af0180020102041c0301040418030102100202040c0202080810030160200202021e025f040001e01e0105040870070101e01e01050438060201e01e01050c050301e01e0109040401e01f020601fe010504083040070101807e01050408105e080003af0180020104021e030104080202020618030104100202020e0202080810030160200202041c040301018001032002025d040004b00180020101e01c0303060870070101e01c03030638060201e01c03030e050301e01c0309040401e01f020601fc030306083040070101807c03030608105c08007c04020202022003011e020403011c04025b040004b00180020101e01c0201113040070101807c02010908105a080003af0180020108021e03010804020202021c030108100202020e0202040c100301602002020818080301018001032002060301018001032004020202020459040004b00180020101e0180703020c70070101e0180703023c060201e01807030e050301e0180705040401e01f020601f80703020c304007010180780703020c10580800,406))) else (if page<23 then (if page<22 then (0xc04080301141ac40203141ac310030208080465040004b00180020101f008040321204064080008080202018419d40203018419d302030c010304040202018219d60203018219d502030e01030601030202018003017008080301047c0202700c020208080202780402020e010306020403017e19da02037e19d90203027e0202700e02020808020278060202061ad20203061ad102030c0103040402027c020263040062010003af0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030102021c0301020602020404180301020e0202040c020208081061040004b1010104b00180020101e01f0302040870070101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204083040600800,323) else (0x1f80601051c050301f807020601fe01050c10204076080004020603010c1acc02030c1acb0804040108020275040004b00180020101f80403030e106074080004b0018072030003af0180020102020c03010206020204040871040004b00180020101f00f0302041860070101f00f03020438060201f00f03021c050301f00f0306040401f00f05030501ff03020418204070080003af0180020102040c030104040803010e1aca02030e1ac90203020e026f040001f00e0105041860070101f00e01050438060201f00e01051c050301f00f020601fe0105041820406e080003af0180020104020e0301040802020206080301040c0403011002026d040001f00c0303061860070101f00c03030638060201f00c03031e050301f00f020601fc0303061820406c080004b001806a030003af0180020108020e03010804020202020c0301080808030110020603011004020202020469040004b00180020101f0080703021c60070101f0080703023c060201f00807031e050301f0080705040401f00f020601f80703021c204068080006021003010e0208030108080267040004b00180020101f0080601212040660800,434)) else (if page<24 then (0x80802023e01031e01030e0103060204030101c0201008040201018308000182010003af01800181030004b00180020101ff030204081060070101ff0302040830060201ff03020418050301ff03020c040401ff0306030501ff0504081020400180080003af01807f030004b00180020101fe010504081060070101fe0105040830060201fe01050418050301fe01050c040401fe0109030501ff0504081020407e080003af01807d030004b00180020101fc030306081060070101fc0303060830060201fc03030618050301fc03030e040401fc0309030501ff0306081020407c080003af0102018219d60203018219d50203020201800301022060030102404003017c19dc02037c19db7c0302061ad20203061ad1020404017c01030202027b040004b1010104b00180020101fc020109081060070101fc0201090830060201fc03020601fe0109081020407a080003af0180020102020479040004b00180020101f80703020c1060070101f80703020c30060201f80703021c050301f807030e040401f80705030501ff03020c10204078080003af01800201061ad20203061ad1020302060277040001f80601050c1060070101f80601050c3040760800,449) else (0x300103101002023001031008080301400103200103100206030140010320040202020204018904001010020218010308080202421a960203421a9502031e01030e010306024003013010020238010308080202221ab60203221ab502033e01030e0103060220030120200202380103180802023e01031e0103060210030120200202300103101002023e01031e01030e02080301221ab60203221ab5020320200202121ac60203121ac502033001031010020238010318010308080201870400018501001010400301380820030120200202380802023c0402023e0210030120200202101002021c0402021e02080301202002023001031010020238010318080401830400,261)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x30010310100202300103100e02018f040001e0100e01050438018e0800101002021c01030c0440030120010310023e030120010310010304080202020638030140010310010304021e0301020618030110300202201002023c0410030140010320010304020e0301400802020206080301043c020220200202201c020230100202300103100103040c040301400103200103100202018d040001e0100c03030638018c080001c0300c02010918070101c0201c02010908018a080010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022020020220010308180801890400,293) else (if page<27 then (0x4020603011c1abc02031c1abb0203201c02023808020218040403014001030802020195040001c0380403030e100194080001e018040201113001920800101040030120010310023e03012001031004020202023c03012001031008020202060202040438030120200202301020030140010310021e030140010310041c0301400103100802020206020204041803011030020220200202200103101010030140010320020e030140010320040c03014001032008020202060202040408019104001e01030e0240030120010310010302043c0301200838030140010310010302041c030104041803011030020220200202201010030140010320010302040c0301200802020404080301023e020220200202200103021e02018f0400,285) else (0x40010304010302100202080810030120200202201c02023e01031e0204030120200202201e02023c01031c0402023c01031c0202019b040003b1019a0200180840030120010308023e030120010308043c030120010308100202020e0202040c3003014001030804020202021c0301040c1003010838020220200202201808030140010320020603014001032004040199040020010308010302043c0301040c300301380820030140010308041c030140010308100202040c10030120200202200103081802023e02080301400103200103020404030120200202201e0202380802023801031806020197040001c0380601050c100196080008010304023e0301020e300301201802023c0408030140020601950400,278))) else (if page<29 then (0xc1acc02030c1acb0203300c020238080202080404030140010308020201a5040001f008040201212001a2080020023e030102023c03012008020202060202040438030120100202020e0202040c02020808300301202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f0302040830070101c03f030204081001a008001e0240030120010302043c0301200103020838030120010302100202040c02020808300301202002023e0220030102041c0301400103020818030140010302100202080810030120200202021e02019f04001c0440030120010304023e0301200103040838030120010304100202020e02020808300301400103040818030108081003012020040301200202019d04002001030401030208380301080830019b0400,307) else (if page<30 then (0x20838030108182003013c041003014001030408080301441a940203441a93400302141ac40203141ac30203301002023e01030e02040301301002023c01030c040201ab040001aa0100080840030110010308023e03013c1a9802033c1a97020310010308043c030110010308200202021e0202041c2003014001030804020202020c030108380202301002023008080301061ad00203061acf02034001031002060301041ad00203041acf020340010310040401a9040010010308010302043c0301041c200301380810030140010308040c03013008080301400103100103020404030130100202300e02023801030808020238010308060201a7040008010304023e0301021e200301300808030140010304020601a50400,282) else (0x210300301080103022002021010200301083802023e0208030140010302040401b7040003b101b6020004044003010801030410300301080103042002021010200301481a900203481a8f4003023c040803010402060301380804030140010308020201b5040001b401001010200301380804030104020201b3040010023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e03014004020202020c030102060801b104000e0240030110010302083803011001030220020208182003013e02100301400103020808030130100201af04000c0440030110010304083803011001030420020208182003014001030408080301441a940203441a9340030230100401ad040010010304083801ab0400,300)))) else (if page<34 then (if page<32 then (0x808020218010308010302060201c7040010010308010304021e030120010308010304020e030110100202100802021c01030c04080301200103100206030110100202100c020218010308080202180103080103040404030120010310010308020201c5040002023c0301020602020404380301020e0202040c02020808300301021e0202041c02020818020210102001c1040003b101c0020002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301421a960203421a95400302023e0201bf040004023e0301020e300301021e20030140020201bd0400020240030104010302202003013e020401bb040001fc02010908102001ba0800020e300301021e020210102001b90400060240030108103001b70400,298) else (if page<33 then (0x100103020e0201cf040003b101ce02000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030120010310020201cd040003b101cc020020010304010302080803011010040301101002021c0402020c010302020201cb0400080820030110010308021e03011c1ab802031c1ab7020310010308041c030110100202180810030120010308020e030120010308040c03010818020210100202100103080808030120010310020603012001031004020202020401c9040010010308010302041c030120010308010302040c030110100202100802021e01030e02080301200103100404030110100202100e020218080201c70400,275) else (0x20618030104100202020e100301041c04030120020201dd040002022003011e020403011c040201db040008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020401d90400060220030108010302101003011e0208030118080201d704001c0408030118080401d5040008010304010302101003011c0402021e010302020803010c1acc02030c1acb0203180802021e01030602040301180802021c010304040201d3040001d2010010021e03011004020202021c030110080202020602020404180301101010030120020e03012004020202020c0301200802020206020204040801d104000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100201cf0400,301))) else (if page<36 then (if page<35 then (0x1ff02850200061ad20203061ad104030202020201fb040003b101fa020002020401f90400020404030102060201f70400040206030108020201f5040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c0301080808030110020603011004020202020401e9040006021003010a1ace02030a1acd02030e0208030108080201e704000c0408030108080401e504000c1acc02030c1acb0203080802020e01030602040301080802020c010304040201e3040001e2010002021c0301020602020404180301020e0202040c020208081001e1040003b101e0020002041c030102080202040418030102100202040c02020808100301221ab60203221ab5200302021e0201df040004021e030104081801dd0400,337) else (0x1e3029f020035ba010101f9010101f5010101f3010101ef010101e9010101e7029d020001fb010101f7010101f5010101f1010101eb010101e7029b020035be010101fd010101f9010101f7010101f1010101ef010101eb0299020001ff010101fb010101f9010101f3010101f1010101eb029702000281010101f5010101ef0295020035c60101028501010281010101fd010101fb010101f7010101f302910200028701010283010101ff010101fd010101f9010101f3028f0200028901010281010101ff010101f9010101f7028d0200028d0101028501010281010101ff010101fb0289020035d00101028f0101028701010283010101fb0287020035d2010102910101028d01010289010102850101028102850200,280)) else (if page<37 then (0x1db010101d5010101d1010101cf02b5020001e3010101e1010101dd010101d7010101d3010101cf02b3020001e5010101e3010101dd010101db010101d7010101d302b1020035a8010101e7010101e5010101df010101dd010101d302af020035aa010101e9010101e7010101e1010101df010101d9010101d702ad020001eb010101e9010101e3010101e1010101db010101d702ab020035ae010101ed010101eb010101e5010101e1010101df010101db02a9020001ef010101ed010101e7010101e3010101e1010101db02a7020001e9010101e5010101e1010101df02a5020001f5010101f1010101ef010101eb010101e7010101e302a1020035b8010101f7010101f3010101f1010101ed010101e9029f0200,278) else (0x1b9010101b702cd020001cd010101c7010101c3010101c1010101bb010101b702cb0200358e010101cf010101c9010101c5010101c1010101bf010101bb02c9020001d1010101cb010101c7010101c3010101c1010101bb02c7020001d3010101cd010101c9010101c5010101c1010101bf02c502003596010101d5010101d3010101cf010101cb010101c7010101c302c1020001d7010101d5010101d1010101cd010101c9010101c302bf020001d9010101d7010101d3010101cf010101c9010101c702bd0200359c010101db010101d9010101d5010101d1010101cb010101c702bb020001cf02b9020035a0010101df010101dd010101d9010101d3010101d1010101cb02b7020035a2010101e1010101df02b50200,280))))) else (if page<44 then (if page<41 then (if page<39 then (0x1ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a302df020001bb010101b5010101b3010101af010101a9010101a702dd020034fc010101bd010101b7010101b1010101ab010101a702db020001bf010101b9010101b7010101b1010101af010101ab02d902003580010101c1010101bb010101b9010101b3010101b1010101ab02d702003582010101c3010101bd010101bb010101b5010101b1010101af02d5020001c5010101bf010101bd010101b7010101b3010101af02d3020001c7010101c1010101bd010101bb010101b7010101b302d102003588010101c9010101c3010101bf010101bd010101b9010101b302cf0200358a010101cb010101c5010101c1010101bf02cd0200,278) else (if page<40 then (0x197010101910101018f0101018b02f9020001a10101019d0101019901010193010101910101018b02f7020001a30101019f0101019b01010195010101910101018f02f5020034e6010101a7010101a30101019d0101019b010101970101019302f1020001a9010101a50101019f0101019d010101990101019302ef020001ab010101a7010101a10101019f010101990101019702ed020001af010101ab010101a5010101a10101019f0101019b02e9020034f0010101b1010101ad010101a7010101a30101019b02e7020034f2010101b3010101af010101a9010101a5010101a10101019f02e5020001b5010101b1010101ab010101a7010101a30101019f02e3020034f6010101b7010101b1010101af02e10200,278) else (0x19901010195010101930101018f0101018b03910200019f0101019b0101019701010195010101910101018b038f020001a10101019d0101019901010197010101910101018f038d020001a5010101a10101019d0101019901010197010101930389020001a7010101a30101019f0101019b01010199010101930387020001ab010101a7010101a30101019f0101019b01010197038302000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018302ff020034da0101019b01010197010101930101018f010101890101018702fd0200019d0101019901010195010101910101018b0101018702fb020034de0101019f0101019b02f90200,278))) else (if page<42 then (0x7b01017901017301016f03ab020001850101018301017d01017901017701017303a9020001870101018501017f01017b01017901017303a702000189010101870101018101017d01017901017703a50200018d01010189010101870101018301017f01017b03a10200018f0101018b01010189010101850101018101017b039f020001910101018d0101018b010101870101018101017f039d020001930101018f0101018d010101890101018301017f039b02000195010101910101018f010101890101018701010183039902000197010101910101018b010101890101018303970200019901010195010101930101018d010101890101018703950200019d03910200,260) else (if page<43 then (0x6501016101015d01015901015703c502006d01016b01016701016301015f01015b03c102006f01016d01016901016501016101015b03bf02006701016103bd02007301017101016d01016901016301015f03bb02007503b902007701017501017101016b01016901016303b702007901017701017301016d01016901016703b502007b01017901017501016f01016b01016703b302007d01017b01017501017301016f01016b03b102007f01017d01017701017501017101016b03af0200018101017f01017901017701017101016f03ad020001830101018103ab0200,221) else (0x4901014301013f03db02005701015101014f01014901014701014303d902005901015301015101014b01014901014303d702005b01015501015301014d01014901014703d502005d01015701015501014f01014b01014703d302005f01015901015501015301014f01014b03d102006101015b01015701015501015101014b03cf02006301015d01015901015701015101014f03cd02006501015f01015b01015901015301014f03cb02006701016101015d01015901015701015303c902006901016301015f01015b01015901015303c702006b03c50200,216)))) else (if page<47 then (if page<45 then (0x2703f502003f01013b01013501013301012f01012b03f102004101013d01013701013501013101012b03ef02004301013f01013901013701013101012f03ed02004701014301013d01013901013701013303e902004901014501013f01013b01013901013303e702004b01014701014101013d01013901013703e502004d01014901014301013f01013b01013703e302004f01014901014701014301013f01013b03e102005101014b01014901014501014101013b03df02005301014d01014b01014701014101013f03dd02005501014f01014d03db0200,216) else (if page<46 then (0x610101350101330101091d02010a1c04ca030004c9010004c7010004c5010004c1010004bf010004bd010004b901000204af02000204ab02000204a702000204a3020002049f020002049b02000204970200020493020002048f020002048b0200020487020002048302002f01012701012301011f01011b048102003101012d01012901012501012101011b03ff02003301012f01012b01012701012101011f03fd02003501013101012d01012901012301011f03fb02003701013301012f01012901012701012303f902003901013501013101012b01012901012303f702003b01013701013301012d01012903f50200,241) else (0x172892020117288e05d10300172dd60201172dd40201172dd205cf0300172dc20201172dc00201172dbe05cd03002893010117288005cb0300172db00201172dae0201172dac05c903001727d805c50300172d9e0201172d9c0201172d9a05c30300172d8a0201172d880201172d8605c103002d8b0101172cf80201172cf605bb030027b705b902002cf90101172ce405b703002ce505b5020005b1010005af010005ad010005a9010005a7010005a10100059f0100059d010005990100058f0100058d010005890100058101002c04ff02002e01010204fd020004fb010004f9010004f7010004f501002104f0020004ef010004ed01004401012a01011801011604e702001f0b04e6030004e3010004e1010004d9010004d7010004d1010004cf010004cd01002601012c02161b04cb0500,307))) else (if page<49 then (if page<48 then (0x172ffc0201172ffa0201172ff806910300172aa8068d0300172fec0201172fea0201172fe80201172fe6068b0300172a9406890300172fda0201172fd80201172fd60201172fd406870300172fc60201172fc40201172fc20201172fc006850300172fb40201172fb20201172fb005ff0300172fa00201172f9e0201172f9c05fd0300172f8e0201172f8c0201172f8a05f90300172efe0201172efc0201172efa0201172ef805f30300172ee80201172ee60201172ee405f103001729ac02011729a805ef0300172ed80201172ed60201172ed40201172ed205eb0300172984020117298005e90300172ec60201172ec40201172ec20201172ec005e703001728f202011728ee05e30300172ea20201172ea00201172e9e0201172e9c05df0300172e8e0201172e8c0201172e8a0201172e8805dd0300172dfa0201172df80201172df605d903001728ba02011728b605d70300172dea0201172de80201172de60201172de405d30300,362) else (0x1530e302001530e102001530cd02001530cb02001530b702001530b502001530a1020015308b02001530870200152ff50200152ff10200152fdf0200152fdb0200152fc90200152fc50200152fb30200152faf0200152f850200152f810200152ebf0200152ebb0200152ea90200152ea50200152dfb0200152df70200152db50200152d870200152cf10200172bd006b10300173192020117319006af03001730fe02011730fc02011730fa06ad0300172bbe06ab03001730ec02011730ea02011730e806a90300172b980201172b9606a503001730dc02011730da02011730d802011730d606a303001730c802011730c602011730c402011730c206a103001730b802011730b602011730b402011730b202011730b0069b0300172ae00201172ade069903001730a602011730a402011730a202011730a0020117309e06970300173090020117308e020117308c020117308a06950300,344)) else (if page<50 then (0x1535870200153585020015358302001534ef02001534db02001534d902001534d702001534d502001534c502001534c302001534c102001534bf02001534af02001534ad02001534ab02001534a902001534a7020015349902001534970200153495020015349302001534910200153483020015348102001533ff02001533fd02001533fb02001533eb02001533e902001533e702001533e502001533d502001533d302001533d102001533cf02001533bb02001533a702001533a502001533a302001533a10200153391020015338f020015338d020015338b02001532f902001532f702001532f502001532e302001532e102001532df02001532cb02001532c902001532c702001532b302001532b1020015329b0200329901001531eb02001531d502001531d302001531a702001531a50200153191020015318f0200,319) else (0x37d901001537c302001537c102001537ad02001537ab02001537a90200153797020015379502001537930200153791020015378102001536ff02001536fd02001536fb02001536eb02001536e902001536e702001536e502001536e302001536d502001536d302001536d102001536cf02001536cd02001536bd02001536bb02001536b902001536b702001536b502001536a502001536a302001536a1020015369f020015368f020015368d020015368b020015368902001535f902001535f702001535f502001535f302001535e302001535e102001535df02001535dd02001535db02001535cb02001535c902001535c702001535c502001535b502001535b302001535b102001535af020015359f020015359d020015359b020015359902001535890200,294))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2.u25Bank0 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2.u25Bank0).symm
def seedNeed : Nat := 0x7ffdffbffffffffffffffefebfffffff7ffff7ffffffffffffffffffffffffffffffffffffff7ffbfffc807ff81b81f947823ffffffa21fe3ffffe00250220225e0fff7fff03ffff1c1fc05df0f707f780101ffe0408004003f8000007ffff80003f03ffffc08100080001000fffe07ffc8fffff000f0204002001e000007ffec28000587fea8181000407fff0804c173047c1330217e000fc2003bf801c04005ffff400049f37fffff989d7ef8707fe9000030c6fe19fffba70cf5fe00507d74cb575d3dc0f1c00003d42b04000000000648cb7c7fffffff81f1f3c79876380dff54c180380c236ffffffff0833fdf4003a09067a004829fffffffffffe02080119004ccc120040f99ea1e07c0515c31ff0002f7f00003ef0633ffff04078758da81800be001353fbffffffffffdec0148018801800fd87ffffffffff86701c40fe03f83fbfff5be008542103fbffeb14d01fffdf20cbf7e7cf7dfe7ebdfc17e409ae0c1fff15ffffb74113cfd80810003f0082020e400f1c003edabff0118000000c1fe1af900000007ff0017fabfff05ffffffffffff
def seedValue (i : Nat) : Nat := bankIn (if i<3259 then if seedNeed.testBit i then i else 0 else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<3259, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2.u25Bank0) j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  rw [bankInEq]
  split
  · split
    · exact h _ (by assumption)
    · exact h 0 (by decide)
  · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1,0xe005,3,0x42fc8000⟩,
⟨8,0x16005,3,0x202fc8000⟩,
⟨12,0x26005,3,0x302fc8000⟩,
⟨23,0x16007,3,0x5c2fc8000⟩,
⟨27,0x26007,3,0x6c2fc8000⟩,
⟨33,0x2600b,3,0x842fc8000⟩,
⟨36,0x11600b,3,0x902fc8000⟩,
⟨41,0x126013,3,0xa42fc8000⟩,
⟨2,0x34012005,2,0x10000⟩,
⟨3,0x54012005,2,0x18000⟩,
⟨4,0x94012005,2,0x20000⟩,
⟨5,0x114012005,2,0x28000⟩,
⟨9,0x5401a005,2,0x48000⟩,
⟨10,0x9401a005,2,0x50000⟩,
⟨11,0x11401a005,2,0x58000⟩,
⟨13,0x11402a005,2,0x68000⟩,
⟨16,0x11404a005,2,0x80000⟩,
⟨19,0x3c012007,2,0x98000⟩,
⟨20,0x5c012007,2,0xa0000⟩,
⟨21,0x9c012007,2,0xa8000⟩,
⟨22,0x11c012007,2,0xb0000⟩,
⟨24,0x5c01e007,2,0xc0000⟩,
⟨25,0x9c01e007,2,0xc8000⟩,
⟨26,0x11c01e007,2,0xd0000⟩,
⟨28,0x9c02e007,2,0xe0000⟩,
⟨29,0x11c02e007,2,0xe8000⟩,
⟨30,0x11c04e007,2,0xf0000⟩,
⟨31,0x1a00b,3,0x7c16a8000⟩,
⟨32,0x1e00b,3,0x8016a8000⟩,
⟨34,0x3600b,3,0x8816a8000⟩,
⟨35,0x9600b,3,0x8c16a8000⟩,
⟨37,0x2a013,3,0x942670000⟩,
⟨38,0x2e013,3,0x982670000⟩,
⟨39,0x36013,3,0x9c2670000⟩,
⟨40,0x66013,3,0xa02670000⟩,
⟨390,0x74032015,2,0xc3034e⟩,
⟨75,0x6402a005,2,0x25834e⟩,
⟨392,0x154032015,2,0xc4034e⟩,
⟨76,0x7402a005,2,0x26034e⟩,
⟨396,0x15403a015,2,0xc6034e⟩,
⟨77,0x15402a005,2,0x26834e⟩,
⟨42,0x23,4,0x54157416a8000⟩,
⟨642,0xb4052025,2,0x141034e⟩,
⟨78,0xa404a005,2,0x27034e⟩,
⟨644,0x194052025,2,0x142034e⟩,
⟨79,0xb404a005,2,0x27834e⟩,
⟨647,0x19405a025,2,0x143834e⟩,
⟨80,0x19404a005,2,0x28034e⟩,
⟨57,0x49014806401600a004a004,2,0x1c802a⟩,
⟨652,0x14a025,3,0xa303d4834e⟩,
⟨99,0x49814c06601b00b804e006,2,0x31802a⟩,
⟨98,0x49814c06601b00a004e006,2,0x31002a⟩,
⟨97,0x49814c06601700a004e006,2,0x30802a⟩,
⟨634,0x49814c06601b00b8050027,2,0x13d002a⟩,
⟨96,0x49814c03601700a004e006,2,0x30002a⟩,
⟨726,0x5e02d,3,0xb583b802d5⟩,
⟨729,0x7602d,3,0xb643b802d5⟩,
⟨214,0x5a00b,3,0x3583b802d5⟩,
⟨733,0xd602d,3,0xb743b802d5⟩,
⟨739,0x7602f,3,0xb8c3b802d5⟩,
⟨215,0x5e00b,3,0x35c3b802d5⟩,
⟨741,0xd602f,3,0xb943b802d5⟩,
⟨216,0x7600b,3,0x3603b802d5⟩,
⟨746,0xd603b,3,0xba83b802d5⟩,
⟨217,0xd600b,3,0x3643b802d5⟩,
⟨208,0x25406a01d00b805800a,3,0x34016a802a⟩,
⟨734,0x15a02d,3,0xb783b802d5⟩,
⟨742,0x15e02f,3,0xb983b802d5⟩,
⟨747,0x17603b,3,0xbac3b802d5⟩,
⟨752,0x1d606b,3,0xbc03b802d5⟩,
⟨645,0xc405a025,2,0x14282d5⟩,
⟨727,0xf406202d,2,0x16b82d5⟩,
⟨253,0xc405a00d,2,0x7e82d5⟩,
⟨728,0x1b406202d,2,0x16c02d5⟩,
⟨252,0xb404a00d,2,0x7e02d5⟩,
⟨646,0x1b405a025,2,0x14302d5⟩,
⟨254,0xf405a00d,2,0x7f02d5⟩,
⟨730,0x1b407a02d,2,0x16d02d5⟩,
⟨255,0x1b405a00d,2,0x7f82d5⟩,
⟨673,0xc405e027,2,0x15082d5⟩,
⟨737,0xfc06202f,2,0x17082d5⟩,
⟨301,0xc405e00f,2,0x9682d5⟩,
⟨738,0x1bc06202f,2,0x17102d5⟩,
⟨674,0xfc05e027,2,0x15102d5⟩,
⟨300,0xbc04e00f,2,0x9602d5⟩,
⟨675,0x1bc05e027,2,0x15182d5⟩,
⟨302,0xfc05e00f,2,0x9702d5⟩,
⟨740,0x1bc07e02f,2,0x17202d5⟩,
⟨303,0x1bc05e00f,2,0x9782d5⟩,
⟨837,0xec06e033,2,0x1a2834e⟩,
⟨375,0x4c816407201d00d8066012,2,0xbb802a⟩,
⟨838,0x72033,3,0xd183d4834e⟩,
⟨839,0x7a033,3,0xd1c3d4834e⟩,
⟨648,0x66025,3,0xa203d4834e⟩,
⟨398,0x66015,3,0x6383d4834e⟩,
⟨840,0xea033,3,0xd203d4834e⟩,
⟨849,0x7a039,3,0xd443d4834e⟩,
⟨649,0x72025,3,0xa243d4834e⟩,
⟨399,0x72015,3,0x63c3d4834e⟩,
⟨851,0xea039,3,0xd4c3d4834e⟩,
⟨650,0x7a025,3,0xa283d4834e⟩,
⟨400,0x7a015,3,0x6403d4834e⟩,
⟨855,0xea03d,3,0xd5c3d4834e⟩,
⟨397,0x4a015,3,0x6343d4834e⟩,
⟨651,0xea025,3,0xa2c3d4834e⟩,
⟨401,0xea015,3,0x6443d4834e⟩,
⟨385,0x4d00e803c01c00c8048014,2,0xc0834e⟩,
⟨852,0x172039,3,0xd503d4834e⟩,
⟨864,0x1ea075,3,0xd803d4834e⟩,
⟨847,0x104072037,2,0x1a7834e⟩,
⟨712,0xe406e029,2,0x164034e⟩,
⟨470,0xe406e019,2,0xeb034e⟩,
⟨848,0x1e4072037,2,0x1a8034e⟩,
⟨713,0x104072029,2,0x164834e⟩,
⟨471,0x104072019,2,0xeb834e⟩,
⟨850,0x1e4082039,2,0x1a9034e⟩,
⟨469,0xe4052019,2,0xea834e⟩,
⟨714,0x1e4072029,2,0x165034e⟩,
⟨472,0x1e4072019,2,0xec034e⟩,
⟨508,0xf407601b,2,0xfe02d5⟩,
⟨743,0xfc076033,2,0x17382d5⟩,
⟨509,0xfc07601b,2,0xfe82d5⟩,
⟨745,0x1ec07e03b,2,0x17482d5⟩,
⟨507,0xec06601b,2,0xfd82d5⟩,
⟨744,0x1ec076033,2,0x17402d5⟩,
⟨510,0x1ec07601b,2,0xff02d5⟩,
⟨853,0x10407a03b,2,0x1aa834e⟩,
⟨540,0xf407601d,2,0x10e034e⟩,
⟨778,0x10407a02d,2,0x185034e⟩,
⟨541,0x10407a01d,2,0x10e834e⟩,
⟨854,0x1f408203d,2,0x1ab034e⟩,
⟨539,0xf405a01d,2,0x10d834e⟩,
⟨779,0x1f407a02d,2,0x185834e⟩,
⟨542,0x1f407a01d,2,0x10f034e⟩,
⟨43,0x43,4,0x5615742670000⟩,
⟨59,0x51018806402a013008a004,2,0x1d802b⟩,
⟨58,0x510188054026012008a004,2,0x1d002b⟩,
⟨1017,0x51018806402a0130090045,2,0x1fc802b⟩,
⟨103,0x51818c06602b013808e006,2,0x33802b⟩,
⟨102,0x51818c06602b012008e006,2,0x33002b⟩,
⟨101,0x51818c066027012008e006,2,0x32802b⟩,
⟨100,0x51818c056027012008e006,2,0x32002b⟩,
⟨1018,0x51818c06602b0138090047,2,0x1fd002b⟩,
⟨212,0x52819406a02d013809600a,2,0x6a002b⟩,
⟨211,0x52819406a02d013009600a,2,0x69802b⟩,
⟨210,0x52819406a027013009600a,2,0x69002b⟩,
⟨1231,0xae055,3,0x133c42c04ce⟩,
⟨1234,0xb6055,3,0x134842c04ce⟩,
⟨1236,0xe6055,3,0x135042c04ce⟩,
⟨379,0xaa013,3,0x5ec42c04ce⟩,
⟨1242,0xb6057,3,0x136842c04ce⟩,
⟨1244,0xe6057,3,0x137042c04ce⟩,
⟨380,0xae013,3,0x5f042c04ce⟩,
⟨1249,0xe605b,3,0x138442c04ce⟩,
⟨381,0xb6013,3,0x5f442c04ce⟩,
⟨382,0xe6013,3,0x5f842c04ce⟩,
⟨376,0x2a407202d01580a8012,3,0x5e0267002b⟩,
⟨1237,0x1aa055,3,0x135442c04ce⟩,
⟨1245,0x1ae057,3,0x137442c04ce⟩,
⟨1250,0x1b605b,3,0x138842c04ce⟩,
⟨1254,0x1e6073,3,0x139842c04ce⟩,
⟨1232,0x1740b2055,2,0x26804ce⟩,
⟨1044,0x1640aa045,2,0x20a04ce⟩,
⟨1233,0x1d40b2055,2,0x26884ce⟩,
⟨405,0x1640aa015,2,0xca84ce⟩,
⟨1045,0x1740aa045,2,0x20a84ce⟩,
⟨1235,0x1d40ba055,2,0x26984ce⟩,
⟨406,0x1740aa015,2,0xcb04ce⟩,
⟨1046,0x1d40aa045,2,0x20b04ce⟩,
⟨404,0x15408a015,2,0xca04ce⟩,
⟨1240,0x17c0b2057,2,0x26c04ce⟩,
⟨1072,0x1640ae047,2,0x21804ce⟩,
⟨1241,0x1dc0b2057,2,0x26c84ce⟩,
⟨443,0x1640ae017,2,0xdd84ce⟩,
⟨1073,0x17c0ae047,2,0x21884ce⟩,
⟨1243,0x1dc0be057,2,0x26d84ce⟩,
⟨444,0x17c0ae017,2,0xde04ce⟩,
⟨1074,0x1dc0ae047,2,0x21904ce⟩,
⟨442,0x15c08e017,2,0xdd04ce⟩,
⟨445,0x1dc0ae017,2,0xde84ce⟩,
⟨1246,0x17c0ba05b,2,0x26f04ce⟩,
⟨1121,0x1740b604b,2,0x23084ce⟩,
⟨1247,0x1ec0ba05b,2,0x26f84ce⟩,
⟨513,0x1740b601b,2,0x10084ce⟩,
⟨1122,0x17c0b604b,2,0x23104ce⟩,
⟨1248,0x1ec0be05b,2,0x27004ce⟩,
⟨514,0x17c0b601b,2,0x10104ce⟩,
⟨1123,0x1ec0b604b,2,0x23184ce⟩,
⟨512,0x16c09601b,2,0x10004ce⟩,
⟨515,0x1ec0b601b,2,0x10184ce⟩,
⟨1374,0xce065,3,0x1578449055d⟩,
⟨1379,0xd6065,3,0x158c449055d⟩,
⟨1381,0xe6065,3,0x1594449055d⟩,
⟨1387,0xd6067,3,0x15ac449055d⟩,
⟨1389,0xe6067,3,0x15b4449055d⟩,
⟨1391,0xe606b,3,0x15bc449055d⟩,
⟨635,0x16203901a80cc064,4,0x4f61574015802a⟩,
⟨1382,0x1ca065,3,0x1598449055d⟩,
⟨1390,0x1ce067,3,0x15b8449055d⟩,
⟨1375,0x1b40d2065,2,0x2af855d⟩,
⟨1376,0x1d40d2065,2,0x2b0055d⟩,
⟨1047,0x1a40ca045,2,0x20b855d⟩,
⟨656,0x1a40ca025,2,0x148055d⟩,
⟨1380,0x1d40da065,2,0x2b2055d⟩,
⟨1048,0x1b40ca045,2,0x20c055d⟩,
⟨657,0x1b40ca025,2,0x148855d⟩,
⟨1049,0x1d40ca045,2,0x20c855d⟩,
⟨655,0x19408a025,2,0x147855d⟩,
⟨1385,0x1bc0d2067,2,0x2b4855d⟩,
⟨1386,0x1dc0d2067,2,0x2b5055d⟩,
⟨1075,0x1a40ce047,2,0x219855d⟩,
⟨686,0x1a40ce027,2,0x157055d⟩,
⟨1388,0x1dc0de067,2,0x2b6055d⟩,
⟨1076,0x1bc0ce047,2,0x21a055d⟩,
⟨687,0x1bc0ce027,2,0x157855d⟩,
⟨1077,0x1dc0ce047,2,0x21a855d⟩,
⟨688,0x1dc0ce027,2,0x158055d⟩,
⟨685,0x19c08e027,2,0x156855d⟩,
⟨749,0xda06b,3,0xbb42ae82d5⟩,
⟨750,0xde06b,3,0xbb82ae82d5⟩,
⟨751,0xf606b,3,0xbbc2ae82d5⟩,
⟨748,0xd604b,3,0xbb02ae82d5⟩,
⟨1251,0xea073,3,0x138c2ae84ce⟩,
⟨1252,0xee073,3,0x13902ae84ce⟩,
⟨1253,0xf6073,3,0x13942ae84ce⟩,
⟨844,0xe6033,3,0xd302ae84ce⟩,
⟨863,0x1f40f2075,2,0x1af834e⟩,
⟨861,0x1e40ea065,2,0x1ae834e⟩,
⟨859,0x1e40ea055,2,0x1ad834e⟩,
⟨862,0x1f40ea065,2,0x1af034e⟩,
⟨860,0x1f40ea055,2,0x1ae034e⟩,
⟨858,0x1d40ca055,2,0x1ad034e⟩,
⟨44,0x116087,3,0xb02fc8000⟩,
⟨45,0x126087,3,0xb42fc8000⟩,
⟨48,0x12608b,3,0xc02fc8000⟩,
⟨1530,0x6081840a2049022810c084,2,0x2fd05f9⟩,
⟨1531,0x23c112087,2,0x2fd85f9⟩,
⟨1532,0x25c112087,2,0x2fe05f9⟩,
⟨1533,0x29c112087,2,0x2fe85f9⟩,
⟨1534,0x31c112087,2,0x2ff05f9⟩,
⟨1535,0x25c11e087,2,0x2ff85f9⟩,
⟨1536,0x29c11e087,2,0x30005f9⟩,
⟨1537,0x31c11e087,2,0x30085f9⟩,
⟨1538,0x29c12e087,2,0x30105f9⟩,
⟨1539,0x31c12e087,2,0x30185f9⟩,
⟨1540,0x31c14e087,2,0x30205f9⟩,
⟨1541,0x11a08b,3,0x18143b805f9⟩,
⟨1542,0x11e08b,3,0x18183b805f9⟩,
⟨1543,0x13608b,3,0x181c3b805f9⟩,
⟨1544,0x19608b,3,0x18203b805f9⟩,
⟨1545,0x12a093,3,0x182442c05f9⟩,
⟨1546,0x12e093,3,0x182842c05f9⟩,
⟨1547,0x136093,3,0x182c42c05f9⟩,
⟨1548,0x166093,3,0x183042c05f9⟩,
⟨1722,0x274132095,2,0x35d07a9⟩,
⟨1724,0x354132095,2,0x35e07a9⟩,
⟨1730,0x35413a095,2,0x36107a9⟩,
⟨1549,0xa3,4,0xc1a22483b805f9⟩,
⟨1851,0x2b41520a5,2,0x39d87a9⟩,
⟨1853,0x3941520a5,2,0x39e87a9⟩,
⟨1858,0x39415a0a5,2,0x3a107a9⟩,
⟨640,0x6901c80ac0540294108024,2,0x140060d⟩,
⟨663,0x6981cc0b6057029c10c026,2,0x14b860d⟩,
⟨662,0x6981cc0b6054029c10c026,2,0x14b060d⟩,
⟨661,0x6981cc0ae054029c10c026,2,0x14a860d⟩,
⟨664,0x6981cc0b605702a014e026,2,0x14c060d⟩,
⟨660,0x69816c0ae054029c10c026,2,0x14a060d⟩,
⟨757,0x15e0ad,3,0xbd43b802d5⟩,
⟨758,0x1760ad,3,0xbd83b802d5⟩,
⟨753,0x15a08b,3,0xbc43b802d5⟩,
⟨759,0x1d60ad,3,0xbdc3b802d5⟩,
⟨762,0x1760af,3,0xbe83b802d5⟩,
⟨754,0x15e08b,3,0xbc83b802d5⟩,
⟨763,0x1d60af,3,0xbec3b802d5⟩,
⟨755,0x17608b,3,0xbcc3b802d5⟩,
⟨766,0x1d60bb,3,0xbf83b802d5⟩,
⟨756,0x1d608b,3,0xbd03b802d5⟩,
⟨1626,0x3540ea05d02b815808a,3,0x19683b8060d⟩,
⟨1856,0x2c415a0a5,2,0x3a00770⟩,
⟨1905,0x2f41620ad,2,0x3b88770⟩,
⟨1647,0x2c415a08d,2,0x3378770⟩,
⟨1906,0x3b41620ad,2,0x3b90770⟩,
⟨1646,0x2b414a08d,2,0x3370770⟩,
⟨1857,0x3b415a0a5,2,0x3a08770⟩,
⟨1648,0x2f415a08d,2,0x3380770⟩,
⟨1907,0x3b417a0ad,2,0x3b98770⟩,
⟨1649,0x3b415a08d,2,0x3388770⟩,
⟨1868,0x2c415e0a7,2,0x3a60770⟩,
⟨1908,0x2fc1620af,2,0x3ba0770⟩,
⟨1677,0x2c415e08f,2,0x3468770⟩,
⟨1909,0x3bc1620af,2,0x3ba8770⟩,
⟨1869,0x2fc15e0a7,2,0x3a68770⟩,
⟨1676,0x2bc14e08f,2,0x3460770⟩,
⟨1870,0x3bc15e0a7,2,0x3a70770⟩,
⟨1678,0x2fc15e08f,2,0x3470770⟩,
⟨1910,0x3bc17e0af,2,0x3bb0770⟩,
⟨1679,0x3bc15e08f,2,0x3478770⟩,
⟨1958,0x2ec16e0b3,2,0x3d307a9⟩,
⟨835,0x6c81e40ba05b02cc124032,2,0x1a1860d⟩,
⟨876,0x1720b3,3,0xdb03d4834e⟩,
⟨877,0x17a0b3,3,0xdb43d4834e⟩,
⟨872,0x1660a5,3,0xda03d4834e⟩,
⟨868,0x166095,3,0xd903d4834e⟩,
⟨878,0x1ea0b3,3,0xdb83d4834e⟩,
⟨879,0x17a0b9,3,0xdbc3d4834e⟩,
⟨873,0x1720a5,3,0xda43d4834e⟩,
⟨869,0x172095,3,0xd943d4834e⟩,
⟨880,0x1ea0b9,3,0xdc03d4834e⟩,
⟨874,0x17a0a5,3,0xda83d4834e⟩,
⟨870,0x17a095,3,0xd983d4834e⟩,
⟨881,0x1ea0bd,3,0xdc43d4834e⟩,
⟨867,0x14a095,3,0xd8c3d4834e⟩,
⟨875,0x1ea0a5,3,0xdac3d4834e⟩,
⟨871,0x1ea095,3,0xd9c3d4834e⟩,
⟨1719,0x6d01e80bc05c02c8148094,2,0x35b87a9⟩,
⟨1962,0x3041720b7,2,0x3d507a9⟩,
⟨1890,0x2e416e0a9,2,0x3b107a9⟩,
⟨1765,0x2e416e099,2,0x37287a9⟩,
⟨1963,0x3e41720b7,2,0x3d587a9⟩,
⟨1891,0x3041720a9,2,0x3b187a9⟩,
⟨1766,0x304172099,2,0x37307a9⟩,
⟨1964,0x3e41820b9,2,0x3d607a9⟩,
⟨1764,0x2e4152099,2,0x37207a9⟩,
⟨1892,0x3e41720a9,2,0x3b207a9⟩,
⟨1767,0x3e4172099,2,0x37387a9⟩,
⟨1789,0x2f417609b,2,0x37e8770⟩,
⟨1915,0x2fc1760b3,2,0x3bd8770⟩,
⟨1790,0x2fc17609b,2,0x37f0770⟩,
⟨1917,0x3ec17e0bb,2,0x3be8770⟩,
⟨1788,0x2ec16609b,2,0x37e0770⟩,
⟨1916,0x3ec1760b3,2,0x3be0770⟩,
⟨1791,0x3ec17609b,2,0x37f8770⟩,
⟨1965,0x30417a0bb,2,0x3d687a9⟩,
⟨1925,0x30417a0ad,2,0x3c287a9⟩,
⟨1799,0x30417a09d,2,0x38387a9⟩,
⟨1966,0x3f41820bd,2,0x3d707a9⟩,
⟨1798,0x2f415a09d,2,0x38307a9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a1 : List (Nat × Nat) := [(1,0xe005),(2,0x34012005),(3,0x54012005),(4,0x94012005),(5,0x114012005),(8,0x16005),(9,0x5401a005),(10,0x9401a005),(11,0x11401a005),(12,0x26005),(13,0x11402a005),(16,0x11404a005),(19,0x3c012007),(20,0x5c012007),(21,0x9c012007),(22,0x11c012007),(23,0x16007),(24,0x5c01e007),(25,0x9c01e007),(26,0x11c01e007),(27,0x26007),(28,0x9c02e007),(29,0x11c02e007),(30,0x11c04e007),(31,0x1a00b),(32,0x1e00b),(33,0x2600b),(34,0x3600b),(35,0x9600b),(36,0x11600b),(37,0x2a013),(38,0x2e013),(39,0x36013),(40,0x66013),(41,0x126013),(42,0x23),(43,0x43),(44,0x116087),(45,0x126087),(48,0x12608b),(57,0x49014806401600a004a004),(58,0x510188054026012008a004),(59,0x51018806402a013008a004),(75,0x6402a005),(76,0x7402a005),(77,0x15402a005),(78,0xa404a005),(79,0xb404a005),(80,0x19404a005),(96,0x49814c03601700a004e006),(97,0x49814c06601700a004e006),(98,0x49814c06601b00a004e006),(99,0x49814c06601b00b804e006),(100,0x51818c056027012008e006),(101,0x51818c066027012008e006),(102,0x51818c06602b012008e006),(103,0x51818c06602b013808e006),(208,0x25406a01d00b805800a),(210,0x52819406a027013009600a),(211,0x52819406a02d013009600a),(212,0x52819406a02d013809600a),(214,0x5a00b),(215,0x5e00b),(216,0x7600b),(217,0xd600b),(252,0xb404a00d),(253,0xc405a00d),(254,0xf405a00d),(255,0x1b405a00d),(300,0xbc04e00f),(301,0xc405e00f),(302,0xfc05e00f),(303,0x1bc05e00f),(375,0x4c816407201d00d8066012),(376,0x2a407202d01580a8012),(379,0xaa013),(380,0xae013),(381,0xb6013),(382,0xe6013),(385,0x4d00e803c01c00c8048014),(390,0x74032015),(392,0x154032015),(396,0x15403a015),(397,0x4a015),(398,0x66015),(399,0x72015),(400,0x7a015),(401,0xea015),(404,0x15408a015),(405,0x1640aa015),(406,0x1740aa015),(442,0x15c08e017),(443,0x1640ae017),(444,0x17c0ae017),(445,0x1dc0ae017),(469,0xe4052019),(470,0xe406e019),(471,0x104072019),(472,0x1e4072019),(507,0xec06601b),(508,0xf407601b),(509,0xfc07601b),(510,0x1ec07601b),(512,0x16c09601b),(513,0x1740b601b),(514,0x17c0b601b),(515,0x1ec0b601b),(539,0xf405a01d),(540,0xf407601d),(541,0x10407a01d),(542,0x1f407a01d),(634,0x49814c06601b00b8050027),(635,0x16203901a80cc064),(640,0x6901c80ac0540294108024),(642,0xb4052025),(644,0x194052025),(645,0xc405a025),(646,0x1b405a025),(647,0x19405a025),(648,0x66025),(649,0x72025),(650,0x7a025),(651,0xea025),(652,0x14a025),(655,0x19408a025),(656,0x1a40ca025),(657,0x1b40ca025),(660,0x69816c0ae054029c10c026),(661,0x6981cc0ae054029c10c026),(662,0x6981cc0b6054029c10c026),(663,0x6981cc0b6057029c10c026),(664,0x6981cc0b605702a014e026),(673,0xc405e027),(674,0xfc05e027),(675,0x1bc05e027),(685,0x19c08e027),(686,0x1a40ce027),(687,0x1bc0ce027),(688,0x1dc0ce027),(712,0xe406e029),(713,0x104072029),(714,0x1e4072029),(726,0x5e02d),(727,0xf406202d),(728,0x1b406202d),(729,0x7602d),(730,0x1b407a02d),(733,0xd602d),(734,0x15a02d),(737,0xfc06202f),(738,0x1bc06202f),(739,0x7602f),(740,0x1bc07e02f),(741,0xd602f),(742,0x15e02f),(743,0xfc076033),(744,0x1ec076033),(745,0x1ec07e03b),(746,0xd603b),(747,0x17603b),(748,0xd604b),(749,0xda06b),(750,0xde06b),(751,0xf606b),(752,0x1d606b),(753,0x15a08b),(754,0x15e08b),(755,0x17608b),(756,0x1d608b),(757,0x15e0ad),(758,0x1760ad),(759,0x1d60ad),(762,0x1760af),(763,0x1d60af),(766,0x1d60bb),(778,0x10407a02d),(779,0x1f407a02d),(835,0x6c81e40ba05b02cc124032),(837,0xec06e033),(838,0x72033),(839,0x7a033),(840,0xea033),(844,0xe6033),(847,0x104072037),(848,0x1e4072037),(849,0x7a039),(850,0x1e4082039),(851,0xea039),(852,0x172039),(853,0x10407a03b),(854,0x1f408203d),(855,0xea03d),(858,0x1d40ca055),(859,0x1e40ea055),(860,0x1f40ea055),(861,0x1e40ea065),(862,0x1f40ea065),(863,0x1f40f2075),(864,0x1ea075),(867,0x14a095),(868,0x166095),(869,0x172095),(870,0x17a095),(871,0x1ea095),(872,0x1660a5),(873,0x1720a5),(874,0x17a0a5),(875,0x1ea0a5),(876,0x1720b3),(877,0x17a0b3),(878,0x1ea0b3),(879,0x17a0b9),(880,0x1ea0b9),(881,0x1ea0bd),(1017,0x51018806402a0130090045),(1018,0x51818c06602b0138090047),(1044,0x1640aa045),(1045,0x1740aa045),(1046,0x1d40aa045),(1047,0x1a40ca045),(1048,0x1b40ca045),(1049,0x1d40ca045),(1072,0x1640ae047),(1073,0x17c0ae047),(1074,0x1dc0ae047),(1075,0x1a40ce047),(1076,0x1bc0ce047),(1077,0x1dc0ce047),(1121,0x1740b604b),(1122,0x17c0b604b),(1123,0x1ec0b604b),(1231,0xae055),(1232,0x1740b2055),(1233,0x1d40b2055),(1234,0xb6055),(1235,0x1d40ba055),(1236,0xe6055),(1237,0x1aa055),(1240,0x17c0b2057),(1241,0x1dc0b2057),(1242,0xb6057),(1243,0x1dc0be057),(1244,0xe6057),(1245,0x1ae057),(1246,0x17c0ba05b),(1247,0x1ec0ba05b),(1248,0x1ec0be05b),(1249,0xe605b),(1250,0x1b605b),(1251,0xea073),(1252,0xee073),(1253,0xf6073),(1254,0x1e6073),(1374,0xce065),(1375,0x1b40d2065),(1376,0x1d40d2065),(1379,0xd6065),(1380,0x1d40da065),(1381,0xe6065),(1382,0x1ca065),(1385,0x1bc0d2067),(1386,0x1dc0d2067),(1387,0xd6067),(1388,0x1dc0de067),(1389,0xe6067),(1390,0x1ce067),(1391,0xe606b),(1530,0x6081840a2049022810c084),(1531,0x23c112087),(1532,0x25c112087),(1533,0x29c112087),(1534,0x31c112087),(1535,0x25c11e087),(1536,0x29c11e087),(1537,0x31c11e087),(1538,0x29c12e087),(1539,0x31c12e087),(1540,0x31c14e087),(1541,0x11a08b),(1542,0x11e08b),(1543,0x13608b),(1544,0x19608b),(1545,0x12a093),(1546,0x12e093),(1547,0x136093),(1548,0x166093),(1549,0xa3),(1626,0x3540ea05d02b815808a),(1646,0x2b414a08d),(1647,0x2c415a08d),(1648,0x2f415a08d),(1649,0x3b415a08d),(1676,0x2bc14e08f),(1677,0x2c415e08f),(1678,0x2fc15e08f),(1679,0x3bc15e08f),(1719,0x6d01e80bc05c02c8148094),(1722,0x274132095),(1724,0x354132095),(1730,0x35413a095),(1764,0x2e4152099),(1765,0x2e416e099),(1766,0x304172099),(1767,0x3e4172099),(1788,0x2ec16609b),(1789,0x2f417609b),(1790,0x2fc17609b),(1791,0x3ec17609b),(1798,0x2f415a09d),(1799,0x30417a09d),(1851,0x2b41520a5),(1853,0x3941520a5),(1856,0x2c415a0a5),(1857,0x3b415a0a5),(1858,0x39415a0a5),(1868,0x2c415e0a7),(1869,0x2fc15e0a7),(1870,0x3bc15e0a7),(1890,0x2e416e0a9),(1891,0x3041720a9),(1892,0x3e41720a9),(1905,0x2f41620ad),(1906,0x3b41620ad),(1907,0x3b417a0ad),(1908,0x2fc1620af),(1909,0x3bc1620af),(1910,0x3bc17e0af),(1915,0x2fc1760b3),(1916,0x3ec1760b3),(1917,0x3ec17e0bb),(1925,0x30417a0ad),(1958,0x2ec16e0b3),(1962,0x3041720b7),(1963,0x3e41720b7),(1964,0x3e41820b9),(1965,0x30417a0bb),(1966,0x3f41820bd)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := Q7RupNew.carry 6 s0 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : Q7RupNew.checkCarry 6 s0 p1 a1 = true := by decide +kernel
def p2 : List Q7RupNew.Step := [
⟨1926,0x3f417a0ad,2,0x3c307a9⟩,
⟨1800,0x3f417a09d,2,0x38407a9⟩,
⟨1550,0xc3,4,0xc1c224842c05f9⟩,
⟨1025,0x7101c80d40660314108044,2,0x200860e⟩,
⟨1024,0x7101c80d40640314108044,2,0x200060e⟩,
⟨1023,0x7101c80cc0640314108044,2,0x1ff860e⟩,
⟨1022,0x7101a80cc0640314108044,2,0x1ff060e⟩,
⟨1054,0x7181cc0d6067031c10c046,2,0x20f060e⟩,
⟨1053,0x7181cc0d6064031c10c046,2,0x20e860e⟩,
⟨1052,0x7181ac0ce064031c10c046,2,0x20e060e⟩,
⟨1055,0x7181cc0d6067032018e046,2,0x20f860e⟩,
⟨1114,0x7281d40da067032c11404a,2,0x22d060e⟩,
⟨1113,0x7281d40da066032c11404a,2,0x22c860e⟩,
⟨1112,0x7281d40ce066032c11404a,2,0x22c060e⟩,
⟨1259,0x1ae0d5,3,0x13ac42c04ce⟩,
⟨1260,0x1b60d5,3,0x13b042c04ce⟩,
⟨1261,0x1e60d5,3,0x13b442c04ce⟩,
⟨1255,0x1aa093,3,0x139c42c04ce⟩,
⟨1262,0x1b60d7,3,0x13b842c04ce⟩,
⟨1263,0x1e60d7,3,0x13bc42c04ce⟩,
⟨1256,0x1ae093,3,0x13a042c04ce⟩,
⟨1264,0x1e60db,3,0x13c042c04ce⟩,
⟨1257,0x1b6093,3,0x13a442c04ce⟩,
⟨1258,0x1e6093,3,0x13a842c04ce⟩,
⟨1718,0x3a40f206d03581a8092,3,0x1ad842c060e⟩,
⟨2137,0x3741b20d5,2,0x42c8858⟩,
⟨2038,0x3641aa0c5,2,0x3fb0858⟩,
⟨2138,0x3d41b20d5,2,0x42d0858⟩,
⟨1732,0x3641aa095,2,0x3620858⟩,
⟨2039,0x3741aa0c5,2,0x3fb8858⟩,
⟨2139,0x3d41ba0d5,2,0x42d8858⟩,
⟨1733,0x3741aa095,2,0x3628858⟩,
⟨2040,0x3d41aa0c5,2,0x3fc0858⟩,
⟨1731,0x35418a095,2,0x3618858⟩,
⟨2140,0x37c1b20d7,2,0x42e0858⟩,
⟨2057,0x3641ae0c7,2,0x4048858⟩,
⟨2141,0x3dc1b20d7,2,0x42e8858⟩,
⟨1754,0x3641ae097,2,0x36d0858⟩,
⟨2058,0x37c1ae0c7,2,0x4050858⟩,
⟨2142,0x3dc1be0d7,2,0x42f0858⟩,
⟨1755,0x37c1ae097,2,0x36d8858⟩,
⟨2059,0x3dc1ae0c7,2,0x4058858⟩,
⟨1753,0x35c18e097,2,0x36c8858⟩,
⟨1756,0x3dc1ae097,2,0x36e0858⟩,
⟨2145,0x37c1ba0db,2,0x4308858⟩,
⟨2090,0x3741b60cb,2,0x4150858⟩,
⟨2146,0x3ec1ba0db,2,0x4310858⟩,
⟨1793,0x3741b609b,2,0x3808858⟩,
⟨2091,0x37c1b60cb,2,0x4158858⟩,
⟨2147,0x3ec1be0db,2,0x4318858⟩,
⟨1794,0x37c1b609b,2,0x3810858⟩,
⟨2092,0x3ec1b60cb,2,0x4160858⟩,
⟨1792,0x36c19609b,2,0x3800858⟩,
⟨1795,0x3ec1b609b,2,0x3818858⟩,
⟨1392,0x1ce0e5,3,0x15c0449055d⟩,
⟨1393,0x1d60e5,3,0x15c4449055d⟩,
⟨1394,0x1e60e5,3,0x15c8449055d⟩,
⟨1397,0x1d60e7,3,0x15d4449055d⟩,
⟨1398,0x1e60e7,3,0x15d8449055d⟩,
⟨1401,0x1e60eb,3,0x15e4449055d⟩,
⟨1848,0x1e207903a81cc0e4,4,0xe702248307060d⟩,
⟨2195,0x3b41d20e5,2,0x4498892⟩,
⟨2196,0x3d41d20e5,2,0x44a0892⟩,
⟨2041,0x3a41ca0c5,2,0x3fc8892⟩,
⟨1860,0x3a41ca0a5,2,0x3a20892⟩,
⟨2197,0x3d41da0e5,2,0x44a8892⟩,
⟨2042,0x3b41ca0c5,2,0x3fd0892⟩,
⟨1861,0x3b41ca0a5,2,0x3a28892⟩,
⟨2043,0x3d41ca0c5,2,0x3fd8892⟩,
⟨1859,0x39418a0a5,2,0x3a18892⟩,
⟨2198,0x3bc1d20e7,2,0x44b0892⟩,
⟨2199,0x3dc1d20e7,2,0x44b8892⟩,
⟨2060,0x3a41ce0c7,2,0x4060892⟩,
⟨1876,0x3a41ce0a7,2,0x3aa0892⟩,
⟨2200,0x3dc1de0e7,2,0x44c0892⟩,
⟨2061,0x3bc1ce0c7,2,0x4068892⟩,
⟨1877,0x3bc1ce0a7,2,0x3aa8892⟩,
⟨2062,0x3dc1ce0c7,2,0x4070892⟩,
⟨1878,0x3dc1ce0a7,2,0x3ab0892⟩,
⟨1875,0x39c18e0a7,2,0x3a98892⟩,
⟨1919,0x1da0eb,3,0x1dfc4490770⟩,
⟨1920,0x1de0eb,3,0x1e004490770⟩,
⟨1921,0x1f60eb,3,0x1e044490770⟩,
⟨1918,0x1d60cb,3,0x1df84490770⟩,
⟨2148,0x1ea0f3,3,0x21904490858⟩,
⟨2149,0x1ee0f3,3,0x21944490858⟩,
⟨2150,0x1f60f3,3,0x21984490858⟩,
⟨1960,0x1e60b3,3,0x1ea04490858⟩,
⟨1974,0x3f41f20f5,2,0x3db07a9⟩,
⟨1972,0x3e41ea0e5,2,0x3da07a9⟩,
⟨1970,0x3e41ea0d5,2,0x3d907a9⟩,
⟨1973,0x3f41ea0e5,2,0x3da87a9⟩,
⟨1971,0x3f41ea0d5,2,0x3d987a9⟩,
⟨1969,0x3d41ca0d5,2,0x3d887a9⟩,
⟨50,0x49022810c084009002800c004,5,0x320c1c1834015802a⟩,
⟨209,0x1d40ba05702b011406a01d00b805800a,3,0x344306802a⟩,
⟨377,0x1e40da06b035012407202d01580a8012,3,0x5e4307002b⟩,
⟨636,0x7903a81cc0e403901a80cc064,5,0x27c0c1c1834015802a⟩,
⟨60,0x568004,2,0x1e060f⟩,
⟨42,0x2d2,3,0x9f4306802a⟩,
⟨43,0x2f2,3,0xfec307002b⟩,
⟨7,0x6b0b56c012005,2,0x38000⟩,
⟨6,0x6b03568012005,2,0x30000⟩,
⟨15,0x6b6b56c02a005,2,0x78000⟩,
⟨14,0x6b6356802a005,2,0x70000⟩,
⟨18,0x6beb56c04a005,2,0x90000⟩,
⟨17,0x6be356804a005,2,0x88000⟩,
⟨637,0x380db0a02d,3,0xb803b802d5⟩,
⟨735,0x3809b0802d,3,0xb7c3b802d5⟩,
⟨732,0x6cab60c07a02d,2,0x16e02d5⟩,
⟨731,0x6ca360807a02d,2,0x16d82d5⟩,
⟨677,0x6c1b5fc05e027,2,0x15282d5⟩,
⟨676,0x6c135f805e027,2,0x15202d5⟩,
⟨305,0x6c1b59c05e00f,2,0x9882d5⟩,
⟨304,0x6c1359805e00f,2,0x9802d5⟩,
⟨736,0x3835b2a03d,3,0xd643d4834e⟩,
⟨856,0x3831b2803d,3,0xd603d4834e⟩,
⟨654,0x3835afa025,3,0xa383d4834e⟩,
⟨653,0x3831af8025,3,0xa343d4834e⟩,
⟨403,0x3835ada015,3,0x64c3d4834e⟩,
⟨402,0x3831ad8015,3,0x6483d4834e⟩,
⟨857,0x3835b9a075,3,0xd883d4834e⟩,
⟨846,0x3831b98075,3,0xd843d4834e⟩,
⟨865,0x38adb5a055,3,0x135c42c04ce⟩,
⟨866,0x38a9b58055,3,0x135842c04ce⟩,
⟨1019,0x38edb7a065,3,0x15a0449055d⟩,
⟨1230,0x38e9b78065,3,0x159c449055d⟩,
⟨1238,0x6e0b6ec0d2065,2,0x2b1055d⟩,
⟨1239,0x6e036e80d2065,2,0x2b0855d⟩,
⟨1079,0x6ddb67c0ce047,2,0x21b855d⟩,
⟨1078,0x6dd36780ce047,2,0x21b055d⟩,
⟨690,0x6ddb5fc0ce027,2,0x159055d⟩,
⟨689,0x6dd35f80ce027,2,0x158855d⟩,
⟨47,0x377dab6087,3,0xbc2fc8000⟩,
⟨0,0x3779ab4087,3,0xb82fc8000⟩,
⟨46,0x706b7c4132095,2,0x35f07a9⟩,
⟨1377,0x70637c0132095,2,0x35e87a9⟩,
⟨1378,0x706b8041520a5,2,0x39f87a9⟩,
⟨1383,0x70638001520a5,2,0x39f07a9⟩,
⟨761,0x3815b060ad,3,0xbe43b802d5⟩,
⟨760,0x3811b040ad,3,0xbe03b802d5⟩,
⟨765,0x381db060af,3,0xbf43b802d5⟩,
⟨725,0x3819b040af,3,0xbf03b802d5⟩,
⟨764,0x70bb80c17e0af,2,0x3bc0770⟩,
⟨1384,0x70b380817e0af,2,0x3bb8770⟩,
⟨1529,0x723b80c1de0af,2,0x3bd0770⟩,
⟨1725,0x72338081de0af,2,0x3bc8770⟩,
⟨1726,0x72ab8341fa0bd,2,0x3d807a9⟩,
⟨1854,0x72a38301fa0bd,2,0x3d787a9⟩,
⟨1855,0x71bb8ac1be0d7,2,0x4300858⟩,
⟨1904,0x71b38a81be0d7,2,0x42f8858⟩,
⟨1396,0x38f5b760e5,3,0x15d0449055d⟩,
⟨1395,0x38f1b740e5,3,0x15cc449055d⟩,
⟨1400,0x38fdb760e7,3,0x15e0449055d⟩,
⟨1373,0x38f9b740e7,3,0x15dc449055d⟩,
⟨1399,0x723b8ec1de0e7,2,0x44d0892⟩,
⟨1911,0x72338e81de0e7,2,0x44c8892⟩,
⟨1912,0x339d9b7,2,0x5e0002a⟩,
⟨1913,0x33a19b9,2,0x5e0802a⟩,
⟨1914,0x33a59bb,2,0x5e1002a⟩,
⟨42,0x33a99bd,2,0x5e1802a⟩,
⟨1961,0x3505a6b,2,0x5f1002b⟩,
⟨1967,0x3509a6d,2,0x5f1802b⟩,
⟨1968,0x350da6f,2,0x5f2002b⟩,
⟨43,0x3511a71,2,0x5f2802b⟩,
⟨2136,0x1bc3,2,0x65c8cba⟩,
⟨2143,0x1bad,2,0x65b8858⟩,
⟨2144,0x1b97,2,0x65a085f⟩,
⟨2194,0x1b81,2,0x6580860⟩,
⟨2201,0x1b6b,2,0x6560892⟩,
⟨2202,0x1b55,2,0x6538899⟩,
⟨62,0x41008802400a0030010005,2,0x1f060f⟩,
⟨1530,0xc10248114086,4,0xbf41838306860f⟩,
⟨159,0x6201900a804c0240112008,2,0x4f860f⟩,
⟨158,0x6201900a804c022410c008,2,0x4f060f⟩,
⟨157,0x6201900a8048022410c008,2,0x4e860f⟩,
⟨156,0x620190098048022410c008,2,0x4e060f⟩,
⟨155,0x620150098048022410c008,2,0x4d860f⟩,
⟨233,0x6301980ac04e023411400c,2,0x74860f⟩,
⟨232,0x6301980ac048023411400c,2,0x74060f⟩,
⟨231,0x63019809c048023411400c,2,0x73860f⟩,
⟨230,0x63015809c048023411400c,2,0x73060f⟩,
⟨387,0x6501a809c04c0254124014,2,0xc1860f⟩,
⟨640,0x3480e405602a014a024,2,0x140060f⟩,
⟨1025,0x3880e406a033018a044,2,0x200860f⟩,
⟨1024,0x3880e406a032018a044,2,0x200060f⟩,
⟨1023,0x3880e4066032018a044,2,0x1ff860f⟩,
⟨1022,0x3880d4066032018a044,2,0x1ff060f⟩,
⟨200,0x112009,2,0x640b74⟩,
⟨266,0x11a00d,2,0x850b75⟩,
⟨320,0x11e00f,2,0xa00b76⟩,
⟨374,0x122011,2,0xbb0b77⟩,
⟨407,0x12a015,2,0xcb8b78⟩,
⟨446,0x12e017,2,0xdf0b79⟩,
⟨482,0x132019,2,0xf10b7a⟩,
⟨552,0x13a01d,2,0x1140b82⟩,
⟨585,0x13e01f,2,0x1248b83⟩,
⟨633,0x142021,2,0x13c8b84⟩,
⟨691,0x14e027,2,0x1598b85⟩,
⟨724,0x152029,2,0x16a0b86⟩,
⟨834,0x162031,2,0x1a10b87⟩,
⟨845,0x166033,2,0x1a68b88⟩,
⟨955,0x17a03d,2,0x1dd8b8e⟩,
⟨978,0x17e03f,2,0x1e90b8f⟩,
⟨1050,0x18a045,2,0x20d0b91⟩,
⟨1080,0x18e047,2,0x21c0b92⟩,
⟨1111,0x192049,2,0x22b8b93⟩,
⟨1124,0x19604b,2,0x2320b94⟩,
⟨1229,0x1a2051,2,0x2668b98⟩,
⟨1301,0x1b2059,2,0x28a8b99⟩,
⟨1327,0x1ba05d,2,0x2978b9a⟩,
⟨1342,0x1be05f,2,0x29f0b9b⟩,
⟨1427,0x1d2069,2,0x2c98b9c⟩,
⟨1439,0x1da06d,2,0x2cf8b9d⟩,
⟨1450,0x1de06f,2,0x2d50b9e⟩,
⟨1461,0x1e2071,2,0x2da8b9f⟩,
⟨1477,0x1ee077,2,0x2e28ba0⟩,
⟨1486,0x1f2079,2,0x2e70ba1⟩,
⟨1512,0x1fa07d,2,0x2f40ba2⟩,
⟨1520,0x1fe07f,2,0x2f80ba3⟩,
⟨1528,0x202081,2,0x2fc0ba4⟩,
⟨50,0x248114086009002800c004,2,0x19060f⟩,
⟨1549,0x3202331,2,0x6118c47⟩,
⟨1550,0x367a317,2,0x604089a⟩,
⟨1551,0x36a631b,2,0x6078899⟩,
⟨2194,0x36d2321,2,0x6098892⟩,
⟨2144,0x36fe323,2,0x60b8860⟩,
⟨2143,0x372a329,2,0x60e085f⟩,
⟨2136,0x375632d,2,0x6100858⟩,
⟨2201,0x378232f,2,0x6110cba⟩,
⟨160,0x59c0110008,2,0x5d400a0⟩,
⟨160,0x5a18110008,2,0x61200a0⟩,
⟨2202,0x5b2ad3a2c5,2,0x6130bb2⟩,
⟨2932,0xb7d5b2c5a22cb,2,0x5db0bbf⟩,
⟨2932,0xb885b2c5a22cb,2,0x6140b74⟩,
⟨2933,0x5cfae222d7,2,0x6150bc5⟩,
⟨2934,0x2ea1725,2,0x6148c2b⟩,
⟨2933,0x5d52e222d7,2,0x6160b75⟩,
⟨2933,0xbb65c445c62d7,2,0x5ba8bd2⟩,
⟨2933,0x1784b888ba45c62d7,2,0x5ec0b75⟩,
⟨2933,0x179ab888ba45c62d7,2,0x6170b75⟩,
⟨2935,0x5f22f362ef,2,0x6180bde⟩,
⟨2936,0x2fe97c9,2,0x6190c34⟩,
⟨2936,0x30157c9,2,0x5bc0c36⟩,
⟨2937,0x306d80b,2,0x61c0c39⟩,
⟨2938,0x3179891,2,0x6208c43⟩,
⟨2946,0x32018d5,2,0x6228c46⟩,
⟨2947,0x65d328e2c3,2,0x6258baf⟩,
⟨1912,0x339d9a1,2,0x62c0778⟩,
⟨42,0x33d59bd,2,0x150c60⟩,
⟨2948,0x68633d62dd,2,0x6348bcc⟩,
⟨2949,0x344d9fb,2,0x6328c6a⟩,
⟨2950,0x3489a19,2,0x6370c73⟩,
⟨2951,0x695344e2eb,2,0x6378bd9⟩,
⟨1961,0x3505a55,2,0x63c07a9⟩,
⟨43,0x353da71,2,0x158c80⟩,
⟨2952,0x6d8b66a31b,2,0x64f0c0b⟩,
⟨2958,0x6efb72232d,2,0x6588c1e⟩,
⟨60,0x3234004,2,0x1e0ba5⟩,
⟨1287,0xc1a60741b0058,2,0x2838bf7⟩,
⟨1491,0xc8063a41f407a,2,0x2e98c1d⟩,
⟨2201,0x6f041fc07e,2,0x44c85ef⟩,
⟨1519,0xdeb6efc1fc07e,2,0x2f78c21⟩,
⟨1527,0x6404200080,2,0x30685f7⟩,
⟨160,0x5a70110008,2,0x61280a0⟩,
⟨1549,0x5e6ad962e91718b5c5a22cb,2,0x5ba0b75⟩,
⟨2932,0x5d42e1a2d7,2,0x5bb0bc4⟩,
⟨2933,0xbc05d445d22e3,2,0x5e88bd7⟩,
⟨2933,0xbcb5d445d22e3,2,0x6168b75⟩,
⟨2934,0x5f12f2e2ef,2,0x6178bdd⟩,
⟨2959,0x2fe17c5,2,0x6198c31⟩,
⟨2961,0x30397f1,2,0x61b8c35⟩,
⟨2936,0x306d7c9,2,0x5bc8b78⟩,
⟨2937,0x30ed84b,2,0x61f0c3c⟩,
⟨2962,0x30f184d,2,0x61f8c3d⟩,
⟨2963,0x62930ee319,2,0x6200c09⟩,
⟨2938,0x62f30f2319,2,0x5bd0c0a⟩,
⟨2964,0x634b14a325,2,0x6210c18⟩,
⟨2964,0x63a314a325,2,0x6220b94⟩,
⟨2946,0x640317a325,2,0x5c10c19⟩,
⟨2968,0x3260004,2,0x1e0c48⟩,
⟨60,0x64c856e004,2,0x1e0ba6⟩,
⟨2969,0x652056e004,2,0x625003c⟩,
⟨60,0xca50aec56e004,2,0x1e0baa⟩,
⟨2970,0xcb00aec56e004,2,0x626803c⟩,
⟨60,0x19621608aec56e004,2,0x5d7003c⟩,
⟨60,0x19781608aec56e004,2,0x628003c⟩,
⟨2971,0x3341975,2,0x6288c54⟩,
⟨2972,0x668b2ea2cd,2,0x6288bb8⟩,
⟨2973,0x669b2f22c9,2,0x62b8bb5⟩,
⟨1912,0x339d975,2,0x5cd8778⟩,
⟨2971,0x66e32ea2cf,2,0x5cd8bbb⟩,
⟨2974,0x33d59a7,2,0x150c5b⟩,
⟨42,0x67ab34a2cf,2,0x150bbd⟩,
⟨2975,0x33d19bb,2,0x3bd0c5f⟩,
⟨1914,0x67ab3762d9,2,0x3bd0bc8⟩,
⟨2976,0x33f59cf,2,0x62e8c61⟩,
⟨2977,0x67f339e2dd,2,0x62e8bc9⟩,
⟨2949,0x344d9cf,2,0x5d00b85⟩,
⟨2976,0x684b39e2df,2,0x5d00bcd⟩,
⟨2978,0x34519fd,2,0x6358c66⟩,
⟨2976,0x68a339e2df,2,0x6358ba0⟩,
⟨2979,0x34559ff,2,0x6360c67⟩,
⟨2980,0x68ab3fa2df,2,0x6360bce⟩,
⟨2981,0x3459a01,2,0x6368c68⟩,
⟨2982,0x68b33fe2df,2,0x6368bcf⟩,
⟨2984,0x69134022df,2,0x5c30bd0⟩,
⟨2948,0x69133d62dd,2,0x5c30b84⟩,
⟨2950,0x68fb39e2e7,2,0x5c28bd3⟩,
⟨2949,0x695339e2eb,2,0x5c28b87⟩,
⟨2951,0x34e1a45,2,0x63d8c77⟩,
⟨2986,0x69c34862eb,2,0x63d8bdc⟩,
⟨2990,0x3539a6f,2,0x3d80c7f⟩,
⟨1968,0x6a7b4de2f9,2,0x3d80be8⟩,
⟨2991,0x355da83,2,0x63e8c81⟩,
⟨2994,0x6ac35062fd,2,0x63e8be9⟩,
⟨43,0x3569a71,2,0x642002b⟩,
⟨1968,0x6ad34de2f9,2,0x64207b0⟩,
⟨2997,0x3589a83,2,0x5d78c85⟩,
⟨2991,0x6b1b5062ff,2,0x5d78bec⟩,
⟨2998,0x35b5a83,2,0x5da8c89⟩,
⟨2997,0x6b73506305,2,0x5da8bef⟩,
⟨3000,0x35e1a83,2,0x5db0c8d⟩,
⟨2998,0x6bcb506307,2,0x5db0bf3⟩,
⟨3003,0x6be3596305,2,0x6488bf2⟩,
⟨3000,0x6c2350630b,2,0x5dc0bf8⟩,
⟨3005,0x6d3363e317,2,0x64d0c04⟩,
⟨2952,0x6d8b63e31b,2,0x64d0b88⟩,
⟨3007,0x6e436c6323,2,0x6540c14⟩,
⟨3008,0xdeb6ea41fc07e,2,0x65a85ef⟩,
⟨1519,0x1bd6dc88cb41fc07e,2,0x5c705ef⟩,
⟨448,0x10402e00f004001c80d8050018,2,0x4a501c0⟩,
⟨388,0xb655a74128014,2,0xc2089a⟩,
⟨2202,0xcc665d4130018,2,0xe60bb3⟩,
⟨2378,0xcc765dc130018,2,0xe60bb4⟩,
⟨460,0xcd365e4130018,2,0xe60b9d⟩,
⟨2958,0xcd2663413801c,2,0x10b8bb9⟩,
⟨2973,0xcd3663c13801c,2,0x10b8bba⟩,
⟨535,0xcd165d413801c,2,0x10b8b9c⟩,
⟨2972,0xcdd668c13c01e,2,0x11b0bbc⟩,
⟨2971,0xcdc65d413c01e,2,0x11b0b9b⟩,
⟨42,0xcf5669413c01e,2,0x11b002a⟩,
⟨566,0xd366954180040,2,0x1ef0bdf⟩,
⟨2995,0xd37695c180040,2,0x1ef0be0⟩,
⟨990,0xd386964180040,2,0x1ef0be1⟩,
⟨2996,0xd4d6a0c190048,2,0x2210be6⟩,
⟨3001,0xd4e6a14190048,2,0x2210be7⟩,
⟨1090,0xd5a69bc190048,2,0x22107b0⟩,
⟨1968,0xd596a6c19804c,2,0x2368bea⟩,
⟨3002,0xd5a6a7419804c,2,0x2368beb⟩,
⟨1133,0xd586a0c19804c,2,0x2368bb2⟩,
⟨2994,0xd646ac419c04e,2,0x24b0bed⟩,
⟨3004,0xd656acc19c04e,2,0x24b0bee⟩,
⟨1174,0xd636a0c19c04e,2,0x24b0baf⟩,
⟨2963,0xc5261dc1d0068,2,0x2c58b93⟩,
⟨1419,0xc5e61e41d0068,2,0x2c58b7a⟩,
⟨2143,0x6e541f0078,2,0x42f85cc⟩,
⟨2938,0xdd46e441f0078,2,0x2e60c1a⟩,
⟨1484,0xdd56e4c1f0078,2,0x2e60c1b⟩,
⟨2136,0x6eac1f807c,2,0x42c05e7⟩,
⟨2991,0xde06ea41f807c,2,0x2f38c1f⟩,
⟨1511,0x37adb9107f03f00fc07c,2,0x2f385ef⟩,
⟨1519,0x5fc2f2e2ef,2,0x5c78b76⟩,
⟨460,0xcf565e4130018,2,0x5cf01cc⟩,
⟨2934,0xcf5663c13801c,2,0x5cf0b9d⟩,
⟨2959,0x69c345a2e7,2,0x5c38bd6⟩,
⟨2973,0x69c34022df,2,0x5c38ba8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a2 : List (Nat × Nat) := [(0,0x3779ab4087),(6,0x6b03568012005),(7,0x6b0b56c012005),(14,0x6b6356802a005),(15,0x6b6b56c02a005),(17,0x6be356804a005),(18,0x6beb56c04a005),(42,0xcf5669413c01e),(43,0x3569a71),(46,0x706b7c4132095),(47,0x377dab6087),(50,0x248114086009002800c004),(60,0x19781608aec56e004),(62,0x41008802400a0030010005),(155,0x620150098048022410c008),(156,0x620190098048022410c008),(157,0x6201900a8048022410c008),(158,0x6201900a804c022410c008),(159,0x6201900a804c0240112008),(160,0x5a70110008),(200,0x112009),(209,0x1d40ba05702b011406a01d00b805800a),(230,0x63015809c048023411400c),(231,0x63019809c048023411400c),(232,0x6301980ac048023411400c),(233,0x6301980ac04e023411400c),(266,0x11a00d),(304,0x6c1359805e00f),(305,0x6c1b59c05e00f),(320,0x11e00f),(374,0x122011),(377,0x1e40da06b035012407202d01580a8012),(387,0x6501a809c04c0254124014),(388,0xb655a74128014),(402,0x3831ad8015),(403,0x3835ada015),(407,0x12a015),(446,0x12e017),(448,0x10402e00f004001c80d8050018),(460,0xcf565e4130018),(482,0x132019),(535,0xcd165d413801c),(552,0x13a01d),(566,0xd366954180040),(585,0x13e01f),(633,0x142021),(636,0x7903a81cc0e403901a80cc064),(637,0x380db0a02d),(640,0x3480e405602a014a024),(653,0x3831af8025),(654,0x3835afa025),(676,0x6c135f805e027),(677,0x6c1b5fc05e027),(689,0x6dd35f80ce027),(690,0x6ddb5fc0ce027),(691,0x14e027),(724,0x152029),(725,0x3819b040af),(731,0x6ca360807a02d),(732,0x6cab60c07a02d),(735,0x3809b0802d),(736,0x3835b2a03d),(760,0x3811b040ad),(761,0x3815b060ad),(764,0x70bb80c17e0af),(765,0x381db060af),(834,0x162031),(845,0x166033),(846,0x3831b98075),(856,0x3831b2803d),(857,0x3835b9a075),(865,0x38adb5a055),(866,0x38a9b58055),(955,0x17a03d),(978,0x17e03f),(990,0xd386964180040),(1019,0x38edb7a065),(1022,0x3880d4066032018a044),(1023,0x3880e4066032018a044),(1024,0x3880e406a032018a044),(1025,0x3880e406a033018a044),(1050,0x18a045),(1052,0x7181ac0ce064031c10c046),(1053,0x7181cc0d6064031c10c046),(1054,0x7181cc0d6067031c10c046),(1055,0x7181cc0d6067032018e046),(1078,0x6dd36780ce047),(1079,0x6ddb67c0ce047),(1080,0x18e047),(1090,0xd5a69bc190048),(1111,0x192049),(1112,0x7281d40ce066032c11404a),(1113,0x7281d40da066032c11404a),(1114,0x7281d40da067032c11404a),(1124,0x19604b),(1133,0xd586a0c19804c),(1174,0xd636a0c19c04e),(1229,0x1a2051),(1230,0x38e9b78065),(1238,0x6e0b6ec0d2065),(1239,0x6e036e80d2065),(1255,0x1aa093),(1256,0x1ae093),(1257,0x1b6093),(1258,0x1e6093),(1259,0x1ae0d5),(1260,0x1b60d5),(1261,0x1e60d5),(1262,0x1b60d7),(1263,0x1e60d7),(1264,0x1e60db),(1287,0xc1a60741b0058),(1301,0x1b2059),(1327,0x1ba05d),(1342,0x1be05f),(1373,0x38f9b740e7),(1377,0x70637c0132095),(1378,0x706b8041520a5),(1383,0x70638001520a5),(1384,0x70b380817e0af),(1392,0x1ce0e5),(1393,0x1d60e5),(1394,0x1e60e5),(1395,0x38f1b740e5),(1396,0x38f5b760e5),(1397,0x1d60e7),(1398,0x1e60e7),(1399,0x723b8ec1de0e7),(1400,0x38fdb760e7),(1401,0x1e60eb),(1419,0xc5e61e41d0068),(1427,0x1d2069),(1439,0x1da06d),(1450,0x1de06f),(1461,0x1e2071),(1477,0x1ee077),(1484,0xdd56e4c1f0078),(1486,0x1f2079),(1491,0xc8063a41f407a),(1511,0x37adb9107f03f00fc07c),(1512,0x1fa07d),(1519,0x5fc2f2e2ef),(1520,0x1fe07f),(1527,0x6404200080),(1528,0x202081),(1529,0x723b80c1de0af),(1530,0xc10248114086),(1549,0x5e6ad962e91718b5c5a22cb),(1550,0x367a317),(1551,0x36a631b),(1718,0x3a40f206d03581a8092),(1725,0x72338081de0af),(1726,0x72ab8341fa0bd),(1731,0x35418a095),(1732,0x3641aa095),(1733,0x3741aa095),(1753,0x35c18e097),(1754,0x3641ae097),(1755,0x37c1ae097),(1756,0x3dc1ae097),(1792,0x36c19609b),(1793,0x3741b609b),(1794,0x37c1b609b),(1795,0x3ec1b609b),(1800,0x3f417a09d),(1848,0x1e207903a81cc0e4),(1854,0x72a38301fa0bd),(1855,0x71bb8ac1be0d7),(1859,0x39418a0a5),(1860,0x3a41ca0a5),(1861,0x3b41ca0a5),(1875,0x39c18e0a7),(1876,0x3a41ce0a7),(1877,0x3bc1ce0a7),(1878,0x3dc1ce0a7),(1904,0x71b38a81be0d7),(1911,0x72338e81de0e7),(1912,0x339d975),(1913,0x33a19b9),(1914,0x67ab3762d9),(1918,0x1d60cb),(1919,0x1da0eb),(1920,0x1de0eb),(1921,0x1f60eb),(1926,0x3f417a0ad),(1960,0x1e60b3),(1961,0x3505a55),(1967,0x3509a6d),(1968,0xd596a6c19804c),(1969,0x3d41ca0d5),(1970,0x3e41ea0d5),(1971,0x3f41ea0d5),(1972,0x3e41ea0e5),(1973,0x3f41ea0e5),(1974,0x3f41f20f5),(2038,0x3641aa0c5),(2039,0x3741aa0c5),(2040,0x3d41aa0c5),(2041,0x3a41ca0c5),(2042,0x3b41ca0c5),(2043,0x3d41ca0c5),(2057,0x3641ae0c7),(2058,0x37c1ae0c7),(2059,0x3dc1ae0c7),(2060,0x3a41ce0c7),(2061,0x3bc1ce0c7),(2062,0x3dc1ce0c7),(2090,0x3741b60cb),(2091,0x37c1b60cb),(2092,0x3ec1b60cb),(2136,0x6eac1f807c),(2137,0x3741b20d5),(2138,0x3d41b20d5),(2139,0x3d41ba0d5),(2140,0x37c1b20d7),(2141,0x3dc1b20d7),(2142,0x3dc1be0d7),(2143,0x6e541f0078),(2144,0x36fe323),(2145,0x37c1ba0db),(2146,0x3ec1ba0db),(2147,0x3ec1be0db),(2148,0x1ea0f3),(2149,0x1ee0f3),(2150,0x1f60f3),(2194,0x36d2321),(2195,0x3b41d20e5),(2196,0x3d41d20e5),(2197,0x3d41da0e5),(2198,0x3bc1d20e7),(2199,0x3dc1d20e7),(2200,0x3dc1de0e7),(2201,0x6f041fc07e),(2202,0xcc665d4130018),(2378,0xcc765dc130018),(2932,0x5d42e1a2d7),(2933,0xbcb5d445d22e3),(2934,0xcf5663c13801c),(2935,0x5f22f362ef),(2936,0x306d7c9),(2937,0x30ed84b),(2938,0xdd46e441f0078),(2946,0x640317a325),(2947,0x65d328e2c3),(2948,0x69133d62dd),(2949,0x695339e2eb),(2950,0x68fb39e2e7),(2951,0x34e1a45),(2952,0x6d8b63e31b),(2958,0xcd2663413801c),(2959,0x69c345a2e7),(2961,0x30397f1),(2962,0x30f184d),(2963,0xc5261dc1d0068),(2964,0x63a314a325),(2968,0x3260004),(2969,0x652056e004),(2970,0xcb00aec56e004),(2971,0xcdc65d413c01e),(2972,0xcdd668c13c01e),(2973,0x69c34022df),(2975,0x33d19bb),(2976,0x68a339e2df),(2977,0x67f339e2dd),(2978,0x34519fd),(2979,0x34559ff),(2980,0x68ab3fa2df),(2981,0x3459a01),(2982,0x68b33fe2df),(2986,0x69c34862eb),(2990,0x3539a6f),(2991,0xde06ea41f807c),(2994,0xd646ac419c04e),(2995,0xd37695c180040),(2996,0xd4d6a0c190048),(2997,0x6b73506305),(2998,0x6bcb506307),(3000,0x6c2350630b),(3001,0xd4e6a14190048),(3002,0xd5a6a7419804c),(3003,0x6be3596305),(3004,0xd656acc19c04e),(3005,0x6d3363e317),(3007,0x6e436c6323),(3008,0xdeb6ea41fc07e)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := Q7RupNew.carry 6 s1 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : Q7RupNew.checkCarry 6 s1 p2 a2 = true := by decide +kernel
def p3 : List Q7RupNew.Step := [
⟨2948,0x69c33d62dd,2,0x5c38b84⟩,
⟨43,0x3595a71,2,0x644002b⟩,
⟨1090,0xd6569bc190048,2,0x6440442⟩,
⟨2951,0xd656a7419804c,2,0x6440bba⟩,
⟨167,0x1b04d61017804401e009,2,0x9800a7⟩,
⟨166,0x1b06d60017804401e009,2,0x9880a6⟩,
⟨15,0x706356c02a005,2,0xc9000f⟩,
⟨14,0x706b56802a005,2,0xc9800e⟩,
⟨18,0x706356c04a005,2,0x1468012⟩,
⟨17,0x706b56804a005,2,0x1470011⟩,
⟨304,0x706360c07a02d,2,0x1ac02dc⟩,
⟨305,0x706b60807a02d,2,0x17002db⟩,
⟨402,0x375db0807f02080fc06202d,2,0x18303c9⟩,
⟨403,0x3759b0a07f02080fc06202d,2,0x1e40307⟩,
⟨196,0x1b74d61033812408e009,2,0x21b00c4⟩,
⟨195,0x1b76d60033812408e009,2,0x21b80c3⟩,
⟨653,0xe2a6e881e40b2055,2,0x1b104f6⟩,
⟨654,0xe2b6e801e40b2055,2,0x1b084f5⟩,
⟨731,0xe3a6e881e40d2065,2,0x267057e⟩,
⟨732,0xe3b6e801e40d2065,2,0x1fd857d⟩,
⟨672,0x1b74d7f0348194052027,2,0x26b82a0⟩,
⟨671,0x1b76d7e0348194052027,2,0x26b029f⟩,
⟨736,0x375db0807f03881bc06202d,2,0x18405a7⟩,
⟨774,0x3759b0a07f03881bc06202d,2,0x2d30309⟩,
⟨775,0xe0c6ec82040f2075,2,0x1a705bb⟩,
⟨776,0xe0d6ec02040f2075,2,0x1ac85ba⟩,
⟨777,0x3955bb00fd07d82040fe07b,2,0x2eb85df⟩,
⟨846,0x3951bb20fd07d82040fe07b,2,0x2ef05d8⟩,
⟨776,0xe5470683f41f608103f81ec0f2075,2,0x184034e⟩,
⟨775,0xe5570603f41f608103f81ec0f2075,2,0x1838309⟩,
⟨777,0x1c18ddf04c8254112087,2,0x2b08616⟩,
⟨46,0x1c1adde04c8254112087,2,0x170615⟩,
⟨725,0xe016c102c415e0a9,2,0x16a875e⟩,
⟨765,0xe006c182c415e0a9,2,0x17e875d⟩,
⟨846,0x1cb2e02080830417e0af,2,0x2b407d0⟩,
⟨764,0x1cb0e03080830417e0af,2,0x17e07cf⟩,
⟨856,0x38f5bbc0e9072832418e087,2,0x3188821⟩,
⟨857,0x38f1bbe0e9072832418e087,2,0x4100632⟩,
⟨654,0x38d9ba00df06b81e40b2055,2,0x3b8028e⟩,
⟨653,0x38ddba20df06b81e40b2055,2,0x39f828d⟩,
⟨653,0xe586e884041c20df06b81e40b2055,2,0x441828d⟩,
⟨654,0xe596e804041c20df06b81e40b2055,2,0x442028e⟩,
⟨732,0x3919ba00ef07381e40d2065,2,0x3bb82dc⟩,
⟨731,0x391dba20ef07381e40d2065,2,0x2bb82db⟩,
⟨865,0xe496dd03c41de0e7,2,0x2ae88a0⟩,
⟨866,0xe486dd83c41de0e7,2,0x2bc089f⟩,
⟨865,0x3811b740f1077839c1620ad,2,0x3c18361⟩,
⟨866,0x3815b760f1077839c1620ad,2,0x1b10784⟩,
⟨968,0x3965bac10107e83ec0fe07b,2,0x2ec88be⟩,
⟨969,0x3961bae10107e83ec0fe07b,2,0x45e85da⟩,
⟨775,0xe0c07e83ec17a08103f81ec0f2075,2,0x39f0307⟩,
⟨776,0xe0d07e83ec17a08103f81ec0f2075,2,0x35f0308⟩,
⟨1019,0x5bd85a22cb,2,0x5db8bbe⟩,
⟨1078,0xc2560741b0058,2,0x61d0507⟩,
⟨1079,0x184cc0e8c341b0058,2,0x5fe0507⟩,
⟨1230,0xc52612c1d0068,2,0x5bc8b93⟩,
⟨1238,0xc5e61341d0068,2,0x5c9058b⟩,
⟨1239,0x1900c528c941f407a,2,0x5ca05d3⟩,
⟨1269,0x328c2b7,2,0x5d38c49⟩,
⟨1270,0x65205762b7,2,0x5d38ba9⟩,
⟨1287,0x328c004,2,0x5cc0c49⟩,
⟨1373,0x6520576004,2,0x5cc0ba9⟩,
⟨1377,0x32e9949,2,0x6260c4e⟩,
⟨1384,0x65db2922c3,2,0x6260bb0⟩,
⟨1399,0xcbb651c5862c1,2,0x5d60bb0⟩,
⟨1400,0x65db2922c1,2,0x6278bad⟩,
⟨1405,0xcbc65245862c1,2,0x5d68bb1⟩,
⟨1406,0xcbb0aec56e004,2,0x6278b9a⟩,
⟨1419,0x3345977,2,0x6290c55⟩,
⟨1446,0xcd265dc13801c,2,0x6290b8e⟩,
⟨1447,0xcd165d4130018,2,0x62a889a⟩,
⟨1466,0x334997504e0260038018,2,0x44d0b8e⟩,
⟨1467,0x3349979,2,0x6298c56⟩,
⟨1491,0xcf565e413801c,2,0x6298b76⟩,
⟨1495,0xcd265dc130018,2,0x62b094a⟩,
⟨1496,0x33d597704e0260038018,2,0x4a50b76⟩,
⟨1497,0x33a19a3,2,0x62c8779⟩,
⟨1498,0xce865d413c01e,2,0x3bc8b9b⟩,
⟨1502,0x33f99d1,2,0x62f0c62⟩,
⟨1503,0x67fb3a22dd,2,0x62f0bca⟩,
⟨1557,0x67f339e2d9,2,0x6310bc6⟩,
⟨1558,0xcff673c5ba2d9,2,0x5e30bca⟩,
⟨1585,0x33fd9bb,2,0x5cf8c63⟩,
⟨1586,0x68033762dd,2,0x5cf8bcb⟩,
⟨1726,0x67fb3a22d9,2,0x6318bc7⟩,
⟨1854,0xd0067445ba2d9,2,0x5e38bcb⟩,
⟨1855,0x347d9fd,2,0x5d10c70⟩,
⟨1885,0x69033fa2e7,2,0x5d10bd4⟩,
⟨1886,0x68fb39e2df,2,0x6380ba0⟩,
⟨1904,0xd20673c5ce2df,2,0x5d00bd4⟩,
⟨1911,0x34819ff,2,0x5d18c71⟩,
⟨1913,0x690b3fe2e7,2,0x5d18bd5⟩,
⟨1923,0x69033fa2df,2,0x6388ba4⟩,
⟨1924,0xd2167f45ce2df,2,0x5d20bd5⟩,
⟨1999,0x3485a01,2,0x5d28c72⟩,
⟨2000,0x69c34022e7,2,0x5d28b8f⟩,
⟨2080,0x690b3fe2df,2,0x6390ba6⟩,
⟨2081,0xd3867fc5ce2df,2,0x5d30b8f⟩,
⟨2179,0x3505a3f,2,0x63a07a9⟩,
⟨2180,0xd3668fc180040,2,0x63a0236⟩,
⟨1961,0x6a0b39e2eb,2,0x3d48b85⟩,
⟨566,0x1a6cce78bac180040,2,0x5c28236⟩,
⟨2202,0x34d9a41,2,0x63a8c79⟩,
⟨2207,0xd376904180040,2,0x63a8bb3⟩,
⟨2208,0x69b347e2eb,2,0x63c8bda⟩,
⟨2237,0x1a6ed1f8bac180040,2,0x5ed0bb3⟩,
⟨2238,0x34dda43,2,0x63b0c7a⟩,
⟨2378,0xd38690c180040,2,0x63b03de⟩,
⟨2934,0x69bb4822eb,2,0x63d0bdb⟩,
⟨990,0x1a70d208bac180040,2,0x5ed83de⟩,
⟨2937,0x3535a6f,2,0x63e0c7e⟩,
⟨2949,0x3535a6d,2,0x3d78c7e⟩,
⟨1967,0xd4e69b4190048,2,0x3d78bb9⟩,
⟨2958,0x358da9b,2,0x6410c86⟩,
⟨2959,0xd646a6c19c04e,2,0x6410bb2⟩,
⟨2962,0xd636a0c19804c,2,0x643046d⟩,
⟨1133,0x3591a83067033009c04c,2,0x2368bb2⟩,
⟨2963,0x3591a9d,2,0x6418c87⟩,
⟨2964,0xd656a7419c04e,2,0x6418bbc⟩,
⟨2968,0xd646a6c19804c,2,0x64387b0⟩,
⟨1968,0x3595a9b067033009c04c,2,0x3d80bbc⟩,
⟨2970,0x35e5ac7,2,0x6450c8e⟩,
⟨2971,0x6bd358e307,2,0x6450bf4⟩,
⟨2974,0x6bcb506305,2,0x6470bb5⟩,
⟨2975,0xd7a6a0c60e305,2,0x5da8bf4⟩,
⟨2976,0x35e9ac9,2,0x6458c8f⟩,
⟨2978,0x6bdb592307,2,0x6458bf5⟩,
⟨2979,0x6bd358e305,2,0x6478bf0⟩,
⟨2980,0xd7b6b1c60e305,2,0x5f80bf5⟩,
⟨2981,0x35edacb,2,0x6460c90⟩,
⟨2982,0x6be3596307,2,0x6460bf6⟩,
⟨2983,0x6bdb592305,2,0x6480bf1⟩,
⟨2984,0xd7c6b2460e305,2,0x5f88bf6⟩,
⟨2985,0x363daf3,2,0x6490c96⟩,
⟨2988,0x6c835e6311,2,0x6490bfd⟩,
⟨2989,0x6c7b50630b,2,0x64b0bb8⟩,
⟨2992,0xd906a0c62230b,2,0x5dc0bfd⟩,
⟨2993,0x3641af5,2,0x6498c97⟩,
⟨2994,0x6c8b5ea311,2,0x6498bfe⟩,
⟨2995,0x6c835e630b,2,0x64b8bf9⟩,
⟨2997,0xd916bcc62230b,2,0x5fc8bfe⟩,
⟨2999,0x3645af7,2,0x64a0c98⟩,
⟨3000,0x6c935ee311,2,0x64a0bff⟩,
⟨3001,0x6c8b5ea30b,2,0x64c0bfa⟩,
⟨3002,0xd926bd462230b,2,0x5fd0bff⟩,
⟨3004,0x3649af9,2,0x64a8c99⟩,
⟨3006,0x6c935ee30b,2,0x64c8bfb⟩,
⟨3009,0x3699b21,2,0x64d8c9f⟩,
⟨3010,0x6d3b642317,2,0x64d8c05⟩,
⟨3011,0x6d3363e315,2,0x64f8c00⟩,
⟨3012,0xda76c7c62e315,2,0x6000c05⟩,
⟨3013,0x369db23,2,0x64e0ca0⟩,
⟨3014,0x6d43646317,2,0x64e0c06⟩,
⟨3015,0x6d3b642315,2,0x6500c01⟩,
⟨3016,0xda86c8462e315,2,0x6008c06⟩,
⟨3017,0x36a1b25,2,0x64e8ca1⟩,
⟨3018,0x6d4b64a317,2,0x64e8c07⟩,
⟨3019,0x6d43646315,2,0x6508c02⟩,
⟨3020,0xda96c8c62e315,2,0x6010c07⟩,
⟨3021,0x6deb69a321,2,0x6518c10⟩,
⟨3022,0x6e4369a323,2,0x6518bbf⟩,
⟨3023,0xdbd6c7c64231b,2,0x5c40c10⟩,
⟨2952,0xdc86c7c64631b,2,0x5c40bbf⟩,
⟨3007,0x36f5b4f,2,0x6520ca9⟩,
⟨3024,0x6df369e321,2,0x6520c11⟩,
⟨3025,0x6deb69a31b,2,0x6548c0c⟩,
⟨3026,0xdbe6d3464231b,2,0x6060c11⟩,
⟨3027,0x36f9b51,2,0x6528caa⟩,
⟨3028,0x6dfb6a2321,2,0x6528c12⟩,
⟨3029,0x6df369e31b,2,0x6550c0d⟩,
⟨3030,0xdbf6d3c64231b,2,0x6068c12⟩,
⟨3031,0x36fdb53,2,0x6530cab⟩,
⟨3032,0x36a6321,2,0x6530892⟩,
⟨3033,0x6dfb6a231b,2,0x6558c0e⟩,
⟨2194,0x6d4464231b,2,0x4490c0e⟩,
⟨3034,0x3751b7d,2,0x6570cb2⟩,
⟨3035,0xdd56df41f0078,2,0x65705cc⟩,
⟨3036,0x6ea36f6323,2,0x6590c15⟩,
⟨1484,0x1baadbd8c8c1f0078,2,0x60a85cc⟩,
⟨3037,0x3755b7f,2,0x6578cb3⟩,
⟨3038,0x6dfc1f0078,2,0x657885f⟩,
⟨3039,0x6eab6fa323,2,0x6598c16⟩,
⟨2143,0xdbe8c8c1f0078,2,0x60b085f⟩,
⟨3040,0x37adbab,2,0x65b0cb8⟩,
⟨3041,0x6eac1fc07e,2,0x65b0899⟩,
⟨3042,0xdeb6ea41f807c,2,0x65c0baf⟩,
⟨2201,0x1ba907f03f00fc07c,2,0x44c8baf⟩,
⟨2246,0x101021808c02600b0038010007,2,0x463006a⟩,
⟨2247,0x105021808c02600b0038010007,2,0x463806a⟩,
⟨2248,0x107021808c02600b0038010007,2,0x464006a⟩,
⟨2249,0x10b021808c02600b0038010007,2,0x464806a⟩,
⟨106,0xdeb821808c02600b0038010007,2,0x465006a⟩,
⟨2250,0x81014806401600a004a004,2,0x4860039⟩,
⟨2316,0x81814806401600a004a004,2,0x4868039⟩,
⟨2317,0x82814806401600a004a004,2,0x4870039⟩,
⟨57,0x83814806401600a004a004,2,0x4878039⟩,
⟨923,0x11703e01800b905b02a0130038,2,0x553039b⟩,
⟨2318,0x10f03f01800bd05d02b013803c,2,0x55683b4⟩,
⟨948,0x11203f01800bd05d02b013803c,2,0x55703b4⟩,
⟨2274,0x10202500a801c00c0054024004,2,0x4710038⟩,
⟨2275,0x10502500a801c00c0054024004,2,0x4718038⟩,
⟨56,0x10b02500a801c00c0054024004,2,0x4720038⟩,
⟨2276,0x40406a01d00b805800a,2,0x48e80d0⟩,
⟨2319,0x40c06a01d00b805800a,2,0x48f00d0⟩,
⟨2333,0x41806a01d00b805800a,2,0x48f80d0⟩,
⟨2334,0x41c06a01d00b805800a,2,0x49000d0⟩,
⟨2335,0x42806a01d00b805800a,2,0x49080d0⟩,
⟨208,0x42c06a01d00b805800a,2,0x49100d0⟩,
⟨2336,0x80816407201d00d8066012,2,0x49b0177⟩,
⟨2337,0x81816407201d00d8066012,2,0x49b8177⟩,
⟨2338,0x82816407201d00d8066012,2,0x49c0177⟩,
⟨2358,0x84016407201d00d8066012,2,0x49c8177⟩,
⟨2359,0x85016407201d00d8066012,2,0x49d0177⟩,
⟨375,0x85816407201d00d8066012,2,0x49d8177⟩,
⟨2360,0x10202f00f804001e80e805801c,2,0x4a9020b⟩,
⟨2361,0x10302f00f804001e80e805801c,2,0x4a9820b⟩,
⟨2362,0x10602f00f804001e80e805801c,2,0x4aa020b⟩,
⟨2363,0x10802f00f804001e80e805801c,2,0x4aa820b⟩,
⟨2386,0x10a02f00f804001e80e805801c,2,0x4ab020b⟩,
⟨523,0x10b02f00f804001e80e805801c,2,0x4ab820b⟩,
⟨2387,0x10203d00f807803a81c80c8054,2,0x4f804f1⟩,
⟨2388,0x10303d00f807803a81c80c8054,2,0x4f884f1⟩,
⟨2389,0x10503d00f807803a81c80c8054,2,0x4f904f1⟩,
⟨2390,0x10803d00f807803a81c80c8054,2,0x4f984f1⟩,
⟨2391,0x10a03d00f807803a81c80c8054,2,0x4fa04f1⟩,
⟨1265,0x10c03d00f807803a81c80c8054,2,0x4fa84f1⟩,
⟨2544,0x10d0248114086,2,0x50e85fa⟩,
⟨2545,0x10f0248114086,2,0x50f05fa⟩,
⟨2546,0x1110248114086,2,0x50f85fa⟩,
⟨2547,0x1130248114086,2,0x51005fa⟩,
⟨2548,0x1150248114086,2,0x51085fa⟩,
⟨1530,0x1170248114086,2,0x51105fa⟩,
⟨2549,0x10d031814c096047022010e006,2,0x5118069⟩,
⟨2589,0x110031814c096047022010e006,2,0x5120069⟩,
⟨2590,0x111031814c096047022010e006,2,0x5128069⟩,
⟨2591,0x113031814c096047022010e006,2,0x5130069⟩,
⟨2592,0x115031814c096047022010e006,2,0x5138069⟩,
⟨105,0x117031814c096047022010e006,2,0x5140069⟩,
⟨2593,0x8701a809c04c0254124014,2,0x5208183⟩,
⟨2594,0x8781a809c04c0254124014,2,0x5210183⟩,
⟨2595,0x8881a809c04c0254124014,2,0x5218183⟩,
⟨2596,0x8a01a809c04c0254124014,2,0x5220183⟩,
⟨2597,0x8a81a809c04c0254124014,2,0x5228183⟩,
⟨387,0x8b81a809c04c0254124014,2,0x5230183⟩,
⟨2598,0x4380e405602a014a024,2,0x5350280⟩,
⟨2599,0x43c0e405602a014a024,2,0x5358280⟩,
⟨2600,0x4440e405602a014a024,2,0x5360280⟩,
⟨2625,0x44c0e405602a014a024,2,0x5368280⟩,
⟨2626,0x4580e405602a014a024,2,0x5370280⟩,
⟨640,0x45c0e405602a014a024,2,0x5378280⟩,
⟨2627,0x4340ea05d02b815808a,2,0x53e065a⟩,
⟨2628,0x43c0ea05d02b815808a,2,0x53e865a⟩,
⟨2629,0x4480ea05d02b815808a,2,0x53f065a⟩,
⟨2630,0x44c0ea05d02b815808a,2,0x53f865a⟩,
⟨2666,0x4580ea05d02b815808a,2,0x540065a⟩,
⟨1626,0x45c0ea05d02b815808a,2,0x540865a⟩,
⟨2667,0x10e03b01780b0056829011802c,2,0x5410303⟩,
⟨2668,0x10f03b01780b0056829011802c,2,0x5418303⟩,
⟨2669,0x11203b01780b0056829011802c,2,0x5420303⟩,
⟨2670,0x11303b01780b0056829011802c,2,0x5428303⟩,
⟨2671,0x11603b01780b0056829011802c,2,0x5430303⟩,
⟨771,0x11703b01780b0056829011802c,2,0x5438303⟩,
⟨2684,0x10d03b817c0b0057829811c02e,2,0x5440317⟩,
⟨2685,0x11003b817c0b0057829811c02e,2,0x5448317⟩,
⟨2686,0x11203b817c0b0057829811c02e,2,0x5450317⟩,
⟨2687,0x11303b817c0b0057829811c02e,2,0x5458317⟩,
⟨2688,0x11603b817c0b0057829811c02e,2,0x5460317⟩,
⟨791,0x11703b817c0b0057829811c02e,2,0x5468317⟩,
⟨2689,0x8681e40ba05b02cc124032,2,0x54a0343⟩,
⟨2690,0x8781e40ba05b02cc124032,2,0x54a8343⟩,
⟨2691,0x8881e40ba05b02cc124032,2,0x54b0343⟩,
⟨2692,0x8a01e40ba05b02cc124032,2,0x54b8343⟩,
⟨2693,0x8b01e40ba05b02cc124032,2,0x54c0343⟩,
⟨835,0x8b81e40ba05b02cc124032,2,0x54c8343⟩,
⟨2694,0x8701e80bc05c02c8148094,2,0x54d06b7⟩,
⟨2695,0x8781e80bc05c02c8148094,2,0x54d86b7⟩,
⟨2696,0x8881e80bc05c02c8148094,2,0x54e06b7⟩,
⟨2697,0x8a01e80bc05c02c8148094,2,0x54e86b7⟩,
⟨2698,0x8b01e80bc05c02c8148094,2,0x54f06b7⟩,
⟨1719,0x8b81e80bc05c02c8148094,2,0x54f86b7⟩,
⟨2699,0x10d03e817c0bc05d82c813403a,2,0x55383a7⟩,
⟨2700,0x10f03e817c0bc05d82c813403a,2,0x55403a7⟩,
⟨2701,0x11203e817c0bc05d82c813403a,2,0x55483a7⟩,
⟨2708,0x11403e817c0bc05d82c813403a,2,0x55503a7⟩,
⟨2709,0x11603e817c0bc05d82c813403a,2,0x55583a7⟩,
⟨935,0x11703e817c0bc05d82c813403a,2,0x55603a7⟩,
⟨2710,0x4340f206d03581a8092,2,0x57286b6⟩,
⟨2711,0x43c0f206d03581a8092,2,0x57306b6⟩,
⟨2712,0x4440f206d03581a8092,2,0x57386b6⟩,
⟨2713,0x4500f206d03581a8092,2,0x57406b6⟩,
⟨2714,0x4540f206d03581a8092,2,0x57486b6⟩,
⟨1718,0x4600f206d03581a8092,2,0x57506b6⟩,
⟨2715,0x10e03d01b80d806a8310128054,2,0x57584f2⟩,
⟨2716,0x10f03d01b80d806a8310128054,2,0x57604f2⟩,
⟨2717,0x11103d01b80d806a8310128054,2,0x57684f2⟩,
⟨2718,0x11403d01b80d806a8310128054,2,0x57704f2⟩,
⟨2719,0x11503d01b80d806a8310128054,2,0x57784f2⟩,
⟨1266,0x11803d01b80d806a8310128054,2,0x57804f2⟩,
⟨2726,0x10d03d81bc0d806b831812c056,2,0x57884f9⟩,
⟨2727,0x11003d81bc0d806b831812c056,2,0x57904f9⟩,
⟨2728,0x11103d81bc0d806b831812c056,2,0x57984f9⟩,
⟨2729,0x11403d81bc0d806b831812c056,2,0x57a04f9⟩,
⟨2730,0x11503d81bc0d806b831812c056,2,0x57a84f9⟩,
⟨1273,0x11803d81bc0d806b831812c056,2,0x57b04f9⟩,
⟨2731,0x10d03e81bc0dc06d832813405a,2,0x57e8517⟩,
⟨2732,0x10f03e81bc0dc06d832813405a,2,0x57f0517⟩,
⟨2733,0x11203e81bc0dc06d832813405a,2,0x57f8517⟩,
⟨2734,0x11403e81bc0dc06d832813405a,2,0x5800517⟩,
⟨2789,0x11503e81bc0dc06d832813405a,2,0x5808517⟩,
⟨1303,0x11803e81bc0dc06d832813405a,2,0x5810517⟩,
⟨2790,0x21a07903a81cc0e4,2,0x58a8738⟩,
⟨2791,0x21e07903a81cc0e4,2,0x58b0738⟩,
⟨2792,0x22207903a81cc0e4,2,0x58b8738⟩,
⟨2793,0x22607903a81cc0e4,2,0x58c0738⟩,
⟨2794,0x22c07903a81cc0e4,2,0x58c8738⟩,
⟨1848,0x23007903a81cc0e4,2,0x58d0738⟩,
⟨2795,0x10e03d01d80e80728310148064,2,0x58d857a⟩,
⟨2796,0x10f03d01d80e80728310148064,2,0x58e057a⟩,
⟨2797,0x11103d01d80e80728310148064,2,0x58e857a⟩,
⟨2798,0x11303d01d80e80728310148064,2,0x58f057a⟩,
⟨2799,0x11603d01d80e80728310148064,2,0x58f857a⟩,
⟨1402,0x11803d01d80e80728310148064,2,0x590057a⟩,
⟨2800,0x10d03d81dc0e8073831814c066,2,0x5908580⟩,
⟨2801,0x11003d81dc0e8073831814c066,2,0x5910580⟩,
⟨2802,0x11103d81dc0e8073831814c066,2,0x5918580⟩,
⟨2803,0x11303d81dc0e8073831814c066,2,0x5920580⟩,
⟨2804,0x11603d81dc0e8073831814c066,2,0x5928580⟩,
⟨1408,0x11803d81dc0e8073831814c066,2,0x5930580⟩,
⟨2805,0x10e03f01f00f507903901a8074,2,0x59f85b7⟩,
⟨2806,0x10f03f01f00f507903901a8074,2,0x5a005b7⟩,
⟨2813,0x11103f01f00f507903901a8074,2,0x5a085b7⟩,
⟨2814,0x11403f01f00f507903901a8074,2,0x5a105b7⟩,
⟨2815,0x11603f01f00f507903901a8074,2,0x5a185b7⟩,
⟨1463,0x11803f01f00f507903901a8074,2,0x5a205b7⟩,
⟨1400,0xcbb6524120010,2,0xaa8578⟩,
⟨1399,0x1976ca38b0c120010,2,0xaa8577⟩,
⟨1405,0x1978ca48b0c120010,2,0xaa857d⟩,
⟨60,0x32f02bb15b8240020004,2,0xaa803c⟩,
⟨341,0xb7b0b4413401a,2,0xf483fb⟩,
⟨489,0xbcd5b2c5d22e316b8b4413401a,2,0xf4860d⟩,
⟨1019,0xba85c3414c026,2,0x14c8b74⟩,
⟨489,0x179ab658ba45c62d1053026804c01a,2,0x14c81e9⟩,
⟨665,0xcfe673c15802c,2,0x1820ba1⟩,
⟨1549,0xd3867ac15802c,2,0x1820b84⟩,
⟨1503,0xcff674415802c,2,0x18205df⟩,
⟨1586,0xd0066ec15802c,2,0x1820632⟩,
⟨1558,0x19fece78b6415802c,2,0x1820616⟩,
⟨772,0x1a00ce88b6415802c,2,0x182073e⟩,
⟨1079,0x309981d06e03600b8058,2,0x2920437⟩,
⟨1316,0x81008802400a0030010005,2,0x45f803e⟩,
⟨1854,0x81808802400a0030010005,2,0x460003e⟩,
⟨2239,0x82808802400a0030010005,2,0x460803e⟩,
⟨2240,0x83808802400a0030010005,2,0x461003e⟩,
⟨2241,0x84808802400a0030010005,2,0x461803e⟩,
⟨2242,0x85808802400a0030010005,2,0x462003e⟩,
⟨62,0x6f5c08802400a0030010005,2,0x462803e⟩,
⟨2243,0x10202b00d803c01800b404800c,2,0x49180df⟩,
⟨2244,0x10302b00d803c01800b404800c,2,0x49200df⟩,
⟨2245,0x10602b00d803c01800b404800c,2,0x49280df⟩,
⟨2339,0x10702b00d803c01800b404800c,2,0x49300df⟩,
⟨2340,0x10a02b00d803c01800b404800c,2,0x49380df⟩,
⟨2341,0x10b02b00d803c01800b404800c,2,0x49400df⟩,
⟨223,0xdeb82b00d803c01800b404800c,2,0x49480df⟩,
⟨2342,0x10102b80dc03e01800bc04c00e,2,0x495010f⟩,
⟨2343,0x10602b80dc03e01800bc04c00e,2,0x495810f⟩,
⟨2344,0x10702b80dc03e01800bc04c00e,2,0x496010f⟩,
⟨2345,0x10a02b80dc03e01800bc04c00e,2,0x496810f⟩,
⟨2346,0x10b02b80dc03e01800bc04c00e,2,0x497010f⟩,
⟨271,0xdeb82b80dc03e01800bc04c00e,2,0x497810f⟩,
⟨2347,0x8100e803c01c00c8048014,2,0x49e0181⟩,
⟨2348,0x8180e803c01c00c8048014,2,0x49e8181⟩,
⟨2349,0x8280e803c01c00c8048014,2,0x49f0181⟩,
⟨2350,0x8400e803c01c00c8048014,2,0x49f8181⟩,
⟨2351,0x8500e803c01c00c8048014,2,0x4a00181⟩,
⟨2364,0x8580e803c01c00c8048014,2,0x4a08181⟩,
⟨385,0x6f5c0e803c01c00c8048014,2,0x4a10181⟩,
⟨2365,0x10102e80f403e01e00ec06401a,2,0x4a581e3⟩,
⟨2366,0x10302e80f403e01e00ec06401a,2,0x4a601e3⟩,
⟨2367,0x10602e80f403e01e00ec06401a,2,0x4a681e3⟩,
⟨2368,0x10802e80f403e01e00ec06401a,2,0x4a701e3⟩,
⟨2369,0x10a02e80f403e01e00ec06401a,2,0x4a781e3⟩,
⟨2370,0x10b02e80f403e01e00ec06401a,2,0x4a801e3⟩,
⟨483,0xdeb82e80f403e01e00ec06401a,2,0x4a881e3⟩,
⟨2379,0x40407202d01580a8012,2,0x4c90178⟩,
⟨2380,0x40c07202d01580a8012,2,0x4c98178⟩,
⟨2381,0x41407202d01580a8012,2,0x4ca0178⟩,
⟨2382,0x42007202d01580a8012,2,0x4ca8178⟩,
⟨2383,0x42407202d01580a8012,2,0x4cb0178⟩,
⟨376,0x43007202d01580a8012,2,0x4cb8178⟩,
⟨2384,0x10203500e805c02c0154088014,2,0x4cc0182⟩,
⟨2385,0x10303500e805c02c0154088014,2,0x4cc8182⟩,
⟨2450,0x10503500e805c02c0154088014,2,0x4cd0182⟩,
⟨2451,0x10803500e805c02c0154088014,2,0x4cd8182⟩,
⟨2452,0x10903500e805c02c0154088014,2,0x4ce0182⟩,
⟨2453,0x10c03500e805c02c0154088014,2,0x4ce8182⟩,
⟨386,0xdeb83500e805c02c0154088014,2,0x4cf0182⟩,
⟨2454,0x10103580ec05e02c015c08c016,2,0x4cf819f⟩,
⟨2455,0x10403580ec05e02c015c08c016,2,0x4d0019f⟩,
⟨2456,0x10503580ec05e02c015c08c016,2,0x4d0819f⟩,
⟨2457,0x10803580ec05e02c015c08c016,2,0x4d1019f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a3 : List (Nat × Nat) := [(14,0x706b56802a005),(15,0x706356c02a005),(17,0x706b56804a005),(18,0x706356c04a005),(43,0x3595a71),(46,0x1c1adde04c8254112087),(56,0x10b02500a801c00c0054024004),(57,0x83814806401600a004a004),(60,0x32f02bb15b8240020004),(62,0x6f5c08802400a0030010005),(105,0x117031814c096047022010e006),(106,0xdeb821808c02600b0038010007),(166,0x1b06d60017804401e009),(167,0x1b04d61017804401e009),(195,0x1b76d60033812408e009),(196,0x1b74d61033812408e009),(208,0x42c06a01d00b805800a),(223,0xdeb82b00d803c01800b404800c),(271,0xdeb82b80dc03e01800bc04c00e),(304,0x706360c07a02d),(305,0x706b60807a02d),(341,0xb7b0b4413401a),(375,0x85816407201d00d8066012),(376,0x43007202d01580a8012),(385,0x6f5c0e803c01c00c8048014),(386,0xdeb83500e805c02c0154088014),(387,0x8b81a809c04c0254124014),(402,0x375db0807f02080fc06202d),(403,0x3759b0a07f02080fc06202d),(483,0xdeb82e80f403e01e00ec06401a),(489,0x179ab658ba45c62d1053026804c01a),(523,0x10b02f00f804001e80e805801c),(566,0x1a6cce78bac180040),(640,0x45c0e405602a014a024),(653,0xe586e884041c20df06b81e40b2055),(654,0xe596e804041c20df06b81e40b2055),(665,0xcfe673c15802c),(671,0x1b76d7e0348194052027),(672,0x1b74d7f0348194052027),(725,0xe016c102c415e0a9),(731,0x391dba20ef07381e40d2065),(732,0x3919ba00ef07381e40d2065),(736,0x375db0807f03881bc06202d),(764,0x1cb0e03080830417e0af),(765,0xe006c182c415e0a9),(771,0x11703b01780b0056829011802c),(772,0x1a00ce88b6415802c),(774,0x3759b0a07f03881bc06202d),(775,0xe0c07e83ec17a08103f81ec0f2075),(776,0xe0d07e83ec17a08103f81ec0f2075),(777,0x1c18ddf04c8254112087),(791,0x11703b817c0b0057829811c02e),(835,0x8b81e40ba05b02cc124032),(846,0x1cb2e02080830417e0af),(856,0x38f5bbc0e9072832418e087),(857,0x38f1bbe0e9072832418e087),(865,0x3811b740f1077839c1620ad),(866,0x3815b760f1077839c1620ad),(923,0x11703e01800b905b02a0130038),(935,0x11703e817c0bc05d82c813403a),(948,0x11203f01800bd05d02b013803c),(968,0x3965bac10107e83ec0fe07b),(969,0x3961bae10107e83ec0fe07b),(990,0x1a70d208bac180040),(1019,0xba85c3414c026),(1078,0xc2560741b0058),(1079,0x309981d06e03600b8058),(1090,0xd6569bc190048),(1133,0x3591a83067033009c04c),(1230,0xc52612c1d0068),(1238,0xc5e61341d0068),(1239,0x1900c528c941f407a),(1265,0x10c03d00f807803a81c80c8054),(1266,0x11803d01b80d806a8310128054),(1269,0x328c2b7),(1270,0x65205762b7),(1273,0x11803d81bc0d806b831812c056),(1287,0x328c004),(1303,0x11803e81bc0dc06d832813405a),(1316,0x81008802400a0030010005),(1373,0x6520576004),(1377,0x32e9949),(1384,0x65db2922c3),(1399,0x1976ca38b0c120010),(1400,0xcbb6524120010),(1402,0x11803d01d80e80728310148064),(1405,0x1978ca48b0c120010),(1406,0xcbb0aec56e004),(1408,0x11803d81dc0e8073831814c066),(1419,0x3345977),(1446,0xcd265dc13801c),(1447,0xcd165d4130018),(1463,0x11803f01f00f507903901a8074),(1466,0x334997504e0260038018),(1467,0x3349979),(1484,0x1baadbd8c8c1f0078),(1491,0xcf565e413801c),(1495,0xcd265dc130018),(1496,0x33d597704e0260038018),(1497,0x33a19a3),(1498,0xce865d413c01e),(1502,0x33f99d1),(1503,0xcff674415802c),(1530,0x1170248114086),(1549,0xd3867ac15802c),(1557,0x67f339e2d9),(1558,0x19fece78b6415802c),(1585,0x33fd9bb),(1586,0xd0066ec15802c),(1626,0x45c0ea05d02b815808a),(1718,0x4600f206d03581a8092),(1719,0x8b81e80bc05c02c8148094),(1726,0x67fb3a22d9),(1848,0x23007903a81cc0e4),(1854,0x81808802400a0030010005),(1855,0x347d9fd),(1885,0x69033fa2e7),(1886,0x68fb39e2df),(1904,0xd20673c5ce2df),(1911,0x34819ff),(1913,0x690b3fe2e7),(1923,0x69033fa2df),(1924,0xd2167f45ce2df),(1961,0x6a0b39e2eb),(1967,0xd4e69b4190048),(1968,0x3595a9b067033009c04c),(1999,0x3485a01),(2000,0x69c34022e7),(2080,0x690b3fe2df),(2081,0xd3867fc5ce2df),(2143,0xdbe8c8c1f0078),(2179,0x3505a3f),(2180,0xd3668fc180040),(2194,0x6d4464231b),(2201,0x1ba907f03f00fc07c),(2202,0x34d9a41),(2207,0xd376904180040),(2208,0x69b347e2eb),(2237,0x1a6ed1f8bac180040),(2238,0x34dda43),(2239,0x82808802400a0030010005),(2240,0x83808802400a0030010005),(2241,0x84808802400a0030010005),(2242,0x85808802400a0030010005),(2243,0x10202b00d803c01800b404800c),(2244,0x10302b00d803c01800b404800c),(2245,0x10602b00d803c01800b404800c),(2246,0x101021808c02600b0038010007),(2247,0x105021808c02600b0038010007),(2248,0x107021808c02600b0038010007),(2249,0x10b021808c02600b0038010007),(2250,0x81014806401600a004a004),(2274,0x10202500a801c00c0054024004),(2275,0x10502500a801c00c0054024004),(2276,0x40406a01d00b805800a),(2316,0x81814806401600a004a004),(2317,0x82814806401600a004a004),(2318,0x10f03f01800bd05d02b013803c),(2319,0x40c06a01d00b805800a),(2333,0x41806a01d00b805800a),(2334,0x41c06a01d00b805800a),(2335,0x42806a01d00b805800a),(2336,0x80816407201d00d8066012),(2337,0x81816407201d00d8066012),(2338,0x82816407201d00d8066012),(2339,0x10702b00d803c01800b404800c),(2340,0x10a02b00d803c01800b404800c),(2341,0x10b02b00d803c01800b404800c),(2342,0x10102b80dc03e01800bc04c00e),(2343,0x10602b80dc03e01800bc04c00e),(2344,0x10702b80dc03e01800bc04c00e),(2345,0x10a02b80dc03e01800bc04c00e),(2346,0x10b02b80dc03e01800bc04c00e),(2347,0x8100e803c01c00c8048014),(2348,0x8180e803c01c00c8048014),(2349,0x8280e803c01c00c8048014),(2350,0x8400e803c01c00c8048014),(2351,0x8500e803c01c00c8048014),(2358,0x84016407201d00d8066012),(2359,0x85016407201d00d8066012),(2360,0x10202f00f804001e80e805801c),(2361,0x10302f00f804001e80e805801c),(2362,0x10602f00f804001e80e805801c),(2363,0x10802f00f804001e80e805801c),(2364,0x8580e803c01c00c8048014),(2365,0x10102e80f403e01e00ec06401a),(2366,0x10302e80f403e01e00ec06401a),(2367,0x10602e80f403e01e00ec06401a),(2368,0x10802e80f403e01e00ec06401a),(2369,0x10a02e80f403e01e00ec06401a),(2370,0x10b02e80f403e01e00ec06401a),(2378,0xd38690c180040),(2379,0x40407202d01580a8012),(2380,0x40c07202d01580a8012),(2381,0x41407202d01580a8012),(2382,0x42007202d01580a8012),(2383,0x42407202d01580a8012),(2384,0x10203500e805c02c0154088014),(2385,0x10303500e805c02c0154088014),(2386,0x10a02f00f804001e80e805801c),(2387,0x10203d00f807803a81c80c8054),(2388,0x10303d00f807803a81c80c8054),(2389,0x10503d00f807803a81c80c8054),(2390,0x10803d00f807803a81c80c8054),(2391,0x10a03d00f807803a81c80c8054),(2450,0x10503500e805c02c0154088014),(2451,0x10803500e805c02c0154088014),(2452,0x10903500e805c02c0154088014),(2453,0x10c03500e805c02c0154088014),(2454,0x10103580ec05e02c015c08c016),(2455,0x10403580ec05e02c015c08c016),(2456,0x10503580ec05e02c015c08c016),(2457,0x10803580ec05e02c015c08c016),(2544,0x10d0248114086),(2545,0x10f0248114086),(2546,0x1110248114086),(2547,0x1130248114086),(2548,0x1150248114086),(2549,0x10d031814c096047022010e006),(2589,0x110031814c096047022010e006),(2590,0x111031814c096047022010e006),(2591,0x113031814c096047022010e006),(2592,0x115031814c096047022010e006),(2593,0x8701a809c04c0254124014),(2594,0x8781a809c04c0254124014),(2595,0x8881a809c04c0254124014),(2596,0x8a01a809c04c0254124014),(2597,0x8a81a809c04c0254124014),(2598,0x4380e405602a014a024),(2599,0x43c0e405602a014a024),(2600,0x4440e405602a014a024),(2625,0x44c0e405602a014a024),(2626,0x4580e405602a014a024),(2627,0x4340ea05d02b815808a),(2628,0x43c0ea05d02b815808a),(2629,0x4480ea05d02b815808a),(2630,0x44c0ea05d02b815808a),(2666,0x4580ea05d02b815808a),(2667,0x10e03b01780b0056829011802c),(2668,0x10f03b01780b0056829011802c),(2669,0x11203b01780b0056829011802c),(2670,0x11303b01780b0056829011802c),(2671,0x11603b01780b0056829011802c),(2684,0x10d03b817c0b0057829811c02e),(2685,0x11003b817c0b0057829811c02e),(2686,0x11203b817c0b0057829811c02e),(2687,0x11303b817c0b0057829811c02e),(2688,0x11603b817c0b0057829811c02e),(2689,0x8681e40ba05b02cc124032),(2690,0x8781e40ba05b02cc124032),(2691,0x8881e40ba05b02cc124032),(2692,0x8a01e40ba05b02cc124032),(2693,0x8b01e40ba05b02cc124032),(2694,0x8701e80bc05c02c8148094),(2695,0x8781e80bc05c02c8148094),(2696,0x8881e80bc05c02c8148094),(2697,0x8a01e80bc05c02c8148094),(2698,0x8b01e80bc05c02c8148094),(2699,0x10d03e817c0bc05d82c813403a),(2700,0x10f03e817c0bc05d82c813403a),(2701,0x11203e817c0bc05d82c813403a),(2708,0x11403e817c0bc05d82c813403a),(2709,0x11603e817c0bc05d82c813403a),(2710,0x4340f206d03581a8092),(2711,0x43c0f206d03581a8092),(2712,0x4440f206d03581a8092),(2713,0x4500f206d03581a8092),(2714,0x4540f206d03581a8092),(2715,0x10e03d01b80d806a8310128054),(2716,0x10f03d01b80d806a8310128054),(2717,0x11103d01b80d806a8310128054),(2718,0x11403d01b80d806a8310128054),(2719,0x11503d01b80d806a8310128054),(2726,0x10d03d81bc0d806b831812c056),(2727,0x11003d81bc0d806b831812c056),(2728,0x11103d81bc0d806b831812c056),(2729,0x11403d81bc0d806b831812c056),(2730,0x11503d81bc0d806b831812c056),(2731,0x10d03e81bc0dc06d832813405a),(2732,0x10f03e81bc0dc06d832813405a),(2733,0x11203e81bc0dc06d832813405a),(2734,0x11403e81bc0dc06d832813405a),(2789,0x11503e81bc0dc06d832813405a),(2790,0x21a07903a81cc0e4),(2791,0x21e07903a81cc0e4),(2792,0x22207903a81cc0e4),(2793,0x22607903a81cc0e4),(2794,0x22c07903a81cc0e4),(2795,0x10e03d01d80e80728310148064),(2796,0x10f03d01d80e80728310148064),(2797,0x11103d01d80e80728310148064),(2798,0x11303d01d80e80728310148064),(2799,0x11603d01d80e80728310148064),(2800,0x10d03d81dc0e8073831814c066),(2801,0x11003d81dc0e8073831814c066),(2802,0x11103d81dc0e8073831814c066),(2803,0x11303d81dc0e8073831814c066),(2804,0x11603d81dc0e8073831814c066),(2805,0x10e03f01f00f507903901a8074),(2806,0x10f03f01f00f507903901a8074),(2813,0x11103f01f00f507903901a8074),(2814,0x11403f01f00f507903901a8074),(2815,0x11603f01f00f507903901a8074),(2934,0x69bb4822eb),(2937,0x3535a6f),(2949,0x3535a6d),(2951,0xd656a7419804c),(2952,0xdc86c7c64631b),(2958,0x358da9b),(2959,0xd646a6c19c04e),(2962,0xd636a0c19804c),(2963,0x3591a9d),(2964,0xd656a7419c04e),(2968,0xd646a6c19804c),(2970,0x35e5ac7),(2971,0x6bd358e307),(2974,0x6bcb506305),(2975,0xd7a6a0c60e305),(2976,0x35e9ac9),(2978,0x6bdb592307),(2979,0x6bd358e305),(2980,0xd7b6b1c60e305),(2981,0x35edacb),(2982,0x6be3596307),(2983,0x6bdb592305),(2984,0xd7c6b2460e305),(2985,0x363daf3),(2988,0x6c835e6311),(2989,0x6c7b50630b),(2992,0xd906a0c62230b),(2993,0x3641af5),(2994,0x6c8b5ea311),(2995,0x6c835e630b),(2997,0xd916bcc62230b),(2999,0x3645af7),(3000,0x6c935ee311),(3001,0x6c8b5ea30b),(3002,0xd926bd462230b),(3004,0x3649af9),(3006,0x6c935ee30b),(3007,0x36f5b4f),(3009,0x3699b21),(3010,0x6d3b642317),(3011,0x6d3363e315),(3012,0xda76c7c62e315),(3013,0x369db23),(3014,0x6d43646317),(3015,0x6d3b642315),(3016,0xda86c8462e315),(3017,0x36a1b25),(3018,0x6d4b64a317),(3019,0x6d43646315),(3020,0xda96c8c62e315),(3021,0x6deb69a321),(3022,0x6e4369a323),(3023,0xdbd6c7c64231b),(3024,0x6df369e321),(3025,0x6deb69a31b),(3026,0xdbe6d3464231b),(3027,0x36f9b51),(3028,0x6dfb6a2321),(3029,0x6df369e31b),(3030,0xdbf6d3c64231b),(3031,0x36fdb53),(3032,0x36a6321),(3033,0x6dfb6a231b),(3034,0x3751b7d),(3035,0xdd56df41f0078),(3036,0x6ea36f6323),(3037,0x3755b7f),(3038,0x6dfc1f0078),(3039,0x6eab6fa323),(3040,0x37adbab),(3041,0x6eac1fc07e),(3042,0xdeb6ea41f807c)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := Q7RupNew.carry 6 s2 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : Q7RupNew.checkCarry 6 s2 p3 a3 = true := by decide +kernel
def p4 : List Q7RupNew.Step := [
⟨2458,0x10903580ec05e02c015c08c016,2,0x4d1819f⟩,
⟨2459,0x10c03580ec05e02c015c08c016,2,0x4d2019f⟩,
⟨415,0xdeb83580ec05e02c015c08c016,2,0x4d2819f⟩,
⟨2460,0x10103680f405e02e016c09401a,2,0x4d601e4⟩,
⟨2461,0x10303680f405e02e016c09401a,2,0x4d681e4⟩,
⟨2462,0x10603680f405e02e016c09401a,2,0x4d701e4⟩,
⟨2463,0x10903680f405e02e016c09401a,2,0x4d781e4⟩,
⟨2464,0x10c03680f405e02e016c09401a,2,0x4d801e4⟩,
⟨484,0xdeb83680f405e02e016c09401a,2,0x4d881e4⟩,
⟨2465,0x20203901a80cc064,2,0x4e2027b⟩,
⟨2466,0x20603901a80cc064,2,0x4e2827b⟩,
⟨2467,0x20a03901a80cc064,2,0x4e3027b⟩,
⟨2468,0x20e03901a80cc064,2,0x4e3827b⟩,
⟨2469,0x21403901a80cc064,2,0x4e4027b⟩,
⟨635,0x21803901a80cc064,2,0x4e4827b⟩,
⟨2476,0x10203900e806c0340194088024,2,0x4e5027f⟩,
⟨2477,0x10303900e806c0340194088024,2,0x4e5827f⟩,
⟨2478,0x10503900e806c0340194088024,2,0x4e6027f⟩,
⟨2479,0x10703900e806c0340194088024,2,0x4e6827f⟩,
⟨2480,0x10a03900e806c0340194088024,2,0x4e7027f⟩,
⟨2481,0x10c03900e806c0340194088024,2,0x4e7827f⟩,
⟨639,0xdeb83900e806c0340194088024,2,0x4e8027f⟩,
⟨2500,0x10103980ec06e034019c08c026,2,0x4e88293⟩,
⟨2501,0x10503980ec06e034019c08c026,2,0x4e90293⟩,
⟨2502,0x10703980ec06e034019c08c026,2,0x4e98293⟩,
⟨2503,0x10a03980ec06e034019c08c026,2,0x4ea0293⟩,
⟨2504,0x10c03980ec06e034019c08c026,2,0x4ea8293⟩,
⟨659,0xdeb83980ec06e034019c08c026,2,0x4eb0293⟩,
⟨341,0x16f6050026804001a,2,0x12e0155⟩,
⟨489,0x2f356cb1748b8c14c0a004d009804001a,2,0x12e01e9⟩,
⟨604,0xd38680415c02e,2,0x18c0b9d⟩,
⟨1886,0xd1f673c15c02e,2,0x18c075e⟩,
⟨1923,0xd2067f415c02e,2,0x18c0783⟩,
⟨2080,0xd2167fc15c02e,2,0x18c0820⟩,
⟨1904,0x1a40ce78b9c15c02e,2,0x18c0770⟩,
⟨1924,0x1a42cfe8b9c15c02e,2,0x18c0784⟩,
⟨792,0x1a70cff8b9c15c02e,2,0x18c0821⟩,
⟨2081,0xd9e6c941c8064,2,0x2bd8c03⟩,
⟨2505,0xda66c7c1c8064,2,0x2bd8bc3⟩,
⟨2506,0xda76c841c8064,2,0x2bd8bc7⟩,
⟨2507,0xda86c8c1c8064,2,0x2bd8bcb⟩,
⟨2508,0x1b4ed8f8c5c1c8064,2,0x2bd8bc4⟩,
⟨2509,0x1b50d908c5c1c8064,2,0x2bd8bc8⟩,
⟨1403,0x1b52d918c5c1c8064,2,0x2bd8bcc⟩,
⟨2510,0xc8062f41e8074,2,0x2dc0b82⟩,
⟨1239,0x32018a507d03d00f4074,2,0x2dc04d7⟩,
⟨403,0x3809bac07f02080fc06202d,2,0x16f8193⟩,
⟨735,0x3809bac07f03881bc06202d,2,0x16f8306⟩,
⟨402,0x380dbae07f02080fc06202d,2,0x13e8192⟩,
⟨637,0x380dbae07f03881bc06202d,2,0x13e82e0⟩,
⟨731,0xe476eb03bc1ce07f03c81dc0d2065,2,0x2e182db⟩,
⟨653,0x3961bac101070837c1ae07f03c81dc0b2055,2,0x2e1828d⟩,
⟨732,0xe466eb83bc1ce07f03c81dc0d2065,2,0x2e202dc⟩,
⟨654,0x3965bae101070837c1ae07f03c81dc0b2055,2,0x2e2028e⟩,
⟨736,0xe016c102c415a0a9,2,0x17c075a⟩,
⟨760,0x36edb040f1077839c1620ad,2,0x17c0362⟩,
⟨774,0xe006c182c415a0a9,2,0x17c8759⟩,
⟨761,0x36e9b060f1077839c1620ad,2,0x17c8361⟩,
⟨865,0xe016dd03a41ca0a9,2,0x2b9876c⟩,
⟨856,0x3779b740e9072832418e087,2,0x2b98358⟩,
⟨866,0xe006dd83a41ca0a9,2,0x2ba076b⟩,
⟨857,0x377db760e9072832418e087,2,0x2ba0359⟩,
⟨1395,0x6b2b4862eb,2,0x158baa⟩,
⟨1396,0x6b2b4022e7,2,0x1587d0⟩,
⟨1464,0xd65690c180040,2,0x15894a⟩,
⟨1475,0xd6567ac15802c,2,0x15860d⟩,
⟨604,0xd65680415c02e,2,0x15825c⟩,
⟨990,0x1acad208bac180040,2,0x1583de⟩,
⟨43,0x1acacff8b9c15c02e,2,0x158318⟩,
⟨792,0x651810c006,2,0x27a8068⟩,
⟨1269,0xca4021800c004,2,0x340b99⟩,
⟨1270,0xca40aec10c006,2,0x3404f6⟩,
⟨1406,0x197615d821800c004,2,0x34057e⟩,
⟨60,0x65e0576090043004000c004,2,0x34003c⟩,
⟨104,0x651811400a,2,0x5d580d5⟩,
⟨1373,0xca40228014004,2,0x6a855d⟩,
⟨1270,0x19480450218014006,2,0x6a84f6⟩,
⟨1406,0x32ec08a043002800c004,2,0x6a857e⟩,
⟨60,0xcbc0240114086008002800c004,2,0x6a803c⟩,
⟨213,0xcf566ec150028,2,0x160077a⟩,
⟨1476,0xcfe673c150028,2,0x1600615⟩,
⟨1549,0xcff6744150028,2,0x16006be⟩,
⟨1557,0x33fd9cf05602a0058028,2,0x1600616⟩,
⟨704,0x34019d105602a0058028,2,0x1600304⟩,
⟨772,0xd7c6b2c1a8054,2,0x2798bbb⟩,
⟨1558,0xd796a0c1a8054,2,0x2798b9e⟩,
⟨1726,0xd7a6b1c1a8054,2,0x2798ba3⟩,
⟨1881,0xd7b6b241a8054,2,0x2798ba7⟩,
⟨1882,0x1af4d418c1c1a8054,2,0x2798b9f⟩,
⟨1899,0x1af6d638c1c1a8054,2,0x2798ba4⟩,
⟨1267,0x1af8d648c1c1a8054,2,0x2798ba8⟩,
⟨1900,0xd796a0c1ac056,2,0x27d0bb6⟩,
⟨1914,0xd7a6b1c1ac056,2,0x27d0b9b⟩,
⟨2000,0xd7b6b241ac056,2,0x27d0ba2⟩,
⟨2378,0xd7c6b2c1ac056,2,0x27d0ba6⟩,
⟨1882,0x35e9a8306b03500ac054,2,0x27d075a⟩,
⟨1899,0x35edac706b03500ac054,2,0x27d076b⟩,
⟨1267,0x35f1ac906b03500ac054,2,0x27d04f3⟩,
⟨1274,0x6cf41cc066,2,0x3070581⟩,
⟨1550,0xda66c7c1cc066,2,0x2c08bbd⟩,
⟨2511,0xda76c841cc066,2,0x2c08bc2⟩,
⟨2512,0xda86c8c1cc066,2,0x2c08bc6⟩,
⟨2513,0xda96c941cc066,2,0x2c08bca⟩,
⟨2508,0x369db1f07303900cc064,2,0x2c089cc⟩,
⟨2509,0x36a1b2107303900cc064,2,0x2c089cd⟩,
⟨1403,0x36a5b2307303900cc064,2,0x2c0857b⟩,
⟨1409,0x92819a04d,2,0x5be848d⟩,
⟨2514,0x99c19a04d,2,0x5c5048d⟩,
⟨2515,0x9fc19a04d,2,0x5ca848d⟩,
⟨1165,0xaac19a04d,2,0x5cb048d⟩,
⟨1134,0x2aa13f099849604c,2,0x2370b80⟩,
⟨2093,0x2aa13f09984960cc,2,0x4168b80⟩,
⟨2516,0x9c01c2061,2,0x5c8055c⟩,
⟨1372,0x99c1c2061,2,0x5c6055c⟩,
⟨1351,0x9c44cc060,2,0x2a38b89⟩,
⟨2187,0x9c44cc0e0,2,0x4458b89⟩,
⟨2517,0x9281f607b,2,0x5bf85e0⟩,
⟨2518,0x99c1f607b,2,0x5c685e0⟩,
⟨2816,0x9fc1f607b,2,0x5cb85e0⟩,
⟨1165,0x7d83340f604d,2,0x2f0048d⟩,
⟨1504,0x27e133092c0f404c,2,0x2ea046e⟩,
⟨1134,0x27e133092c1f404c,2,0x45d846e⟩,
⟨1492,0x27e133092c19807a,2,0x2ea082d⟩,
⟨2093,0x27e133092c1f40cc,2,0x45d882d⟩,
⟨883,0x5d80fc07703901980ac036,2,0x2e28373⟩,
⟨882,0x5d80f007703901980ac036,2,0x2e28372⟩,
⟨884,0x5d80fc07803b81c80ac036,2,0x2e28374⟩,
⟨885,0x5d80fc07803b81c80cc036,2,0x2e28375⟩,
⟨1272,0x5d80fc07803b81c80cc056,2,0x2e284f8⟩,
⟨2235,0x6cf4634073,5,0x5750b2813e82b7856d⟩,
⟨2235,0x6cf464431a,7,0x15ac2ca04fa0af215d82db08bb⟩,
⟨2817,0x19d0cba892c17605b,5,0x5da040e07e837881ea⟩,
⟨2818,0x4e024a,2,0x5be0b7b⟩,
⟨2837,0x3757b7f08083fc182075,5,0x35f17bc21603f207e5⟩,
⟨2838,0xdd587f02000f305e02040ea05d,6,0x42c05e40a5a14bc4320866⟩,
⟨2839,0x37afbab11804001e60be05e02040f407502d812803e01a,11,0x17b05f082470a7c079058b0b6216b813c04328866⟩,
⟨2840,0xdd587f02000f307082f013a07c,5,0x7110bc821604320866⟩,
⟨2839,0xdebeeaf591a9b1900c403f8100079830417c0bc05c02b013a09b04081e80ea05b025010403e01a,34,0x54306c0144c150c3b008400b620f9458c0b0f16dc2d7439285ec0e0a2e3c5f085460482091c123053e03c82c58278057210c8219443307a805162ae85b98b17⟩,
⟨2841,0xdebeeac3fc10007d03d81b40be04081f40f407502d812808201a,6,0x2f6053e17c207901f4852d⟩,
⟨2842,0xdd587f82000f305f017c0b601f,6,0x5f085ec048e14f84328866⟩,
⟨2843,0x37afbabcd165d462027108003cc17609e04d02040fe07a037016c07401f,27,0x2c6010b8b5703d82db80cc0a8b03721ee03db837d0a8c151c1de024707c60fa42f80905142c21983d407ad079409a81ef87db⟩,
⟨2844,0x3757b7f18809c42000fa07b03d01d40e605d82c813e09a04081f80dc03a,34,0x2e508a20f542f782f288580f6e0f841f1088b0a8c168039208470bd817b45af0b57166c2d345b78b6e16e22dc05460a8b15282a3417d03df0f5a1c643ed8be1⟩,
⟨2845,0xcbb651c58624a08e04001f40f105f02ec1700b2050017007803a0100074028005,14,0x3928ab50d542db82bb8a8b008a082806e81800f5a1f6c5810228⟩,
⟨499,0x3757976ca3892823810007983c417c0bb05c028010207502d80e803a005,24,0xe4a1aa855b057716de01145ac00db162c07cc58e822810cc1ea00bd017d09d41eb41ab819104d40f7c3ed8b02⟩,
⟨2838,0x3757b7f08083c4182075,5,0x35f17bc21603f007e1⟩,
⟨2846,0x1b7f18805f02020c103e81d40d605b,11,0x1f742a30bde0a320ec41af85e805da0bbc1ab85f8⟩,
⟨2847,0xdd58c404e217e08083f40d605b,14,0x1c003be06fa1468445854617c21f783f282ee05de0f7c3ed85f8⟩,
⟨2848,0xdebeeac62027108081d00d605b,10,0x1ab03b310b02c7c2fc0a0f142c0bb417783df⟩,
⟨2849,0xcd165d423c10007e83cc1820be05e02dc13c09d04381780ba05b01f00dc04001f,24,0xbfa1b180e306dd0d74293455005a716de2db80d301be16b02d5c0cc05e4040214bc432086510cc1ea02f407aa⟩,
⟨2850,0x37af9a2ca38b0c49410007d03c41760b805b82c814009c03f81e80e806e02d80f807803a01c00dc040005,18,0xc0800a0696036c1de020109bc2c74026021711fc28585c1858b0be01ee03ed8b02⟩,
⟨2843,0x37afbabce865d462010007982ec16e09e03f81e80dc05b01f00e806e020,14,0x1050198163606e41df03bc048e17684828a160bb22c0858085f0⟩,
⟨2850,0x1bd7cd1651c6202c312504001f40f105d82dc16409f04d81fc0f4074037016c07c03c01d00dc040005,16,0x44a15180c0071300982c8810b86f2041423f85c187aa0fb60d3c1ef8b02⟩,
⟨2851,0x3100bf03e81ec0c105d82dc16409f04d021c0fe07a037010407c03a,21,0x3e3077c151829f0713046408c030006c614c42a885b90b70152a2a343d685f00f541ee01248623⟩,
⟨2850,0x37afbabce8651c64031008003cc1760b704381fc0f4074037016c07c03c01d00dc040005,27,0x13781df018007cc01302d8821716441bc81050b23163623f850b086510cc1ea02ec83df0fb62c085808b8302f405f427505f0⟩,
⟨2852,0x5f80fe06b030816c08203e,6,0x1df051a07c60bb817785f0⟩,
⟨2850,0x6f5f7579d01900c402000f305d81fc0e806b02d80f8078020,25,0xb220f6e0df42a38b24142c0ba817702ef09ec00042ae85680b1617641ef8b0216022e0c03402f301b205e80be84ea⟩,
⟨2853,0xdebe7432ea2e607d03d81b40bb059021c0fe07a02d812807e03a,25,0x225042e0790379020a15182dbc550837a0a34188c3d505470bb40df01be823f07000f482ec83df0f5a1f6c5810b01⟩,
⟨499,0x1bd7dd5e74064031017304001e60bb03f81ac0b6020,51,0x16c40f983e6077c13785910180043a013010b86f204141c4c59187b80f542c6c3db837d0a8c151c5920b250be023f850b02ea05dc0bbc17604f010ca21983d404f6000215742b4058b0bb20f7c3ed8b0216022e0c03402f301b205e80be84ea⟩,
⟨2843,0x2000ff07983841820be05b827c10e07e,18,0x30002330d8c29885510b7216e02d845af85ec0e26188c392024910ca21983d407aa⟩,
⟨2850,0x668b2ea24a0ff84781f40f4072036817c0bb05c02c815009e049017807c03a01b809004001f,19,0x169c35d01a603cc06601050a861518294c5130b6f16dc2d785ae82f605e61eb43ed8b02⟩,
⟨2853,0x7982f01700ac054028013209604a0220048018,8,0x150e289c5b78a4d038c15c843207a8⟩,
⟨2854,0x37afbabcd165d449410007982f01700ac054028013c09b04b022811007a02f016c09403e01b809004001f,21,0xb570bc82db842c0a52044c079810b86ba164a169c29781a603c80660105090509e013a84320866⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a4 : List (Nat × Nat) := [(43,0x1acacff8b9c15c02e),(60,0xcbc0240114086008002800c004),(104,0x651811400a),(213,0xcf566ec150028),(341,0x16f6050026804001a),(402,0x380dbae07f02080fc06202d),(403,0x3809bac07f02080fc06202d),(415,0xdeb83580ec05e02c015c08c016),(484,0xdeb83680f405e02e016c09401a),(489,0x2f356cb1748b8c14c0a004d009804001a),(499,0x1bd7dd5e74064031017304001e60bb03f81ac0b6020),(604,0xd65680415c02e),(635,0x21803901a80cc064),(637,0x380dbae07f03881bc06202d),(639,0xdeb83900e806c0340194088024),(653,0x3961bac101070837c1ae07f03c81dc0b2055),(654,0x3965bae101070837c1ae07f03c81dc0b2055),(659,0xdeb83980ec06e034019c08c026),(704,0x34019d105602a0058028),(731,0xe476eb03bc1ce07f03c81dc0d2065),(732,0xe466eb83bc1ce07f03c81dc0d2065),(735,0x3809bac07f03881bc06202d),(736,0xe016c102c415a0a9),(760,0x36edb040f1077839c1620ad),(761,0x36e9b060f1077839c1620ad),(772,0xd7c6b2c1a8054),(774,0xe006c182c415a0a9),(792,0x651810c006),(856,0x3779b740e9072832418e087),(857,0x377db760e9072832418e087),(865,0xe016dd03a41ca0a9),(866,0xe006dd83a41ca0a9),(882,0x5d80f007703901980ac036),(883,0x5d80fc07703901980ac036),(884,0x5d80fc07803b81c80ac036),(885,0x5d80fc07803b81c80cc036),(990,0x1acad208bac180040),(1134,0x27e133092c1f404c),(1165,0x7d83340f604d),(1239,0x32018a507d03d00f4074),(1267,0x35f1ac906b03500ac054),(1269,0xca4021800c004),(1270,0x19480450218014006),(1272,0x5d80fc07803b81c80cc056),(1274,0x6cf41cc066),(1351,0x9c44cc060),(1372,0x99c1c2061),(1373,0xca40228014004),(1395,0x6b2b4862eb),(1396,0x6b2b4022e7),(1403,0x36a5b2307303900cc064),(1406,0x32ec08a043002800c004),(1409,0x92819a04d),(1464,0xd65690c180040),(1475,0xd6567ac15802c),(1476,0xcfe673c150028),(1492,0x27e133092c19807a),(1504,0x27e133092c0f404c),(1549,0xcff6744150028),(1550,0xda66c7c1cc066),(1557,0x33fd9cf05602a0058028),(1558,0xd796a0c1a8054),(1726,0xd7a6b1c1a8054),(1881,0xd7b6b241a8054),(1882,0x35e9a8306b03500ac054),(1886,0xd1f673c15c02e),(1899,0x35edac706b03500ac054),(1900,0xd796a0c1ac056),(1904,0x1a40ce78b9c15c02e),(1914,0xd7a6b1c1ac056),(1923,0xd2067f415c02e),(1924,0x1a42cfe8b9c15c02e),(2000,0xd7b6b241ac056),(2080,0xd2167fc15c02e),(2081,0xd9e6c941c8064),(2093,0x27e133092c1f40cc),(2187,0x9c44cc0e0),(2235,0x6cf464431a),(2378,0xd7c6b2c1ac056),(2458,0x10903580ec05e02c015c08c016),(2459,0x10c03580ec05e02c015c08c016),(2460,0x10103680f405e02e016c09401a),(2461,0x10303680f405e02e016c09401a),(2462,0x10603680f405e02e016c09401a),(2463,0x10903680f405e02e016c09401a),(2464,0x10c03680f405e02e016c09401a),(2465,0x20203901a80cc064),(2466,0x20603901a80cc064),(2467,0x20a03901a80cc064),(2468,0x20e03901a80cc064),(2469,0x21403901a80cc064),(2476,0x10203900e806c0340194088024),(2477,0x10303900e806c0340194088024),(2478,0x10503900e806c0340194088024),(2479,0x10703900e806c0340194088024),(2480,0x10a03900e806c0340194088024),(2481,0x10c03900e806c0340194088024),(2500,0x10103980ec06e034019c08c026),(2501,0x10503980ec06e034019c08c026),(2502,0x10703980ec06e034019c08c026),(2503,0x10a03980ec06e034019c08c026),(2504,0x10c03980ec06e034019c08c026),(2505,0xda66c7c1c8064),(2506,0xda76c841c8064),(2507,0xda86c8c1c8064),(2508,0x369db1f07303900cc064),(2509,0x36a1b2107303900cc064),(2510,0xc8062f41e8074),(2511,0xda76c841cc066),(2512,0xda86c8c1cc066),(2513,0xda96c941cc066),(2514,0x99c19a04d),(2515,0x9fc19a04d),(2516,0x9c01c2061),(2517,0x9281f607b),(2518,0x99c1f607b),(2816,0x9fc1f607b),(2817,0x19d0cba892c17605b),(2818,0x4e024a),(2837,0x3757b7f08083fc182075),(2838,0x3757b7f08083c4182075),(2839,0xdebeeaf591a9b1900c403f8100079830417c0bc05c02b013a09b04081e80ea05b025010403e01a),(2840,0xdd587f02000f307082f013a07c),(2841,0xdebeeac3fc10007d03d81b40be04081f40f407502d812808201a),(2842,0xdd587f82000f305f017c0b601f),(2843,0x2000ff07983841820be05b827c10e07e),(2844,0x3757b7f18809c42000fa07b03d01d40e605d82c813e09a04081f80dc03a),(2845,0xcbb651c58624a08e04001f40f105f02ec1700b2050017007803a0100074028005),(2846,0x1b7f18805f02020c103e81d40d605b),(2847,0xdd58c404e217e08083f40d605b),(2848,0xdebeeac62027108081d00d605b),(2849,0xcd165d423c10007e83cc1820be05e02dc13c09d04381780ba05b01f00dc04001f),(2850,0x668b2ea24a0ff84781f40f4072036817c0bb05c02c815009e049017807c03a01b809004001f),(2851,0x3100bf03e81ec0c105d82dc16409f04d021c0fe07a037010407c03a),(2852,0x5f80fe06b030816c08203e),(2853,0x7982f01700ac054028013209604a0220048018),(2854,0x37afbabcd165d449410007982f01700ac054028013c09b04b022811007a02f016c09403e01b809004001f)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := Q7RupNew.carry 6 s3 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : Q7RupNew.checkCarry 6 s3 p4 a4 = true := by decide +kernel
def p5 : List Q7RupNew.Step := [
⟨2850,0x37afbabcff651c36c10007983a81760b7050027812c08703f01e80dc05e02d812807c03a01b80b0040005,54,0x20057701221aa81a107250b402ad459b0b6e16e22a2c54a0b26108e17b02f68b22009c18542fe862705661b18482891c09e015c82bb086410ca21983d402fa05e61de02c585d90f5a1f185f0834f07be1ea83ed8b02160217682ef82f6170605e80be84ea⟩,
⟨2854,0x37af9feca38b0c2000fa05f02ec16e0b2050027812e08702f016c07c03a01c00b0040005,30,0x35207250aee185455a803f00842db80460a8b009607e82d381980c4206f847889050ef0162c2ec87ad0f541f6c5810b010bb4177c17b0b83⟩,
⟨2850,0x37afbabd646a6f3fd94708003cc1d40bb05b828013c08703f01e80dc05e02d812807c03a01b80b0040005,47,0x15dc355011d0b402e3c423810e0bd817b4105072516be2cd45460ab516e02dbc5b70aa215422a805910b26120a15d843288660f500be82c585d90f5a1f185f0834f07be1ea83ed8b02160217682ef82f6170605e80be84ea⟩,
⟨2854,0x1bd7dd5eb235379feca384001e60ea07082ec16e08703f01e80dc05e02d812807c03a01b80b0040005,23,0x6600d301ec0b4e085c3710705164424142ec85da16361f185f087db16042c042ef82f6170605e80be84ea⟩,
⟨2839,0x1bd7dd5eb235379feca38c8062010007983a817608703f01e80dc06c030016c09403e01d00b0040005,49,0xb17075e09281a103560bd01c9458c070503cc2a305298b57156a2dbc5b70b5e16ba2c6810104de164c176858d87aa069e1edc1be85460a8e259050784f010cc1ea017983df0f5a1f185f087db16042c045c1817a02fa13a82ef82f6⟩,
⟨2854,0x1bd7dd5e68b2ea100079838417c0bc05c02dc13c07a030816c09403e01b008003e01a,16,0x16b82dcc58c0aa5042e0de828c8225037c07900cc090509e021943d40246⟩,
⟨2850,0x1bd7dd5eb235379feca384001e60ea05d82dc14009e04381f80f406e030816c09403e01d00b0040005,30,0x301037b06f42a885b80a8d03f42c98445837d16441ea843288660f5017643d687c617c21f6c5810b01048c17682ef82f6170605e80be84ea⟩,
⟨2854,0x37579a2cba85f02000f307082f81780bb03d01b00c205b02080e803e01b,14,0x1d8835607c417a058c0b5716dc085c54581ec040207e843307a8⟩,
⟨2850,0x37afbabd646a6f3fd94717304001e60ea05d828013c08703f01e80dc06c030816c09403e01d00b0040005,46,0x2ab81cb0bd829345ae8b6f16dc2d605ab86ba0dcc2c6010b85a70a3208940d301be03c80660593088b06f81edc59102460bb4241450784f010ca21982ec83df0f5a1f185f087db16042c045c1817a02fa13a82ef82f6⟩,
⟨2879,0x334597508e02700c205b0208080034005,5,0x180044a08740260217⟩,
⟨2880,0xdebeeaf34597508003e81ec0f406d02f81780bb059027c0fc07a030816c09404101d0080034005,17,0x8580bc8146429781e40a7c17b05af0b5716de2db85460a8b0de42cfc47f0be1⟩,
⟨2850,0x1bd7dd5eb235379feca38b982000f307502ec14008703f01e80dc06c030816c09403e01d00b0040005,41,0x60004601b1831187aa0f6e222c39205ec16bc29885510b6f16e42dc05460a95151a08285a00249164413c0432086510cc1ea02ec83df0f5a1f185f087db16042c045c1817a02fa13a82ef82f6⟩,
⟨2881,0xdd5edff591a9bcbb651c6202c312505802000fa07b03d01d40e606d03581760b205081f80dc06102d80e804001b,25,0x17304a815dc58e069c0a622e3c2a888470bd817b45af0b0d16de2dc85460a950414080410107ad0f8c2f843ed8b02⟩,
⟨2839,0x37afbabdbfeb235379feca38c806202e608003cc1d40bb04381f80f406e036016c09403e01d00b0040005,39,0x6600d3037d048c169c44585da0dba1c145a00b3f16822c8858b88fe120a270c27784f00aec219043288660f50162c2ec83df0f5a1f185f087db16042c045c1817a02fa13a82ef82f6⟩,
⟨2850,0x6f5f7579d0cba8b982000f305d821c0fc07a030816c09403f01d0080034005,32,0xc040dec1bd0aa016dc2d5c58c05190f54222c0f2037c06fa091811e05da16802cfc47f04f010c8219443307a80bb20f7c3d687c617c21f6c5810b01⟩,
⟨2880,0xce865d462027108003fc1e60be04381f80c003f,9,0x5da163608f03db837d0a8c151c1ef87db⟩,
⟨2854,0x1babce865d42f8100079837c19c0be05d82780f406c030816c07401b,18,0x59305310bb413bc27805d907be08085868b72152a08283d407ad0fb62c085808866⟩,
⟨499,0x1bd7dd5edff591a9b1900c402000ea05d81ac0b6020,76,0xc0008c036306230f541edc445872404922c9842385ec0bda2d785310aa216de2dc85b80a8c152a2a345a0820a16442d0058b87c617c207cc4e18a0f05d40bb417702ef05d813bc278057610c8219443307a80f080a643bc04f6000215742b4058b0bb21eb43ed8b0216022e0c03402f301b205e80be84ea0b6c15bc43005df10400be817288be175c2e4c17b02dd⟩,
⟨2839,0xdd5e74058617e07d02ec16409a03581840b6021,33,0xa6216e408c054a861a0c401f182bb85a70bb42f840b001d304702c9017504f6000215742b4058b0bb21eb413c826807be1f6c5810b01170601a017980d9⟩,
⟨2850,0x1bab18805f82000f307083041760b704f826810e07a037010407c03a,7,0x2f8458d8b2310ca21983d407b8⟩,
⟨2851,0x19a2ca38b0c1e60be05e02e016e0ac043810404201f,29,0x62714840a303630a8715402dc85b78b6e14a0293452601c60d74188430805a7042e15dc0e8021802b815c843208650f502e0c2c58279⟩,
⟨2854,0xdd585f81c20df04f82000d603e,6,0x1df0be10e4814f817702ef⟩,
⟨2880,0x37afbabdbfea734da3201880b0c4e210005d81ac0c0021,67,0x115819405b117bc1ebc35506f00dd41c940e50ab514982db852f0233164c184030d05770b4e05680e702170de42c8831185da16461ee03d507b70a8c151c4f78a1605d40bb417702ef0b6c15bc4300b8300d013d8000855d0ad0162c2ec85df10400be817288be175c0bd816e80d905e61eb413c826804c209a81ef87db⟩,
⟨499,0x1bd7dd5edff591a9bd368c8062010007502ec0d605b,34,0x37902170bb42c5c10d0238168007cc50b08660f5017641ef8b0216022e0c03402f301b205e80be84ea0b6c15bc43005df10400be817288be175c2e4c17b02dd⟩,
⟨499,0xdebeeaf6ffac8d4de9b464031007502ec0d605b,29,0xb1e10b02c8058f81f30fb62c085808b830bbe01a041002f305f40bd85078a1605ba0b9406c817a02fa13a82db056f10c022f85d70b93⟩,
⟨2817,0xdebeeaf6fe31013884040d605b,7,0x2c7842c0b20163e1f6c5078a16⟩,
⟨2839,0xce865d449605b,8,0x408176810b81fa03e81bc40f505d9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a5 : List (Nat × Nat) := [(499,0xdebeeaf6ffac8d4de9b464031007502ec0d605b),(2817,0xdebeeaf6fe31013884040d605b),(2839,0xce865d449605b),(2850,0x1bab18805f82000f307083041760b704f826810e07a037010407c03a),(2851,0x19a2ca38b0c1e60be05e02e016e0ac043810404201f),(2854,0xdd585f81c20df04f82000d603e),(2879,0x334597508e02700c205b0208080034005),(2880,0x37afbabdbfea734da3201880b0c4e210005d81ac0c0021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := Q7RupNew.carry 6 s4 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : Q7RupNew.checkCarry 6 s4 p5 a5 = true := by decide +kernel
def p6 : List Q7RupNew.Step := [
⟨2846,0xc404e210007c83cc15e09f04e821c0f0060,29,0x5850b2620703c6875b0b9417243928b4b164e2ad45b70aa00d8c18ac31187b70a8c151c2b9057610c821943d407040e0e1eb038a87db⟩,
⟨2847,0x2f807d03581840b6041,7,0xec428c83e205da0bbc2f40356⟩,
⟨2848,0x8702000f907983841820be05e02b4140078,16,0xb0a164c40e07570f0417282e4872516962c9c55a85720aec219043287ac⟩,
⟨2841,0x6f5f757b7fd20673c62027104f827410e07d03a81ac0b601a,45,0xb2616320e005f08724046618003630b5d154029785b70b2005321e0c58f07ac17bc0d7c50b02dd05ca0bbc17604f010ca21983d405b60ade218058082490e081c1c2a3037d0e2e1f6c31187b70a8e2c7c1ef8a0f⟩,
⟨2841,0x37afbabdbfe90339e310138827c13a08703e81ac0b601a,21,0xb1b17c20fa41d98b190e2e1edc2a30547163e0d582f40a0f05da0bbc2db056f10c00f7c3ed8b01⟩,
⟨2846,0x1babd20673f2ed9471880b0c4e212808003cc1d40ba04f827411408703e018005c005,35,0x1002bb8091009c1a982e20a430f060d08315862705661c943630ab615402dbc5b70b5816ae188c38b87aa069e2c603db837d0a8c151c43287a807be1c1038387db⟩,
⟨2848,0x13306d81e60c105f02dc13e087,6,0x1bd03950c461ea843287a8⟩,
⟨2881,0xd20673c5ce06b,6,0x17a82990ee01d7416e82e5⟩,
⟨2882,0x65db28e32016185c01820b105681ac0c2041,10,0x193817507c015dc2d886a60f040d0817682ee⟩,
⟨2883,0x6f5f6ff9fccd165d728e32016187002000c105f02f014006b0308104070005,19,0x23c0f080420096074c5ef05a70b881eb037307630e4a2d0814c88f113de0b743bc058b⟩,
⟨2884,0x1b7fcff668b2ea11806082e415806102080e0058005,12,0x11e0784021004b03a62f782d386150f581b983b18778⟩,
⟨2932,0x1bd7dd5edff4819a2cbae51c6402c308003841820be04f827410e07c0358184082005,39,0xc9c0ba83e00aee16c4354078d06841c945a202f50f062d0c1a7837c16402ad85500b6f16dc2d605ab8b180ab823c44f782dd05ca0bb417705b60ade21803bb8b410ef0162c3820707⟩,
⟨2939,0x34819cf08003f41f40f607a03a81c80c105f02dc1640ac050027412c08703e01b005c02c,17,0x5950e181e342f285e40e4a2d5c5968ab516dc2a80363062b0f060a6438387aa⟩,
⟨2940,0x37afbabdbfe9033459751900b0c4e210007502f813e09d04d81f00d6061,42,0x54387410d8017942f20b5816de2ad83928b4216f6188c3d507b711162dd04f782dd05ca0bb42b9086410ca21983d405b60ade21803bc03df0e081c1c3ed806809ec00042ae85680b1603643038858⟩,
⟨2940,0x6f5f757b7fd2067432ea32018803a817409f04e826c0d605b,32,0x17c22c9038d03d216f82c7858c84f600021574034020a0c0e247050b02e501b21de02b4058b0bb205e80be84ea0b6c15bc43003df0fb62c045810b17⟩,
⟨2941,0xdd589c42fc0bf04f81ac0c205b,6,0x5f08b240e340f481ef87db⟩,
⟨2846,0xdebeeaf6ffa40ce865d464031007502e813e09d04381f00d605b,51,0x18003630230154029785b70ab50e4a2d085bd86230f541edc4458b7416fa2c7842c091c13de285816e82e505da15c8432086510cc1ea00bd017d09d416d82b788600ef0162c2ec83df1602092438207070fb62c0858b8b7c007a01a001600d9⟩,
⟨2841,0x6f5f757b7fd2067432ea32018803a817409f04e821c0d605b,26,0x58d8be107d21c5c1d887b7040215182a38b19163e0d582f40b1e141e0bb417785b60ade21803bc03df0fb62c045810b17⟩,
⟨2846,0x375610007983841780a004e826810c07c,13,0x2150c0a29704f80b7216dc2d6c5ab8711163013a81140858⟩,
⟨2932,0xd20673c11606b,6,0x3c1829905e40bc416e82e5⟩,
⟨2940,0x2000c105e02dc1600af050027c134087,10,0x5b70a5e156a08c039286230f54092438a861d⟩,
⟨2943,0xdebeeaf591a9bcd165d728e2c312504001f40f4057827c13808703581840b6005,35,0x2dbc5ac0a3c0bc8055041c06b111161edc5be06a80d382e602bb87ae04140124022810a10b02cfc06e8225163e086847f0a0f0b161f6c026021d042e0f7c581061d⟩,
⟨2943,0x1bd7dd5eb235379a2cba8c4049410007d03d81e80da05d02c815e09f04e02480d605b,39,0x79c105023014c0294c5b80b6f15442a84363062b0c461ea838987b70a8c151c5bf861d0e2a01a03ed8b0209ec00042ae85680b1605e80be80d916e81de05bb03a805d42eb85c98249⟩,
⟨2944,0x19fcce7e5db28e2c30cd84a02000f306082dc15a0a004f821c082005,25,0x91009c01002e2057705660d3c3ab86a606841b181bd07250c461c5c3d508650f501e1455a8b6e14a42a845b78a53⟩,
⟨2883,0x37afbabdbfe7f3345975ca38c805cc2710cd840014009f04381ac0b6005,25,0xb4316fa0d3c2a3837c0f6e2e0048e0a1602f405f427505b60ade21802c583df0f0a0a643bc02dd0fb62ad45b70a52⟩,
⟨2883,0xdebeeaf6ff9fcce865d464031017302e813e09c04d82280d605b,28,0xa8c2cfc38982791686079c10508fe09e001a01ef87db16022c0858b84f6000215742b4058b0bb205e80be84ea0b6c15bc43000d9⟩,
⟨2944,0x1976ca38c4058611c060828413e09c02d80f003a005,9,0xdd008a08942bb85460d381c4c13c804c⟩,
⟨2941,0x1bd7dd5eb23537976ca38c8058627108003e81e80ad050027c13806b030816c03a005,30,0x1b4872514dc2ad85b88b6f16b42d602f287891730012408500dd10b02d081128b7d163e086847f09ef141e285816e804c043a0f7c3c287db⟩,
⟨2946,0x4001820be05c02b414009f04d0258122087,9,0xb6e14bc2ad411807250c341a981248785⟩,
⟨2948,0x8e02700b603c010007402800c,3,0x80406e80db⟩,
⟨2841,0x37afbabdbfeb235379d0cba8c806200ea05d027c0d605b,55,0x5685c200450aee2e0831187170f541edc2a38b7d17002d0c14c878316fe08740260217163223f816e82e509e0219043288660f502d0403403df0fb62c045810b1709ec00042ae85680b1617640bd017d09d416d82b7886001b22dd03bc0b7607500ba85d70b93⟩,
⟨2883,0x1bd7dd5eb235379a2cbae51c62027108003cc13c09c043816c03e005,45,0x1500c2028f02d38b6f028006985ac010e03301ac435005e40f5c08f02bb8b9810b00df4022810a0440089826f052f0a8c151c06d8180167e0874026021803d8085c47f090510c821980bd017d09d4162c1ef87db⟩,
⟨2941,0x19a2cba84781780b8050027813a091046021c0ba05b01f00dc04001f,15,0x2dbc5268a59038c085030806ba0b4e06980df0198040213782978228⟩,
⟨2943,0xdd5eb2353610007d03d81d40e106082e816e0a0048823011408702f816c03e010,18,0x52206a80d4c055051d8b6f16dc2d785ae861c0d6617b03dd0b8f17c20904123853e⟩,
⟨2944,0x334597508c0260070037010007c028008,3,0x2300d305a7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a6 : List (Nat × Nat) := [(2841,0x37afbabdbfeb235379d0cba8c806200ea05d027c0d605b),(2846,0x375610007983841780a004e826810c07c),(2847,0x2f807d03581840b6041),(2848,0x13306d81e60c105f02dc13e087),(2881,0xd20673c5ce06b),(2882,0x65db28e32016185c01820b105681ac0c2041),(2883,0x1bd7dd5eb235379a2cbae51c62027108003cc13c09c043816c03e005),(2884,0x1b7fcff668b2ea11806082e415806102080e0058005),(2932,0xd20673c11606b),(2939,0x34819cf08003f41f40f607a03a81c80c105f02dc1640ac050027412c08703e01b005c02c),(2940,0x2000c105e02dc1600af050027c134087),(2941,0x19a2cba84781780b8050027813a091046021c0ba05b01f00dc04001f),(2943,0xdd5eb2353610007d03d81d40e106082e816e0a0048823011408702f816c03e010),(2944,0x334597508c0260070037010007c028008),(2948,0x8e02700b603c010007402800c)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := Q7RupNew.carry 6 s5 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : Q7RupNew.checkCarry 6 s5 p6 a6 = true := by decide +kernel
def p7 : List Q7RupNew.Step := [
⟨2946,0x1bd7dd5eb235379a2cba8c4049410007d03d81d40da05d027813a091046022810e07a030016c09402000f8050020008,29,0xb6f149a29640e302110c201ae831081e2170008280f20b7f16fa1ea811e034f0f6e0df42a3054711e224141ef82280e0e1a683ed8b02⟩,
⟨2953,0x6f5f34597513389281b409e04e824411808703d01780b604a010007c028008,26,0x52d0b700422293810501c603c8184035d062103c42df45c007aa04780d3c3db837d11e224141ef82280e0e1a683ed8b02⟩,
⟨2946,0xdebeeaf591a9bcd165d462024a08003cc1d40ba04f01ac0b602000f805002000d,50,0xf4020a042a29705290b7216dc2d6c5ab87111630222c5c48858048c2c7c5c100020214283c17782ec09e0219443303df04501c1c34d0577168613d8000855d0ad0162c0bd017d09d401a05ba077816ec0ea01750bae172603643ed8b02⟩,
⟨2954,0x1bd7d646a6c33819a06e03681780ba050027813a09204882280f406102f016c09401a,7,0x19845cc021508f207a00f20228⟩,
⟨2954,0xdebeeaf591a9bcd165d44cc24a08003cc17409e04e82440d605b010007c02800c,55,0x23c00284bf03ae039407185a717301ae83308216042a08281008b8a14b829485b90b6e0e222d6c5ab88581630091858f888b0a8e23c44c20a0f05da0bbc17604f007be15745ba077816ec0ea01750bae172615a02c5817a02fa13a806c82280e0e1a683ed8b02⟩,
⟨2956,0x6f5f591a9bd20668b2ea10007b030416e0b204e824411a087036017009403801b80b805802000f8050018005,23,0x2a803630b6e0c422ad45c00725000a18ac3c706a801c61e0c5cc02990cc2198047889840ef01c1c34d07aa⟩,
⟨2957,0xd646a6c2980cc035817008800c,4,0x1c62e6017682ec⟩,
⟨2960,0x1780b805b828013a09a04c8230110087,9,0xb6f14b2293410881c60d7418840f10228⟩,
⟨2953,0xdebeeaf591a9bd36e903345975188099c49410007b036816409e04e824410e06b02d808003e01b00a0040018005,46,0x58f88580a8c1c30385821514b22dbc51e01500d5805003d7810d008606982d38b90171a00140640b89171808281008202120a261050782dd05ca0bb417782ec172608a0383869a069e08f01be83df0f541edc3ed8b02⟩,
⟨2956,0x1bd7dd5eb23537a40cd165d462010007d03d81d40da06082e816e0b204e824411408703d01b00b805b02500e006e02e016008003e01a00a0040018005,6,0x2a30b7f048c2e300f2069a⟩,
⟨2946,0xdebeeaf591a9bd36e68b2ea31012504001e60ea05d02780d605b010007c028010,58,0x5bd88580f1c11e83c18b98053206f8330866003302df426f0b8c17121ea811e034f0f6e0df45c50b82120a0b7417282ed05de0bb0278057210c8219443307a807be1c1c34d0577168613d8000855d0ad0162c0bd017d09d401a05ba077816ec0ea01750bae172603643ed8b02⟩,
⟨2941,0x1a40cd165d44ce11e079830413c09d04a024410e05d02d810405c02c012008003e018,24,0xd8c1e3855007460f062db85928299149819800e30b7d0c4208f03db837d10ca1ea03bc07070d341b9830805a7⟩,
⟨2941,0x1bd7dd5eb23537a40cd165d44e2100079827813a09404881ac0ba05b012008003e018,33,0xa5c04282dc83308b5b17302c6023c8b1f1116151c5be852f120a283c16e82e507be13d8000855d0ad0162c0bd017d09d403645ba077804501c1c34d07db⟩,
⟨2943,0x6eaf591a9b18809c42000fa07b03a81740a0048823011408702f816c03e010,6,0x5bf87b70a8c151c12307db⟩,
⟨2941,0x6f5f757ac8d4de9b734597518809282000f307502e813c06b02d808003e010,57,0xb1816b62c7c5b9088b0a8e29703db8211172008280f20b7f0cc22e345be86100dcc169c025800d0012065c0c68b821308283c17782ec09e0219443303df04501c1c34d0577168613d8000855d0ad0162c0bd017d09d401a05ba077816ec0ea01750bae172603643ed8b02⟩,
⟨2943,0x6f5f757ac8d4de9b734597518809282000f307502e813c06b02d80f003e010,56,0x3d00858100852f076217a058c0b5814b229485b78b6e149a29300e306210c201ae837307b70b4e15182a381d0047009a85be869a0aee283c17682ef09e00f7c1140707168613d8000855d0ad0162c0bd017d09d401a05ba077816ec0ea01750bae172603643ed8b02⟩,
⟨2946,0x34819cf0ce03d81b80da06683041740b7059028013c09d04b025012408a04380b805801a,15,0x1b18550862b0f1c2dbc3c18a53053207a03360216042808a038387aa⟩,
⟨2953,0x6eac2fc0fe03b01ac0bc03e,4,0x7782f8417702ef⟩,
⟨2849,0xdebeeaf591a9bcd165d462026708003cc1820ba04f02740d605d02d810403e011,58,0x2f60b5d108c2db82a30a58163e2e085cc047a10b02c843dd05f017121ae836e8b8f0b4e04740dc81a6037c04380cc023c0f6e0df44828a0f142c0b7417284f010ca21983d404f6000215742b4058b02f405f427500d916e81de05bb03a805d42eb85c9870702b814bc26f0201⟩,
⟨2849,0x1bd7dd5eb235379a2cba8c404e210007982e813c06b02e816c03e011,49,0x8f007e075c2d386ba032e08580f40a5c14a42dc85b70b5b16ae2c60382850a163e222c2a38b21040214bc4788a0f09e008a03838b4309ec00042ae85680b1605e80be84ea00d02dd03bc0b7607500ba85d70b9301b21f6c0ae03df⟩,
⟨2946,0xdebeeaf34597512504001e60e104e81ac0c205c02d807c022005,37,0x88097e048c047808c007e075c2d386ba032e042810b021514b82dc81050b5b0e22079058c0858048c2c7c47088f1141e0bbc17604f004501c1c0bb015c07be1c143ed8b02⟩,
⟨2954,0x668b2ea11804e8254070037010007c022005,5,0x3f1700169c35d0197⟩,
⟨2956,0x334597508c0260070037010007c022005,5,0x1a6011800fc02585a7⟩,
⟨2965,0xdd5edfc33a17c08003841780b8050027413209604a01ac0b803c,19,0xd7c5ef03af0bd01bc058c01cb16b629345b90b6f14b8296417682ef0b6c15bc43001e2⟩,
⟨2966,0x6f5f757ac8d4de9b433810007d03d81c20c105b827413409904a021c0d605c02080f0022005,36,0x16dc2d7452605ec038c21183dd0614171e2f843d7817007d2014407283b110b02e345cc010a0e221c2c10882161308283c17682ef05d82e4c11407070e0a1ea80f10621⟩,
⟨2965,0xdebeeaf6ffac8d4de9b734597512504001c20ba04f02740d605c02d80f003e011,54,0x2f607ba16bc2f845b782470a7c294c0f201e804142e585ca862117182e283d5034f0f6e0df42a38b820e0a23c450782ef05d813c0432886609ec00042ae85680b1605e80be84ea0b6c15bc43000d916e81de05bb03a805d42eb85c987070fb605701ef8b02⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a7 : List (Nat × Nat) := [(2849,0x1bd7dd5eb235379a2cba8c404e210007982e813c06b02e816c03e011),(2941,0x6f5f757ac8d4de9b734597518809282000f307502e813c06b02d808003e010),(2943,0x6f5f757ac8d4de9b734597518809282000f307502e813c06b02d80f003e010),(2946,0xdebeeaf34597512504001e60e104e81ac0c205c02d807c022005),(2953,0x6eac2fc0fe03b01ac0bc03e),(2954,0x668b2ea11804e8254070037010007c022005),(2956,0x334597508c0260070037010007c022005),(2957,0xd646a6c2980cc035817008800c),(2960,0x1780b805b828013a09a04c8230110087),(2965,0xdebeeaf6ffac8d4de9b734597512504001c20ba04f02740d605c02d80f003e011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := Q7RupNew.carry 6 s6 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : Q7RupNew.checkCarry 6 s6 p7 a7 = true := by decide +kernel
def p8 : List Q7RupNew.Step := [
⟨2847,0x37afbabdbfeb23537a6dce865d464031007501ac0b603c,79,0x19b81088a8714b22dbc55b072516842dec3dd0be10c421b745920b8c171408283d5023c069e079042c07b706fa091858f888b0a8c2e54590815c16fe23c44f78a0f142c0b7417282ed05de0bb0278057210c8219443307a807be08a03838b430bb42c6427b00010aba15a02c5817a02fa13a858085d900d02dd03bc0b76075007cc1750bae172603642db056f10c01f6c5810b17⟩,
⟨2852,0x37afbabd646a6f4dba40ce78c4049410007d03d81e80ea07203801b40b204e826410e08003e01ac0b805b01f008003e011,35,0x2e40336061416f62e603d787ba02e21120105062117c2095412a01e40f6e2c90123088b0a8c270c50b02dd05ca0bb417782ec17260f7c38388580dba1b983ed8b02⟩,
⟨2852,0x6f5f757ac8d4de9b734597518809282000f307502e813c08003e01ac0b603e01c00dc04001f,47,0x7a0105021614b829485b90b6e16b62d5c3888b1816481b745c60b8a11e213c02b9086410ca21983d402280e0e2d0c27b00010aba15a02c5817a02fa13a80340b740ef02dd81d402ea175c2e4c06c87db10b02c845be8b02⟩,
⟨2817,0x1bd7dd5edff591a9bd36e7432ea32018803a80d605b,43,0x2e08445854706fa2c905908b7d076e09981db035606a22c7c5a185da163213d8000855d16021f6c1ef8b02162e15a02c585d902f405f427505b60ade21800340b740ef02dd81d401f305d42eb85c980d9⟩,
⟨2841,0x69033a206b,7,0xbd43c185df0bbc0b741728777⟩,
⟨104,0x328c00a,5,0x318005800040340507⟩,
⟨792,0xd37673c11606b,5,0xb7607502dd017982ea⟩,
⟨499,0x6f5f757b7fd646a6f48232018803a80d605b,7,0xea00f98b7611340ba85d70b93⟩,
⟨2847,0xd20673c17606b,6,0x3c1829905f40bd816e82e5⟩,
⟨2849,0x68fb39e06b,6,0x17a82990ebc1cfc16e82e5⟩,
⟨2817,0x37afbabdbfeb2064031017583a80d605b,18,0x5808b85163222805bb0bae17262c843bc0b8300d003640bd017d09d416d82b78860⟩,
⟨499,0xdebeeaf6ffb24d7b8c801d406b,27,0x2e140f9889a163e0ea05808778170605e8279817d09b4134828c0bb8177c0ba827684ef09e013a82db056f10c02ef003400d9⟩,
⟨2817,0x1af6d6383581a805b,3,0x1dac26d04d2⟩,
⟨2852,0x19a2cba892c17601f,5,0x217040a07b437881ea⟩,
⟨2883,0x1bab17309c42000fa07a02ec16409a02e80e806c01d,13,0xb570bc82db842c0a8b044e1ee02a3837c06fa1eb43ed852f⟩,
⟨2932,0x1bab13885f817e0bb035815c07c037,12,0x70a0f001f1854717c21edc3e307b805dc0bbc1ef87db⟩,
⟨2941,0x6eac3f8100079837017807c,4,0xbc821604320866⟩,
⟨2943,0x37af9fecba870036c10007b03841820be05e02dc1640ac04380e006e02c010007c022005,18,0x200091009c185431382b306841b1839286210dc41b985c608f112381de02ec85df⟩,
⟨2883,0x37afbabcff65d46202e608003cc17609c035815c03e011,52,0x69e2dfc3db85460a8e089c5be8b57156a2a885b70b7015162a345ba023c168614bc10500dd01b6011410e804c042e23f850b02ea10c8219443307a809ec00042ae82f301b215a02c5817a02f813a83d687db02b80f7c5810b240bb2177c17b02dd⟩,
⟨2946,0x4380f305e02e01580a004c8258128087,10,0x5130613051807185430a4c0ae421903d401e2⟩,
⟨2965,0x37af9fecba8c402000f305d827410e060016007c022005,34,0x52701c616e017f455b86c616fe2a805b70b8203c418843dc07aa17182e281a787050f6e0df42a3054711e221943d407ad0fb605701ef8b02164817642ef82f6⟩,
⟨2966,0x1bd7dd589284340fa05d82c80d605e02b80dc04001f,14,0x545820a16e8066011e01af120a2858175024907be1eb43ed8b02⟩,
⟨2966,0x6f5f7562e612508681f40f605d82c810e06b02f015c04001f,10,0x301037b06f41ee03d5037c172c2a803ed8b02⟩,
⟨2967,0x37afbabdbfea734db9fecba87f03f010006082f015806b03081780ba0570208080022005,39,0x169c0bf86f00374094c04d016e00821ebc40e85930a2a17282e48bde16880d7c0c883530766149c1ab05e816fa14bc47889771386283c17682ef10c821942db056f10c017642ef82dd⟩,
⟨2969,0x2f807d03581840b8041,6,0x1d883e206ac17a017682ef⟩,
⟨2971,0x334597510e04601e60c105e02e016e0ac04e821c070037010007c022005,5,0xb820c421b745c60b8a⟩,
⟨2883,0xdebeeaf6ffac8cba8c402000bb035815c03e011,58,0x72804702e22e603860b7d10b02e645cb8b5716962db85cb0244172a2d0c0ae0984141e0bb4176086510cc1ea05c2889a163e1e1014c877809ec00042ae82f301b215a02c5817a02f813a82db056f10c00f7c3d687db16042c902ec85df104022f85d70b9305ca0be817b02dd⟩,
⟨2967,0x6eac4e221c08003cc1d40bb04e82440f806c,22,0x39287b80f541aa83db85950e18222c2f28b7d163021602b9086410cc0bd83d6869a0fb62ad45968b57⟩,
⟨2973,0x37afb7fd6469b73fd9750fc06702000c105e02b013a09103e81ac0c2057020808003e005,40,0x8602300d385a70d741ebc10a081d0cc217282e48b9817bc2d1023d852f06be06441a98b9907660f884788a0f05da0bbc43208650b6c15bc4300b85172617642ef82dd04501a682f40356⟩,
⟨2973,0xdebeeaf6ffac8cba8c8043810007502ec13a091035815c04001f,51,0xf942d8824a0d540d0839287b80f5408f01a787b706fa151c5ce8356172e2d2c55a8a5812c80bb444d0b1f0ef015742b4058b02f405f027505b60ade218017980d907be1eb434d07db16042c902ec85df104022f85d70b9305ca0be817b02dd⟩,
⟨2966,0x6f5f7562e612508682000fa07b02ec164087035815c04001f,9,0x5ec0f8c2f84122853e172c2d743ed8b02⟩,
⟨2974,0x92843c0fa06d02f81760b204f027012403a,8,0x3cc08285460a5305e61eb43ed8b02⟩,
⟨2884,0x1b7fcff65d44e211805c82b0058005,9,0x5470f6e2d103d503540bb2177c1ef87db⟩,
⟨2975,0x6f5f757b7fd6465d464031008003a817c0bb03581800ae01f,78,0x43705c90bd82df45ef0be107ca0f901f30b5e0b6209285b7821d0d540d085cf02170e4a2e745ab8b4b156a2db811e034f172c1a801be8b400a8c151c4b202ea09e0219043288660f50226858f878405321de027b000104920f7c3d687db16882c08592055d0ad00bcc4788577168601a006c817a02f813a82db056f10c0162c2ec85df104022f85d70b9305ca0be817b02dd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a8 : List (Nat × Nat) := [(104,0x328c00a),(499,0xdebeeaf6ffb24d7b8c801d406b),(792,0xd37673c11606b),(2817,0x1af6d6383581a805b),(2841,0x69033a206b),(2847,0xd20673c17606b),(2849,0x68fb39e06b),(2852,0x19a2cba892c17601f),(2883,0xdebeeaf6ffac8cba8c402000bb035815c03e011),(2884,0x1b7fcff65d44e211805c82b0058005),(2932,0x1bab13885f817e0bb035815c07c037),(2941,0x6eac3f8100079837017807c),(2943,0x37af9fecba870036c10007b03841820be05e02dc1640ac04380e006e02c010007c022005),(2946,0x4380f305e02e01580a004c8258128087),(2965,0x37af9fecba8c402000f305d827410e060016007c022005),(2966,0x6f5f7562e612508682000fa07b02ec164087035815c04001f),(2967,0x6eac4e221c08003cc1d40bb04e82440f806c),(2969,0x2f807d03581840b8041),(2971,0x334597510e04601e60c105e02e016e0ac04e821c070037010007c022005),(2973,0xdebeeaf6ffac8cba8c8043810007502ec13a091035815c04001f),(2974,0x92843c0fa06d02f81760b204f027012403a),(2975,0x6f5f757b7fd6465d464031008003a817c0bb03581800ae01f)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := Q7RupNew.carry 6 s7 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : Q7RupNew.checkCarry 6 s7 p8 a8 = true := by decide +kernel
def p9 : List Q7RupNew.Step := [
⟨2977,0x6dff3fd9cf19007e02e010006082e01620ac04881ac0c2041,19,0x2f782e502d30b260ca01f005b10c2a1aa8352034205ba0bb4177086410ca16d82b78860⟩,
⟨2883,0x37afbabdbfeb232ea32018804001d40be05d81ac0ae01f,57,0x17f03be075c0d385a70d301c945d0804c042e2e745a58ab516dc2e5811c0b9f13de219443307a80f080a643bc04f600020f7c3d687db16882c08592055d0ad00bcc4788577168601a006c817a02f813a82db056f10c0162c2ec85df104022f85d70b9305ca0be817b02dd⟩,
⟨2932,0xdd58b984e217e05f82ec0d6057,5,0x37c16e81ee01e907db⟩,
⟨2966,0xdd5edfc2f810107083040d6041,10,0x1af83b306ac2f7842c07dd0fbc0bb417785f8⟩,
⟨2973,0x1bd7dd5edfc2020f806081ac0c205e02b80f8070037,9,0xb1507322e2427d838417bc280850b05f8⟩,
⟨2883,0xdebeeaf6ffac8cba8c806200ea05d81ac0ae01f,35,0xef85f087e4173a08f01a7837d0488222c2a30b960bf02d0c5ba07db07be2c085920a0f142c0bb8177878405321de02ec85df104022f85d70b9305ca0be817b02dd⟩,
⟨2973,0xdd585f81fc080035815c082037,6,0x1c283c007002f8417702ef⟩,
⟨2975,0xdebeeaf6fe27108083040d6057,15,0xecc1ab0858162a1f945ce837d11162e581ef8a0f142c0bb417785f8⟩,
⟨2978,0x92c17609f,3,0x81c37881ea⟩,
⟨2979,0x1bd7dd5edff3fd9cf1900b0c2000c105f02f01700ac04f82700d60610208074034005,28,0x17421c945a60ab616de1a705ac057716fa0114113852f01b6060010d08fe13de16d82b7886000d003642c585d90bbe0b74026021d⟩,
⟨2843,0x10007f83cc1c20c105f02dc13e087,2,0x58d85f0⟩,
⟨2980,0xdebeeaf6ffa9ccba8c806200bb04d81ac0ae01e,72,0x14bc08cc5b7053e16ae2e245be838507000fa430d0b9d17c215dc58d80450a5e188c06d81800e261edc1be8b400a8c151c5d1821d0098085c379020a11fc01a044d0b1f09ec00041ef8b440aba15a02c585d902f405f027505b60ade218017980d911e22e7c5ba078405321de050b07ad0fb62c085d105da0bbe208045f0bae05ca0be817b02dd⟩,
⟨2850,0x375631013385f82000f307082f817609f04d021c0d6057,14,0x1e38b9d17c22c8858d87b706fa0ba817702ef07be1f6c5810ba2⟩,
⟨2844,0x1babdbf8c402000fa07b03d01d40e605d82c813e09a04081b80c203a,5,0xb1c07c60f7c5810ba2⟩,
⟨2850,0x3757b7f1880b982fc100075038417609f04d021c0d6057,31,0x17b039205f0173a2c701be0b200a8e2c88177057610c821941ef8aa216e02a345af0b6f15181ea017508660b6c15bc43007ad0fb62dd05810ba2⟩,
⟨2850,0x37afbabdbfec932ea32007502ec0d6054,84,0x11800fc0d4804c0aee169c10b869c0dbe1c1013c82300c001b18311834f0f6e0df44458b2214c42a885b90b70152a2a345d207ad16e82e7c5a207db07be2c085d105da168613d8000855d0ad0162c2ec85df0f08208045f0bae02f42ee85c9817c0d7c1d643b588f1142c0b9417504ea10ca21983d4006801b20be8179829905ec0b7428c0b01171c2e1444d0b1f0ef007cc27784ed09e016d82b78860⟩,
⟨2883,0x19fece783e81ec0f407203501820bb05c02dc16409f04d024810e03a0160078028005,23,0x2a185108a260dbe1c1002702300c2a180031386c614c42a885b70b7216e02a2c54a8a8d05ec1eb438c8623⟩,
⟨2880,0x37afbabdbfea732ea32018809c44ce10005d81ac0aa01e,78,0x119853e14bc2e245b7034b16ae18680c08b7d0aee0e0026982240a5e01140050be10300036c58d8713168015185d1821d042e1bc81050b430c460d3c3db837d11fc285817504ed0ae4219043288660f5001a044d0b1f0ef0013427b000107be2e045a2055d0ad0162c2ec817a02f613a82db056f10c00bcc06c88f10f5a1c642ed05df104022f85d702e505f40bd816e87db⟩,
⟨2932,0x37afbabdbfe7fb2ea32016189c42000bb04f826c0d6061,21,0x21717461bc8105077807be2e045a2055d0ad0162c2ec85df05e6036417b02dd11e21eb438c87db⟩,
⟨2979,0x19a2cba847013806102a8104022005,7,0x3740228223043a085c0268160⟩,
⟨2844,0x37afbabdbfea732ea32018809c42000ea05d81ac0aa01e,63,0xecc1ab035c0bd02c605d1857717421c945ab8ab5169a2db85b80b1c15162a345ba07131116151c5a008fe13de283c17502ed05dc0bbc2bb086410ca21983d400680ef00f7c5a2055d0ad0162c2ec817a02f613a82db056f10c00bcc06c88f10f5a1c642ed05df104022f85d702e505f40bd816e87db⟩,
⟨2844,0x1bd7dd5edff5399751900c404e20ea05d81ac0aa01e,52,0x300088c10d021d042e1bc81050b430f6e222c2a30b961638176847f0a0f05d413b42b9086410ca21983d40778009a13d800083df0fb62e045a2055d0ad0162c2ec85df02f405ec27505b60ade218017980d9104022f85d702e505f40bd816e88f1⟩,
⟨2880,0xdebe7fb2eb94716186d83200f606082f81700b705902b01380870308154082037016008003e005,30,0x1a10091029e1854300062705661b1831086100d302e000050002021403742bb8223174623c447f091c0ef0162c026834f043a085c2ec85df⟩,
⟨2880,0x37afbabdbfe7fb2ea320188099c4940ea06082ec17009c035815408201f,62,0x2d008460bda17b05f083e60b62092835503420e4a1a802bb8b7f172c15185a00b5e16682ad85508a3c16de08745cf021712c8283c17502ee09e015d843288660f500be8124834f04780df459187b80f6e13d8000855d05e615a02c585d90bbe0bd816e806801b21eb40bd017b09d416d82b78860⟩,
⟨2883,0x6eac6402710a004001e60ea07082f81760b104e82440dc06c01f00f0070020,21,0x5a0108c17b42f60b5d16662db85f08b9707cc0f942d8824a0d540d082bb086510cc0be81ef87db⟩,
⟨2883,0x1bd7dd5eb2353632013884001e60ea07082f81760b804e824410e07a03701b00aa03e01e00e0040010,24,0xbf605480aa06b10cc22e6023c03af06b817a058c0a3e16b02dc45b78ab8156c1c945a18964141e1eb438287db⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a9 : List (Nat × Nat) := [(2843,0x10007f83cc1c20c105f02dc13e087),(2844,0x1bd7dd5edff5399751900c404e20ea05d81ac0aa01e),(2850,0x37afbabdbfec932ea32007502ec0d6054),(2880,0x37afbabdbfe7fb2ea320188099c4940ea06082ec17009c035815408201f),(2883,0x1bd7dd5eb2353632013884001e60ea07082f81760b804e824410e07a03701b00aa03e01e00e0040010),(2966,0xdd5edfc2f810107083040d6041),(2973,0xdd585f81fc080035815c082037),(2975,0xdebeeaf6fe27108083040d6057),(2978,0x92c17609f),(2979,0x19a2cba847013806102a8104022005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := Q7RupNew.carry 6 s8 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : Q7RupNew.checkCarry 6 s8 p9 a9 = true := by decide +kernel
def p10 : List Q7RupNew.Step := [
⟨2883,0x37afbabdbfeb232ea32018809c44ce0ea05d81ac0c0055,73,0xbde0b940b4c2c98615065016c435206aa0e4a2d3055b0b6f16b02c601db833306ac2d0c2bb8b950e0a2e582a309ef141e0bb417702ef10c821945c2889a163e1de01a7823c06fa2c8c3dc07b709ec000403407ad16802c705a2055d0ad0162c2ec85df02f405ec27505b60ade218017980d905ec0b744788b810fb60f7c41008be175c2e4c17282fa⟩,
⟨2932,0xdd585f81fc080035818407c01f,5,0x248077c2f8417702ef⟩,
⟨2851,0x1babcd165d728e2c3138887023010007983a81760b805b827410e07c03600dc03e005,11,0x15dc5cb8b9b0b160d3c59182f60f700f7c3d687db⟩,
⟨2965,0x8682000ff079838017c09e,12,0x108e14c429f05ed0bd817c027784f010ca21985848b5d⟩,
⟨2967,0xdd585f81fc06b030810407c01f,3,0xf8c5ba0be1⟩,
⟨2971,0x2f807d03581840aa041,2,0x27b8b99⟩,
⟨2851,0x1bd7dd5edff5919751900c404e226707502ec0d6055,48,0x16dc2c8c5ca87e510b02e6c5cb855c16862d003dc023c0f6e0df45078a1605da01a027b000107be1f6c5c08b440aba15a02c585d90bbe05e80bd84ea0b6c15bc43002f301b2208045f0bae05ca0be817b02dd11e2092458e0b93⟩,
⟨2880,0x3757ac8d4de68b2eb947161892843411e08003fc1e60e105f02f01760b804381f00c203e01d00dc04001f,33,0x1c90d74184052685770b4e2dbc08e81a616b02e3c0870198163015442ab88460a7c079810505ec15162d7452904f009d4219443307a805e6162c12485f0⟩,
⟨2880,0xdebeeaf59197516189282000f307503841820bb05c01f00d606102080dc03e014,51,0x165458e821d1070154029782170bca2df458c0b57165a2db85a007c6172e08f047f0905142c0ba8176857210c821983d40068170a226858f877809ec00042ae82f301b215a02c585d90bbe208045f0bae17260b9417d02f605ba1eb411c0858⟩,
⟨2845,0xdd5e68b2eb947161892843811c08003cc1d40e105f02f01760b803e01b00c204101d0080028005,19,0x165458e821d1070154029782170bca2df458c0b57165a15c843208660f500bd82c58858⟩,
⟨2844,0xdebeeaf6ffac8cba8c8062027107502ec0d6055,56,0xc040dec1bd0aa016dc2c743dc037c16802e585cd82381116151c5918b1c0f5a2d105c087db07be23c447f0a0f05d40bb443287a800d01e1014c8778009a13d8000855d05e603642b4058b0bb2177c41008be175c2e4c17282fa05ec0b740bd017b09d416d82b78860⟩,
⟨2844,0x1bd7dd5edff64997519003a817606b,34,0x2ed0ba216482c0858e05d90bbe208045f0bae17742e4c3bd07d0099e2c8828c0b01171c2e1444d0b1f0ef00b7417284ed09de13c02db056f10c007cc17b02fa⟩,
⟨2844,0xdebeeaf6ffb2419003a817606b,13,0xc02f415745c1856116380bcc27505b60ade218003400d9⟩,
⟨2845,0x65d328e092,7,0x13d401e801b001805e85c18561⟩,
⟨2850,0x1af6d6383581a8013,3,0x1dac0be017b⟩,
⟨2851,0x34dd9cf1758b0c0d6004,8,0xb1615a02ec855d16320c605bb00d9⟩,
⟨2880,0xd7b6b241ac0d4,3,0x133c3e80759⟩,
⟨2883,0x6eac3f8100079833417807c,6,0x41c85e516fa21904330858⟩,
⟨2947,0x334597508c02600c20550208080028008,4,0x11e07740eb85a7⟩,
⟨2977,0x375621c08003cc19a0a004c825811007c,7,0xdbc0e3036616862d5c52601e2⟩,
⟨2980,0x1bd7dd5eb235379a21618998496100079827c11c06b0308154082005,51,0x7181b3036f168629385ac0b7016de28f451e01500c20188034b81e217061ac041e8b980bc00124001010a0aee037410d0ba31736087447888fe141e0bbc27b05680b160c605d70b930ef000040268223042e081037881ea163a01a006c84ea⟩,
⟨2982,0x10006082f81600ac0500270132091047022810e040,15,0x1994074810a029e054c51f0a3016e22dbc55c0ab607b418403730176⟩,
⟨2983,0x64019a0b0050024411c088,4,0xcca053c0a98176⟩,
⟨987,0x7002000c105f02c0140040,3,0xdbc1ed03db⟩,
⟨2984,0xd646a6c32014c058028012208e0358170012005,5,0xb8d174e000800280c8⟩,
⟨2982,0x1bd7d646a6f3442e613304001e60c105782b014009f04e024410e06b0308154080005,32,0x11e073c5d401d606f82c8051f0aa016e22db855c0ab507b607742d38ba60d5023c44c20318175c2e4c3bc004d0c3a088c10b8b1d00d003642750715⟩,
⟨2986,0x1bab10f04001e60e005e02700f805c,7,0x14785a18b7d16b02c1027684f0⟩,
⟨2982,0x6f5f757ac8d4de7fb3442e616189982000f3070030415e0ac050027c13806b0308154080005,39,0x23c0ee80400b4e1854373075b07b80f6c55b0b6f175408781dd835101ba01140ad8577174c23c447f02dd09ec15a02c58318175c2e4c3bc0001009a088c10b8b1d00d003642750715⟩,
⟨2980,0x37afbabd640bac58627013304001e60ac04f81ac0c2055,50,0x1a880dd011e011401f81dd0aee169c34e06df04f22e9845e8ba40446275047888fe170a228059087771682013410b82040de207a8581061d0f060a6416e82e509ec15a02c585d916322dd818c000116462eb85c98778163a01a006c84ea⟩,
⟨2982,0x6f5f34597504c01540700240100044018005,7,0x105001f008f007e169c478804d⟩,
⟨2987,0x1bab133092c2000f3070830417c0bc04f826411c08703e01e808001e,15,0x20f42ea071e168608cc5ac0a5e16de2db855b0ab507b818803730713⟩,
⟨2991,0xdebeeaf5902eb1618998496100079838415e06b02e015407a01e,49,0x54171a2e605a18b5816de2ad81ed86a80aee2e985d587130e2a22f407b821e043a07b81dd828a06a226101778b8511402c8410b82040de207a830e84f60ad0162c2ec831800022c8c3bc05da16322dd85d70b93163a01a006c84ea⟩,
⟨2998,0xd4e69b42000e106f0340140091047023010e06002c8154032010,9,0xa3e02a02dc43090b120f5e15080ec8515⟩,
⟨2998,0xdebeb234db976ca38b0c4cc24b08003841a809f04c023810e07a03001700aa03c0100074032005,25,0x353011e06085db071e0d6220f434e8b980bc015dc0058049008a000808500dd11e223f85c28b93009a081037881ea⟩,
⟨3003,0x37afa9cd36e7fb39e0ac048822410e0550160030010005,8,0x7c014802707af0c2a1848308804d⟩,
⟨2984,0x37afac8cba8bac58626612584001c20d4056027c13006b03001700aa03c,51,0x3a40a78ba717762ea051f0a3016e22dbc55c0ab607b61aa038a88bd0aee03d80e7015604f22ed82d3898405de01a05c288a016421ddc10b82040de207a830e878305320b7417284f60ad0162c2ec8b1916ec0c6006c800116462eb85c98778⟩,
⟨2998,0x1ac8d4d853019806b02e0154018005,3,0x1505c68b98⟩,
⟨3003,0xd4e69b44cc24b08003841a009f04c822010e07a030015408a005,15,0x2dc05648b1108781508317071e107a1ba82f007af00a8014820d06e0⟩,
⟨3005,0x100070834019e0c9057827c132088043818003c006,13,0x74d046627d452f0b6e161e150831706ea0c3a1b80310071e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a10 : List (Nat × Nat) := [(987,0x7002000c105f02c0140040),(2844,0xdebeeaf6ffb2419003a817606b),(2845,0x65d328e092),(2850,0x1af6d6383581a8013),(2851,0x34dd9cf1758b0c0d6004),(2880,0xd7b6b241ac0d4),(2883,0x6eac3f8100079833417807c),(2932,0xdd585f81fc080035818407c01f),(2947,0x334597508c02600c20550208080028008),(2965,0x8682000ff079838017c09e),(2967,0xdd585f81fc06b030810407c01f),(2971,0x2f807d03581840aa041),(2977,0x375621c08003cc19a0a004c825811007c),(2980,0x37afbabd640bac58627013304001e60ac04f81ac0c2055),(2982,0x6f5f34597504c01540700240100044018005),(2983,0x64019a0b0050024411c088),(2984,0x37afac8cba8bac58626612584001c20d4056027c13006b03001700aa03c),(2986,0x1bab10f04001e60e005e02700f805c),(2987,0x1bab133092c2000f3070830417c0bc04f826411c08703e01e808001e),(2991,0xdebeeaf5902eb1618998496100079838415e06b02e015407a01e),(2998,0x1ac8d4d853019806b02e0154018005),(3003,0xd4e69b44cc24b08003841a009f04c822010e07a030015408a005),(3005,0x100070834019e0c9057827c132088043818003c006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := Q7RupNew.carry 6 s9 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : Q7RupNew.checkCarry 6 s9 p10 a10 = true := by decide +kernel
def p11 : List Q7RupNew.Step := [
⟨3010,0x7841bc0cd057828013e096048823811001e,9,0x774174e08cc51f0a5e16e22db85890b0f⟩,
⟨3011,0x37afb7f07083641a809902e0154088014,5,0x35b17bc06083780515⟩,
⟨3012,0x2000e106f036019a0af050027c12c09104702200c001e,3,0x15085e106b1⟩,
⟨455,0x6601b00a004c8258110018,3,0xd940e501c7⟩,
⟨3003,0x1bd7dbfeb234da320133092c2000e106a033415e09f04c824410e07a03601800b80550250078018005,26,0xe38a4e16e028f45d386a90b6211c007005e0171e20f438f0bc417862eec358861013082e145c9804d0c3a07883700620⟩,
⟨3014,0x6eac2f80fc03581700aa03c,5,0x3af06b8216017682ef⟩,
⟨2987,0x1babd3768fc5d626612584001fa0f307082bc13e09904381e808001e,6,0x5d587ae0e2a22f430e85e8⟩,
⟨3015,0x11c04e017008203c00e8050022005,3,0x374022815a⟩,
⟨3012,0xdebedff591a9b133092c2000e106a02bc13e09904b024411c08803d01800b805500f007401a005,10,0x38f0bc4107a2f0c5cc05e00016012402686e0⟩,
⟨2984,0x1bd7dd5edff5903201758b0c4cc24b080038415806b03001700aa01e,51,0x2eec5db0bc40c2015dc5e38bab178c18805d40baf11fc261050782ed05de0bb02768b8511402c84026821704081bc40f5061d0f060a6416e82e509ec15a02c585d90630000459187780bb42c645bb0bae17262c7403400d909d416d82b78860⟩,
⟨2987,0x3757a6ed1f8c805d62e6138099828010007983841bc0dc068033415e09f04c821c0f807a03000f004001e,28,0x49e0f981a785b106f82f8441e07140e2c0f482f3023316b029785b78b6e16202c3c1fc054317561880370086410cc2c0830e8858⟩,
⟨2991,0x32ed94716184001c20de06e034019a0af04f825811c06000f0064012005,6,0x2a18bc20d3a15dc01f80c8⟩,
⟨3003,0x37ae09802c011004001900a0030010005,4,0x512023c01f08f1⟩,
⟨2980,0x6f5f757b7fd640c806202eb16189c04cc10005601ac0aa01e,63,0x7581be017f0c4606f85d78bbb0b4e2eac417071e107a2e602f001f2043e105407c022409a007bc2978ba80a8c2e90478896405de2e144500b211682013410b82040de207a8581061d0f060a6416e82e509ec15a02c585d90630000459187780bb42c645bb0bae17262c7403400d909d416d82b78860⟩,
⟨2984,0x6f5f757b7fd4e68ff39f976ca38c806202eb1730b0c4cc24b08083d815e0ac04f821c0f405d02a80b003a006,50,0x5b90aa414400de43b106230c5c1844313037c0aee1ebc30a838007a405a822b02d3049e09301cb835217c222f45ef05b1107a22443ef088f111a178042c054603e4087c2698224044613400f78964140422803bb8b76175c07a830e85f8⟩,
⟨2987,0x37afbabdbf84041c209c03581700b005501e008003a005,14,0x1ad818217bc002c44780dd178c23f850784ed0b6c15bc430004d⟩,
⟨2991,0xdd5e9bb47e2eb080838407a01d,5,0x7de10b022f410f021d⟩,
⟨3012,0x37afbabdbfeb235379a2161899849610107082bc13e09603581800b805501e008003c005,45,0x5401784184038f05a7107a1ac434e81de173017802bb8515009201145d580dd11fc0bbc026821704081bc40f5061d09ec15a02c58318175c2e4c3bc0b1d00d013a82db056f10c00364000887c17bc223c5e30a0f⟩,
⟨3016,0x33fd9cf0b803c01620af056024410007903881b80d802c,5,0x2d30c2a0ca03518342⟩,
⟨3012,0x6f5f757b7fd6469b73442c3133092c2020e105802bc13e09603581800b805502080f003c005,43,0x1483d78bc30dd4071c5270b70147a2e9c3080bb60b4e03d80e70279178826102768b850c3a13d82b40318175c2e4c3bc00010aee2f1c10b8b1d09d416d82b7886004081bc40f5004d11fc01a006c858b⟩,
⟨2987,0xdebeeaf6ffac81900bac58627013304041c20ac03581700aa01e,57,0xbab039c07782d3862017882f202bb8bc717bc16c445e888f111a1f785e30baf13a823f84f78a0f05da0bb84500b210eee13d82b4058b063000040268b23042e081037881ea160417682ec8b190f060a643bc0b1d00d0036427505b60ade218016e82e516ec2eb85c985f8⟩,
⟨3012,0xdebeeaf4dda3f17584041c006b03081700b0055028013c03a01b,12,0xfca2f845e308bd094407b810d04b404a4270c50785f8⟩,
⟨3012,0x37afbabd3768fc6402eb133092c2020e006a01e40d606102e015403a005,23,0x1f845e308bd03dc086812a85b10934126c5e2083d092e178002a018209e80d6c4e18a0f05de01340f505f8⟩,
⟨3016,0xdd5e9bb47e2eb0be04041f20f103581700aa01d,5,0x21d178c22f445987e0⟩,
⟨3018,0xdd5e9bb47e2eb08083e407a01d,5,0x7e310b022f410f021d⟩,
⟨2980,0x37afbabdbfeb206403101758b0c4e026605601ac0aa01e,61,0x2540936128824b85e00092037410d0be1117a22e83f18bc6179416c45e40bde178815185d58ba80bf02e9047f09c3141e0bbc276886516422d0427b05680b160c60000804d1646085c10206f103d42c082ed05d916321e0c14c8778163a01a006c84ea0b6c15bc43002dd05ca2dd85d70b93⟩,
⟨2984,0x6eac62014008083f41f20c002080f006e01d,9,0x24f070008685f085461174223c2fc034f⟩,
⟨2987,0x6eac2f80fc035815407801d,3,0x8905e30858⟩,
⟨2984,0xdebeeaf4dda3f1880bac2020f9035815406e01d,7,0x2ea045e87e317562f284b20a0f⟩,
⟨3016,0xdeb899c1f00c004001e40ba05502080f003a01b,11,0xe081cc824f09a007bc4b20a020f6e0d6c1a8037d⟩,
⟨3019,0x37ae267060027010007402e01040780380100074028005,9,0x1810694002812780dd11fc25901be87b7⟩,
⟨3016,0x1bd7dd58c404e026708083f41f009c03d01e40dc05502080f003a005,18,0x1e0038807002f84448854604342f2c5e403f8142c01340f50b020bf00d6c1a8037d⟩,
⟨3016,0xdebeeaf4dda3f1880bac4e026708082700f206b02a80f003a005,19,0xe641c404f417c215183f287de117a2f205d58a02141e0bb817785f817500d6c1a8037d⟩,
⟨2991,0x1bd7dd5edff4dc31017589c04ce10104e01ac0aa005,32,0x7100e645f084f40fca151842c08bd175e087810e8bc806a00d6c5ef0ba80bf028085908778042e2c7403400d909d416d82b788600bb22c645bb037d⟩,
⟨3016,0xdd5eb205d614c08003cc17c0b705302580d605501e8074036005,25,0xb6e15402d5c3630b430f542ed845e80f703e4087810e83bb10ca1ea05c288a016421de058e806801b213a85d70b93⟩,
⟨3019,0xdd5e9bb47e2eb08003f41e60ea05f02dc15e0ac05302580d8040,20,0xb2a1e342f28b4307ba2d5c5968ab516dc2a8036307aa0f5c22f42b9086410ca21983d405e8⟩,
⟨3020,0x1ac8d4d853019806c02a812803a005,5,0xe30092087c02a0b98⟩,
⟨3043,0xdd5e68b2ea100079833417c0b7053025812208703e010404201d,11,0x2a805b706c617421b9430805a7039c09e443287a8⟩,
⟨3044,0x6eac438100079833413e09904b024410e07c,3,0x2e8434b8610⟩,
⟨3045,0xdd5e68b2ea31010e04602000fd079833413e096048821c0aa04101c0080028008,12,0xa821ac441c069d0a2a15180478b830b4e2f9058785e8⟩,
⟨3043,0x6f5f757b7fcd1651c6202c308003f41e60cd05f02dc14c09f04e021c0b805502080f0070005,26,0xef008f17bc169c3d586e50d8c2a805b70be5000403745f18577178e23c447f08650f50162c0268217163a13a831185e8⟩,
⟨3045,0x19fecd165d42300b905b82b00b00380160080028005,7,0x23c02105a70c2a1b943b10778⟩,
⟨3046,0x1bd7cd165d416e09803a016007803801b8080028005,7,0x60400201b6011e05fc2d388f1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a11 : List (Nat × Nat) := [(455,0x6601b00a004c8258110018),(2980,0x37afbabdbfeb206403101758b0c4e026605601ac0aa01e),(2984,0xdebeeaf4dda3f1880bac2020f9035815406e01d),(2987,0x6eac2f80fc035815407801d),(2991,0x1bd7dd5edff4dc31017589c04ce10104e01ac0aa005),(3003,0x37ae09802c011004001900a0030010005),(3010,0x7841bc0cd057828013e096048823811001e),(3011,0x37afb7f07083641a809902e0154088014),(3012,0x37afbabd3768fc6402eb133092c2020e006a01e40d606102e015403a005),(3014,0x6eac2f80fc03581700aa03c),(3015,0x11c04e017008203c00e8050022005),(3016,0xdd5eb205d614c08003cc17c0b705302580d605501e8074036005),(3018,0xdd5e9bb47e2eb08083e407a01d),(3019,0xdd5e9bb47e2eb08003f41e60ea05f02dc15e0ac05302580d8040),(3020,0x1ac8d4d853019806c02a812803a005),(3043,0x6f5f757b7fcd1651c6202c308003f41e60cd05f02dc14c09f04e021c0b805502080f0070005),(3044,0x6eac438100079833413e09904b024410e07c),(3045,0x19fecd165d42300b905b82b00b00380160080028005),(3046,0x1bd7cd165d416e09803a016007803801b8080028005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := Q7RupNew.carry 6 s10 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : Q7RupNew.checkCarry 6 s10 p11 a11 = true := by decide +kernel
def p12 : List Q7RupNew.Step := [
⟨2980,0x37afbabdbfeb206403101758b0c4e00ea05601ac0aa01e,94,0x2d98be104982f78392016a0de008cc2bb81cb0dc02f900f10be60b6220f01b305e6168629805ab8a4c16e02db85510aa00d8c2f942a304d3044613400f7852f17c60d3c1fc0bcb0bd02eac5e40baf0c561c5031187b706fa2e9030e8783053223c44b20a0f05ba0b94432086510cc1ea03bb84f60ad0162c18c0001009a2f3010b82040de207a858105da0bb22c645bb0b23175c2e4c5c288a016421de058e806801b213a82db056f10c00bb01768984⟩,
⟨3016,0x6f5f539a6d188066013e09904b02200ba0550148074036005,13,0x6ea0f5e071c02206e0007c151820a80f8044601340f1004e⟩,
⟨3016,0x1bd7d4e69b73f99cfcbb651c6202c30cc064019a0b7056829c13e09c04c821c0aa04101c0074036005,23,0x1ebc356004402a002443318342174e1a5c2bb8bc7179001382e206270c0017f415988fe12380134311821d⟩,
⟨3019,0x32ed947161889838c190073035819a0ad0530280132096047021c020006,9,0x41f0d581ac021c0150143e198c3080577⟩,
⟨2987,0xdebeeaf539a6dcfe668b2ea3201880b0c4e010007d03d81e80e606b033416e0b2056827c13206b02a810406e005,56,0x106416c42a1816a0a5e15181258bc7174605685e586fb0d0e1be01e906c617902c405268a3c15822a805b88b6f16dc2d685ac0b570bca1e183c485e817560d3c10e83f811fc25905078068009a085c10206f103d42c0831184f60ad0162c18c0bae0ef0036400086e5⟩,
⟨3043,0x375617c03e81ac0aa01d,4,0x178c089010f05e8⟩,
⟨2987,0xdebeeaf5399751900c405d62c313804001f40f607a03981ac0cd05b82c815a09f04c81ac0aa037,31,0xf7036f8717117a2eac37288a016422c8c3bc078305ea0b9455b0b6f16b017943c4878610b02f8c10b82040de207a858105d916322dd85d70a0f⟩,
⟨3045,0x34dda3f17587002000bc05b828013e040,4,0x7b81ea838b88bd⟩,
⟨3047,0xdeb82dc13809802e01540780370100074032005,12,0x30206d8268808c011e002800100dd11e223f802681d6⟩,
⟨3048,0x69bb47e2eb0e004001780b704f808403a019,3,0x2f940e70279⟩,
⟨3045,0xdebe9bb47f9a2cbae51c5d62c30e004001780b704f82600aa03d01c0074036005,11,0x1a702bb8be5117a2e9807b821d0514162c5f405a7⟩,
⟨2987,0x6f5f757b7fd4e0c806202eb16189c04ce0cd056827c0d6055,47,0x2f9826984d017ce2f945f401d60b4e2eac55b0b6f16b017945d787b706fa13bc2bb086410ca21983d40b21009a2c8c3bc07890f0c21605f1821704081bc40f50b02163a01a006c84ea0b6c15bc43005d916322dd85d70a0f⟩,
⟨2991,0x37af9fcce7e5db28e310161899849619006682b413e09804381e80ba0550100074032005,20,0xd442e9c34e861e0b8815dc41e8042007e03202f005461776087c20a80f80446134002681ea⟩,
⟨3045,0x6f5c13809802e016008202000e8064028005,7,0x804780dd03ae087447888fe⟩,
⟨2848,0x99836c0f306082dc13e087,2,0x5900717⟩,
⟨3048,0x37afb7fd3768ff3f99a2cbae51c6202eb16189984961f80e006402000f607a03341780b7056827c13008703d0154082005,16,0xb921eac5ef01de0a2a2f945d78be80b4e1de02c5804d042e081037881ea⟩,
⟨3016,0xdebedff539a3fcfe668b28e3101758b0c4cc24b0fc070036c1980c804001e60cd05e02dc15a09f04381e80aa005,24,0x59217105e4062706ee1b945f408bd16400e54311886410ca1ea03bc08a0175c162c10b82040de207a858e84ea⟩,
⟨3048,0x34c0e605b02b81500a7,2,0x14c02b3⟩,
⟨3049,0x32ed94716187f41cc0d606682b414c09f04c821c020006,13,0xbcb0d2e18682bb8b7116b42b045b70b5714782dbc5ac0620⟩,
⟨3049,0x1bd7cfe673f2ed94716187f41cc0d606682d815a0a804f827013208702a810403a005,17,0x3e082a01005e3804517d22fa002705c411fc000402682f514e02db85ab821d⟩,
⟨3050,0x18809984961e0080033413e09903d01740aa01d,10,0x2a1882e0e3c20f437005e00a8c087c111852f⟩,
⟨3049,0xdebe7f339f976ca38c4058626612587f42000e606b033416c0ad04f826410e07a02a810403a005,19,0x2e9c30d06a20d2e15dc5e38bea0c262fa447f004d04081bc40f50a3c16202dbc5ac021d⟩,
⟨3049,0x6f5f3f99a2cbae51c6202c3133092c3fa10007e83981ac0cd05b02b413e08703d0154082005,27,0x150434e88380d6215182bb81dd0a2a2f1c5f28baf039c169c5f4821d11fc1de02c5804d042e081037881ea14782c405b78b58⟩,
⟨3050,0x11307002000ec06683041780ad050024408002c,5,0x36914dc0f643530663⟩,
⟨3051,0x37af9a2cba827013005c02a80e0022005,9,0x28a174c03740ab004511fc013410b85a7⟩,
⟨3050,0x11307002000ec06683041780ad04f824408002c,2,0x5f5069c⟩,
⟨2991,0xdebe7f3345975ca38c40586266125864019a0ad04f826010e07a02a80dc022005,11,0x2ebc5f5815603ac169c3bc058b042e081037881ea⟩,
⟨2991,0x37afb7fd4e68ff3f99a2ca38c806202eb1730b0c4cc24b08003f41e60cd056827c10e07c03d0154058005,48,0x17bc1728169859301280100164004e0b6217103c1075706840f6436f86e6175e15dc5f508bd17d20df05e40b4c156c293451e0aa016e22dbc5b70b5a16b02d5c2f2891c09de15d8432086510cc1de058e84ea175c162c3c48786⟩,
⟨3012,0x1bd7dd5e9bb47e3201880bac4cc24b08083801a8079035815403a005,3,0x2f101118546⟩,
⟨2984,0x6f5f757b7fd370c806202eb133092c20206b02a80dc03a005,27,0xe201e00380117a2f843ef089117882f785d40a1605dc0bbc2768b210ef02c7403400d909d416d82b7886010b02f8c50785f8⟩,
⟨3016,0xdebedff4dda3fcd165d464031017584041fa0c004e0154022005,16,0x49805a81a905b117bc223444785461746056810e88bd11fc259010b85f8⟩,
⟨3049,0x6f5f757b7fd370c806202eb133092c2020c1035815403a005,17,0xbde17881f8c3ef04ed16421de058e806801b213a82db056f10c021605f18a0f⟩,
⟨3012,0x6f5f757a6ed1f8c806202eb133092c2020fa07b03d01d80d406683001780b7059027c12208c04381e40d605501b0074020005,28,0x7a40c8c1bc03420bfa05500a80a3c15402dbc5b70b5816ae1784358869d10f82f101a9096410b02f8c50785f80c46087445e861a⟩,
⟨2980,0x1bd7dd5edff5903201880bac58627007501ac0aa01e,80,0x4a8126c25104970bc0012406e821a044616c45f08546116622e84478bde1788198c2bb821d179022f45f4837c175017e05d78bab0f0c1e2442c0be30f060bd45d20bcc042e081037881ea160423f84c209c3141e0b7417282ed05de0bb0276886410ca21983d40b8511402c845a084f60ad0162c2ec83180002013459187780bb42c645bb0bae17262c7403400d909d416d82b78860⟩,
⟨2984,0x6f5f3459751900b0c4e226607e83e81e80cd056827c13808703e01ac0aa005,24,0x14802dcc0aa0b5c0d62198c30d05e50aee1c4c3ef0b421746222c2a388fe13de01a006c858b07be1eb83ed8789⟩,
⟨2987,0x12506681b40ba04e026c12408a,2,0xf3820a⟩,
⟨2991,0x19a2cbae51c6202c308e030414209f04e0154082005,6,0x5d185770a8c1a70389858b⟩,
⟨3012,0xdd5e5db28e2c3138867c2380f3076033417c0b7050025811c08703e0074028005,27,0x15dc5d38bc70bfa14bc1f906c60bc22d0c5510b5714762dc05b70a6014bc219043288660f5008a010e83df0f5c21603d507db⟩,
⟨3016,0x37afbabdbf8c404e20ec06682e813608a03e01ac03a014,28,0x43406002a3052f172c17845a18b5716dc29485d5820a11fc283c27804ea10c821982db056f10c02e04114021d07be1eb842c07db⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a12 : List (Nat × Nat) := [(2848,0x99836c0f306082dc13e087),(2980,0x1bd7dd5edff5903201880bac58627007501ac0aa01e),(2984,0x6f5f3459751900b0c4e226607e83e81e80cd056827c13808703e01ac0aa005),(2987,0x12506681b40ba04e026c12408a),(2991,0x19a2cbae51c6202c308e030414209f04e0154082005),(3012,0xdd5e5db28e2c3138867c2380f3076033417c0b7050025811c08703e0074028005),(3016,0x37afbabdbf8c404e20ec06682e813608a03e01ac03a014),(3019,0x32ed947161889838c190073035819a0ad0530280132096047021c020006),(3043,0x375617c03e81ac0aa01d),(3045,0x6f5c13809802e016008202000e8064028005),(3047,0xdeb82dc13809802e01540780370100074032005),(3048,0x34c0e605b02b81500a7)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := Q7RupNew.carry 6 s11 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : Q7RupNew.checkCarry 6 s11 p12 a12 = true := by decide +kernel
def p13 : List Q7RupNew.Step := [
⟨3012,0xdd5e5db28e2c313884701e60ec06682dc14009f04d023810e07c00f0074028005,5,0x2301788188c38b87db⟩,
⟨2984,0x37afbabdbfe68864031016189c419a0ba056827c11406b02a807803a005,47,0x2df43ef0b570a5e15185b70bc717462a802bb86c60c3418005e20bc80f541c5c31187b717501e24432086510cc1ea027b05680b160004026821d0f5c21605f18a0f175e08a03ed83df163a13a82db056f10c001a006c88fe⟩,
⟨3012,0x6eaf6fe2710be03341700af050027c13409604381f00d601e,24,0xd8c18ac3db888b172c2d0c5510b5716e02db85300a5e046021943d405b60ade21801ef87ae10b0187438a87db⟩,
⟨3016,0x668b2ea2e6138846013e097043815403a014,12,0x3ba151c0bf81ce03ac0df03db85a70c4618800df03df⟩,
⟨2984,0x1bd7dd5edff5903201880b0c4e20ba035815403c01d,75,0xe001be83be17c2222c29f07e5172c17e01198b4314be2d5c5b78b6e14a629485d58bc417901c5430e878316880a645d40baf0f5c21605f18bcc045023c447f0984141e285816e82e505da0bb817782ec09e02e144500b210eee2d0427b05680b16176418c0001009a2c8c3bc05da16322dd85d70b9307500ba858e806801b213a82db056f10c00f7c3ed8b81⟩,
⟨3012,0xdd5edfc4e217e08083f40d6037,12,0x7800e201c00bde17c21f8c3f285f805dc0bbc1ef87db⟩,
⟨3016,0xdebeeaf6ffa4016189c44ce0ea066827c13a09604381f00d6005,53,0x91008001382bb85c40d4c0d0831382b30e4a1b1855b0aa00f062dbc5b702f516b02d5c5bd8b4317881ea838b834f0f6e0df448e0a1605ba0b94176857210c8219443307a80ef02c7403400d909d416d82b788600b16176458c83df0e081c1c3ed8858⟩,
⟨3049,0xcbb0c805862260ce05c01fa0cd06082b414009d035818408201c,11,0xd8c5370214168419b03c482dd00d00364383870c⟩,
⟨3050,0x65db28e32016189c42e00b105781b80d8061,10,0x19383e002ea16c42bb878d0d500d081ef87db⟩,
⟨2884,0x1bd7dd5edff48032016189c41d40cd05d027c12c08a03e01ac038005,46,0x392871517d4290c5a20be914b82ad85b90b7116de2db85ad8b5a16b02d5c58c07de1116151c5e4085811e227bc16e82ed05dc1ddc27b05680b1600041ef87040e0e085c58e806801b213a82db056f10c0176458c87db⟩,
⟨3016,0x375631013885f01e609f04381f40d6055,17,0xb1b0e2e2f843db83e90bf015182a383b317360d581ae05e805da0bbc1ef87db⟩,
⟨3049,0x37563200bf04001e60e106082dc15a09f04e825810e07c035810406e01e,25,0x3e6164c16c411987820c001c943630ab6154029781c00b6f16dc2f845ac0b5716362c6043287a80e081c1c38b87aa⟩,
⟨3012,0x6f5f757b7fd6469b74803201880b0c4e2267075033013a096035815403c005,64,0x29e28f8309061a16e21ebc2bb8ab80888011c085072507fa2e345a104770a8c2fa45bd87aa0e2e2f103db837d130827bc50b02dd05ca0bb4176057210c8219443307a807be1c1038387db10b02f202ed04f60ad0162c2ec8b1906302eb85c98778163a01a027500d9000216d82b78860141e01505cc0b85⟩,
⟨2884,0x1bd7dd5edff5903201880b0c1d40ba04b01ac0aa01e,64,0x38c1b9830806ba03c429345c1857716de09bc023800216b00ff45c68b180fbc11dc4458547178801505cc0b4411e2261017682ec170a2280590804d07be1c10383821717501f6c42c0bc81748176827b05680b16176458c8b76063000045918bae17261de058e806801b213a81d402ea0b6c15bc4300a0f⟩,
⟨2884,0xdebeeaf6ffac81900c405860ea05d01ac0aa01e,39,0x5fc0e981dd0a8e07581be07b70b4e188c31001be16880f7c5d205da11e22d0427b05680b16176458c8b76063000040268b23175c2e4c3bc0b1d00d0036427505b60ade21801d402ea⟩,
⟨2980,0x334597508c02600c2055020808002c014,4,0x2fe07740eb85a7⟩,
⟨2984,0x6eaf34597512504001e60e105e02e814009e04c82280f801c,16,0x3d0082810b0a5c14a42dc85b70b5b16ae1ae858c0711042e13c02750858⟩,
⟨3012,0x6f5f757ac8d4de68b28e2c313884001e60e105d027812e08a04381f00d806102a8128040005,32,0x147805405b786b102142d602bb80dd16862e8c111821d179808a05d406e2174817fc2fe01be11e223f84c20b1d09d4162c02683df17021eb842c07db⟩,
⟨3011,0xdebeeaf6ffac8d4de68b28e2c313884001e60e105d027813208a04381f00d806102a8128040005,32,0x39429345e18b6f0c20002c5ac057701ba2d0c5d18223043a2f301140ba80dcc1b880f108fe130813b458e84ea0b1601341ef8b810f5c21603ed8bc4⟩,
⟨3016,0x1bd704c01840aa0410100074032005,5,0xbe5044608a002681dd⟩,
⟨3011,0x6f5f757b7fd640b0c4e226605d01ac0aa01f,71,0x54c1f8860006f40ddc51e0aa016de2db85ac0b571630085c5e407aa0d5c1a801be07af0aee0698021803f01902e905c185a717862f103d70858172c2e6c11c088b0a8e23c450782ed05d821943d40b8511402c845a084f60ad0162c2ec8b1916ec0c60000804d16462eb85c98778163a01a006c84ea0b6c15bc43003a805d409241ef87db⟩,
⟨3012,0xdebeeaf591a9bcd10c8058626707983040d606102a810403e005,48,0xe4a1aa836e85b10aee2e0023a004700040ff45c6821700a814bc5e60b9816fa2d0c5ab8ab516dc2e543d707e50f7421605cb8b9b0ab808e04788984141e285817682ec163a01a006c84ea0b160134124823c069e0df43d507b7⟩,
⟨3016,0x10d07002000f6075030417c0bc05d02dc1640a004b0244114087,7,0x290c353062b0e4a1b183d50aa0⟩,
⟨3051,0x1976ca38b0c4341c00c804001ec0ea07083341820bc05d02dc164099045021c082010,11,0x198c0a90a4307e21e385e406b10c2015dc31086e2⟩,
⟨3052,0xbf03f80fe079035810407c037,5,0x3c007100fa017702ef⟩,
⟨3053,0xdbf87e02000f307082e0132078,5,0x5c90de02f784320865⟩,
⟨3054,0xdd585f81fc079035810407c037,2,0x5f60be1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a13 : List (Nat × Nat) := [(2884,0xdebeeaf6ffac81900c405860ea05d01ac0aa01e),(2980,0x334597508c02600c2055020808002c014),(2984,0x6eaf34597512504001e60e105e02e814009e04c82280f801c),(3011,0x6f5f757b7fd640b0c4e226605d01ac0aa01f),(3012,0xdebeeaf591a9bcd10c8058626707983040d606102a810403e005),(3016,0x10d07002000f6075030417c0bc05d02dc1640a004b0244114087),(3049,0x37563200bf04001e60e106082dc15a09f04e825810e07c035810406e01e),(3050,0x65db28e32016189c42e00b105781b80d8061),(3051,0x1976ca38b0c4341c00c804001ec0ea07083341820bc05d02dc164099045021c082010),(3052,0xbf03f80fe079035810407c037),(3053,0xdbf87e02000f307082e0132078),(3054,0xdd585f81fc079035810407c037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := Q7RupNew.carry 6 s12 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : Q7RupNew.checkCarry 6 s12 p13 a13 = true := by decide +kernel
def p14 : List Q7RupNew.Step := [
⟨2943,0x6f5f757b7fd640b0c4940ea07083041740b704c81f00d605502080dc04001f,72,0xb401e08315884716fe1c942f606c60bda1ee82f80bee17da2fac5a60ab614782d745998aa016de2db85ac0b5716862f305d407ae10b0261050b02dd05da0bb8176057610ca21983d40b8511402c843bb824904780d3c3d50b96141e188427b05680b16176458c8b76063000045918bae17261de058e806801b213a82db056f10c00ea017506e2⟩,
⟨2943,0x37afbabdbfeb2058624a07503841820ba05b82640d605502080dc04001f,45,0xa5116e6072c5a806f017da2f7835d03e7042e0ecc5f1835606b817a05bf86e20c42078817682ef09ec15a02c585d916322dd818c000116462eb85c98778163a01a006c84ea0b6c15bc43003a805d41ea85cb0a0f⟩,
⟨2943,0x37afbabdbfeb2058624a07503841820ba05b81ac0c005502080dc04001f,57,0xbe310b0085c41c070b0a822c445b80b4d0b922f785c686ae03bc134028a86a00f5e05fc2bb8043000400140d30b8c1700169c5bf88f1130821904328b8511402c842c585d916322dd80268b23175c2e4c3bc0b1d00d0036427505b60ade21801d402ea069e1ea85cb0a0f⟩,
⟨2943,0xdebeeaf6ffac81900c4058627107502e80d6055,47,0xecc1ae05e817501c1c2d3821704cc09a80e8021804f22dfc5cb054617881edc1be8bc317021f6c1ef8a0f05da0bbc5c288a016420c605918778163a01a006c84ea0b6c15bc43005d916322dd85d70b9307500ba81248b44⟩,
⟨2966,0x36fe10007983841700a004c8258128078,8,0x14a22dcc0e58b500de02fb45ef01e2⟩,
⟨3011,0x2f807d03c81d00d6041,6,0x1f383b306ac17a017682ef⟩,
⟨3012,0x1babdbf85f02000e105b8274132087035815408201c,33,0xa280cdc184c10a028c038c29705440a4d16e42dc05b78b5b16b22d605be87080e2221605e1835b172c1884372857210c81ea02db056f10c0078835d06de⟩,
⟨3055,0xdebeb234db976ca38b0c45c22210d06603200f407503901c20bc05d02e016409d04c82341140870360154094005,29,0x4cd01c4054c5cc06a30cc215dc020803e00a41ebc37505ff039207183098280148619b81460a8813082e145c9804d03c41ae836f010a⟩,
⟨3056,0x9984961e008003841b80d805002340f4060,7,0x12082ea05e0107a20f82a20541⟩,
⟨3057,0x6f5f3fd9cfcbb651c5860cd054027411a04902200b0028005,8,0x7c013802086150aee19b0330810a⟩,
⟨3055,0xdebeeaf591a6dcff65db28e2c3133092c2000f3075038417409d04c822810e07c03d01b00c005502500b0038005,44,0x886125c07105d417302fc402907af0dd42fc03720bef0214085052e0b10149a28f05b98b7216e02dbc5b70b5c16b62d645ac0b5716fa1c203888858130815c843207a80ef02c742750b851726013435d06de⟩,
⟨3012,0xdebeeaf6ffac81900b0c4e01000750384174099035815408201c,57,0xb7016222d342a08bed10641bc03738b980b622f7823c052f07ca2f0c1d783b306ac0d702f40bef0f6e2f1036f09d4141e0b7417682ef05d82e144500b210eee13d82b4058b0630000459187781604085c58e806801b213a82db056f10c0176458c8b76175c2e4c1d402ea⟩,
⟨3055,0x26612585801c007a03081780b0055010007c02200f,6,0x128817108ee178024b811d⟩,
⟨3055,0x37afbabcbb651c58624b08003fc1e60ea07003701740b8050027413208a04381f00f406102a80f804001f,62,0x24b85d4096019840a9857717de043428a81be0a6214f80e481c60bdc1edc30987760ee81a383c78280148619b810a028c14b82a205268a3c172a2d745848b7316e42dc05b78b6e16b82d6c5ac8b5816ae2df448289c309de13c02b9086410ca21983d4024903da1bc40f501e20d7417c03840858⟩,
⟨3055,0x1bd7dd5eb2058624b08003fc1e60ea07002e81700a004c81f00d606102a80f804001f,56,0x149c07185b80621147a1edc0a805d40c3818405c784970aee11bc266804707fa01505db0b980cd41c302978bef13080bb417782ec170a228059084f60ad0162c18c000116461de00f106ba042e07b437881ea163a01a006c84ea0bb22c645bb0bae17260ea01750858⟩,
⟨3057,0x6f5c1a8079030815409a005,6,0xc1047700a801341ad84f4⟩,
⟨3058,0x37afbabdbfeb2058624b08003a81c00ba05002640d606102a810407c01f,57,0x661042815dc52e017316e4094c5ad824216861c3024b8b980bc02fc427a03e117bc1edc37386e517de270c17784ed170a22805908b230ef0162c35d0238172e285838408581736283c10b81ed0de207a858e806801b213a82db056f10c0176458c8b76175c2e4c1d402ea⟩,
⟨3059,0xdebe7fb39e22606f833c1580a604c824011c087030813c08203e016007c022006,16,0x2c8185404586130190287c0df010d095805cc08e88e1120a092411c053e⟩,
⟨3060,0xa601b00c20550268128022005,5,0xe002e2011c23b8054⟩,
⟨3061,0x1bd7dbfe90339e22210d07e02000ff07b03d01d40c005f82f01740b7059026412808a030810407c0380170080022005,18,0x5ef05ca07c2164c1268094008005902e2073b05181e0c5218a880f1e1b9448e0964⟩,
⟨3058,0x6f5f757b7fd640c806202c308003a81740990358154082037,84,0x17e617b841e84970eec1a383a682f50bc00f043db8bf517e82d305ca8b5d155e2dc45b80b6f16dc2d685ac8b5816ae15dc5be86960dea2fc838405f010b02e5c5cd82380a8c2f104c20a0f142c0b7417282ed05de0bb0432086510cc1ea03bb84f60ad0162c18c000116461de012483f804780d3c35d021703da1bc45a201ea16042dfc58e806801b213a82db056f10c0176458c8b76175c2e4c1d402ea⟩,
⟨3059,0xdebeeaf6ffac8d36e5d86402c3080830013a09903581840aa04101b807c038005,55,0x28f85b8815214b61ab010a07af0e18198434b061008ac2e602bb839717e213d00b50bde0b620d081dd8357117422d442c024d049e2e5c5cd823812c828085078a1609da2e1427b056806302eb85c98778163a01a027505b60ade218006c800104780d3c35d05f8⟩,
⟨3062,0x3757b7f0bf04041fa0e1035810407c037,5,0xbec17c22f78448888f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a14 : List (Nat × Nat) := [(2943,0xdebeeaf6ffac81900c4058627107502e80d6055),(2966,0x36fe10007983841700a004c8258128078),(3011,0x2f807d03c81d00d6041),(3012,0xdebeeaf6ffac81900b0c4e01000750384174099035815408201c),(3055,0x1bd7dd5eb2058624b08003fc1e60ea07002e81700a004c81f00d606102a80f804001f),(3056,0x9984961e008003841b80d805002340f4060),(3057,0x6f5c1a8079030815409a005),(3058,0x6f5f757b7fd640c806202c308003a81740990358154082037),(3059,0xdebeeaf6ffac8d36e5d86402c3080830013a09903581840aa04101b807c038005),(3060,0xa601b00c20550268128022005),(3061,0x1bd7dbfe90339e22210d07e02000ff07b03d01d40c005f82f01740b7059026412808a030810407c0380170080022005),(3062,0x3757b7f0bf04041fa0e1035810407c037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := Q7RupNew.carry 6 s13 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : Q7RupNew.checkCarry 6 s13 p14 a14 = true := by decide +kernel
def p15 : List Q7RupNew.Step := [
⟨3058,0x37afbabdbfeb2064031016183a81740990358154082037,41,0x3b306ac0d7042c0bf60a8c2fcc2fc0bf2141e285817682ef11402c8459187780b16085c0f686f103d42c0858e806801b213a82db056f10c0176458c8b76175c2e4c1d402ea07f02dfc11e0b44⟩,
⟨3059,0x6f5f757b7f08083840e806b02e010407c037,8,0xa3a21605fb05f8141e285817682ef⟩,
⟨3058,0x1bd7dd5edff5903201880b0c1d40ba0358154082037,68,0x4280d941b785c9169a29645b80b6f16222c402a08bf30d6219843858bde0d362e340ef04d009a214542a30577000400140bf8ba417182e000d301d00b4e2fc81a7823c11e226104320865170a2280590858b009a2c8c3bc021703da1bc45a201ea16042dfc58e806801b213a82db056f10c0176458c8b76175c2e4c1d402ea⟩,
⟨3059,0x37561fc0be04001e60e106e827413607a03a01b00b8041,5,0x356075e2c6038886f7⟩,
⟨3062,0x2f807d03a01ac0b8041,5,0x3af06ac17a017682ef⟩,
⟨3059,0x3757b7f0be04001c20b704e826c0e806b02c8154082019,22,0x38405e410b02fd85f98b5816de2d302e487ab17bc0778268051505da0bbc432086510cc16d82b78860⟩,
⟨3063,0x1bd7dd5830017a0b204e81d00e404101f00e807003601700b00500240100050024010,13,0x93316d6051c49b034207ca21600c0824b049e1c201dd8964⟩,
⟨3064,0x6f5c1800b203e81d00e404101f00e807003601700b00500240100050024010,11,0x24cc5b58147126c0d081f281810496093c1ab0964⟩,
⟨3065,0xd646a6c4cc24b0a703380f406e02f017409400e,6,0x23985d40bc004545c7883d⟩,
⟨3063,0xdebeeaf6ffac8d36e5d8496100070830016e09d04c01d00d606002a810407c03600f8064024005,61,0x3be07d02f844230bf917bc20702a1854116202dbc5ac05e410b02fe05fb86ae0d3614bc3d7857703040108021803f000a00100d60123011e05fc5f988f11316283c50b02dd05ca0ba817702ef05d813b443208660f5001a006c8b8502f413a82db056f10c02e4c02681ea0de20df40e801d7⟩,
⟨3063,0xdebeeaf6ffac8d36e5d864024b08003841800b704e82600d606002a810407c03600f8064024005,37,0xb4c0b942dbc4120b580f5e16c42f200430f560cd83840711011e2f78125824f178c1344269835c06b60d5c5fb88f112c8283c432086510cc16d82b78860172601340e801d7⟩,
⟨3012,0xdebeeaf6ffac819009c02000ea07082e80d605502080d803e012,41,0xbf309a205fc0d58bf703ae07402d38bc411e2283c4500b210b160134591817a042e07b437881ea1604176458c83f806f82d045bb0bae17260ea01750778163a01a006c84ea0b6c15bc43009d4⟩,
⟨3059,0x6f5f757b7fd646a6f34426612584041c20b704381d00d606002c815408201f,44,0x16282dcc2a00a51105c17500e58b8f092e1b7831086e50d74090c29f05a7077c08fc0ef0be117bc2244447871110b02fd82680515141e285817702ef042e07b437881ea163a01a006c84ea0b6c15bc43005f8⟩,
⟨3063,0x6eac2f80fc04001d00d6041,5,0x3560766216017682ef⟩,
⟨3059,0x1bd7dd5edff591a6dcd10c8058626612584041c20c005b821c0e806b030015408201f,70,0x3f8843d0bc212405648b5815b22dc05b78b6e147a28f051d81530c38184834d85770c5c20b82ea016a06842e3c24b824d0f5e090c0fb053e08ac164c1df039706a408fc2d88be117bc2234448888f0e101c442f40bf717e625905010a0f142c0bb8177886410cc2e145c9858b042e07b437881ea163a01a006c84ea0b6c15bc43005f8⟩,
⟨3012,0x6f5f757b7fd640c804e00ea07082e80d605502080d803e012,39,0x223c5ef0bc609a60d6c1ab8bf31788275050788a0164213d82b4058b0bb22c6418c0001164605e858103f806fa0df05a08b76175c2e4c1d402ea0ef02c7403400d909d416d82b78860⟩,
⟨3059,0x6eac28010107e83e418004101e00e004001f,5,0x23f17c2093c45d05f8⟩,
⟨3064,0x1bd7dd5e68b2ea32008003e41e60e005b827410e07c03c01840b805802a810407e036012007c036014,36,0x144e1e303b78b6f0bca17285508a8616ae2d2c1bd05b116dc188435d03e0172a2e9012a8be1035607e411f83d211e2270c2b9086410ca21983d4024904701c2042c07ab⟩,
⟨3066,0xd646a6c4cc24b06601e80c2051,4,0x92e11bc2ea0b98⟩,
⟨3067,0x1babd6469b44cc24b08003fc1f20f307883a81c00ba05b82c013c09d04501f00f40700308144094044,37,0x44408d2116820007af0cd821284120a430b5c16b03c78ad6157a2ce85ca8acd16e22dc05b78b6e16b42d645ac0b570e1820f05a18bfa099a13b42780572170a2e4c3840858⟩,
⟨3055,0x37afbabdbfeb206402c312583a81c00c005d01d40d606102a810406c01f,72,0xaee1a585fa0bef0bc02e9024b81ac048409445fd85b106840f801258b97049e2fe05f987ab17bc134420b04d306b60a2c1ab835311e225904c209c3142c0bb417782ec11402c8427b05680b160c60000804d1646092410b81ed0de207a82ec8b1906fa0df05a08b76175c2e4c1d402ea0ef02c7403400d909d416d82b78860047021605cd8a0f⟩,
⟨3064,0x1bd7dd5edff591a6dcd1099849610007002dc10e07403581840b805802a810403e005,49,0x6eb17bc07201f08a4d04aa2dbc1210b580c421b9435d01e2092e18505a18b830bc01ebc5db000500a80148005818211e226104e182ef09da2e145c9804d04701c2042c0b9b141e085c0f686f103d42c7403400d909d416d82b78860⟩,
⟨3067,0x36ffa9cd36e68b2ea10007b03d016e09d04381840b2055,16,0x14a22dcc0e40b500c28172431086e50d741ebc5ef05a7089813d00ee8515⟩,
⟨3068,0x1b7fd4e69b72ed94716187e03b01980a404001ec0f407003581a80b704e821c0f006102c013c088005,18,0x34b0577038c010406406210d74078804c84460a021ebc40e85930b9417243d58bde⟩,
⟨3064,0xdebeeaf6ffac8d36e6886402c3133092c2000e005b81d00d606102a810403e005,71,0x12bc2d8046b0cc220f02bb85b102e6126c266859304a60e5c1a903e10b9c2ff056b0b4c16742be0526824216e22dbc41e849716b42d602f00b980bc811dc20a852f17f02fec4bb89c314040bbc27684ef10c821944330b8509ec15a02c58318175c2e4c3bc000104701c2042c0b9b141e085c0f686f103d42c7403400d909d416d82b78860⟩,
⟨3069,0xdd585f81fc080035818408201f,3,0x8fc5ba0be1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a15 : List (Nat × Nat) := [(3012,0x6f5f757b7fd640c804e00ea07082e80d605502080d803e012),(3055,0x37afbabdbfeb206402c312583a81c00c005d01d40d606102a810406c01f),(3058,0x1bd7dd5edff5903201880b0c1d40ba0358154082037),(3059,0x6eac28010107e83e418004101e00e004001f),(3062,0x2f807d03a01ac0b8041),(3063,0x6eac2f80fc04001d00d6041),(3064,0xdebeeaf6ffac8d36e6886402c3133092c2000e005b81d00d606102a810403e005),(3065,0xd646a6c4cc24b0a703380f406e02f017409400e),(3066,0xd646a6c4cc24b06601e80c2051),(3067,0x36ffa9cd36e68b2ea10007b03d016e09d04381840b2055),(3068,0x1b7fd4e69b72ed94716187e03b01980a404001ec0f407003581a80b704e821c0f006102c013c088005),(3069,0xdd585f81fc080035818408201f)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := Q7RupNew.carry 6 s14 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : Q7RupNew.checkCarry 6 s14 p15 a15 = true := by decide +kernel
def p16 : List Q7RupNew.Step := [
⟨2971,0xdebeeaf6ffac81900c401d40ba0358154082012,52,0x4a6126c12104970bc02fc427a0bde0b6222e845a8bfd0bf02fe05f78858173608e02a30bc406f80df45f903f81386283c50b02ef09da22805908b2316821de058e806801b2176458c8b76175c2e4c1d402ea16882c085bf817a09d416d82b78860⟩,
⟨3012,0x37afbabdbf8c8049610107e838018206b030815403e005,26,0x24b849b0bc00df41298bf109e808f40fa824817bc2dd05f085b10fc61f943f089c3142c0bbc27685b60ade21800f505f8⟩,
⟨3012,0xdebeeaf6fe320138040418206b030815403e005,11,0x147427b835c10b02f104ea0a0f05da0bbc58105f8⟩,
⟨3055,0xdb03d817c0b805b82c810e036,3,0x18081bd837a⟩,
⟨3012,0x6f5f757b7fd6469b72ec3201880b98586270080830413a06b02a810003e005,74,0xa806610c3818482bb8174064e0d081ec0ab514762db85500bef07a40ef8121883d092e20403d505e00f5e0df01be845607100e5c1cc8351173013401d984780a3a0d705f085b117bc21603ef87dc0fba1f783828546178817e04f78a02141e285817682ee05de21943d40b8509ec15a018c0bae17261de058e806809d416d82b7886001b200045810707⟩,
⟨3058,0x1bab18805f02000f306082f816e09d04d821c0f40790360154080036,19,0x14742a584f70bd015185be87050dea0f705ab8ab516dc2a805f788650f501c1c3d5035b⟩,
⟨3064,0xdd585f81fc079035818407c01f,3,0x2dd02a60be1⟩,
⟨3070,0x37afbabd646a6c4cc24b08003f81e60e105e028013a08003d01d00dc06c030015407c01f,20,0x8f014742f40b1816b02dbc58805430e1620b82ea05e0171e125c121853e077c283c50b0be1⟩,
⟨3058,0x37afbabd646a6f480320188092c2000f3060821c0f206b02a810006c01f,44,0x156c0f645b7878216b016c458c05b30b9a2ff8382854617f00a643c18be10f1c1ee81e90bf206b6283c50b02dd05ca0bb417702ef0e0e085c0f686f103d4176458c837d0f540df05a08778163a01a006c84ea⟩,
⟨3071,0xfe84001f20f607a03a81cc0e407083041780ba05b82c814008a04381e0080036,20,0xb0a1d5c3c10a431038164c3c705c90b940f645f78b4c16502ad85500b6f16dc2d605ab87aa⟩,
⟨3072,0x1b7fd4e69b73f99a2cba84602000f307883841820bc05c02800f0040016007c028005,24,0x34a023804781d5008617103d785150ede20902d385c90b942fb45a68b70156e0f643c1029910c821943bc0bde⟩,
⟨3073,0x4001ec0c105f02f016e0b2050021c080036,6,0x5b70ab515400f705f787aa⟩,
⟨3070,0x6f5f757b7fd6469b74819a2cba8c8062024b08003cc1d40c105d02dc11408703d01e00dc06c030015408003601700b003e005,32,0xb682ff82d88c000f062f843c707ba07a430041ae0b1817fe1c142a308f10ae415d843208650f502e145c9804d0e0e085c0f686f103d40df43d50bde⟩,
⟨2932,0x6eaf4819cf19005f82000fa07b03d01820bc059028010e06b030810006c01f,24,0x16de2d6055b05e507b21e303c108580b620a642a6854a0f062dd05f0878e0f740f4860082dd05ca1ea81be0b41⟩,
⟨2932,0x1bd7dd5edff5903201880b0c1d40ba0358154080036,84,0x17f82d3057c0a4d16de2d605be84150a4e094412981730358125c04685e0007e2fd02d385770dba1a6837a827916e82fec4ea0bfe17e40df01be88f112ee26104e18a1605ba0b9417682ee05de0bb027684ef10c8219443307a8170a13d82b40318000201343838bc4117a085c0f686f103d42c085bf8b440b16176458c8b4116ec2c8c5d70b9311402c843bc0b1d00d0036427505b60ade21801d402ea⟩,
⟨3058,0x668b2eb94716184601820a104e80dc03e005,8,0x3ac2e302d385770dba1a6813c858b⟩,
⟨3067,0x37afb7fd6469b734431016184001700a004e82600d605501b808003e005,40,0x16e02c445a685410b921c2c3570bde0a8c1ebc5c6857703bc07742680515008600080028b8c02fe02300eb01a60b4e23c44c2086410ca2c7403400d909d416d82b78860170a2e4c2c5804d⟩,
⟨3016,0x4001ec0ea06082f01740b70590280132094048822810e040,15,0x290c353078e07b22f2055b8b7016dc293852601c60c201ea80f10621⟩,
⟨3068,0x6dff4819cf190089025010007b03d01d40c105e02e816e0b2050025011404001b80b8022005,24,0x17bc1728169859316a002505b980400590013835b85c40b621d003ab8782148a1e0c1a1078e07b20f7055b87aa⟩,
⟨3068,0x6f5f757b7fd6469b7481976ca38c8058610007983a81820ba05b828013a099045021c0aa04001b80b8038005,48,0x30414bc1ae021416862d6052c8b9816de011c55b003e07b2014833707400f5e28a030a06130190145414601c603962a205270b7017f815dc5e406210d74078848e04ed0ae4219043287a80ef02c742750b851726013438387aa⟩,
⟨3070,0xdbf87e02000f305c01640aa019,6,0x5ef05c903bc14544320865⟩,
⟨3071,0x6f5f757ac8d4d87042000f307503841a00c105d028013a091045022010e05802a8110028010,21,0xa430d4c186c0a901500cc22e6023c018206b82c6051f0b5816e22dbc5b70ab8156c2ad42768707⟩,
⟨3072,0xd20673c38010006082f016e0a0048810005c02c,7,0xa643c186a60f1c0f641ee07aa⟩,
⟨3068,0x1bd7dd5edff5903201880b0c1d40ba05b81ac0aa040,63,0x1ab83d78bff00860014064008e17fc2d345b80ab7180015dc2a3015703a207580d30bfb0b4e2ff03d502dd05ca2e1427b05680630000402687071788162c5a088a017e42dd045e8b21042e07b437881ea16042dfc5a205d916322dd85918bae17261de01d402ea163a13a82db056f10c001a006c88f1⟩,
⟨3071,0x1bd7dd5eb2353626612587042000f307503841820ba050027412208a044021c0f405802a8110028010,5,0x5d4107a1ac43598bff⟩,
⟨3074,0x3591a9b0a603300d806102a8140094044,3,0xff423b8b98⟩,
⟨3075,0xdeb83500fa06102c0154088014,3,0x60827b835c⟩,
⟨3071,0x6f5f757ac8d4d8c404cc24b0e084001e60ea06082e814009d048822811008703d01b00b00550250110028010,12,0x18042fe85a18c030a8c2ffc4c204ed0e0e2d605b78ab6⟩,
⟨3071,0x37afbabd6469b462026612587042000f307503041740a004e824411408804381e80d805802a8128020005,17,0x61c02a020f435606610bc02e603d7805400a42ffc5c28b93009a28f85b88ab8⟩,
⟨3075,0x334597508c024411208702c00dc03e014,6,0x4701d6034c169c30800c8⟩,
⟨3071,0x6f5f757ac8d36e9033459471880b0c4cc24b08003cc1d40c105d02e011408703d01b00b0055025010006e02e016007c020005,21,0x2990f061a983ba03d907b82ffc60185770ef0162c026870717e4085c0f686f103d42c7427508f1⟩,
⟨3076,0x37afb7fd20668b2ea3200e004001ec0f406082e01640a004e810006e02e016007c022005,30,0xab85a717141ae85438b6f169817285ef02d30b26025002002c8009c16c42e207820e801d5c14c87830ee80d081ec83dc11e224703bc0707⟩,
⟨3077,0x1a40cd165d443c11807a03041700b205882b413a037017007c022005,13,0x1570b4e2e2835d02c8150e17103c187400eae0bd43bc0707⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a16 : List (Nat × Nat) := [(2932,0x1bd7dd5edff5903201880b0c1d40ba0358154080036),(2971,0xdebeeaf6ffac81900c401d40ba0358154082012),(3012,0x6f5f757b7fd6469b72ec3201880b98586270080830413a06b02a810003e005),(3016,0x4001ec0ea06082f01740b70590280132094048822810e040),(3055,0xdb03d817c0b805b82c810e036),(3058,0x668b2eb94716184601820a104e80dc03e005),(3064,0xdd585f81fc079035818407c01f),(3067,0x37afb7fd6469b734431016184001700a004e82600d605501b808003e005),(3068,0x1bd7dd5edff5903201880b0c1d40ba05b81ac0aa040),(3070,0xdbf87e02000f305c01640aa019),(3071,0x6f5f757ac8d36e9033459471880b0c4cc24b08003cc1d40c105d02e011408703d01b00b0055025010006e02e016007c020005),(3072,0xd20673c38010006082f016e0a0048810005c02c),(3073,0x4001ec0c105f02f016e0b2050021c080036),(3074,0x3591a9b0a603300d806102a8140094044),(3075,0x334597508c024411208702c00dc03e014),(3076,0x37afb7fd20668b2ea3200e004001ec0f406082e01640a004e810006e02e016007c022005),(3077,0x1a40cd165d443c11807a03041700b205882b413a037017007c022005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := Q7RupNew.carry 6 s15 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : Q7RupNew.checkCarry 6 s15 p16 a16 = true := by decide +kernel
def p17 : List Q7RupNew.Step := [
⟨3077,0x37afb7fd20668b2ea32010f08683f010007b03d01d40c105d02e01640b104e822806e02e016007c022005,19,0x2f782e502d30b26025002002c8009c18542d8875b0f1a290c602834211e224703bc0777⟩,
⟨2954,0x334597508c027412a03801b807c022005,4,0x2ae169c5c506ba⟩,
⟨3067,0x37afb7fd6469b734431016184001700a004e81ac0aa03700f8064022005,3,0x2fec0ab81e2⟩,
⟨3078,0xdbfea734da32018807e029010007983a41b20b805482640f005802a8044010005,11,0x26402901750b621ebc2a3076f0dd62fb45ef0593⟩,
⟨3079,0x1bab10d07a02f010007983a41b20c1057827813207902c0154070037,17,0x58a0dd41e585ca85ed0f202f841c4039606b617382b9057610ca21985ae8593⟩,
⟨3079,0x37afbabdbfea734db9a2cba8c8062022210f08682000f306082e01600af056028013a08702c015407003700f8060022005,28,0xf5e01043758c0617bc301c0e482be0c26189816a0a2705182a205c508f112ee28082b908640f5009243838a4e14f02ca45a685a7⟩,
⟨3078,0x6f5f757b7fd4e69b73459751900c4044421e10d04001e60ea06082e81700b0056028013a08a04381600aa03700f8060022005,22,0x2087af180c1bac2e485ca17bc289c1a80289180e290c4bb857210ca2d3454406ba0b4e1ea04320707⟩,
⟨3079,0xdbfea734da3100fc05202000f305c02640f005802a8044010005,13,0x16e013201483d785930a8c1bac2e485ca17da2f784320865⟩,
⟨2998,0x37afbabdbfeb2064031016183a81740b803581600aa040,89,0x5460a961474386070b16862ed8005818206b6301c020052f0b8808503c1866e05ea1cec6030a880d74169c5fd8c05169a2d6052c8b7016de2db855b8ab6156a30105ff89771308283c16e82e505da0bbc17604ed10c821943d40b8509ec15a018c0001009a1c1c5e2058b168222805f90b74117a2c8410b81ed0de207a85810b7f1688176458c8b7616462eb85c9877807500ba858e84ea0b6c15bc430006801b223c43db8bfc⟩,
⟨3067,0xdebedff591a6dd200c806202c308003601820b804e81ac0aa04001b807c022005,34,0x2fe01c90396293835d0b700b4e2adc5fd8c0405ba0b9443208650f5013d82b4058b06302eb85c9877800022fc82ec8b19163a13a82db056f10c001a006c88f1⟩,
⟨3068,0x6642000ea06082f01740b80500244114040,10,0x52186a60ee80f641ee0ab716e02db85270a4c⟩,
⟨3071,0x33459750cc03601700a004e824410e018,4,0x392184035d05a7⟩,
⟨2943,0x1bd7dd5edff5903201880b0c1d40ba05c01ac0aa040,54,0x52186a60ee80f641ee0ab716e02db85a68b4b17fc2ffc5fe057717f614545db04f60ad00c6000087071788162c5a088a017e42dd045e8b21042e07b437881ea16042dfc5a205d916322dd85918bae17261de01d402ea163a13a82db056f10c001a006c88f1⟩,
⟨2884,0xdebeeaf6ffb2419003a80d6055,57,0x2f50f0618542e20042011c07780d30bde0b4e1eb0373076306a82dfc5ba08bd17362d105dd077a009a133c47882dd05ca146058084f0164605e85910b8e170a22805908778163a01a006c84ea0eee176458c8b76175c2e4c5a001f309de13b42db056f10c00ea058e02ea⟩,
⟨2932,0xdbfe90334597508c030417205701700b002c005,16,0x5ea1e0c30a85c40084023802581e017bc169c3d606e60ec60d503bc0777⟩,
⟨2943,0x690339e0e106803041740b8056828013c09d048822010e04001f00b8050010,23,0xf083ef862707b00f6415d0ab814f02abc5b88b7016dc1cec51f0a3d147617100a907830cc01a9817a8707⟩,
⟨2943,0x6f5f757a9cd36e90339f976ca38c405860c105d02e014009d04381e80dc05802000e005c02c00f806402c005,38,0x5f083be0fbe17e01ec8ab816e228f80a9861b0d481e0c30a829916fe1ab82a307af0aee07d80fa81d10084010c01f80c802fe02384788a160eee09240f50b0207be1c1c0f1004b⟩,
⟨2971,0x37afbabdbfea734dba40cd165d728e3201880b0c1ec0f407503041740b2045021c0f406e02b810006e02e016007c032005,34,0x52186a60ee815dc1ee0c0407b22adc5b80b6e169a2d2c2e487dd17bc15180f001df0a2a2dfc0eb07780b161c1c5f9021703da1bc40f50b0207be2dd00d788f1⟩,
⟨2998,0x6b234db9a2cbae51c58614c08003d01d40e406082e81700b205782b014009d045021c0d804a0200060020005,38,0x3d78051102a038815f010a1730133416a014f174e054c513828c147c29e05438b7116e02dbc3010ab8156e2ad80e303d917fe186c30806a817f815dc5c28b930b161c1c35d05a7⟩,
⟨3012,0x133092c2900c803d01a00b00570280124010005,6,0x24b85e00842014404d0099⟩,
⟨3067,0xd4e69b44cc24b0a403200f406802c015c022005,7,0x125c2f0016d02d82f1002087af⟩,
⟨2998,0x1bd7dbfeb234dba40cd165d728e3201880b0c2000f607a03a81c80c105d02c815808a04381e80d8057025010006e02e016007c030005,57,0x25302ea15200ae82440b622f782a30767103a1ba85fd87b70c4214542c981c603920af8309862605a83014513828c169a29e05270a8716e02dbc5b70ab7156c2ad46020bb612ee26104e18b930e0e2fc85ba01af11e21ae82d3821703da1bc40f50b0207be1e0c14c8778⟩,
⟨3077,0x1bab0bf03f810007a037015c06e01f,4,0x77c08f41228be1⟩,
⟨3078,0x6f5f757b7f188040418207a037015c06e01f,13,0x39909f60e101a8054617bc1f7c3f20b15180a17e05010a16⟩,
⟨3079,0x4001fe0f3070030417c0bc05c028013c040,4,0x16dc2ad45ca83dc⟩,
⟨3080,0x1bd705b02000f205802b80f806e016,8,0x33c0d201cc838406a017384a48a02⟩,
⟨3081,0x6f5f539a6dcbb651c58626612587042000f907b03d01c00bc05c02c815a0a004e826410e08003d01e00c205e02c015c038005,27,0x54830804cd0aee12d05fd852f0b261bac10a05ca0b9219b83a00a3e169a2a1c52c8b7116e02dbc55c0ab7156c25dc4e186ba⟩,
⟨3076,0x37afb7fd20668b2eb9471900b0c38010007b03d01820b805902b408003701700b003e005,14,0x2bb86a618080f642c5870717e4085c0f686f103d42c081ef88f1⟩,
⟨3081,0x1bd7dbfea734db976ca38b0c4961c108003d81e80e005e02e016c0b2056828013a09904382000f406102f01600ae03e01b807002c005,4,0x18122f7860407b7⟩,
⟨3082,0x1b7f0fc04001ec0f405c01840b2057,4,0x17bc172427d8515⟩,
⟨3077,0xdebeeaf6ffa9cd36e5db28e2c30e084001e60e006082e015a0a004e826410e08003d01b80c205702000dc03e005,32,0x18121ee80fa8c0704aa30144e18a16049206bc29782140cdc2a1c3d401ed0de207a858103df14b22dbc55b06ba0e0e09106050b4d16e02adc4328864⟩,
⟨3079,0x32ed94716186603200b80580280132094046021c030010,5,0x5ff038c053c3080577⟩,
⟨3077,0xdebeeaf6ffac8d36e5db28e3201880b0c3820f307003041700ad050027413208703d01b80ae04001b807c022005,48,0x17c215344250b43171e2e602d705b102e605c426284cd04a205746028c0a048815184e18865170a2e4c6030b58169a2dc055b8b3c16e22ae03a087400a5e08503370a870f5021900f686f103d42c081ef8a5916de2ad835d0707⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a17 : List (Nat × Nat) := [(2884,0xdebeeaf6ffb2419003a80d6055),(2932,0xdbfe90334597508c030417205701700b002c005),(2943,0x6f5f757a9cd36e90339f976ca38c405860c105d02e014009d04381e80dc05802000e005c02c00f806402c005),(2954,0x334597508c027412a03801b807c022005),(2971,0x37afbabdbfea734dba40cd165d728e3201880b0c1ec0f407503041740b2045021c0f406e02b810006e02e016007c032005),(2998,0x1bd7dbfeb234dba40cd165d728e3201880b0c2000f607a03a81c80c105d02c815808a04381e80d8057025010006e02e016007c030005),(3012,0x133092c2900c803d01a00b00570280124010005),(3067,0xd4e69b44cc24b0a403200f406802c015c022005),(3068,0x6642000ea06082f01740b80500244114040),(3071,0x33459750cc03601700a004e824410e018),(3076,0x37afb7fd20668b2eb9471900b0c38010007b03d01820b805902b408003701700b003e005),(3077,0xdebeeaf6ffac8d36e5db28e3201880b0c3820f307003041700ad050027413208703d01b80ae04001b807c022005),(3078,0x6f5f757b7f188040418207a037015c06e01f),(3079,0x32ed94716186603200b80580280132094046021c030010),(3080,0x1bd705b02000f205802b80f806e016),(3082,0x1b7f0fc04001ec0f405c01840b2057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := Q7RupNew.carry 6 s16 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : Q7RupNew.checkCarry 6 s16 p17 a17 = true := by decide +kernel
def p18 : List Q7RupNew.Step := [
⟨2971,0xdebeeaf6ffac8d36e9033459471900c405860f3075030417408a04381e80dc06c02b812808003701700b003e005,66,0x4250b8f0b5c05c02668be10b6203942e685b2008e14745cc035f17da1c443858b18180a301c29782140cdc1d003a08b3c147c2d345270a8716b029645b88b7016de2ae055b8ab618082ed860306ba0b4e2e6c5ba0bf2035e23c44c20a0f0ae4219043287a8170a2e4c2c58707042e07b437881ea16040f7c58e84ea⟩,
⟨2998,0x6dff539a6dcfe673c64024b0cc05201ec0f406082dc1640a004c825010e07a02b80d8022005,24,0xb941f805a58bde0b622db81670593059a2a805fd87af0b880ddc28a86140c2617f40e581c606fa1ea80f10621⟩,
⟨3076,0x1bab0bf04041820bf03d01b80ae01f,6,0x1df024517c217e03e703d2⟩,
⟨3077,0x6eac33217e07b03d01820bc05b82c815a0a004a021c0f406e02b810006c01f,14,0x1ec874018082fbc55b8a8715402dc05b78b6e149c293452607aa⟩,
⟨2998,0xdebeeaf6ffa9cd36e7f339f976ca38c805860f607a030416e0b2056828013a09904381e80dc05702000d803e005,14,0x2bb8610176c071860286210d7407884bb8a1616040f7c38387aa⟩,
⟨3077,0x1bd7dd5ea734dba40cfe673f2ed9471880b0c1820ba05c028013a091044821c0f406e02b810005c02c00f806402c005,7,0x2dfc0ed01d50f5e17103090611⟩,
⟨3078,0x19fcce783d01780b805b82c81600ad04a022010e028,7,0x2dbc53b8a870574189c39d85c4⟩,
⟨2943,0x1bd7dd5edff53831016183041740a004c01ac0ae04001b00a403e016,55,0x30043dd07e417bc2e240fa81e009b213600460b7f03aa01084788a1605ba0b9417702ef10ca1ea04500b2109ec15a02c5831800021c1c10b81ed0de207a858103df0f540df05a0804b0b4e176458c8b7616462eb83bc0b1d00d0036427505b60ade21801d402ea⟩,
⟨3076,0xdebeeaf539a6dd20673f2ed9471880b0c1ec0c105d02dc1640ad050027412208703d01b80ae04001b00b805802800f806402c005,20,0x18080f645f78ab715402dc05b70a7814ec0ae860286a6142c1c1c3d5073b0c4e17103c182f5⟩,
⟨2998,0x1bd7dd5edff5383201880b0c1820ba05682800d605702000d803e016,64,0x16e02adc5a683d90b921f745ef054603c0077c28a808d007e055c2bb8757180817105bf804b0b4e2ed83c182f511e20b7417282ee05de219043287a811402c8427b05680b160c600008b230e0e085c0f686f103d42c081ef85d916321ea81be0b4116ec2eb81d402ea0ef02c7403400d909d416d82b78860⟩,
⟨2943,0xdebeeaf6ffa9c1900c405860c105d02800d605702000d803e016,50,0x5c106210d742dfc30a875b07b02ad45b70aa017de1e383c18299176c0b7417288650f501ddc27b05680b160c600008b230e0e085c0f686f103d42c081ef85d916321ea81be0b4116ec2eb81d402ea0ef02c7403400d909d416d82b78860⟩,
⟨2943,0x6f5f757b7fd4e0c806202c306082e80d605702000d803e016,35,0x23401f804b03be169c2a305770dba1c1434d027916fe23c459187780b16085c0f686f103d42c081ef8b1d00d0036427505b60ade21802ec8b1916ec2eb81d402ea⟩,
⟨2943,0x37afbabdbfeb2064031016183a81820ba035815c08001f,63,0x1d001ec0b82150c2ad45b70aa017de1ee835d06dd1712169c0d581bd0378069c0df0b7f0f540df05cd8707042e07b437881ea16040f7c50b02dd05ca0bb417702ef05d8219043287a811402c845a084f60ad0162c2ec8b1916ec0c600008b23175c2e4c3bc0b1d00d0036427505b60ade21801d402ea⟩,
⟨2971,0x17c03e81e40d6041,2,0x1af8bc3⟩,
⟨2998,0x6eaf6ff9a20be04001820ba050027411406b02b810403e017,23,0x2e6c5d40b9611161ae8373037d0b4e06bc0d381be163a01a006c84ea0b6c15bc430024917020fe01140707⟩,
⟨3011,0xdd5e68b2ea27113304602000f305e02e814008a03e01e40ae04100f807002c005,11,0x5fc02585a7175013ec11c088b0a8e09245c08352⟩,
⟨3076,0x334597508c02600f2057020807c02c005,6,0xbf81e0009607402d38352⟩,
⟨3011,0x37afbabd200c806202c308003cc1d40c105d02e014009d04501e40d6057020807c02c005,46,0x55a872516dc2d085ca854616f62ea03108c040f742fb811e07b706fa2f0c42c0b9b11e227bc5078a1605ba0b94176857210c8219443307a80ef02c7403404ea09ec15a02c585d916320364000824917020fe01140707⟩,
⟨3077,0x1bd7dd5e90064031016184001e60ea06082e81700a004e826411408703e01ac08201f,39,0x1c9455a8b4216dc2dec5ca87ba172e188411e07b706fa222c2a30ba810b027bc50b02dd05ca0bb42b9086410ca21983d40778163a01a006c84ea0b16176458c824917020fe01140707⟩,
⟨3081,0x1bd7dd58c402000f3070030414009d04a01f40d605702080f803e016,23,0x2db852c0b95042c08283dd052f03301edc5cb8b99048808e04458546120a283c50b024917020fe01140707⟩,
⟨2966,0x36fe10007983841700a004c825010e078,10,0x5288b7303922d402fe06f017da2e585ef01e2⟩,
⟨3077,0x1bd7dd5edff4803201880b0c1d40c105d02e014009d04c822810e078035815c08201f,16,0x4780df4604888b172c301435d05b60ade21805db0b9f07f0176458c8a0f⟩,
⟨2998,0x6f5f757b7fd640c806202c307503041740a004e81ac0ae01f,63,0x2e34385852f0a822c445b80b4d0d5c15182e487af0aee077c28a8043007e0008002817f0118075c02581d00b4e30145ef0bc316e82ed84788984141e0b74172886410ca2e144500b2109ec15a02c585d916322dd818c000116462eb85c98778163a01a006c84ea0b6c15bc43003a805d42e7c1fc0b7f⟩,
⟨3011,0x1bd7dbfea734db9a2cbae51c6202c308003d81e80b80500270130057020807c02c005,29,0xb1316e415045a786ae0a5e15182e487af0aee03740ef8515008600fc0010bde02fe02300eb8c040b4e23c447f058b0430013010e8217⟩,
⟨3077,0x37562670db06602fc0f606c03041700b2050026410e07a037015c08201f,13,0x3bc070a09145f087ba0d8c17f40e5062104781edc1be81e2⟩,
⟨3081,0xdd587f02000f305e01840ba01d,3,0x2df4113852f⟩,
⟨3077,0x6f5f757b7fd646a6c1c20c105c028013809904381e00d6057020807c03a005,37,0xb9800922d0c06e8b991812151c6028a5016b02a805b90b6f16dc0d985a78b4c16961bc05cb0bed17bc23f85078a1605dc0bbc43287a80b6c15bc4300b9f07f00860026021d⟩,
⟨3083,0x37afbabd640c8058610007983a81820ba050027013208003e01ac0c205e02e0160082020,51,0x290c5f50b4202a428f05b78b6e16b02d5c5a18b980c201334024810a0aee094006e8bc711fc270c4f782ed05dc2e144500b2109ec15a02c5831800020fe00260b230ef0087410b8b1d00d0036427505d916322dd85d70b9307500ba83d70858⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a18 : List (Nat × Nat) := [(2943,0x37afbabdbfeb2064031016183a81820ba035815c08001f),(2966,0x36fe10007983841700a004c825010e078),(2971,0x17c03e81e40d6041),(2998,0x6f5f757b7fd640c806202c307503041740a004e81ac0ae01f),(3011,0x1bd7dbfea734db9a2cbae51c6202c308003d81e80b80500270130057020807c02c005),(3076,0x334597508c02600f2057020807c02c005),(3077,0x6f5f757b7fd646a6c1c20c105c028013809904381e00d6057020807c03a005),(3078,0x19fcce783d01780b805b82c81600ad04a022010e028),(3081,0xdd587f02000f305e01840ba01d),(3083,0x37afbabd640c8058610007983a81820ba050027013208003e01ac0c205e02e0160082020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := Q7RupNew.carry 6 s17 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : Q7RupNew.checkCarry 6 s17 p18 a18 = true := by decide +kernel
def p19 : List Q7RupNew.Step := [
⟨3084,0x1bd717302d80f206102b810403e016,5,0xc0804780df027d83e1⟩,
⟨3083,0x37afbabd640c8058610007983a81c20c105d02e014009c04c81e40d606102b810403e016,42,0x5f787ba072a30305500b6e16ae30246058bfd07c213ec2ae0244142c21943d40b4109ec15a02c5831800022c8c3bc0218042e2c7403400d909d4176458c8b76175c2e4c1d402ea0f5c21605cd8a0f⟩,
⟨3085,0x21a08003fc1fa0fa07b03d01d40e607083041740b805b82c8140096045021c0f806e,20,0x16de2d6055b05e50e4a1e303c105a01486211831585ed0bd81b185ae8b3315401eb82f807ba⟩,
⟨3054,0x37afbabdbfeb206402c307503841820ba050027013206b02b810403e016,63,0x12406e8b980a5e2d0c5be8b5716dc30345f7062104781edc1be854718161eb842c0b9b180a23f85078a1605dc15d8432086510cc1ea05c288a0164213d82b4058b063000045cf83f80430013010e821716e8176458c8b230ef02dd85d70b9307500ba858e806801b213a82db056f10c00b9416e88f1⟩,
⟨2882,0x34819cf1900b0c2e00c105881ac0c2041,14,0x3c1829917d42d0816e82e505da0bb803400d90b16176458c83f8⟩,
⟨3011,0x6f5f757b7fd640c806202c307503041740a0035815c03e016,51,0x2e6411388580f5c1c945a10ab516dc2e543dd0b9704781edc1be888b0a8c2fb85e18b7411e227bc5078a1605ba0b94432086511402c84591877804922e7c1fc0b7f042e2ed858e806801b213a82db056f10c0176458c8b76175c2e4c1d402ea⟩,
⟨2998,0x37afbabdbfeb2064031016183a81820ba05001ac0ae01f,61,0xab516dc1c943dd0c0d0f5c2ff442c03e1173630145a1088b0a8e1b981be037d0b4e06bc0d381be1786085c5db09ef141e2858177057610c8219443307a8170a22805908b4109ec15a02c585d916322dd818c000116462eb85c98778163a01a006c84ea0b6c15bc43003a805d42e7c1fc0b7f⟩,
⟨3011,0xcd165d728e2c308c03841820a102b810403e005,13,0x3f0118075c0d3804c0aee169c10b86a00dc41c142c58279⟩,
⟨2943,0x1bd7dd5edff5903201880b0c1d40c105d01ac0ae01f,45,0x51e16862df45cc8c0916ae2c0c5b70b95042e2e5c5f9023c06fa222c2a30bc307d80fb45db0b9f07f02dfc12488f1141e285827684f016461de058e806801b213a82db056f10c0176458c8b76175c2e4c1d402ea⟩,
⟨2998,0x334597518804601820a104f815c082005,15,0x77c0bf81d7035201301be85a7042e222c2a306df0e081c4c13c83f8⟩,
⟨3011,0x334597508c02600c205701c008002c014,3,0x77c0bf85a7⟩,
⟨3050,0x36ffa9cd3684001ec0f405c028013209604381840b2057,10,0x52801ca16e418505a787af1814113828a81e2⟩,
⟨3054,0x12508681ec0da05f02e81700b7059028013e09c049022810e01e,8,0xc0008c03630bab154029785290623⟩,
⟨3077,0x1babcd105f02000f606d03041740b705902c014009f04e0248114087035818408201e,16,0x1732089c42c07ae0e4a2ad45b70bee042e2c7403400d917020fe038b87aa⟩,
⟨3083,0x1bd7dd5edff591a9b0ff07e03dc1cc0e504001d40df05f02e015c0ad04f82740fa06b030815c082037,38,0x23588530f1019b02d0045a17301c7c2f685f00b9411ec2978b9d17bc2e641f10b9b141e285817702ec09e015d8432086510cc0c605d70b930ef02c7403400d909d416d82b78860⟩,
⟨3083,0x37afbabdbfeb2064031016183a81c00c105d01ac0ae041,75,0x2a1c3a086c00bca2df442c0c0b046008cc52186000c561b185a68b5815a82d745998acd154029785b80b6f16dc2adc55b0ab50e4a1c1c60287aa0e2e188c3db837d1684222c2a309ef141e13c0432086510cc1ea05c288a0164213d82b4058b063000045cf83f8176c17685bf85d916322dd85918bae17261de01d402ea163a01a006c84ea0b6c15bc43008f1⟩,
⟨2939,0x3757a4019005f82000f307503841820b7050027410e06b02b810406e01e,24,0x16f62fa442c03e9173a0b7417282ed0ae4219043288660f501de03118be116361c5c2ed0b19163a01a006c84ea⟩,
⟨2939,0x6f5f757a401900b0c2000f307503841820b805b828013a087035815c08201e,23,0x2ad43928b6e16842a802a38bef06fa2dec38389ef142c21943d4077807f01c5c2ed0b19163a01a006c84ea⟩,
⟨3049,0x1bd7dd5e9006402c308003d81b40c105d02dc1640a004e0248114087035818408201e,11,0x30145a109ef141e1de02ec85da16322c7403400d9⟩,
⟨2939,0x6f5f757b7fd200c805860ea07083041740b805b828011406b02b810403c005,46,0xbf85a7037813605f68b8907d009a81c00385173a0d3c1be854717d22d2c5b7004c17dc085c5bd8be116361c5c4788a1609e021943d404f60ad0162c2ec80010bb42c6458e806801b213a82db056f10c02e045cf83f8⟩,
⟨3049,0x2f807d035818408201d,2,0x5cc8227⟩,
⟨3054,0x6eaf591a9b0fe04702000f305e02700f806101e008003a005,6,0x248b9801ba2d0c604804c⟩,
⟨3077,0xdd585f81fc06b030815c082037,3,0xf8c5ce8be1⟩,
⟨2882,0x37afbabdbfe9006402c307503841820ba05c028011406b02b810403c005,38,0x5f48858042e1eb83838725156a2db85ae85ec0e341c902f80c051684151c1be07b716f627bc5078a1610ca21985a087780bb2176858c8b1d00d0036427505b60ade21805cf83f8⟩,
⟨2932,0xdbfe90334597517304601820b902b80b8058005,6,0xd485a706f82dd037307aa⟩,
⟨2882,0x1bd7dd5edff5903201880b0c1d40c105d01ac0ae041,27,0x2d086058bb6063017685bf8b740bb22c645a08b230ef02dd85d70b9307500ba858e806801b213a82db056f10c00b9416e88f1⟩,
⟨2939,0x3fc1f40f6070830417c0b8050027c132096043810003c018,16,0x38c17ec1b3023307b8298855a8a4c16e42db85b08b5d0bd81f7c39205f0⟩,
⟨2975,0xdd5edfc1e60e106082f41700a004c821c10207f,6,0x2e68858172c1eb81b305f8⟩,
⟨2998,0x1babdbf89982fc0f3070830417c0b8050027c13209604381e80ec06e02f010003c018,27,0x8cc38f061e107a17505a185cd17da2d345ac0a5e16e02dbc5b70ab7156c2ad41ee0b9f0bf014c05f08b7b10ca219858103df⟩,
⟨3083,0x1babdbfe6884cc17e07083041700a004f821c0d605702000dc03c017,18,0x5c4871a07a42ed82d381bd037806a40df02ee05de2c7403400d909d416d82b78860⟩,
⟨2998,0x1babdbf89982fc0fe07083041700a004f826410e076035817808001e,10,0x1e90b89176c0bb817785b60ade21800f10620⟩,
⟨3085,0x6eac2000f307083781a00cd05e02800f8060,7,0x2c4c5b9054316b620e05a18858⟩,
⟨3086,0x1bd7dd5edfc1fc0f307083781a00cd06082e016c0a004c821c0f407603701b00c004d01f00dc03a016,15,0x6781a98348075e088810f05e8181a2e7c2fc03c01292283c50b0be1⟩,
⟨3087,0xdd5edfc3c01c00be04001e60e106f03401820be05c028013208703f81e80d8040,10,0x1d888580a5e2e7c3d703bb0a860f704ea03df⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a19 : List (Nat × Nat) := [(2882,0x1bd7dd5edff5903201880b0c1d40c105d01ac0ae041),(2932,0xdbfe90334597517304601820b902b80b8058005),(2939,0x3fc1f40f6070830417c0b8050027c132096043810003c018),(2943,0x1bd7dd5edff5903201880b0c1d40c105d01ac0ae01f),(2975,0xdd5edfc1e60e106082f41700a004c821c10207f),(2998,0x1babdbf89982fc0fe07083041700a004f826410e076035817808001e),(3011,0x334597508c02600c205701c008002c014),(3049,0x2f807d035818408201d),(3050,0x36ffa9cd3684001ec0f405c028013209604381840b2057),(3054,0x6eaf591a9b0fe04702000f305e02700f806101e008003a005),(3077,0xdd585f81fc06b030815c082037),(3083,0x1babdbfe6884cc17e07083041700a004f821c0d605702000dc03c017),(3084,0x1bd717302d80f206102b810403e016),(3085,0x6eac2000f307083781a00cd05e02800f8060),(3086,0x1bd7dd5edfc1fc0f307083781a00cd06082e016c0a004c821c0f407603701b00c004d01f00dc03a016),(3087,0xdd5edfc3c01c00be04001e60e106f03401820be05c028013208703f81e80d8040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := Q7RupNew.carry 6 s18 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : Q7RupNew.checkCarry 6 s18 p19 a19 = true := by decide +kernel
def p20 : List Q7RupNew.Step := [
⟨2998,0x1bd7dd5edff591a9b07f03841820b805b028013e09904381ac0ae04001b807803a016,42,0x1af839906a021605ef07de0fba17e06078b0f156a2db852f023307a43038417061e0ba817805c78497093e136029f0bb6070a2f845010a0f142c0bb417702ef0b6c15bc4300b0213a80f7c3db8620⟩,
⟨2939,0xdebeeaf6ffac8d4d83841820b805b028013e09904381ac0ae04001b807803a016,10,0x5bd871a176c18800f1086510cc16d82b78860⟩,
⟨2998,0x19fece7e5db28e2c308c03fc1f40f607503841820ba05c028013e098045010007002c00e806402c005,22,0x460156008415dc30a86a80eb629103c283dc07b62ad45b78b6e16bc2d742f607df0e341c902f8004c⟩,
⟨3086,0x1a40ce7e5db28e2c30e004602000c105f02e014009802000e005c02c00e806402c005,14,0x460156008415dc30a86a80eb61e0c14c878507b80f6c3bb804c⟩,
⟨3087,0x67fb39e1a805c02c01580a60520220058028,2,0x30a82ba⟩,
⟨3088,0x1b7f0fc04001ec0f405c01640ae019,4,0x17bc17240f00515⟩,
⟨3086,0x1bd7dbfeb20586100075030417c0ba050027c13006b02b8100070016,64,0x14881a983540ba70c342e342bb80050190055807b01ef011c05fc6080a3e169a2dc45b80b6f15702adc55b0c0e130821904328b8511402c8427b05680b160c600008b7416820b9416e88f10098085c10206f103d42c081ef8b230ef0169c2ec8b1916ec2eb85c983a805d42c7403400d909d416d82b78860⟩,
⟨3089,0xdebeeaf6fe10107f038418207a03b01b80ae038,12,0x6be0e6426c085817bc14c03ef07dd0bf0280850b0be1⟩,
⟨943,0x5f00fa07a03a01b00b803c,2,0x2f403af⟩,
⟨2939,0x6f5f757b7fd640b0c1d40e106082e816c0a0035815c08001e,78,0x1d78c0d105c17500f78785171e125c0bf829906900d1c24f84d80f0606785c486fb0e2a0f486070c11070a2f845db01d60b4e2dec605837c0f6e25245078a1605da0bb8177886510cc2e144500b210eee13d82b4058b063000045ba0b4105ca0b74478804c042e081037881ea160417682ec8b1916ec2c8c5d70b930ef02c7403400d909d416d82b7886007500ba84ea03df⟩,
⟨2998,0xcff673c2000f907b03c41d40c105f02e81700b7059028011408702000e4058019,17,0x76f057e1d703130a4414ec18545b78b6e0f0a0da85508aa018022fbc0eb01d5⟩,
⟨2998,0x37afb7fd640b0c2000f907883a81820ba05b828013e098035815c080020,59,0x1dbc15f875c0c4c291053b061516de2db8021078506d42a84550008f18022fbc0dd81a9181c2ed82d388650f501ddc27b05680b160c600008b7416820b9416e88f10098085c10206f103d42c081ef85d916322dd85918bae17261de058e806801b213a82db056f10c00ea01750717⟩,
⟨2975,0x37afbabdbfeb206402c307503841820ba05b828013e07d03a01ac0ae040,55,0x2dc055b8b4d07b82fb45cf8bb60b622f782da05cd17c22c6c0f785f8075e0ecc50782ed05de13d82b4058b063000045ba0b4116461de017282dd11e21c5c2f4021e042e081037881ea16040f7c58e806801b213a82db056f10c0176458c8b76175c2e4c1d402ea⟩,
⟨2998,0x6dfc1e60e106082f81700a004c821c0f0040,9,0xab707b82dc01b30b4d172c2fb43ee8bde⟩,
⟨2975,0x1bd7dd5edff59032016183a81c20c105d02dc14009f03e81ac0ae040,59,0xf6c3c68ab50b6229105b78b6e0b681e145508aa00a6030045f781bd037806a460705a7176c2f8458d87dd17bc0d7c1a98b9f142c0bb817788650f5013d82b4058b063000045ba05d916322d04591877816ec2eb85c983a805d42c7403400d909d416d82b7886005ca0b744788717⟩,
⟨2939,0x6f5f757b7fd640c805860ea07083041740a0035815c08001e,75,0x11c05c785b101ca1c783c60049046629105cc052f0c0018ac5a185e516fa1b185ac0aa014bc2dbc5b70ab6156a0f703ef07ae10b02e7c38b862316f6261017682ec10c8219443307a8170a228059084f60ad0162c18c000116e82d04591877805ca0b74478821704081bc40f50b0207be176858e806801b213a82db056f10c0176458c8b76175c2e4c1d402ea⟩,
⟨2975,0x37afbabdbfea734dba40ce784001e60e006082f81780b805b828013809604381e80d806102000b803a005,37,0x440f5e024c40e85930b9417245ef035f059001381d785c4043c1e0c5d506270c560acc60486c6169a2d605500b7016de2db855b8ab6156a0f70600891c141e219043287a8⟩,
⟨2975,0x37afbabdbfea734dba40ce78c802000f3070030417c0b805b828013e08703d01b00c204001700b003a005,30,0x53f078d0f2c2dc05f085b1154415342a486c6076218ac30e82270f06216014c87ae0f0a0eec5cf8623141e21943d402040de207a858103df⟩,
⟨2998,0xdd5e90339e3200be04001f40f606082f817a0b805001e80d806102000b805801d,19,0x2db855a8b5d07b417b43c6879617c216c42a685490762089c3c1885805321eb83c283bb⟩,
⟨2975,0x6f5f757b7fd4e69b7481976ca38c8058610007983a81c00c105f02e81700a004f822810e07a03601840ae04001700b003a005,67,0x2f2c2ea0a4417d014045fd883d0f2c1dbc40e85930e3e1a2036705ed0b9417242f60be10b622f782a6854906be0ec41d7821e0bd02ea86050c09147c2d3457c8b5816ba2b045380b7116e02dbc5b70ab8156e2ad855a83dc176c1edc5cf8977141e13b4277857610c821944330778163a13a800082040de207a858103df⟩,
⟨2986,0x1bab17305f81820bf04f81ac0c2057,8,0x17120e1427e037c17c21c5c38d03d2⟩,
⟨2998,0xdd5e9bb47e2eb0be04041f20c103d01b00c201d,6,0x1d8822710b01f8c5e505f8⟩,
⟨3018,0x2f808003e81ac0c201d,6,0x1d88227043c17a017682ef⟩,
⟨2939,0x1bd7dd5edff5903201880b0c1d40c105d02800d6057,56,0xa6013fc27e0be10fca21605e50bde176c17e05cf8baa0a8c2dec5078a1605da0bb817788a0164213d82b4058b063000045ba0b4116461de017282dd11e2085c10206f103d42c081ef8b420bb42dfc58e806801b213a82db056f10c0176458c8b76175c2e4c1d402ea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a20 : List (Nat × Nat) := [(943,0x5f00fa07a03a01b00b803c),(2939,0x1bd7dd5edff5903201880b0c1d40c105d02800d6057),(2998,0xdd5e9bb47e2eb0be04041f20c103d01b00c201d),(3087,0x67fb39e1a805c02c01580a60520220058028),(3088,0x1b7f0fc04001ec0f405c01640ae019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := Q7RupNew.carry 6 s19 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : Q7RupNew.checkCarry 6 s19 p20 a20 = true := by decide +kernel
def p21 : List Q7RupNew.Step := [
⟨2882,0xdebeeaf6ffac81900c405860ea06082e80d6057,74,0x5ab85e40f5c2db842c0aa0176c089c2978bef06f82f7806e81d603b00d44047803f008a077c2bb85a70a8c1a7036f87130e2409e45bd804c042e081037881ea16040f7c5a10b740bb42dfc47888fe141e0b7417282ed05de219043288660f502c845a084f60ad0162c2ec8b1916ec0c600008b23175c2e4c3bc0b1d00d0036427505b60ade21801d402ea⟩,
⟨2932,0x36ffa9cd36e5db28e2c312585202000f607a03801ac0d405c02dc1640a104f821c0f4078030815c06c005,18,0x34b85770a022fec40e85930b9417246050b4b15ee2db85500bef06fa1be03788bde⟩,
⟨2939,0x1bd7dd5edff539a6dcbb0b9858624b08003801700b6050827c0f006b030815c082005,35,0x1a5c2bb850117f620742c985ca0b9230285a58af716dc2d742f605f0180a0df03db8977142c0bbc27684ef10c8219443305b60ade218003400d90df01be43788bde⟩,
⟨2932,0x37afbabdbfeb2058624b08003a81c00ba05c02840f006b030815c08201d,66,0x522062b0f0c1b185f70aa216ae2dc05b78b6e16be2d785ae85ec0be030145ba0b7b11fc25dc50b02ef09da13bc432086510cc1ea05c288a016422d0427b05680b16176418c000116461de0114021d043421605f48a0f0df01be436605da03da07a858c8b76175c2e4c1d402ea163a01a006c84ea0b6c15bc43006f1⟩,
⟨2939,0x3fc10007f83cc1bc0be,4,0xbd817c04328866⟩,
⟨2943,0x1bab0bf03f810007a03c81b80c2057,4,0xa6013fc27e0be1⟩,
⟨2975,0xdebeeaf591a9bcd1651c6402c310e04001e60e004f825810e07c03c81840bc05702080c403a014,31,0x5fc2d381bd17c80e602bb833802d416c441e0b980bcc0884297825304aa23c44e18a0210c8219858e84ea0b16086842c05ce06a413ec1f08b57⟩,
⟨2932,0x1bd7dd5edff59032016184001d40e006002e81700a103581840ae01d,80,0xc2a18980b20a7f0aee1e4c34b8b8f178612780de0b9f14881e185f70b5716e22dbc5b70b6016bc2d745bd8b7f068409301f0835216e81a1836606f90df023c447f0964142c0b7417282ee05de2e14450077709ec15a02c585d906300004114004c1646087410d05da03da1bc40f50b020fb62c645bb085817d222f45908778163a01a006c84ea0b6c15bc43003a805d42eb85c98a0f⟩,
⟨2986,0x6b235379a2cba84602000ff07982f814009f04381840be05701c008003c014,12,0x14c408cc5b9061e0c402d845c78bc316f612780de053e⟩,
⟨2998,0x6f5f757ac8d4de68b28e32016184001fe0f307002f814009f04d826410e07c03c81840bc05702080c403a014,33,0xb6f16b028f02f30ba7107818402d88577093605cc5c7871f0d102dec5ae8b6e173e188043208660b1621601a102530a5e2e60110825509f60f8410d09c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a21 : List (Nat × Nat) := [(2882,0xdebeeaf6ffac81900c405860ea06082e80d6057),(2932,0x1bd7dd5edff59032016184001d40e006002e81700a103581840ae01d),(2939,0x3fc10007f83cc1bc0be),(2943,0x1bab0bf03f810007a03c81b80c2057),(2975,0xdebeeaf591a9bcd1651c6402c310e04001e60e004f825810e07c03c81840bc05702080c403a014),(2986,0x6b235379a2cba84602000ff07982f814009f04381840be05701c008003c014),(2998,0x6f5f757ac8d4de68b28e32016184001fe0f307002f814009f04d826410e07c03c81840bc05702080c403a014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := Q7RupNew.carry 6 s20 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : Q7RupNew.checkCarry 6 s20 p21 a21 = true := by decide +kernel
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x325fdcbf497472fd65c54b8c978f002e025000a80920120004c047008c01145d34008800f001a002c0440009010c02100038082010001f8002978900fa46148c1918122fe39f452497770006283c03d164700ee01d4039921b2432465403891c7238a2aec037006c00d401a04f5806615fa019403c8062 else (if page<2 then 0x1b800a406d00d801ac009c06a91932322463c8c680d3288250fca1e943b27d6033c06680cb0192031c06280c301825dec05f00bc017402e04f680b6016802c805800ae2fc602b005500a8014c0290051175f004a008c0508021013e0274bf297992fba59fcbe79809003e007404d801b0132025cbe697cb else 0x288050809f8141027a04ec09c8137026804c8098012e025804a809401260248048809017072e02047808e011a0230045808a011202200438086010a02100418082003d0204040007f00fc01f403e001d80f6007203d007900f001dc03b001b8035006603a8074003101cc0390071002f005a038001580de)) else (if page<4 then 0x8e06c40d781ad008a010c020803f01a206a40d381a5034248fc91e923b243e47240d1819e033806680cc0196032806480c8818e031806280c20189030e06080c0017e02f805e80bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014a0290053c0a68146 else (if page<5 then 0x249a087010d0218042c08541090210041c08301050208040c0810101020003fe07f40fd81f903ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e981d1039e07340e5171b039007180e201c2038006fc9259249248e462c8c49187037806e8b8481b8036c06d002481b3 else 0x5280a48148028e05180a28c078288050c0a10141028104fc09f013d027804ec09d0139027004dc09b0135026804cc099012f825d04b6096412b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c2fe608a8114022604480888110021f24aa494c928924f))) else (if page<9 then (if page<7 then 0x9e013402582f405e24a7c94e929b25324a5c17982ef24de49b4922924324820bb417502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab05788afb15de0aa015302a405440a8014f029c05340a6014b17d7 else (if page<8 then 0x265e4cb4c08833c06740ce019b033406646064198032f06460cb4195832906420c7c18e831b06320c5818a031206220c38186830a06120c1ca259449288e5114a21830526564ca4993932525464a84181927924be497492d925924ae601cbaa976d2e7e0c00ba4978705fc591402982fd05f60be417b8051 else 0x7500e981d203a207400e781ce039a07322ebc5a78396071e0e501c9039007185ffc1c50388070c0e101c103812c962ec45ba837e06fa0dec1bc837706ea0dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033f266e4cd49999331)) else (if page<10 then 0x81c10302050408080e1014201840107fa0ff81fd83f907ee0fd01f903f007dc0fb01f503e807c80f881f003de07b80f681ec03d607a80f401e703cc07940f249a0933f267a4cec99c83c7250a4a0c940927f24fa49ec15583d3078a0f08c1083c0077c5ff41de03ba07700ed81da03b207620ebc1d683ab else (if page<11 then 0x8dc5f9c02a9739176a11a8234046608c81188230178508bc117022d045808ac1150229045130261138226044a2dd25f1c224044608881108220043e2fa610f421d8439086e10d02190430174e2d34217842c085410a0213042408445d44210041e0838106820c0417254a49dc93a927324e210502090410 else 0x9cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b6096812c825804ae095812a825404a609481288250049e0938126824c04960928592424984902c6a1238246048a09101218242048209005fec23f17f12e5e11f023d047808ec11d02390470)))) else (if page<18 then (if page<15 then (if page<13 then 0xaa015382a585490a8e15142a605430a8214fc29e053a0a7014d829a04f50a621fdc297852d0a5614a42939391271e4e349c593890a48146428b85230a42147c28a85130a221434287850b0a12141828285020a025214a419451289e513427f936326c24d7c9ae935b26b213f027984f009dc13b027504e8 else (if page<14 then 0x177e14cc632860729be5374a6d94d929ae181030106000bfc60042d485a60b4816882d0059e0b3816682cc05960b2a164c2c8858e0b1816282c405860b08160860d8b89035615f82be057a0af015d82ba180d0ae415c02b7056c0ad41604615981f0ad0159c2b285630ac2157c2ae855b0ab015582aa0552 else 0xca41940327064c0c94192032305cd0c88172c32106400c7c18f031d05c90c70171c31b06340b8a18c82e184b920823c1c75e80571e123b84317950129fe53f4a7d94f90c5818a831406260c4816f431105bb0c40187830e061a0c30098413186170b6a18542d984fb0b7e16c43050325064e16bc2d68b87)) else (if page<16 then 0xe041c00bec86fe0d421a7c37e06fa0df01bd837a06f20de01bb837617df0dd61ba437386e530061a6c34886990d1e17442e7868d0d2c1a50349068b0d101a1ca8595092a0e5414a8186850d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b0654 else (if page<17 then 0xec01d7cbc685d70eb81d683ac05d50eac1d502e987520d561d403a7952b2a52546ca8c95172e7a1d303a507480e8c1aa435387440e841d0039f073c0d4a1ce835187380e6e1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c5cecc058704 else 0x2fde1f183e207c20f805fb4b9987be16e244fc88487bd22f611b43dd07b80f6e1ed03d907b02ff25e443d707ac0f541ea03d307a50f441e803cf079c0f341e603cb07940f1c1e303c507880f0c1e103c107802c9a1df83be077a0ef05c4c3bb87740d5e1dc83b8076e0d5a1db03b50769243a1d983b20762))) else (if page<21 then (if page<19 then 0x1088210842007f5107e20f441d8839106c20d44198831105e20b44158829104c20904110820103c207040d0818102c20504090810101c203040507f310102018402080310021ffc3fe98050ff41fe03f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e41737 else (if page<20 then 0x118a230c46008be117822e845c08b6116a22cc45888af115822a845408a611482288450089e1138226844c089611282248448088e1118222844408862ed222147af8882110021f843e087a10f021d843a087210e221ac434886710ca218c430885e10b8216842c085610a82148428084e109821284240846 else 0x125c5ca4b8f892d125424a049309241244248048f091c274e4e945818918122c24504890910121c24304850908120c2410481091b120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e970f2e625c9446c08d611a8234846808ce178223304650f6111b623242ec88c7)) else (if page<22 then 0x13c64abc95692ab25524a9c4f38ed71d6a266c4cc0996132826484c8098e13185fd44c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930 else (if page<23 then 0x142c28505090a1010da28305050a08140c28105010a0010de26ec4ff09b92d0a27f04fd16ff136e27e04da89b3302a5f544fb09b1252a3e8477a8ed913e65554aa995512a9e55344f889ab0d721adc4d496890d6a269c4f709a50a3a146c4d189e81342267c3048eb31afa30b44f2953f2a7a54eca9c9537 else 0x2fc229f853e8a7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297c52e0a5a14b0295852a0a5214a029385260a4a148c29105210a40147c28f051d162f138a580c51c0a361386270451a09bf146426f45180a2f2b965574aad95592aae28b05158a28144c28905110a20143c287050d0a18))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0x159a1af435d8acb15922bf856385b90b6e2b0457c0abf157a410c9cb939527262bd4aef95dd2bb65764aeb8af727364e6427b934b26924d1c9a2934309f24ea455c8ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8f15182a285440a8615082a08540181b else (if page<26 then 0x168c2d105a10b40167e2cf059d0b38166c2cd05990b30165c2cb059516332c865a0c2f083e72c7e58e431885df15be17742ed8b28164e2c905910b20163c2c7058d0b18135a267458a0b1216202c385860b0a15ba2c2056d8ad9160c2b5c56a8b0415a627d49d193a1273e307458095e92bce5794af195e1 else 0x17482ea45d10ba0173c2e745cd16f52f7a5edc85f8b99172c2e505c90b90171c2e30bed972d17162e105c10b8016fc2df05bd06c12c5658b45bc06bf0c22183c5b9139d16de57fcafe95fb2bda57ac4d789cd139627244e38b6c16d62da05b30b6416c42d805af0b5c16b42d605ab0b5516a42d405a50b48)) else (if page<28 then 0x186430c06170bfb185030985fc861300ba30906110c2017ee5c845fa93e927ce4f949f193e117e22fbc5f60bea17d02f985f20be217c25f0cbc08bdc17b42f605eb0bd417a42f4485897c517982f285e416fb178c2f105e116872c625d0cbe4963d22662f3cb0093ad27562ee85dc0bb60f261e445d60baa else (if page<29 then 0x192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c2e9e017c0008c6a18d0319863006b30d62317862e0c0918b4316062b0c5418a431406270c4c2c8258dcb7c8c07189430146240c4618883108620170500b6300c61f0c01187830e85ff8c38186c30d002c8bfd else 0x19e833c86780cee19d833a86740ce619c8338c6708cdf19ba336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb60bd230442f385e50bc6303c0308c0d181632d4a6a948d29165224a439757196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94))) else (if page<33 then (if page<31 then 0x2a6a54cca98952f2a5a35a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1f1a3a346c68c8d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf6 else (if page<32 then 0x1b9237186e20dc21b8036f86de0dba1b7236dc6da8db31b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c606cf1b1636246c386cd0d961b243638d851b0436006bf0d791aec35d46b90d701ade5454a8995112a1e54344ea89d313a2273c60c8c17182a304cb1d8d6d else 0x1c8839087200e3e1c7838e871c0e361c685d147190e301c5c38b07150e281c4c3890b958e221c40387870e0e1a1c30385870a0e121c22383c7068e0a1c10381c7028e031c0237fc6fe8dfb1bf237d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba0373c6e68dcb)) else (if page<34 then 0x1d7c17ec2d58eb81d6c18342e08eb01d5c3ab47558ea91d4e3a907510ea01d3a3a6c74f0e991d2c3a507490e901d1c3a3036b8e8b1d123a1c36a86d30da23a0c7428e81158a2b3c73d8e781cee39d07390e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e46 else (if page<35 then 0x1e883d087a00f3e1e783ce879c0f361e683cc87980f2e17e635ec79605f71e543ca07930f241e443bb42fc869d1e4017d478f0f1c1dd63c687748f180bde3c5878a0f121e203c387868ee71e1617b477285f30be23c1077185eb1dbc3b7076d06c50d863b507690ed01d9c3b307650ec91d8e3b147610ec0 else 0x1f883f087e00fbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887ce16f71f341b8c7cc0f961eba3e507c905fd1f203e3877d8f8c1eb63e283708f881f0c3e107ac86df1f043e007bf0f7c1ef43de07bb0f741ee43dc07ab8f551edc1b747a886db1df23bdc36c8f4e1e9a3d287a40f46)))) else (if page<42 then (if page<39 then (if page<37 then 0x20904118822103e207840e881c1036206840c8818102e205840a8814102620484088810101e203a406c80c9017202a404c808100e201840288041006200840088000ffe1ff83fe87fc0ff71fea3fcc7f88fef1fda3fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc6 else (if page<38 then 0x1ece3d944ed8f63216e43404ec90b5219c42cc4eb9681215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d8efd20b2415c82a905220a04138826104a else 0x1ed63da4572912b22702b8c8949136224e2b8473895d52ba65744ae795cd2244448088f111c2234446088b911422244440887110c22144410881110021fc43f087d10f821ec43d04f090c721e4431487810c321dc43b087510e821cc439087110e021bc437086d09df21b0435885e90d413ba42ec86910b9)) else (if page<40 then 0x238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588bc117422e445c08b70f6d22d8433486590c922d445a08b3116422c445808af115c22b445608ab115422a43c0c5798f011dfe45408a7114c229445208a3114422842bb4898913c15d644bc89d112d else (if page<41 then 0x251c4a309451288250c49a8934126624c849889301238246c48d09191230245c48b09151228244c48909111220242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c2 else 0x26a44d409a7134c26444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac09491290))) else (if page<45 then (if page<43 then 0x28205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909ab1354 else (if page<44 then 0x296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a1452287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a1412 else 0x2b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5528aa415462a885508aa015262a485488a90151e2a3853d8a7a14f229e053b8a7614ea29d05398a7214e229c05348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6)) else (if page<47 then (if page<46 then 0x2cc45980b2f165c2cb45960b2b16542ca45940b2716282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c57e0afb15f42be457c0af715c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac91590 else 0x2e2c5c08b7e16052dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b45167c2cf459e0b3b16742ce459c0b37166c2cd459a0b331664) else (if page<48 then 0x2e3a5d74b79970b22fa44d48838f9f1dde39fcc640bbd18c662e0c5a0bb316ee2c5c7788ac330ec5c8cb78984e21825efcbdc979d2f625ea4bd0979b183e5eccbd597a32e224494bd697a52f3e45dcbb897652eb25df4bb997672eb65dd4bb597612dde2f7c57396ed22823d4c5748ef31d765c34b758ad1 else 0x5f04bdd97b532b45ebcbd3977f32885e4cbc597832ef25dbcbb197532e965d04b9a9727)))))) else 0; (w >>> (15*(i%64))) &&& 32767
theorem outRefEq : outRef = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25TaggedBank := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25TaggedBank).symm
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773) i
def newAt (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0xc1301fc1300101301201100dc13c13c13c13c13002c1375972a6f770b7013a42bd1c51c01bf1be1bd1010ff0fb0fa0f90f809c09509308d08c08b08808408308107e07a05305205004704604403f03703503202d02c02b02a028025021017729 else (if page<2 then 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c130790740f706e06d06c06b06a069068067c13c13c13c13c13c13c13c13c13c13c13c13c13c13c1305104f04e045043042c13c13c13c13c13c13c13c13c13c13c13 else 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c130c20c1c13c13c13c13c130bc0bd0bb0ba0b90b8c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13)) else (if page<4 then 0x12f12e12d12cc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13119118117116c13c13c13c13c13c1310ec13c13c13c13c131000fe0fd0fc35b0f60f50f40ed0f3c13c13c13c13c13c13c130e5c13c13c130e00dfc13c13c13 else (if page<5 then 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c1338d38e165164163162c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13144c13c13c13c1313ac13c13c13c13c13c13c13c13c13c13 else 0xc131c41c31c21c1c131b51bb1b41aec13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13251c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13174))) else (if page<9 then (if page<7 then 0xc1322322222122021fc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13204c13c13c13c13c13c13c131f41f21f11f03833841f31ef1ee1ed1ec1ebc13c13c131e7c131e5c131e31e21dc1d5c13 else (if page<8 then 0xc13277275274273c13c13c13c13c13c13c1366cc13c13c13c13c13c13c13c13c13250c13c13c13c1325e25824fc13c13c13c13c13c13c13c13c13243242241240c13c13c13c13c13c13c13c13237c13c13c13c13233c13c13c13c13c13c13228 else 0xc13c13c13c13c13c13c13c13c13472c13c13c13c13c13c13c13c13c13c13c13c13c132acc13c13c13c13c13c13c13c13c1329e29d29c29bc13c13c13295c13c13c13c13c13c13c13c13c13c13c13288c13c13c13c13c13c13c1327b27a279278)) else (if page<10 then 0x30dc1338861f625330305c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c133a8c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c132d5c13c13c13c13c13c13c13c13c13 else (if page<11 then 0xc13c13c13c13c13c13c13c13c13c13c13c1334a349348347346345344c13c13c13c13c13c13c1333d33c33b33a338337336c13c13c13c13c1337e32f32d32c32b32a329c1332031f31e58f58e32232131d31c31b31931a318317c13315c13313 else 0xc138e487e8a98b08a689489389f89689075f75d75c75b66d66866666550143c4384353e63e53b83b63b03ae3ab3a987938739639463863738b38938638238187d371c13c13c13c13c13c13c13c13c13367366365c13c13c13c13c13c13c1334e)))) else (if page<18 then (if page<15 then (if page<13 then 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c136693a1c13c13c13c13c13c13c13c13c13c13c1338c38a6f869f69e87ac1358937cc13c13c13 else (if page<14 then 0xc13c13c13c13c13c13c13c13c13c133ef3ee3ed3ec8ea8dd8d88ca8c88c586586186085f7e07dc7db7da7d988c88b6a46a063e63d59759659372472344b44743342642541f41d3fb3fa8a83ea3e8c13c13c133e93e73e43e0c133de3d8c13c13 else 0xc13c13c13c1344dc13c13c13c13c13c13444c13c13c13c1343ec13c13c13c13c13c13c13431c13c13c13c13c13c13c13c13c13c13c1341bc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13)) else (if page<16 then 0x49a499c13c1332e4bc4a0c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13474c13c1346fc13c13c13c13c13c13c13c13464c13c13c13c13c13c13c13c136c36c2c13c13c13c13c13c13c13c13 else (if page<17 then 0xc13c13c13c13c13c13c134d35b35bb4d24d14d04cf4ce4cdc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c134bb4ba4b94b8c134b64b54b44b34b24b14b0c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c1349c49b else 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13511503c13c13c13c13c13c13c13c135025004ff4fec13c13c13c13c13c134f74f64f54f4c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c134dec13c13))) else (if page<21 then (if page<19 then 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c1353cc13c13c13c13c13c13c13c13524c13c13c13c13c13c13c13c13c13c13c13c13c13 else (if page<20 then 0xc13c13c13c13c1364a59f599c13061005c1357958557f99998898397d9799757c97c87c77c66946936926915db5d75d65d45d25b25b05ab5a95a85a469565b59859559259058d58b58a65a576c13c13c13c13c13c13c13c13c13c13c13c13c13 else 0xc135fdc13c13c13c13c13c13c13c13c13c13c13c13c13c135eec13c13c13c13c13c13c13c13c13c13019c13c13c13c13c13c13c13c13c13c13c13c135d0c135c9c13c13c13c13c13c13c13c13c13c13c13c13c13016c13c13c13c13c13c13c13)) else (if page<23 then (if page<22 then 0xc1300318cc1362862e9d118d18b9c69c3bc5bc99bd9ba9b666765365165064e64d64bbc085a63f63c63b63985bbec63663463300a61dc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13608c13c13c13c13c13c13c13 else 0xc13c13c13c13bef225c1347769bc1368fc13c13c13c13c13c13c13c13c13c13684c13c13235296c13c13c13c13c13c1367bc13c13c13c13c13c13c13c13c13c13c13663c13c13c13c13c13c13c13beec13c13c13c13c13c13c13c13c13531645) else (if page<24 then 0x7057006fc6f96f36f18b36eb6eac13c13c13c13c13c136e3bcac13c13c13c13c13c136da6cac13c13c13c13c13c1350737fbf4c13c13c132bbbf0226236c13c136be297c13c13c13c136bac136b4c13c13c13c13c13c136ab35c380c13c13c13 else 0xc13c13c13c13c13c13c13c13c13c13c13c13c1337dbf3c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c1358634dc13c13c13c13c13bdf64635d7c57c47c37c275e75a75875772071471270a708))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13776775774773c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13756c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13 else (if page<27 then 0xc135878b27d4c137d2c13c137cf7c0c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13794793792791c13c13c13c13c13c13c13c13c13c13c13c13 else 0x81a819818817c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c138028018007ffc13c13c13c13c13c13c137f77f67f57f4c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c137df7de7dd7d8c13c13)) else (if page<29 then 0xbf601a859c13857c13c139b5c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13823822821c13c1381e81d81c81b else (if page<30 then 0x9cf9488e18c78c65a1bc4bedbf78aa8a38a18988958913a2c13c13c135a0578c13c13c13c13c13c13884883882c13c13c133a5bc3c13c13577588c13c13876875874873c13c13c13c1386f86e86cc13c13c13c13c13c1386486386285d85e85c else 0xc13c13c13c13c13c13c13c13c139e49bf9be97f97e97c5044dd8e78df8d98cd8ccbc68c9c138c3c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c138998973a33a6c139d29d0))) else (if page<34 then (if page<32 then 0xc13c13c13c13918917916915914913c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c135a2bf8c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13 else (if page<33 then 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13949947946945c13c13c13c13c13c13c13c136323a7c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c1392b92a929928927926c13c13c13c13c13c13c13c13c13 else 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c139e29e19e0998996994be76b598598298097b9789766d9c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13)) else (if page<36 then (if page<35 then 0x1bbfb473c13bd6c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13bc7476c13c13c13c13bfa6cb9c59c29c09bc9b99b7bdac13c13c13c13c13c139a9c13c13c13c13c13c13475bf9c13c13c13 else 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c130ee00c00bc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c1300e07807707607510a10910801e01d01c) else (if page<37 then 0x2542532521d42862852842831b31b2c13c13c13c13c13c131d31d21d11d01cf14314214114013f10d10c10b1b11b01af0f20f10f0c13c13c13c13c13c13c13c13c13c13c13c13c130ef44301000fc13c13c13c13c13c13c13c13c13c13c13c13 else 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c1357e57d57c57b57a2871d71d61ba1b91b81b71b65a3c13c13c13c13c13c13c13257256255)))) else (if page<44 then (if page<41 then (if page<39 then 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c1330c30b30a309308307c13c13c13c13c13c1362462362262162025d25c25b25a2592032022012001ff1fe1db1da1d91d8c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13 else (if page<40 then 0xc13c13c13c13c13c13c13c13c13c1306f6f06ef6ee6ed6ecc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c136c86c761e53353264964864769c62762663163062f328327326325324c13c13c13c13 else 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c1331030f30e1e11e01df1de1dd073072071070c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13)) else (if page<42 then 0x39f39e39d39cc13c13c13c13c13c13c13c13c13c13c13c1337b37a379378377755c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13754753752751312311c13 else (if page<43 then 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c135ce5cd5cc5cb59e59d59c59b59ac13c13c13c13c13c135845835825815807bf7be7bd7bc7bb43042fc13c13c13c13c13c1342e42d42c7ce7cd7cc7cb7ca3dd3dc3db3da3d93a0 else 0x69a699698c13c13c13c13c13c1369769664464364264164062d62c62b62a6299b49b39b29b19b05cfc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13))) else (if page<47 then (if page<45 then 0x4ac13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c134532272d60141c666f71766b6cc7c166a7162d36706cf5dc6a26a3c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13bbc5da6c9 else (if page<46 then 0x5acc136d47158ec6b8bfdbe9bcbbc8bc12a7c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c135946d05af66e974 else 0xc0cbd2066c07018bcebd1bd5c061ccbcd4dfbd0bd4c05bcc054bfebcfbd37501cdc0428e72b02ec031c903c8366cec021cb42b4022bc480c0147950f2c76ac82d53ec0050ebea6f253dbff114039c1303a44ebdb510bc2bfc1050ac70cc130ab)) else (if page<49 then (if page<48 then 0x22e24a2ca46b03e56e14b2c847f47a03b03d2be04d05b5ff3f004b6ad3fd1805a629fc130490410406cd2a66d86e2c12be66b7c11be56b6c10bdebe3c0ebd9bddbe2c0dbd8bdcbe1bd7be4be004cc13c13c0a46a03843dc090201c82b4c086e1 else 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c1324d34cc136001f6c135a72ab1fd1793544010481ce4983eb372) else (if page<50 then 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13 else 0xc13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13c13)))))) else 0; if i<3259 then (w >>> (12*(i%64))) &&& 4095 else 3091
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg0 : ∀ k : Fin 64, outRef (0+k.val)%2≠0 → outRef (0+k.val)/2<3259 ∧ newAt (outRef (0+k.val)/2)=(0+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg64 : ∀ k : Fin 64, outRef (64+k.val)%2≠0 → outRef (64+k.val)/2<3259 ∧ newAt (outRef (64+k.val)/2)=(64+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg128 : ∀ k : Fin 64, outRef (128+k.val)%2≠0 → outRef (128+k.val)/2<3259 ∧ newAt (outRef (128+k.val)/2)=(128+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg192 : ∀ k : Fin 64, outRef (192+k.val)%2≠0 → outRef (192+k.val)/2<3259 ∧ newAt (outRef (192+k.val)/2)=(192+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg256 : ∀ k : Fin 64, outRef (256+k.val)%2≠0 → outRef (256+k.val)/2<3259 ∧ newAt (outRef (256+k.val)/2)=(256+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg320 : ∀ k : Fin 64, outRef (320+k.val)%2≠0 → outRef (320+k.val)/2<3259 ∧ newAt (outRef (320+k.val)/2)=(320+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg384 : ∀ k : Fin 64, outRef (384+k.val)%2≠0 → outRef (384+k.val)/2<3259 ∧ newAt (outRef (384+k.val)/2)=(384+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg448 : ∀ k : Fin 64, outRef (448+k.val)%2≠0 → outRef (448+k.val)/2<3259 ∧ newAt (outRef (448+k.val)/2)=(448+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg512 : ∀ k : Fin 64, outRef (512+k.val)%2≠0 → outRef (512+k.val)/2<3259 ∧ newAt (outRef (512+k.val)/2)=(512+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg576 : ∀ k : Fin 64, outRef (576+k.val)%2≠0 → outRef (576+k.val)/2<3259 ∧ newAt (outRef (576+k.val)/2)=(576+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg640 : ∀ k : Fin 64, outRef (640+k.val)%2≠0 → outRef (640+k.val)/2<3259 ∧ newAt (outRef (640+k.val)/2)=(640+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg704 : ∀ k : Fin 64, outRef (704+k.val)%2≠0 → outRef (704+k.val)/2<3259 ∧ newAt (outRef (704+k.val)/2)=(704+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg768 : ∀ k : Fin 64, outRef (768+k.val)%2≠0 → outRef (768+k.val)/2<3259 ∧ newAt (outRef (768+k.val)/2)=(768+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg832 : ∀ k : Fin 64, outRef (832+k.val)%2≠0 → outRef (832+k.val)/2<3259 ∧ newAt (outRef (832+k.val)/2)=(832+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg896 : ∀ k : Fin 64, outRef (896+k.val)%2≠0 → outRef (896+k.val)/2<3259 ∧ newAt (outRef (896+k.val)/2)=(896+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg960 : ∀ k : Fin 64, outRef (960+k.val)%2≠0 → outRef (960+k.val)/2<3259 ∧ newAt (outRef (960+k.val)/2)=(960+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1024 : ∀ k : Fin 64, outRef (1024+k.val)%2≠0 → outRef (1024+k.val)/2<3259 ∧ newAt (outRef (1024+k.val)/2)=(1024+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1088 : ∀ k : Fin 64, outRef (1088+k.val)%2≠0 → outRef (1088+k.val)/2<3259 ∧ newAt (outRef (1088+k.val)/2)=(1088+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1152 : ∀ k : Fin 64, outRef (1152+k.val)%2≠0 → outRef (1152+k.val)/2<3259 ∧ newAt (outRef (1152+k.val)/2)=(1152+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1216 : ∀ k : Fin 64, outRef (1216+k.val)%2≠0 → outRef (1216+k.val)/2<3259 ∧ newAt (outRef (1216+k.val)/2)=(1216+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1280 : ∀ k : Fin 64, outRef (1280+k.val)%2≠0 → outRef (1280+k.val)/2<3259 ∧ newAt (outRef (1280+k.val)/2)=(1280+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1344 : ∀ k : Fin 64, outRef (1344+k.val)%2≠0 → outRef (1344+k.val)/2<3259 ∧ newAt (outRef (1344+k.val)/2)=(1344+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1408 : ∀ k : Fin 64, outRef (1408+k.val)%2≠0 → outRef (1408+k.val)/2<3259 ∧ newAt (outRef (1408+k.val)/2)=(1408+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1472 : ∀ k : Fin 64, outRef (1472+k.val)%2≠0 → outRef (1472+k.val)/2<3259 ∧ newAt (outRef (1472+k.val)/2)=(1472+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1536 : ∀ k : Fin 64, outRef (1536+k.val)%2≠0 → outRef (1536+k.val)/2<3259 ∧ newAt (outRef (1536+k.val)/2)=(1536+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1600 : ∀ k : Fin 64, outRef (1600+k.val)%2≠0 → outRef (1600+k.val)/2<3259 ∧ newAt (outRef (1600+k.val)/2)=(1600+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1664 : ∀ k : Fin 64, outRef (1664+k.val)%2≠0 → outRef (1664+k.val)/2<3259 ∧ newAt (outRef (1664+k.val)/2)=(1664+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1728 : ∀ k : Fin 64, outRef (1728+k.val)%2≠0 → outRef (1728+k.val)/2<3259 ∧ newAt (outRef (1728+k.val)/2)=(1728+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1792 : ∀ k : Fin 64, outRef (1792+k.val)%2≠0 → outRef (1792+k.val)/2<3259 ∧ newAt (outRef (1792+k.val)/2)=(1792+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1856 : ∀ k : Fin 64, outRef (1856+k.val)%2≠0 → outRef (1856+k.val)/2<3259 ∧ newAt (outRef (1856+k.val)/2)=(1856+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1920 : ∀ k : Fin 64, outRef (1920+k.val)%2≠0 → outRef (1920+k.val)/2<3259 ∧ newAt (outRef (1920+k.val)/2)=(1920+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg1984 : ∀ k : Fin 64, outRef (1984+k.val)%2≠0 → outRef (1984+k.val)/2<3259 ∧ newAt (outRef (1984+k.val)/2)=(1984+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2048 : ∀ k : Fin 64, outRef (2048+k.val)%2≠0 → outRef (2048+k.val)/2<3259 ∧ newAt (outRef (2048+k.val)/2)=(2048+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2112 : ∀ k : Fin 64, outRef (2112+k.val)%2≠0 → outRef (2112+k.val)/2<3259 ∧ newAt (outRef (2112+k.val)/2)=(2112+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2176 : ∀ k : Fin 64, outRef (2176+k.val)%2≠0 → outRef (2176+k.val)/2<3259 ∧ newAt (outRef (2176+k.val)/2)=(2176+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2240 : ∀ k : Fin 64, outRef (2240+k.val)%2≠0 → outRef (2240+k.val)/2<3259 ∧ newAt (outRef (2240+k.val)/2)=(2240+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2304 : ∀ k : Fin 64, outRef (2304+k.val)%2≠0 → outRef (2304+k.val)/2<3259 ∧ newAt (outRef (2304+k.val)/2)=(2304+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2368 : ∀ k : Fin 64, outRef (2368+k.val)%2≠0 → outRef (2368+k.val)/2<3259 ∧ newAt (outRef (2368+k.val)/2)=(2368+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2432 : ∀ k : Fin 64, outRef (2432+k.val)%2≠0 → outRef (2432+k.val)/2<3259 ∧ newAt (outRef (2432+k.val)/2)=(2432+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2496 : ∀ k : Fin 64, outRef (2496+k.val)%2≠0 → outRef (2496+k.val)/2<3259 ∧ newAt (outRef (2496+k.val)/2)=(2496+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2560 : ∀ k : Fin 64, outRef (2560+k.val)%2≠0 → outRef (2560+k.val)/2<3259 ∧ newAt (outRef (2560+k.val)/2)=(2560+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2624 : ∀ k : Fin 64, outRef (2624+k.val)%2≠0 → outRef (2624+k.val)/2<3259 ∧ newAt (outRef (2624+k.val)/2)=(2624+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2688 : ∀ k : Fin 64, outRef (2688+k.val)%2≠0 → outRef (2688+k.val)/2<3259 ∧ newAt (outRef (2688+k.val)/2)=(2688+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2752 : ∀ k : Fin 64, outRef (2752+k.val)%2≠0 → outRef (2752+k.val)/2<3259 ∧ newAt (outRef (2752+k.val)/2)=(2752+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2816 : ∀ k : Fin 64, outRef (2816+k.val)%2≠0 → outRef (2816+k.val)/2<3259 ∧ newAt (outRef (2816+k.val)/2)=(2816+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2880 : ∀ k : Fin 64, outRef (2880+k.val)%2≠0 → outRef (2880+k.val)/2<3259 ∧ newAt (outRef (2880+k.val)/2)=(2880+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg2944 : ∀ k : Fin 64, outRef (2944+k.val)%2≠0 → outRef (2944+k.val)/2<3259 ∧ newAt (outRef (2944+k.val)/2)=(2944+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg3008 : ∀ k : Fin 64, outRef (3008+k.val)%2≠0 → outRef (3008+k.val)/2<3259 ∧ newAt (outRef (3008+k.val)/2)=(3008+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoutePg3072 : ∀ k : Fin 19, outRef (3072+k.val)%2≠0 → outRef (3072+k.val)/2<3259 ∧ newAt (outRef (3072+k.val)/2)=(3072+k.val) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newRoute (i : Nat) (hi : i<3091) : outRef (i)%2≠0 → outRef (i)/2<3259 ∧ newAt (outRef (i)/2)=(i) := by
  by_cases hh24 : i<1536
  · by_cases hh12 : i<768
    · by_cases hh6 : i<384
      · by_cases hh3 : i<192
        · by_cases hh1 : i<64
          · have h := newRoutePg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hh2 : i<128
            · have h := newRoutePg64 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := newRoutePg128 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hh4 : i<256
          · have h := newRoutePg192 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hh5 : i<320
            · have h := newRoutePg256 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := newRoutePg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hh9 : i<576
        · by_cases hh7 : i<448
          · have h := newRoutePg384 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hh8 : i<512
            · have h := newRoutePg448 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newRoutePg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hh10 : i<640
          · have h := newRoutePg576 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases hh11 : i<704
            · have h := newRoutePg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := newRoutePg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases hh18 : i<1152
      · by_cases hh15 : i<960
        · by_cases hh13 : i<832
          · have h := newRoutePg768 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hh14 : i<896
            · have h := newRoutePg832 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newRoutePg896 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
        · by_cases hh16 : i<1024
          · have h := newRoutePg960 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hh17 : i<1088
            · have h := newRoutePg1024 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newRoutePg1088 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
      · by_cases hh21 : i<1344
        · by_cases hh19 : i<1216
          · have h := newRoutePg1152 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases hh20 : i<1280
            · have h := newRoutePg1216 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := newRoutePg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases hh22 : i<1408
          · have h := newRoutePg1344 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hh23 : i<1472
            · have h := newRoutePg1408 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newRoutePg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
  · by_cases hh36 : i<2304
    · by_cases hh30 : i<1920
      · by_cases hh27 : i<1728
        · by_cases hh25 : i<1600
          · have h := newRoutePg1536 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hh26 : i<1664
            · have h := newRoutePg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newRoutePg1664 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
        · by_cases hh28 : i<1792
          · have h := newRoutePg1728 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hh29 : i<1856
            · have h := newRoutePg1792 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newRoutePg1856 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
      · by_cases hh33 : i<2112
        · by_cases hh31 : i<1984
          · have h := newRoutePg1920 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hh32 : i<2048
            · have h := newRoutePg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newRoutePg2048 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
        · by_cases hh34 : i<2176
          · have h := newRoutePg2112 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hh35 : i<2240
            · have h := newRoutePg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newRoutePg2240 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
    · by_cases hh42 : i<2688
      · by_cases hh39 : i<2496
        · by_cases hh37 : i<2368
          · have h := newRoutePg2304 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hh38 : i<2432
            · have h := newRoutePg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newRoutePg2432 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases hh40 : i<2560
          · have h := newRoutePg2496 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hh41 : i<2624
            · have h := newRoutePg2560 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newRoutePg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases hh45 : i<2880
        · by_cases hh43 : i<2752
          · have h := newRoutePg2688 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases hh44 : i<2816
            · have h := newRoutePg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := newRoutePg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases hh47 : i<3008
          · by_cases hh46 : i<2944
            · have h := newRoutePg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := newRoutePg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases hh48 : i<3072
            · have h := newRoutePg3008 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := newRoutePg3072 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg0 : ∀ k : Fin 64, newAt (0+k.val)<3091 → wantedMask (newAt (0+k.val))=get4 s21 (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg64 : ∀ k : Fin 64, newAt (64+k.val)<3091 → wantedMask (newAt (64+k.val))=get4 s21 (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg128 : ∀ k : Fin 64, newAt (128+k.val)<3091 → wantedMask (newAt (128+k.val))=get4 s21 (128+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg192 : ∀ k : Fin 64, newAt (192+k.val)<3091 → wantedMask (newAt (192+k.val))=get4 s21 (192+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg256 : ∀ k : Fin 64, newAt (256+k.val)<3091 → wantedMask (newAt (256+k.val))=get4 s21 (256+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg320 : ∀ k : Fin 64, newAt (320+k.val)<3091 → wantedMask (newAt (320+k.val))=get4 s21 (320+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg384 : ∀ k : Fin 64, newAt (384+k.val)<3091 → wantedMask (newAt (384+k.val))=get4 s21 (384+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg448 : ∀ k : Fin 64, newAt (448+k.val)<3091 → wantedMask (newAt (448+k.val))=get4 s21 (448+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg512 : ∀ k : Fin 64, newAt (512+k.val)<3091 → wantedMask (newAt (512+k.val))=get4 s21 (512+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg576 : ∀ k : Fin 64, newAt (576+k.val)<3091 → wantedMask (newAt (576+k.val))=get4 s21 (576+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg640 : ∀ k : Fin 64, newAt (640+k.val)<3091 → wantedMask (newAt (640+k.val))=get4 s21 (640+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg704 : ∀ k : Fin 64, newAt (704+k.val)<3091 → wantedMask (newAt (704+k.val))=get4 s21 (704+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg768 : ∀ k : Fin 64, newAt (768+k.val)<3091 → wantedMask (newAt (768+k.val))=get4 s21 (768+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg832 : ∀ k : Fin 64, newAt (832+k.val)<3091 → wantedMask (newAt (832+k.val))=get4 s21 (832+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg896 : ∀ k : Fin 64, newAt (896+k.val)<3091 → wantedMask (newAt (896+k.val))=get4 s21 (896+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg960 : ∀ k : Fin 64, newAt (960+k.val)<3091 → wantedMask (newAt (960+k.val))=get4 s21 (960+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1024 : ∀ k : Fin 64, newAt (1024+k.val)<3091 → wantedMask (newAt (1024+k.val))=get4 s21 (1024+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1088 : ∀ k : Fin 64, newAt (1088+k.val)<3091 → wantedMask (newAt (1088+k.val))=get4 s21 (1088+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1152 : ∀ k : Fin 64, newAt (1152+k.val)<3091 → wantedMask (newAt (1152+k.val))=get4 s21 (1152+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1216 : ∀ k : Fin 64, newAt (1216+k.val)<3091 → wantedMask (newAt (1216+k.val))=get4 s21 (1216+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1280 : ∀ k : Fin 64, newAt (1280+k.val)<3091 → wantedMask (newAt (1280+k.val))=get4 s21 (1280+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1344 : ∀ k : Fin 64, newAt (1344+k.val)<3091 → wantedMask (newAt (1344+k.val))=get4 s21 (1344+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1408 : ∀ k : Fin 64, newAt (1408+k.val)<3091 → wantedMask (newAt (1408+k.val))=get4 s21 (1408+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1472 : ∀ k : Fin 64, newAt (1472+k.val)<3091 → wantedMask (newAt (1472+k.val))=get4 s21 (1472+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1536 : ∀ k : Fin 64, newAt (1536+k.val)<3091 → wantedMask (newAt (1536+k.val))=get4 s21 (1536+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1600 : ∀ k : Fin 64, newAt (1600+k.val)<3091 → wantedMask (newAt (1600+k.val))=get4 s21 (1600+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1664 : ∀ k : Fin 64, newAt (1664+k.val)<3091 → wantedMask (newAt (1664+k.val))=get4 s21 (1664+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1728 : ∀ k : Fin 64, newAt (1728+k.val)<3091 → wantedMask (newAt (1728+k.val))=get4 s21 (1728+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1792 : ∀ k : Fin 64, newAt (1792+k.val)<3091 → wantedMask (newAt (1792+k.val))=get4 s21 (1792+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1856 : ∀ k : Fin 64, newAt (1856+k.val)<3091 → wantedMask (newAt (1856+k.val))=get4 s21 (1856+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1920 : ∀ k : Fin 64, newAt (1920+k.val)<3091 → wantedMask (newAt (1920+k.val))=get4 s21 (1920+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1984 : ∀ k : Fin 64, newAt (1984+k.val)<3091 → wantedMask (newAt (1984+k.val))=get4 s21 (1984+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2048 : ∀ k : Fin 64, newAt (2048+k.val)<3091 → wantedMask (newAt (2048+k.val))=get4 s21 (2048+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2112 : ∀ k : Fin 64, newAt (2112+k.val)<3091 → wantedMask (newAt (2112+k.val))=get4 s21 (2112+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2176 : ∀ k : Fin 64, newAt (2176+k.val)<3091 → wantedMask (newAt (2176+k.val))=get4 s21 (2176+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2240 : ∀ k : Fin 64, newAt (2240+k.val)<3091 → wantedMask (newAt (2240+k.val))=get4 s21 (2240+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2304 : ∀ k : Fin 64, newAt (2304+k.val)<3091 → wantedMask (newAt (2304+k.val))=get4 s21 (2304+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2368 : ∀ k : Fin 64, newAt (2368+k.val)<3091 → wantedMask (newAt (2368+k.val))=get4 s21 (2368+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2432 : ∀ k : Fin 64, newAt (2432+k.val)<3091 → wantedMask (newAt (2432+k.val))=get4 s21 (2432+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2496 : ∀ k : Fin 64, newAt (2496+k.val)<3091 → wantedMask (newAt (2496+k.val))=get4 s21 (2496+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2560 : ∀ k : Fin 64, newAt (2560+k.val)<3091 → wantedMask (newAt (2560+k.val))=get4 s21 (2560+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2624 : ∀ k : Fin 64, newAt (2624+k.val)<3091 → wantedMask (newAt (2624+k.val))=get4 s21 (2624+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2688 : ∀ k : Fin 64, newAt (2688+k.val)<3091 → wantedMask (newAt (2688+k.val))=get4 s21 (2688+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2752 : ∀ k : Fin 64, newAt (2752+k.val)<3091 → wantedMask (newAt (2752+k.val))=get4 s21 (2752+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2816 : ∀ k : Fin 64, newAt (2816+k.val)<3091 → wantedMask (newAt (2816+k.val))=get4 s21 (2816+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2880 : ∀ k : Fin 64, newAt (2880+k.val)<3091 → wantedMask (newAt (2880+k.val))=get4 s21 (2880+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2944 : ∀ k : Fin 64, newAt (2944+k.val)<3091 → wantedMask (newAt (2944+k.val))=get4 s21 (2944+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3008 : ∀ k : Fin 64, newAt (3008+k.val)<3091 → wantedMask (newAt (3008+k.val))=get4 s21 (3008+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3072 : ∀ k : Fin 64, newAt (3072+k.val)<3091 → wantedMask (newAt (3072+k.val))=get4 s21 (3072+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3136 : ∀ k : Fin 64, newAt (3136+k.val)<3091 → wantedMask (newAt (3136+k.val))=get4 s21 (3136+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3200 : ∀ k : Fin 59, newAt (3200+k.val)<3091 → wantedMask (newAt (3200+k.val))=get4 s21 (3200+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newEq (i : Nat) (hi : i<3259) : newAt (i)<3091 → wantedMask (newAt (i))=get4 s21 (i) := by
  by_cases hh25 : i<1600
  · by_cases hh12 : i<768
    · by_cases hh6 : i<384
      · by_cases hh3 : i<192
        · by_cases hh1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hh2 : i<128
            · have h := newPg64 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := newPg128 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hh4 : i<256
          · have h := newPg192 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hh5 : i<320
            · have h := newPg256 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := newPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hh9 : i<576
        · by_cases hh7 : i<448
          · have h := newPg384 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hh8 : i<512
            · have h := newPg448 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hh10 : i<640
          · have h := newPg576 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases hh11 : i<704
            · have h := newPg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := newPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases hh18 : i<1152
      · by_cases hh15 : i<960
        · by_cases hh13 : i<832
          · have h := newPg768 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hh14 : i<896
            · have h := newPg832 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg896 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
        · by_cases hh16 : i<1024
          · have h := newPg960 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hh17 : i<1088
            · have h := newPg1024 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newPg1088 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
      · by_cases hh21 : i<1344
        · by_cases hh19 : i<1216
          · have h := newPg1152 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases hh20 : i<1280
            · have h := newPg1216 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := newPg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases hh23 : i<1472
          · by_cases hh22 : i<1408
            · have h := newPg1344 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := newPg1408 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
          · by_cases hh24 : i<1536
            · have h := newPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := newPg1536 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
  · by_cases hh38 : i<2432
    · by_cases hh31 : i<1984
      · by_cases hh28 : i<1792
        · by_cases hh26 : i<1664
          · have h := newPg1600 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases hh27 : i<1728
            · have h := newPg1664 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := newPg1728 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
        · by_cases hh29 : i<1856
          · have h := newPg1792 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases hh30 : i<1920
            · have h := newPg1856 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := newPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
      · by_cases hh34 : i<2176
        · by_cases hh32 : i<2048
          · have h := newPg1984 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hh33 : i<2112
            · have h := newPg2048 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
        · by_cases hh36 : i<2304
          · by_cases hh35 : i<2240
            · have h := newPg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg2240 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
          · by_cases hh37 : i<2368
            · have h := newPg2304 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
    · by_cases hh44 : i<2816
      · by_cases hh41 : i<2624
        · by_cases hh39 : i<2496
          · have h := newPg2432 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases hh40 : i<2560
            · have h := newPg2496 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := newPg2560 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases hh42 : i<2688
          · have h := newPg2624 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases hh43 : i<2752
            · have h := newPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := newPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
      · by_cases hh47 : i<3008
        · by_cases hh45 : i<2880
          · have h := newPg2816 ⟨i-2816,by omega⟩
            rw [show 2816+(i-2816)=i by omega] at h
            exact h
          · by_cases hh46 : i<2944
            · have h := newPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := newPg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
        · by_cases hh49 : i<3136
          · by_cases hh48 : i<3072
            · have h := newPg3008 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := newPg3072 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
          · by_cases hh50 : i<3200
            · have h := newPg3136 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := newPg3200 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
end U25CarryPilot
open U25CarryPilot
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have g0 := seedInit f h
  have g1 := Q7RupNew.checkedCarry 6 s0 g0 p1 a1 ok1
  have g2 := Q7RupNew.checkedCarry 6 s1 g1 p2 a2 ok2
  have g3 := Q7RupNew.checkedCarry 6 s2 g2 p3 a3 ok3
  have g4 := Q7RupNew.checkedCarry 6 s3 g3 p4 a4 ok4
  have g5 := Q7RupNew.checkedCarry 6 s4 g4 p5 a5 ok5
  have g6 := Q7RupNew.checkedCarry 6 s5 g5 p6 a6 ok6
  have g7 := Q7RupNew.checkedCarry 6 s6 g6 p7 a7 ok7
  have g8 := Q7RupNew.checkedCarry 6 s7 g7 p8 a8 ok8
  have g9 := Q7RupNew.checkedCarry 6 s8 g8 p9 a9 ok9
  have g10 := Q7RupNew.checkedCarry 6 s9 g9 p10 a10 ok10
  have g11 := Q7RupNew.checkedCarry 6 s10 g10 p11 a11 ok11
  have g12 := Q7RupNew.checkedCarry 6 s11 g11 p12 a12 ok12
  have g13 := Q7RupNew.checkedCarry 6 s12 g12 p13 a13 ok13
  have g14 := Q7RupNew.checkedCarry 6 s13 g13 p14 a14 ok14
  have g15 := Q7RupNew.checkedCarry 6 s14 g14 p15 a15 ok15
  have g16 := Q7RupNew.checkedCarry 6 s15 g15 p16 a16 ok16
  have g17 := Q7RupNew.checkedCarry 6 s16 g16 p17 a17 ok17
  have g18 := Q7RupNew.checkedCarry 6 s17 g17 p18 a18 ok18
  have g19 := Q7RupNew.checkedCarry 6 s18 g18 p19 a19 ok19
  have g20 := Q7RupNew.checkedCarry 6 s19 g19 p20 a20 ok20
  have g21 := Q7RupNew.checkedCarry 6 s20 g20 p21 a21 ok21
  have ee : outRef i%2≠0 := by rwa [outRefEq]
  change Replay.Sat f (wantedMask i)
  obtain ⟨bb,rr⟩ := newRoute i hi ee
  have q := newEq (outRef i/2) bb (by rw [rr]; exact hi)
  rw [rr] at q
  rw [q]
  exact g21 _
