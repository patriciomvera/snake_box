import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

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


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Replay.Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

end ReplayFast




namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x19543db0f343d3103067f100497f102467b0ffc40619e03fd254c4050e5c94f25392420cd03350d2033e1af07bf1ae12330b3864d0b9c2d61ee47b81ed47b21ec41f607f46b605b816c1aec6ba05a41651ac005019f80d419d0673034866e19b00d019ac15c011c40b02fc0be0fe40bd else 0x4341872dd01852dc81842dc121f2d140580390b430388b422d040e12cfcb3e499125b494924548dc5c1170c8fd17185fd24b4a4429645fb296c58016608cb164c9ec16508be28d48c8291497d15ac83825e49781d58976259525148d84261a7843210a042c11686c0490d2350f2c3cc) else (if page < 3 then 0x49f127049203550d5835e0e0cb7e308cb7a0e04b792de127b49bd24748e42ea2cb02eb0bb02fa0bccc7f0c74b4e0c58b4d0c54b4c0c68c1f0c60c1c2d18c200a80c253088c1a3060c1749b92654971253491923808c0b2a08d0235090c23a09b426a2d102692dd426c2ce82682ce4b77 else 0x17945ec179d28d49e4db2160859a330c59b358459c32ecd8c32f8d5e49dc5591560c7815b856f15c4c7631d4c7a349d28949f92724928b6610e043a2e20d6211b4b862e1446b2e0c46a33c8b824a1127d49c525f495924948ec3e40f803e21054b52104040f1050b4f0e6c39e33ad283)) else (if page < 6 then (if page < 5 then 0x2830a172844e4a392ce4927109fa35b09f427dcd6627e0d6726a099c26889a54a652864a01274496124c48f89112468917396ce683968c91220087523808dc2374cca2398ccd49e0c421fe47ef21488542174c82214cc832ff477e2fdcbf52fd92934a4128a4a1527f49cd26a498524b else 0x1b610db3e350da3e310d9198068e3d7c6904330f5d432c58a15744be13044c21321074412d0484175059411444311c505c3e0cf8241610573e003e83d544183d50f53411d0463d4836c0c00116016ca892bf0b0137fd29d4a692954a4928c4a1d28149d526c498d259493523f35e4a1e) else (if page < 7 then 0x422d105293108d441d1354419146288507b41e507d41e907e41509db27609d1275106426b49a926c09ab26bc9b526a89ae40d8949252c8a822788f043790dd442080e208c80f206881321910103fdc7df1f750f643d50f41c487131c5071e1c607a21e790cf43710ca43246a71b58f8e else (if page < 8 then 0x3350cd940cccdb46b50083160c593190c5f30d8c3546691993ee4c0b3028c053010c093008b922e44f9b2e40f9a2e58f993e60f973e5917c45ecb5a3da0b593d9cb5f3d991713d9116e3d8d16a42a8ac62b04b0f2948a6e29c109629c90984448a74445113b29d509a445513c451ca3e else 0x38351e3369cdb936ecdbd427d1b736fd1de37010a146e8da2368d09046a8da442491ac475d1ab4758d7d35e908141fd0834649080421108247710553564d493548d4a3538d4c35cd06b4760d1e3444d193450d1834bd05134b905034d4d3034d0d2d414d04f41491ca4724cad3298ca1)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x3b40ed14784ed24504ec144dd1d944e11da3ad51203a84e993a78e9d3abceb03ac91c43acd1c53ad11c64818e6c39b911844691bd39ace6d445ce7244751c04465202482520d442510a46b8e5f44311b047f110b46bd20838e8e3443bd0f046510ee43c519538650ae37a4de73798e0c else 0x44cd129443510020ad0f31ec073143606ac431c667138905611150440fb52a14a8d2a94ac12b14ac916347d916547dd2143c94f213c80f1f3c7115b45791ef457115f47c1161484516047c52123bf8efa3be0ef73bd4ef6453d15347ad15745511ea455921c3b6514a479d20c485cec7) else (if page < 12 then 0x211c83c1f187841e007741d787571d4873e1b1068a1a246881a0868111a0464118440d4878f2b3c9ceff486ced848692193b252183b14ea64840e634814e3c47d4dfa47b8dab47a0d9236011db35751d434911c833a51b14699198462d17a2db91662ce11624568a544534a412891139 else 0x1ca03a619204d70e88f0f0ae42b837282b70ad82b42c9c2af2a982ae0ab42ac202c2ab1c982a9191c4d60a94d2a33e0cc73204c2f30b8bf22fc4bf02fb0be72f8cbde2f74bda2f64b002becafa2be4aed2bb0ae92ba0ae42b88ae02b70ad7297499f2660994263498c26148da216c84d)) else (if page < 15 then (if page < 14 then 0x1f886fd1be86f11bc06ef1bb86ed1b946e41b846dd1b6cf12191864437b4640355c63f347463e32c063d31a463a18e4637207c6361cb4633129c4a612904a1128049d1270498125c493122448511fc4db11dcf100edc3b6372c3b50eccd1032bc3b02ca03ad2a9c3ac0ea83a820783a7 else 0x4b412cb4b24e783714d3c34e8d383420d063414d033254c933240c8f3230c493110c4130f4c3b30e0b262c90b212c80b1f2c74b1c2a5ca8d2a20a862a10a8329e49c9271c9c627149c327089be26f4887221487f21f487b21e086d21b0868200c7ff1fe07f71fd87f41fc47eb1fa87e4) else (if page < 16 then 0xeac59d16583a415c82a60e8c3b10ea43a10e80944182493617f8270098c25b0c803120c242560dfc373095c3050e3c37d053c14c05283220c3c30602cc0b00ac82aa0a902a309c425f029414405bc15e056c14e052c14903540c0063c0ec0588152037c0cc02d80a701792e64b6d2d6 else (if page < 17 then 0x257495e33f07d61f64c3130c0e531b306d22e306d12e2ce2c1a30b553af8e5838b8e1e190c6422c8cc2830b0cf730accf63620be62f94bdb2f84b1e2c6cb192c607c41f2495924a874e20d08b820b463818d463218c45fc159058f1664372114044d16403080fe8565363ca381680575 else 0x4009000410103e42810993ff503b424508c3ff103a421d03f40e50383e8512542d50b03f01018405500f3ef103540b5025402502c408cf7e3df0f7a405100d402cf4d3d2cf494004ffb3fe8fbf3d00f753e44f883e18f7d3decf793d88f573d58f4a3d20f8b3dfcf773d70f503d18f32))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x44c11324749131474521543f11a4437d0e246290e1438120047fd0d345e50d445dd1fa47e520b48110c447f919f470d190463d1a946a118c46d11b346351a743e50fb44bd12e451512443a50e844110e5443d0e644050b441d907541bd09441c509b4091061408100c413500a3f49149 else 0x3bf011c3424c4b0f7088d374426f3b70fad28f4deb0f182d40d18a982010a5a1144fd43f8c3392b00f9e4b1c2e119843c00ef8d95376c4c30d8026424642d82b24d941bd471f3e709d21c004a827342c0134042f1cb90f23a682d23a7038e0b8c4c61c541743790caa3f2001f2040d6b) else (if page < 21 then 0x37dcdf20b2c24905ac8124108dd83bb075b017491012b455f003427b1becea01938e8b2804586428cd6a1a0083e17bc4cb407ca1a175c0291a6820606fca373fb89e336684de09302e62af8fdf099c9ca0bbc55225c819c0758d3d2224e7b325cdc726f0d4b31190ff27bc4a2209c2ff else 0x3c992e34b892e14b812df4b752dc4b692d94b612d74b512d34b452cf4b292c54b052c04af52ba4ae52b74ad825300e0f2a37a10a737c0de2267481806841a03a60ee8184401700a072f16b4aaa229475319310af0854e862a7c0ac31b443e23484293a448c41a6ce883a34cb400ac021)) else (if page < 24 then (if page < 23 then 0x4b412b01b006801a406701b407201bccdd33a0ce3304cb6c2daca4e2934a4028fca2223d08f32494d7e35fc5f517d0ec307442be0e442960e7c03301180f93ae4ea53850e163854e1b22c460d1cc057c18bc62d18b058d15885611370a3228c482a20a48283618d85361cd2232e0df9 else 0x40642b00ba4634004c3522018d1a347d0862b080052af41832628fb50be43892064fec24780200068dcc1cac4463c2c6ae1b50e6011cc6261890623188861c185c6150a482910a4028f0a3828d0a2828500fc03e00b402c00a8025196c65a197432401801a6067419e069c1a404b0127) else (if page < 25 then 0xdace8c1c6ce8e31bcdd207d0193237c394019496f18a45703e7c7191c6818e31b8c5e08102190954dc91354ff131acf78326ce3b3a8cfa63a8884915a805c31e4651004457b12e8f350e4c8463cec2203cd004431807e0221080c1af827f21444800b90c4837640f83cd83110db4009 else (if page < 26 then 0x32c80801bccf1d35109f301909cf3c54f4720445df35600b70188fcb226096239e86e3369814d3bb8717262cb642ff0d4d22b4e830338ea43d44444387c595263c64b32a42a8012033b18c043732645de0fa83ec3784dea2754bf90c049003f4c4b203208163bd0d172d5cab82ad0f94 else 0x4ba029c0634d6037210a93d64ab51be0a4329e82652470e9517e40373a7cd403454a8e430c0810344fe90c7836609b8981375c8244214acb235c20204e4e962780dde08cc210087416303d8d1c1ca46140518bfa37743f302d0c162cb8ddf30f003212a8ff81c80e8a1d4492c3a24931)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x45408a06e90d71c2c867089c5481534fc23d147053ce820c0cf054f154001b1c8872515381b616b10a822843590d2c2d72ab8af0229c007447cfc440688ae2610dd628144e10608b2b37bcab920882ba37703d52bc896708c427d153121d3ec008206c41111eb4201064815024e40d7 else 0x418d1b1524c663438e1a3e48f7234f85b90324986003c9692cc00de06e03650184d3942f4d48311ce971528b3442dcfba30180eb42f0d2539d90b82c4d0bb31cc62718a0b162c54b1429dcb172cd4ff03044c123040ce73398b3242e8f2c3fe4b332d9cb6d2da8b682cdcb313d10176) else (if page < 30 then 0x11d84a923e480a3c6ca3c1e0c8f708b85ee17c41c51bf8f2431a0db016ac39a02400890250610295caf42cf498917388f624ac48a1208ed500d44af0bf897028282f73ad8e7712ec4b9023c054014c1d010f405901f054716ec04c0c501982cf05b81fc81f107c01f20168e8112189ea else 0x505531c4d013ab52a94e9528555052ed3974cd135b53114c651d9391518d462529948550354164e7d3f54f993244fd131254b155655813c451714b253894de51f54ac54ed11e08986de12f03ef200486f0008b1211ecee43bf4c741c204783cc02f51fb02c93b98964126448811e847d)) else (if page < 33 then (if page < 32 then 0x4bed2fc4c0d4fa504d4954f09554507d3364bb130e4c453174f0150b54313904c11414530931650ad4ca4cb152753a13be52d53ff4c753e24df93b055894d14d2934853493724ce93384c3d5144fb933f4fc540a5499310535151654e15294ca137d539943e50814214cc532f54a940c else 0x532d36a4d813bf4e394e74fa151c4fad4504fc13ed501d4094fd93c84bf949a4e013dc4ebd44850754dc53c53fe50f5498536d43653614034fc930b52e53db54f136e511d4b84edd36d50a54a05089351509d2f1549136f4f693b9506d496525d2f24bcd2f04bbd499521947c54a13fd) else (if page < 34 then 0x5619583580163e57b175a5ad96f45c7d79e5ac978f5e9967c5a0d79b55ed5955b3963f5d296825b1976157855b45789576561d6115cc95dd5e956cd562d6b455b96a15dd975659e579f59796645a95662597d5885ac56864fed53e546d3e751b135953b93054c194ed4bf535a553154d else (if page < 35 then 0x5b1557f58296965ab57975aa957a5b4172459c17175e6571555e5573599963156096bf5ae15815a4572858e96af55c965c5e75754581558d5cc172b57b97195ba56d25bb96e055bd6ea5d91766561558456297ad56816275d656eb5c8d6ed5e717165d9d6dc59d579259e17a756b1575 else 0x17bb57d9643591d61059156a056656065e3977359cd6a95d6d6215c6d6605a2d7b055dd6715d2578b))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3440db016c0f700c800202f0117014005c041c12002bc11501200b60014071055c08f0244124050402d06fc08706fc150009c05406f800005600c0018017503ec187046414702c004b012401a02d402c01b002901600b902c80b300e4188006c14402b00ad03100b402dc04f03e00c5 else 0xa814906481bf012812f044c16f01a818601840fa011c11601d411a06141bf026813d067012503b415300d0114023804c018c18204e416901d00e500fc16a06fc15105fc02f068c1bf061011e06501bf03e40b100a01bf02b812900b8022059c0bd010810a017c13a04e001903900e0) else (if page < 3 then 0x6fc0c701f41bf06fc1bf03bc08004380cb004009202881bf038c1bf008018d013809304a017305f015c0580013006003001ac06402e01bf053c163062c19b014415606fc08a05881bf06fc09b01541bf06fc0cc06fc19506fc178068415b02801550520024046003a01a41a905e818f else 0x980a9033405602a009e008c1bf03a80820168127069002b037006506b81bf06641bf06fc14600100a406fc0be01fc046063803b001c07b014c1bf002017e06cc1b105ec1bf06fc19306fc01106fc1bf054800104981bd06fc05706fc1bf0630031017807601e8012043413405381bf)) else (if page < 6 then (if page < 5 then 0x6fc0c906fc12a06fc07805641bf06fc1bf06fc1bf06fc1bf05d01bf04c81bf05781bf050c03503b805d04400c105a00c206fc1bf028c06806fc05906c808906fc1ac05940df025c094036419a06fc0860354036056800306fc1bf06fc1bf06fc130028414006240c3051406201cc07e else 0x6fc18106fc17006fc1bf06001bf007c1bf06fc1bf03d817902fc1bf06fc00b06fc1b6038418a040813f04ec07c048401d06fc1bf04f81bf06fc0d801341bf02741bf06fc12306fc1bf041012e06fc1bf029c1bf03381bf069c1bf00dc0de06fc1bf06fc00a02300f406fc1bf06fc1b9) else (if page < 7 then 0x6fc1bf060c1bf06fc1bf06fc10b06fc1bf06fc11f06fc1b706b401e04d41bf06fc06e06780bb019813703881bf06fc17d036810904b01bf06fc11b03fc0d30550106023401c053419f039803304d812b06fc00901c80f006fc1bf04701bf06fc1bf06fc1bf06fc1bf06c01bf03f4142 else (if page < 8 then 0x3500ab064415d04c41bf05c41bf06fc1bf06fc0f106fc0c806fc1a506fc1bf02141bf03b008b06d007906fc1af06fc0980598045003412d05dc1ab01b413c06fc08303f81bf06a009904301bf042003802e811203a41bf00f81bf033c0a506fc1bf06fc1bf01dc1bf06400e706fc1bf else 0x4001bf068816406601bf06fc1bf06a81bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc0d001bc1bf06fc1bf06fc16106fc1bf01c009c019c1a00100044010c03d06fc02506fc041032803c00841a606fc08406fc1bf06fc09606fc1bf003c0eb06fc1bf044416c06fc014)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x6fc10506ec1bf06fc1bf00181bf06fc1bf05d81bf06fc0a606fc1bf06fc0d206fc1bf06fc1bf035801606fc1bf03cc103025411d00541ba06fc1bf06fc1bf06741bf06fc16e06581bf043c1bf06fc1bf06fc0f205ac1bf06fc1bf06fc1bf06fc00c06fc1bf027c19706fc1bf06fc0aa else 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc12206fc1bf06fc1bf06fc1bf06fc1bf06fc1bf005c1bf06fc1bf06fc1bf06d41bf06fc0c606fc0dd) else (if page < 12 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc16d05301bf06fc1bf03f01bf06fc1bf06fc1bf06fc1bf06fc08106fc1bf06fc1bf06fc1bf06fc1bf06fc1bf02201bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bc06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc17206fc1b806fc00e)) else (if page < 15 then (if page < 14 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf) else (if page < 16 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc0d706fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else (if page < 17 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc10106fc1bf06fc1bf06fc1bf06fc1bf else 0x6fc1bf06fc1bf03a01bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x6fc1bf06fc1bf06fc1bf06fc13306fc1bf06fc0f506fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf) else (if page < 21 then 0x6fc1bf06fc1bf01481bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf)) else (if page < 24 then (if page < 23 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc09006fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf052c1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf) else (if page < 25 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else (if page < 26 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc15f06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc14a06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf) else (if page < 30 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf)) else (if page < 33 then (if page < 32 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf) else (if page < 34 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else (if page < 35 then 0x6fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf else 0x1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf06fc1bf))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4d016807401e00e006a0320124d016807401e00e006a03200a4d016807401c00d406402400a4d016807401e00e006a02400a5a81d406a015b503a80d404b6a0350128056d40ea03d01af501e80d402bd407a035012fa0350128057a80d4066015ea03501980975019809402bd407a035019fa0350198056640b203900e806c033011004b980dc06a033ec06e035019cbc25b2e05700f806002f015009801d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801dbc07e02f013ef01f80bc057bc05e02b013cb42532c05600f006002d01500900192c05601b007803001680a80492c05601b007803001680a80192c05601b007803001680900195a06d01680aeac0d602d015d580ec05a02bd602f01680afb01780b40572803400e006002901300900112805401a00700300148090011520a7014809e9c06e027003d380bc04e007a701b80bc04f9c06e02f013ee02f013801f7014809c00fb80bc0520279202900c802c0140094044004a503280d404b4a03501280169406a02d012e501a80b404ba80b404a005a501a80a404b9406a029012ea0290128017501680a404b5c06e017003c5012805400e006002a0120024a815406a0159501a805400b5406a015002d501a807402ba807402a005,0xeeb0e870e230dbf0d5b0d2c0cfd0cce0c9f0c710c430c160be80bba0b8d0b5f0b320ace0aa00a730a5d09f90995093108cd089f08710843082d07c907650701069d066e063f061005e205b5055104ed04be048f04600431040303d603a9037c031802e902ba028b025d0230020101d301a60179014b00e700b80089005b002d0000) else (0xa303180cc056027011c084006c7024811c00f8e057024811eb812408e007c7027812408f3c092047003d7027812408f4508ae48314092045a203100c80540260114084004c5024811400b8a0550248116a812408a005ca05502481171409a049022cd024811400b9409a049022d5026812408b4109bd0426b41097d0425b41094d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f0070030010608204082021c104081040638208102080f70410204101fc0810407e021c105f810407f3e05f01f807e03a01b00b803d7e04101f807efc08203f017c101f80bc03f7e04101f80de080fc06e01f8203f01b80befc08203f01dc101f80ec05f820bd02080f6f408203d01ac101e80d403b0407a035016c101e80ec06b7207901c80d7c80e406a029f204101c80d7c80e406e0359b84be6e1299b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016ee037019805fb80dc0660279a84b66a1299a01d007803801a80c80480149a02d007803801a80c8048014,0xd980d340d050cd60ca80c790c4b0c1d0c070bd80b740b450b160ae80aba0a8b0a5d0a2f0a0109eb09d509bf09a90993092f08cb0867080307d407a507760747071806e906850656062705f905ca059c056e053f051104e204b304850457042903fa03cc039e0370035a034402e0027c021801b40150012200f400de00c800640000)) else (if page < 3 then (0x53c2934f0a0d3c25b4e06701780a004f025011801d4e06701b80a004f025011801d4e06701b80bc050027811801dbc09e047007ef02f813c08fbc0be04f025e7813c0960479e04b023803f7813c096047be04f025811e9a149a685069a12da684a69806c02e014009a04a0220032980cc03601700a004d0250112980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d0220033340da05d026ed02e813401b9a06d02681176813408a00dcd02e813408b7409a045006ed02e813408b9a04d0258037340da04d025dd026812c01bb40ba04d025dd026812c08b9a0cb026812e940ca035016809c04b021002b2c0d604f025e5816c09e04bd605b026812f5813c09a04bb604f026812e92141a484de92135a484be9212da484a69006802c01400920460220022900c803401600a00490230112900c802c01400920460220022900c803401600920460220022900c803401600a00490230022900c803401600a00490220023240d2049004e4812408a009c9034812408ba4092045004e481a4092047d2049023802724092047022c90238114013a4092047022e4831c092047,0xdb70da10d8b0d750d110cad0c490c1b0bed0bbf0b900b620b340b060af00ada0ac40aae0a4a09e60982091e08ba0856082707f907ca079c076d073f071106e206b306850657062905fa059605670538050a04dc04ae04980482046c04560440042a03c6036202fe029a023601d201a301740145011700e800ba008b005d002f0000) else (0x2c00e003081780b80580280082c00e004001840bc0580280082c00e004001840b80580280082be153af851f841be06102fd781bc07e02f81680ac04e00f5f02b813c03fbe06102f813f0817c09e01fdf030817c0af840be05700fe102f815c09fbe06102f816f0817c0b604fc205f02d815eba145ae03700f806002e816809801cae03700f805d02d015009801cdd02e815409b740aa04d00ee102e813403b840ba05500ee102e815409b740b6055026e102e816c09b840ba05b02ad5c29f570a4d5c28357096d581ac07602f01600ae0520235581ac05e02c015c0a404600b5581ac07602f01600ae04600b6b81dc0ae047d703b817c0afdc0be05700beb817c0ae047ee05f02b811fb815c0a6017ee057029811ef815c0a6017ee05f02b814ef815c0a6047aa8536aa149aa8506aa135aa84beaa12daa84a6a80d403a01700b00550290052a80d403a01600aa0520220052a80d403a01700b00550220053540ba05500aea81740aa045ba0550228056a814c08a015ba0550298056e81540a6045a901c80b405602a014c084012a903480e405a02b014c084012e605702a814e9e14d,0xd160cb20c4e0bea0bd40bbe0b8f0b2b0afd0ace0aa00a710a430a1509e609b8098a0974091008ac087d084f082107f307c507970769073b0725070f06f906e3067f061b05b705880559052b04fc04ce04a004720444041603e803d203bc03a60390037a0364034e02ea0286022201f301c401960168013a010c00a8004400160000))) else (if page < 6 then (if page < 5 then (0xbc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b00388103c81d40d30207903b81a7c81dc0ea069bb03d80fc07703901980ac036f703c81dc06fee07903b815fc81dc0ae037f207703380dfc81dc0ce057f207703980dfc81dc0e6057f503c81d406be40ea05501af903a819406be40ea07301adc42c3710a6dc4293710a0dc425f71096dc42537004001c40dc06c03401400617007802000e206e03401400617007802000e206c0340140061e208103881b7c4102071037f881c40de06db703b80fc07003781a80cc04eb703b80fc07003781a80cc02eb703b80fc06f035019809c02eef037813c05fbc0d604f017f1037813c05fc40de067027f103781ac05fc40de06b027db428b6c07601f00e006d03501900996c07601f00e006d03501900596c07601f00da06a0320130059b40ca04d016f1036813405bc40da065016f1036819409bb40d604d016f103681ac09bd20790348127c81a4092029f20710348127c81a40ca049f20690338126c2157b08556c214fb08536c2149b08506c2137b084d6c212d,0xcb00c4c0be80b840b550b260af80a940a650a360a0809da09ac097e0950092108f308c508970881086b0855083f0829081307fd0799073506d106a20673064405e0057c051804e904bb048d045f0431040303ed0389032502c1029302650237020901db01ad017e0150012200f400c600b0009a0084006e00580042002c00160000) else (0x16e0a9053809f9c16e0a9053db82a414e087e705782a414f5e0a9053821edc15e0a9053f202d01580a50510210049520a50428097941520a5042d682a414a025e505682a414b5a0a90528216d415a0a9052ef02f814009f04b023803db80bc050027412808c00e5c028013209604a0220031b00a004c825812808800c6c02e013209604a0220031b00b8050026412808800c6c82e4142099d905c826412b720a104c82576417209904bdc8284132097b904c825c12bac0b604f025c12408600b5b826412e017d705b826412fae09904b821edc132097043eb827c132097b704f826412f3e09904b821f5016809804a8248108014d504e825410b32095042805754132095042da826412a085d504e826412b6a09d04c825674132095042e702b813c08f045021801d980ac04e023411408400663029812c08e044021c00d880a404a023011008500260020008103f01f00e00600204081e40c20418103c81c4083020790388186f2171bc8586f2157bc8556f214fbc8536f2149bc8506f2137bc84d6f212fbc84b6f2129bc03e010007903b01d00d0058bc03e010007903b01d00b0038,0xd150ce60cb70c880c590c2a0bfb0ba50b760b470b180ae90aba0a8b0a3509df0989093308dd08870858082907fa07cb079c076d071706e806b9068a065b062c05fd05ce05780549051a04eb04bc048d045e042f03d90383032d02d702730244021501e601d001ba01a4018e01780162014c01360120010a00f400de00c800640000)) else (if page < 7 then (0x1fa0bd0568277f417a0b5056fe830417a03dfd06082f413bfa0c105e82b7f41820bd05afe82f41760adfd06082f4177f00c005c82d81680a801c6082e4152099b905a82a4133820b905a8266e416e0a904ce082e416e099f605f02e016e0b2053025bd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbdc16e0a704bfa82d412a035b5052825406b7a0b505280d6e416a09501adc82d414a035bd05c82d406b6a0b304a80d6d41660a501af902e816c0b40598288125740b605a02cc1440920197902e81680b30510248065dc0be05802bc15408e0177702f81600af053023805d7e0af05380bfbc15e0ab053df82bc1560a7fd07682f415b780b005682a814808c0167602f01600ad0550290059d80b005682a814808c0167602f01600ad0550230059d80bc05802b414808c0165e82b414a02dad055829411bd40ba05702b01560a20455d82bc15602bbb05682ac057d60bb05682afac15e0ad055dd82bc15a0abb805802a414c0a404400a3a01600a90530290110028e805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41720a9014f482a414a029e905c82a414bd20b9054829fa41520a7052dc82a414e0a5e605b02b814e0a2043009adc14e087013f382a414e087,0xf410f120ee30eb40e850e560e270df80dc90d730d440d150ce60cb70c880c320bdc0b860b300ada0aab0a7c0a4d0a1e09ef09c009910962093308dd0887083107db07850756072706f806c90673061d05c70571051b04ec04bd04670438040903da03ab037c032602d0027a022401ce019f01700141011200e300b4005e002f0000) else (if page < 8 then (0xcf065823c09fde0cf065813fbc19e0cb047f7834419e04ffd076837419bd80dc06803341940c40466e034019a0ca0620230099d80d0066832818808c0267603701a00cd0650230099d80dc068033418808c02675833419604bdb066832c097d60cf066832f6c19e0cd065f403601a00c90630310111d20d10648127641a20c9024f4832418a049d90648314093d20c906381272418e0c5024f3831c10e047d7063821c08fce0d7063821f3c18e087023f3833c18e087d7067831c08fae0cf063821f9c1920c7043eb832418e087cf064831c10fce0cf064831f5c19e0c9063ea831410a045e506a831410b9a0c504281179419a0c5042ea833418a045d5066831410bca0d50668317541920c5042f283541920c5cd064831410baa0cd0648316000c105f02f01700b00504001820be05e02c01400408003041780b80580280081820bf05e81070017e0ba05b02b813c03eff05f827c07ffe0bf05780fffc17e0af04fff82fc16e03fff05f82dc13ffe0bf05b82bffc17e0bb01fff82fc1760afff05f82ec16ffe0c105f80fffc1820bf04fff830417e0afff06082fc16ffe0c105f82ef0017a0ba05a02b013803c,0xd700d410d120ce30cb40c850c2f0bd90b830b2d0ad70aa80a790a4a0a1b09c5099609670938090908da08ab087c084d081e07ef07c0079107620733070406d506a606770648061905ea05bb058c055d052e04ff04d004a10472041b03c4036d033e02e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000) else (0x3841be0d1030f0837c1ba0d9e006f83681ac0ce04f017bfc1be09f02fff837c19e05fff06f835c0bffe0df06b827ffc1be0d7067ff837c1b605fff06f836c1affe0e106f817ffc1c20df04fff83841be0cffd06e83340bbfa0dd06a8177f41ba0d504efe83741aa0cdfd07083740bbfa0e106e8277f41c20dd066fe83841ba0d5fd06e836c19bfa0dd06d8357e01c00d906b0350190058f806c83581a80c804c0163841b20c904cec8354192099e106c8354133c20d906a8327641ae0c904cf083641ae099d906b8354133c20df06c835fd81bc0d806b834818c096f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015bd81bc0d7069031812c056f706b831c0afbe0d7069825ff41ea0dd06afa03701b00d506903100a9b80d806a834818809402a7a03701b00d506902500a9e80dc06a834818809402a7a03701b00d506202500a9ea0d504a8157d41aa0c504aee835412a055dd06a831412bea0d906a8157641aa0c502aee83641aa055d506982540abea0d50698257541a60c504aee83541a6095f306b83541a7b60d706a834fb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04e,0xe7e0e4f0e200dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40bc50b960b670b380b090ada0aab0a7c0a4d0a1e09c809720943091408e508b608870858082907fa07a4074e06f806a2064c05f605a005710542051304bd0467041103bb03650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x7f83dc1ae077ff07b839c0effe0f7073835ffc1ee0f303bff83dc1e60b7f807a83c81c80d405a01d3f41ea0d505afe83d41ca0d5fd07a83cc16bfa0f50798357e81ec0f407983481640728003c41dc0ec07403401610007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c3c41d20d1038f883b41a2071f107683a40e3e20ed0748347c41de0e9038f883bc1d20d1f107783b40e3e20ef0768347c41de0ed074ff83bc15e06fff077833c0dffe0ef06782bffc1de0e7057ff83bc1ce0cff107782bc0dfe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7057ff83c41de0e7ff07883bc1d70107e83c41dbfa0ed06682b7f41da0e5056fe83b41ca0cdfd07883b40dbfa0f107682b7f41e20ed066fe83c41da0e5fd07683ac15bfa0ed0758337f41e20ed075fc03c01d20e607203200d1f00e907303901900a80347883a41920a9f10748394153e20e90728327a41ce0c9054f883a41ce0a9f1074839c193e80ec07403941880a40324001c20de06e03601a00a08003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00307083741a2061,0xdeb0dbc0d8d0d5e0d2f0d000caa0c7b0c4c0c1d0bee0b980b410aea0a940a3d09e609b709880959092a08fb08cc089d086e083f081007e107b207830754072506f606c706980669063a060b05dc05ad057d054e051f04f004c1049204630434040503d603a7035102fb02cc029d026e023f021001e1018b013400dd0086002f0000) else (0x1b505a6cc165af0576b4159ad0166ac155ab0156a4051a705369c04da50526940499900c65c12d9700b6541299500a4001fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581a80d306903301960ca4041fa0e1060c041fa0f1070c041fe0fd060c041fe0fd070c041fe0fd078c001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f7f83e81ec0ee06f02f80fdfe0ef06f82fffc1ee0ef05fff83dc1de0dfff07d837c17ffe0fb07782fffc1f60ef06fff83ec1ee0bfff07d83dc1df0107f83bc17f0107f83bc1bf0107f83dc1df0007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd076837417bfa0f507682f6020fd0768376020fd07a82f7f41f60ed05efe83ec1da0ddfd07d83d417b0107f83f41f7fe0fd07d81effc1fa0fb05dff83f41f60dbff07e83ec1d7fe0fd07d83cfe01ee0f2073035816c076,0x16b5169f16891673165d16471631161b160515ef15d915c315ad15971581156b1555153f1347114f0f570d5f0b67096f093f090f08df08af087f082807d1077a072306cd069e066f0640061105e205b305840555052504f504c5046e041703c00369031302bc028d025e022e01fe01cf01a001710141011200e300b4008500560000)) else (if page < 12 then (0x3c418e0ad038811c05b920b5056812406a02dc105a82ac082035015f8832c15207102580a7c41920a90388124053e20c105481c4082029f105a82a40e2035014e082d415204101a80a7c41660a903880cc053820ad054810405a029c9060829c092041013f8838414a0710308097841aa0a5030815404be20cd05281c409a025e106082940c2041012e4830414a049020809784192097030812402fe20c104b81c4082017c9060825c09204100be4830412a049020805601080402080ff81fbfa07cfd83ebf607afc83e3ee0f6fb81dbea0f4fa81d3e2070f783bbde06ef483a3d2068f08383c2060ef837bbe05eee8373ba05cec8163ae0d6eb815baa0d4ea8153a60d2e9814b9e0cee68333960cae483238e0c6e3811b8a0c4e28113820c0df82fb7e03ede82f37a03cdc80e36e0b6,0x97e093508ec08a3085a081107c8077f073606ed06a4065b061205c90580053704ee04a5045c041303ca03b3039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xa804980a2a005001393011cc024c03130018009ff022c0fdfc07e005f801c0017c008b030700180017ac056005e70138017160438600bc004581030008000bb601b002eb805c00bac04580b2b005800ba804580a2a005000b8b011cc022c03130018005f883841aa0710308157c41c20d303881840a7ee0e106781dc0c204ff107083340e2061026fb8384196077030812fc41c20cb0388184097ee0e106481dc0c2049f107083240e2061024f7838419206f0308127841ae0c9030815c093c20d306481840a6049e106783240c204f024f8833419207102681278419a0c90308134093e20cb06481c4096049e106583240c204b024fb83c41820770388107c41c20c10388184083de0e106081bc0c2041f106f83040e205f020f8833418207102681078419a0c10308134083c20cb0608184096041d306583040a604b020f883241820710248107841920c10308124083ba0c90608174092041cd064830409a049020f0831c1820610238107841920bf030812407fe20e105a81c40c2035e106582d40c204b01af8832416a07102480d7c41820b5038810406bc20c105a8184082035c906082d409204101af0832c15e06102580bfc41c20ad038818405be20c905681c409202d,0xe3c0e1a0df80de30dc10d9f0d7d0d5b0d390d170cf50cd30cb10c9c0c880c660c440c220c000bde0bbc0b9a0b780b630b410b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0x15c0ac01700b3f815007e0147802a00e0028e00540180051ac0a802b00a3501500540146702a009c028cc0540130051500430146002a0080028b605400d80515c0a801700a2b015002c0147f028c0fdfc07e011f801c0047c00a3030700180047ac0a302b6b0158047a80a302a6a01500479c0a3027670138047980a30266001000476c036011d700b8047580a30165600b0047500a30145400a0047fc09803f0063c013007000c7002600c0018d604c0158031a809802a00633813004e00c6602600980189802180630013004000c5b026006c018ae04c00b8031580980160062a013002800c5182600313002300c7f024c0fdfc07e009f801c0027c0093030700180027ac056009ea024c0a99c0930276701380272604386013c0049810300080013b601b004eb805c013ac04980b2b0058013,0x99d096e093f091008e108b2088308540825080307d407a5077607470725070306e106bf069d067b06590637061505f305d105af058d056b05490527050504e304c1049204630434040503d603a703780356032702f802c9029a026b02490227020501e301c1019f017d015b0139011700f500e000cc00aa00880066004400220000) else (0xbf45e7b4c593af8569fe07801f80e1fc0e003f0183f81ac07e02b7803580e0056e006b01800adfc0d403f0153c01a807002a7003500c0054d606a01580a9fc0ce03f013bc019c0700277003380c004ed6067015809da80ce02a013bf819807e0267803300e004ce00660180099ac0cc02b01335019805402667033009c04cfe03f010fc00e0043e0030010f580ac043d402a010f3809c043cc026010ff818007e0207003000c0040d60600158081a80c002a01033818004e020660300098040c00218103f816c07e01b7802d80e0036e005b018006dac0b602b00db5016c05401b6702d809c036b602180db0016c04001b7f02b80fc02ef005701c005dc00ae03000bb5815c0560176a02b80a802ece057013805d5c0430176002b808002eb605700d805dfc0ac03f00b3c01580700167002b00c002cd60560158059a80ac02a00b33815804e0166602b009802cac02180b3001580400165b02b006c02c,0xaec0ad40abc0aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806d606b406920670064e062c060a05db05ac057d054e051f04f004ce049f04700441041203e303b4039203630334030502d602a702780249022701f801c9019a016b013c010d00de00af0080005e002f0000)) else (if page < 16 then (0x1d804ed807fb00ffc0276c03bd005f40274c0279804ee013a804ec406342021a2031a2021a2009c401308026880371006c200dd004e200f8401fe009f006c7803e780bc01f3c01e007bc01e007f803c00f1a00d9a02d006da01d006cd0068016d00680165802eb005f802f40171200992029004c900480164802400f1c04e0078e017003ce017003c7007801e7007801ee00f003c501280162805400b0e00785002c60079801e180163002cc00b6005e005e046efc9c63bc48611,0x5d105be05aa059705850571055f054d053905260514050204ed04d804c404b0049c048904760462044f043c042b0418040503f403e303ce03ad038c036c034d0338031702f702d602b602a2028f027e026d02580237021601f501d401b30193017201520133011200f100dc00c700b400a2008e007b006900580048003000180000) else (if page < 17 then (0xe6053019f703980cfb81cc0a7ac09602bde06b015ef035812f681ac097bc0da06bce047013f7033809fb819c08fbc0ce027de067023f7037819f6819404bb40ca045f3039f581af9c0cfca065d6023ce023ce043b6053025df02d812ef816c0a7740b604bba05b029df02e816f88144093840a2049a204d024d102781269810e5810e3810e2810fb01980aff01d80aff01d80cf881040630406202982031016c101880bf101780b73011d60239c0472808f081040430404201d8202100fdf01f807ef807c01f7c03e017fc03e017be02100fdd00e8036e807402b7404201ddb02ddd80ee7c03f3a01d,0x7480727070606e506c406a3068206610640061f05fe05dd05bc059b057a055905380523050e04f904e404d004bc04a80487046604450424040303e203c103a0037f035e034a03360322030e02ee02ce02ae028d026c024b022a020a01f701e401d101be019d017c015b013a011900f800d800b7009600750054003f002a00150000) else (0x1b608bbb045ed824eec127b609fbb04fcf822e7c127b609dbb04ece822e741273e09dd3049cb824e54127a00b00500238118088d1058e88286c414362089d1046d882368411b1a089d1047d8823e8411f1e08dcf057823f3c13e08fcf047821ebc11e0879f047821f3415a08dcd04e8236b413a08dcd0468216b411a0859d04682172c1171e08b8d045e4826411332089042cc822410f8e0a7043e3825c10f4e097043e3823c10f4e08f043cb823c10f8a0a5042e2825410b4a095042d2823410b2a08d042d1821e4c10f16087a3042c982162c10b0e085,0x6b906a4068f067a06650650063b0626061105fc05e705d205bd05a80593057e05690520050b04f604e104cc04b704a2048d04780463044e04390424040203e003be039c037a03580336031402f202d002ae02990284026f024d022b020901e701c501a30181015f013d011b00f900d700b50093007e00690054003f002a00150000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x3cc1a60b3f707982cfdc1e60d3f507982cfd41e60d3f707a83cfac1960abef075832f9c18e0a7f7073829fdc1ce0c7ef073829fa41ce0a7f7074839fbc1d20e7e50628297d41ca0c5e90728297a41ca0c5f50748397b41d20e5f3075f9839f94147e60e5db069832fc41c20d1f10688327841a20c9f10688337841a20cdd10668327c41a20cfe1068833f4419e0c9d10678336ec1660abbf05d82aefc1760b3bd05d82cefc17a0bbf106082c7c41620a9c105882a7c41620adb105682a7c41620afb105782a6c415e0ade1060828784142099c105082668413a099e1050827e8413e099df05f827f7c13e08fdf04f825e7c12e08fbd04e8236f413a0959d04a82376817409e04e0248115b60bb,0x86608440822080007de07bc079a077807560734071206f006ce06ac068a066806460624060205e005be059c05870572055d05480526050404e204c0049e047c045a0438041603f403d203b0038e036c034a0328030602e402c202a0027e025c023a021801f601d401b20190016e014c012a010800e600c400a20080005e00150000) else (0x10007e83e81e80f106a83340f99e0c905302581100870036a0218108054cc04302100995406a03000f205c02c011008003500a7f83c417c0b0057829810e02efd07883841aa0d005002640c16007002000f206102b813c013fa0f807a03c01d80e006e030017808003e68033415a0a905002381110007e83d01d80dc06002f41680ac04e01f0079fa0f107083601aa0a003070035010007403081700b00550280110040014b604b01d80ac03e01c00c804c01e00c005a02400653819c0a803701780a0046014003b0010c08402056021810802c8003f41820b805a82c014004101fd801c008003b81840b0057028008002f0007f83f41b40c105c02d41600a004e0248115fe0da06082fc1380920454b815c06e02080dc06002f013003bfc1820bc05c02c0140040d00580280116088980499a6033015006c02e01400880280067e83c41da0b405282881080249a02d008203801a80c804801d00a6082d015209c04c825811008400c0053f41c20d806803040c005dfd07083601aa0d006082800c1c20c904c825812808800c58419c06e02f014009e0460077c038010007903b01a00c205c02c00e00136107802000e206e03401400614105601b00780300168090019fa0f106082f01700a00204001fa0e106803241400990300177c41700a905302200d2028f107382e01520a604400a3fc1fa0fb073039010ffe0b805b82c814c09601b5402181080289804302100316c08604200db5013807402e01600aa04401e008003a01400670832417009904b02200313605b01d808203801b80bc052016f1064828c051f40be05e02ec1640aaff07883b01d00d005801c2580ac036010406a0300168090019fa0f107703a01a00b00386802c014008c044003e580ac03600f006a03001680a4019b00b7050026412808800c7883241520a605202200512805401a007003001780a400f0007e83841b00d506802800c1fe0ee06b834019e0c9047013b681aa0ba04f026412a0920457203501980c804201100480140060027e82c015a0aa05202300597c0b805181e40ee057,0x17b9175516ff16d016a1162315c0155d14f9146f14191381132b129411ef117e114f112010af10310f990f430ed20e7c0e400e280db70d540ce30c660c100bad0b570af30a690a0509a1094b08da0884082e07e5078f076007310702066b061505a40575052c04d60465040f03c6035502ff02a9024501e1017e011b009f00490000)) else (if page < 21 then (0x10007083781b80d80307883841bc0d80608182580ac01f80f006002f016809c04800ca403200d005802a8134092008e805802a4148088017809c00fd80bb05802b414808c0166e03341780a004e8252000ff07083701a009f0304001fa0fa076037016a07cbc03e010007903401600aa035014e6831014809404402140097007802000e206b0340140061b00d505c02801320880428063701820ad050027412801cb404201d008803c01c009002800c004e406a03301900b404201d008803c01c009002b041620700147f83c41dc0e807082c00e12c05601b007802d0150093fc1fa0f107703401600ad03850018008002080f8078038ff07082f814009f04c821c03dfa0e106082f81700ad0506082fc14408604201e40ee057a9052828810c08401a8097901680ac0528288108035016d801fe0df06782000c20580280083541700a004c8258110018ee06f036c1a00cf066831811d7807f83dc1ae08003c81a00b0038b0038010007703081600ae05002380828e04201100480140060024b815c06e02780f806002f0137c02a010007903a01a00b003801800a404c008cc06401b00d005c02c014009a0490220030011b409e04e024811403bfd06d030417a09e049022af00f804001e40d006102b80e006ffa0dd03081775c1920b70548280132018a403200d005802b814009e0490044b015806c01a80c005a02a0064001820bb05c02c0140040ff06f83681ae0ba04e0248115600a7038019c06102f016009e04d0230114013e20c1051820406d4c06601b00c2055028013408800cb7c59304f027003c01cbc03e01ea07903b01a00b003801aca40a00300100038018008b405401d00d003c01c00d40600290120050011ac086042015ab810c084017780218108070ce043021009dc00860420183001520a7042010006dfe0d806b834818c09602b7e83e01e20dc06a034019a0c105e02d011807c03a0133c01da0ea07203301597807c02000f206802c015c0820378003541920a004c01800ba018fd06682f01600ad05200b3401980b0056028013808e045022010800c,0x17d5178b174216c4166015fd15a7155e150714b0143f13e91385132212cc125011ba118b113510de107b10240fc10f6b0f080eb20e4f0dde0d880d250cb40c360bdf0b7b0ae40a4d0a0409ae093d090e08b8084707e3078c07290691065505e40598052704d00439040a03db03ac037d034e030502af01fe01b5014400e0008a0000) else (0x76b07f01fb761b17631a7f621a77611a6f4f19df4e19d74d19cf26189725188f2418871d184f1117ef1017e70817a6fc1746d215f64c1176060f96050f8fde1dbec433bd80673880b570e169da4088004568043021000c0049d61000407f83f41c20db06802800c1fe0f106082f01700af0507f83841b80cf0608182000ff070837019e0a00306a02d0138095042015406bd80c105a82c015a0a904600b292050018008001c00c0045040a003001000380180088003fc1e20ec06782c00e1fe0fd07a03c41760ad03e7b01f80ee07203501980c805602100d80458806402a013008a0420110048014006002514084022009002800c004f106482e01520a601450018008002080e006a02d0107f83c41820b704c8103fc1dc0b705802bc15208e0174a0150075038812407a03801a80a6500a803881240700290124001fe0f107083701b60d80504a015006801c00d405a0290047f83f41e20e805802bc15a070ff07e83681820b805802801380920450102580ac03600f006a030016803000bd80dc066832818804cab03580ec06102c015c09e04900b53819c06e02f014009e046017eb02d80ec05e02c015c08c03e01c00dc04c016ff07883a01c20b005781c39816c0ae053828810c037017cb815c07102780f805e026f107703a019a0b005681c3fc1fa0f107703a01600ad03877037819e0ca063013aa60420110048014006002454084022009002800c004,0x106f104a1032101a10020fea0fd20fba0fa20f8a0f720f5a0f420f2a0f120efa0ee20eca0eb20e9a0e820e6b0e540e3d0e260e0f0deb0dac0d870d310cdb0c920c3b0be50b820b2b0ad40a7d0a27099d091308bc0873080f07c6076306f2069b063705d3057004e60475042c03bb035702c0026a020701b0015a00f700ae00570000))) else (if page < 24 then (if page < 23 then (0x53410c046013005801c008003d0410c046013005801c008003d241080440120050018008002cb41080440120050018008002cbc1080440120050018008002ca41080440120050018008002d341080440120050018008002de41080440120050018008002d541080440120050018008002c3620583481a005202843220483480a50d881a0d002840c1f183280950307c60c60234081ef831808df20ee41880be02200fbe21db831017c04401f77038f05e00f3b61c682f0079db0e34170038e386c60b205800c8061c60d841640b001900c38c1b182c00611708660d802c43706c01633a18882800419c0c3c1400209d44c107a01d2d4047022001c008b5011c08c0070032ca15a413009200c004abe02481140120055922b48248025648114086042002800c004ad008a04200280095a0114086005001ba183c80e5d0c1e0070e060ea07303900d406603274238183a81c806a03274238183981c806603271637683900c9840bf60ae0175e82de82a01440280115e62e882a0051740b4a0a204f008803d7a0b7e0a20115e62de8288045740b4e0a20115bc2d3827803d6f0b2609c00e5a62be8270039648afa09800c64e31282e8075930c460ba01d6122f482b0059840bce0ac0165fa2e882b0059bb8d8a0da02d6ec36183680b5b1c1b405ad8c69d06a01534f833809dbbc1c0060,0xf7b0f170eb30e4f0deb0d870d230cbf0c5b0bf70bab0b790b470b150ae30ab10a660a1b09ea09b90988093d08f208c1088f086a0839080807d60798075a070e06cf069d0644060505c605a1057c052304d7048b0459042703db03a9035d032b02f902c702950263023101ff01cd019b01690137010500d300a1007c004a00250000) else (0x6f02f814009f04b023a9c0ce037014008c00ba603300b8050022010c0192805401a0070030014808e980cc04201b00b804e022009002800c004a703380dc050023010c01dd80bc05802b415208c04280b3d01b80db06c035c1aa09402a7e83d01b60d806b8354188054b7859304f0273f41820be05c02c0140040a703380e406e03301900a004f026811808402200900380140060024001820bc05b82c0140040a703380dc05e028013c08c007bc03e010007903401600aa04101af403841a00c90630310132088a603f41c20dd036014009a04400657021810804f007fe83b016a0b005682a411802cfd070837417409e049022ae00fd07803b41000710340140061dc0e406f0350190084022009002800c004ee072035019008e04201100480140060024001c20dc068032414009903060828c13202897042006002ffc08604201fa9c108028013d4829c108027fd07681b6800e406a03301900c0042020008804201e00e00630207203501980c80420115dc0e406a0330190084022b781c80d406603201080456d03901a80cc064021008a8a07203501980c80420114940e406a03301900840228a81c80d406603201080456f02d00e803c01c009002ada05a01d007803801200557c0b403a00f007002400aae816807401e00e00480155302d00e803c01c009002a9605a01d00780380120054fc0b403a00f007002400a92816807401e00e00480156d046013005801c006802800945046013005801c00680280096f021008802400a0030012da042011004801400600252c084022009002800c00499810804401200500180094907201d00d806803281100492d07201d00d806803281100497907201d00d806803281100494904f017807c02000f805801d0805002200c004802000a0038018008002dc40a0030010003801800896814006002000700300112f02800c004000e0060022f2050018008001c00c0045540a00300100038018008a4821808c02600b003801000796821808c02600b0038010007,0x170b16c21678162115ca154014e91486142313c0138e1338125f120811a4113310d0105f10230fc00f6a0ef90e700de70d830d540d250cf60cc70c980c760bd20b7b0b240acd0a760a1f09c80971091a08c3086c081507be0767071006b9065505f1059a054304ec0495043103cd03690305027b022401cd0176011f00c800640000)) else (if page < 25 then (0x1a00ce05802b814009e04602281100860077e83c41d00e105802b40e16e0b505682a414c0880147f83c41d80e806082c015e070b260cc0267e83c41c20d505002640c1c00c804001a00c205802b814009e0490100022b4052019008a03401600ae05502801240140088003fc1e20e806802c00de04f017dbc2b4827012401c0096402100d0058028012408802400a0030010005bc03e010007903981600ae03801ad9307002140c0022e006a017409a01de106782c013208e0460223a01820b80548290110028f106482e01520a404400a2900c803401600ae050024801ff41d80eb06d834019a0c402676036c1a00cd06202300992805401a006a03001480980112805401a006e03501780a40115a01140490050027fc1fa0e106f83401820bd04902280c15208900c7f83f41c20df06e82e812408afd07083341880ad0266802c014e0a0046021fb81bc0d7068033c10e04ef807803ac1d20c80344001e20ee07603a00e1c20cf058027c118088ff07883a019e0c10385301fa0e106e81f00e2055026812405b40040010407c03801a80c003b880ad05202501100850027140aa04d9602b00e204d01e00c005a024e406a033010806a029012808802400a003001326164c1740a204f027004401ed805b82a41400990438063541920a404c8230110085b7c56904f027012401e00e004a980cc03881700a004d02200b7541920ad05482501100859402b414a08503400e00600290046202b4152094046022010b64812408a0420048014004fd07603841a00cd06202300995808f02700b8059e00ee05f02c014c08e03800bbb01780b0056822c059e00a905381c005e027ca035016809c04b02100e803c01c009002ae00f004001c40d005002680b7041720b70140062580ac03881b007803501680a4019fc0ec06e034018808c03f0133f41c20d506803241820a0030592049022810c012005001b401600a004a8238110085cc043021005a00dce05f82b811e08a043003ad010805e02d015808803c01c009002800c004,0x172d16a3164d15f71594156f1519148213e81377132b1294122311e411a8115210fc10a610420fdf0f890f250ec10e820e050de30d800d370cee0c980c4f0c050bbc0b730af50a910a3b0a1809b4091e08b80862080c07a6074206ec067b062505cc0569052d04ca0481043803ae034a030e029d023a01d7017e012800ec00960000) else (if page < 26 then (0x3fc1c20cf06302bc09d6808403c815408803c01c00d404800c0040017c01600a605201c00d2028ff07e83d81dc0de05f01fbd81bc0d806b835418c0ba04e026412408a02b78036018c0ba04e02580f2077038015806f9008402c0140092046022009002800c0040017fc1de0df05b82a414c09904b00da000ff07d03d81bc0af03f7e837015a0a004e8264118085fd05d82c015e0ad052023005960078038010007002c015c09e020f607983781ae0d506483180ad9008403401600920440188090028005f804202000f207603a01600880380120050018008002ed02e8142099049022bfc1600af055029811c02ea0030010004101d80e006e035fd07883a01a00cd05802040e1800b705782901320400144001fe0f607703801ac0ce05f02780fc05e9b02d80ec03e01c00dc01e0078003f41e80ec06e02ec0f9d00b705802a41480880145e01f00f504001e40d005802080d69c0ce03701ac0bc04f026811bf41e20ee06802c00f2069024fb03781ae0d506302580ade20cf05f02bc14c02efd07883b81920a90384d016807902a80f007003501200178183c00e1a20c4052025010bac0b604b824811e016e2e0f003901c00d4066ab03580ec05802b813c08c03700fd501a805c02c01540a404401aca00f204901b80bc052024ff078836c19e0c6047013a580ac01e00c004800be005102100c004201100480092e05701ac07c030017809801d3405a01d0078038012008eac0d603b01600ae04300b77037819e0cd063021c09d6007002000c205802b813c041ba0d405a025412408400a6a02f414a0950490053fc1e20e106c033c140060ff07e83841ae0d50500183fc1de0df05c02dc14c09601b5c02c01520a404401e40d2049cc05e82b011a08a0420032800c003c818408203e01c00c3fc1fa0fb04f027012408ad706a8280132094044021c031a20b805a027013209604200d4030005fd07883041600ad05202300590007e83e81d80d505e01f3cc1b80d806a8310128054d505682a41320880428117fc1e20c105c02bc140040fd07883041700ad0500103fc1e20e8073835c152087,0x181617cd173616e0168a15f3156914d21462140b13a8134512d4127111f4114310fa10a410400fdd0f870efc0e980e410deb0d7a0d160cb30c5d0c140bcb0b5a0b350af90ab00a6409f3098f093808e20898083507d1077a072306cd0669061305ca0574051e04bb04580402039e034802e50268020501ae0158010200ac00560000) else (0x1da8e075a02500a804501c40d00490238114070030014802a900c8034016009e049003e8033c1940c604701840be0578003fc1fa0e106c034017409c0428183fc1fa0c105e02e016e0b00507e835415a0a004e8217fc1fa0c105e02c015e0a00207803a01700b005302200e0028f0054829410a07002080f7141800850248114081800490200026e00fd07683341000710340140061fa0f1074038419a0b00387c032010007903b01a00b004902200e0043800400030013f41e20ec0740384160070f606f035c1aa0c904b021c0ade80dc06b835418809402a4041fe0f103001037c14729042015409a0350120030010005fd078828c052025002fe836817a0ad04f0248115fa0f1051813401b4e06701b80bc057027812401d46049004f8828c07a035fd07883841b009d0307602f015a0aa05200b3fc1fa0da060828c13c09ca302053819c06e02f015c09e049017ca00d003801a80b40520260046702180dc05e028013c08c02600b002000f0007e83c41d00cd05801c2f00f803c81d00d005802b80e006f0007f83f41c20cf06682800c17903401600a004902301100112803400dc06a03001780b40520089402a00f206801b80bc0520089401a007002f014809000fc80d4066026812408a0420110048014006f406c03541880bd04e8152dc1600a304c80a3b80fc07203801bc0d40660320138084022a081840ae03e00f803800f4609903c81a40930007783841b80d0067832c140060e1064826412c08802a80d4030015f1058028c01a005fd076036c1a00cd04601300974804c82240d00580280113fc1fa0e106f034019a0a00307602d014409504302100aa04ce406a033019008403300500180097e0b805382801320940440210031de0ba05702b01560a20457883941700b005682a4110028ff07e83c419e0b005681c2b8158031014f883bc15007e02080c6000f107403341600ad038780300082031,0x15e515cd152614cf146c13ee138b134212df127c122611dd11ae113d10e7105d102e0fd80f750f1f0ee20ecd0e5c0e130dbd0d810d1d0cfb0ccc0c830c3a0be40bcf0b6b0b070a7d0a2609b5095108ed087c081807c1073806e206a6061c05c50589051804a8046c040903b2034f02ec027d020d01b7015400fe00cf0086002f0000))))) else (if page < 31 then (if page < 29 then (if page < 28 then (0x1980920450218098006c805401a00b005002480e006002900a802000b580a803601a007803801680a404800c0047b03b81d00e7063029ba01700b005782a4144092045021c051520a704380d805d4803c81600a00490230110052008b260ac051027005802200f0072c983681740a204f027008402200f0073401820b0051026412408e046022b5419a0b50548288114085e805c02d41600a9051022810a028d50668290128088042d201900a803401600a004601400225c0ad05581b807c030017809801d88cafa0ba05402880b403a014007803944093045016807401e00e7903901a80d2049021008802400a003001264112028d0058028013208b0145401c80d4066032016807402800f00729205002780c005e0200060022800c002080f80700350168083fc1fa0c105b82d41600a0ff07883041600af053023805d4e06701840b6050027813408c00e9702b81520a704201b807c030017803a6a0ac03600f006002d0120033f41e20c105a82a4140040b002000c205e02e01600a0041ff07702ec1600af055023805d1c04e02100fc05c022009003c0140060024001fe0f107603a019e0b0ff07e83ec19a09e0490234115bc0be05b828013e0990477f83b816e0b005782a815202ebc05501f00d403c81a00be05c02c015c0aa04402080d7fc1e20e106b82640c179064030010006802c015409a04902080f8071c20d705b82a4132018a403200b00500278124088007bc83200d0058028012408c044fd070836019a0c10304001fe0c105c02bc140040fd078830414602c86042002e000ff070835c1920a00306a02f41700b0054829812a09204400a00296007001e40c205c02c01400837807c02000f2074034016006e035a681a00b00500248118088008ddc57d06d028813c09c04902280b402200f007002400ac9457d05d028807402200f0073da0fdf1068033415a0a004702229205502200d405200c0040017401600ae04f024811006002f0100030011ae0a604c8238110087023801bbc17e0ab05102280552805401e409204101480900115a01f00a804502000f2074034016007003701680a40140088003f81e20e805801f80e000f003d801c008003081700b00319402a00f206801a80c0052005,0x1985193c18a5181b17d21755171916a8164215c2155214fc148c144313d2136112e1128b120211e01197111a10b610520ffc0f990f280eaa0e460df00d8c0d290c9f0c480be50b8f0b2c0a7a0a310999095008ec0888083f07e807ac078a073306a9064505d4057004bc0456044003ea038602fd029a025101ed012c00bb00640000) else (0x18c096047022010e084014009c00dfa0f306e03601ae0d504a01537715f414406102e813408403a01100780395a419809202656906a02480a9fa0ec07403941aa0c405682a40c9fe0ee074039c1ae0c6054821f1815e0a904b022010ffe0f107783a01ae0d50648318144099044021c0ad4908003f41f00ec06e030010007c03c81a00b004101c00d4060020c005602000e204d02080e006a02d0100017e01c008003c81a00c205802a814009a04101ae102f816809e04201d00880380120050018009740b605a02cc10e03701af403901b00d406803301920c60440210089c80b4056029414408401a80170010004f02481040700370178080018008a483380dc05e02b813c09200eff07e83c419c0a904201c00bc05802b814009e049022009002800e006002000bfe0f107783b01d00d706a83181880b9054826412a08e044021c0c8056fd07903c41da0e60517f83cc1ae0d5063026412c056ff07e83c41de0ec06a833414408c03e0133fc1fa0f1074033c160070ddc57d051016808403a0110078039a80c806282b41520a50227e83d41d40e605a828a881320920450227981ac0ce064031c093c80d406603140aa005ff07903c41de0e40516d03581a80d3049015c0ab0007e83c41d80e406e03401780b005101f00e1fe0f7075039016e0a2ddc62304e810bfc1fa0fb0730390145b40ce066032c11404f026eee2c98288084022b2a0a2021008b3b19340859d0c96042ce46490216763258300084040c9e042d4066031415a0a90528113a01700b005482981480a2049022ba81b40cc0658228095d40da067032c11404aea067033019608a0257903681ac0d3049014bc81b40d406982480a5c80d40640314108044f207503981c80a2a2049022810c084ea06d03381980cb0457203501980c504201135819c0c8063821808dcc0d6067032018e046e606b033818e0860237303381900c7043011b901a80cc0640314089c80cc0640314108044e806b83541a00cf064828812408a042ca015006801c00bc052007,0x172d16bd165a15cd159b156914f91496144d13a912d0124611af111910c310390fd60f4c0ee80de90d040cbb0c580bce0b780b050aaf0a660a2a09e10998094f08f90861081807e6079d0747070806d606b1068c06670628061005ba054a050104b8046f042603dd03940358031c02d3028a024101f801af0166011d00d400570000)) else (if page < 30 then (0x7e83c41da0e806703301820b0054821c108066032014009a04902000d406002801080635417e0b8053828013208804382100310007e83e81f00ec06683000f807903401840b005002080e006a030ec05802b414808b0164001fe0fa077035c17c07e8003f41e80ee07503981c80dc06002d01580a204302100fc07c03b80f3fc1e20ec07403241600a902480a69210007e83e01d80d506001f00f206803081600a004d02080e006a030f806401e40d006102c015409a04902080d40116008003fc1f40f6077035c10007e03081600a0020b003fc1be0d704001840b00500106002000a004d02080e006a030016808001c008f107403981ca0b005702b415209904402181080288003fc1f40f307703781ae07efd076034019a0c404e8132000e106e03541a00a004c81840bf6006c83581aa0ac04c82000ee06102c014008e02c01076a2b48288124042011004be01900c004202000f206802c014009a04902080e006a030010002000b7905402100f206802200d405201400400172015008403401600aa05002480e006a0290040017b80fc07203801bc0d4066032010805c022fe05f81f808203fb003f41ba0cd03c81840b0050020ea033010e04c02481168210007e83e81f00ec06a81f00f206803081600a004101afe83c41da0c0043820009804101c00d40410007e83e81f00ec06a83000f807903401840b005002681040700350184001e20ec06803001600a803f01040634907f83f41f00f107483001600a904381f80f807903401840b0050026810407003500c5e02c00ff07e83e01e20ed07482a410e07e03c81a00c205802a01400820380160063e01ee0f2073035816c079e0066030015807903901b00cc06403081700b0050027813408404101c00d40180060026a83401700b005002641180880438062000fd07d03d01aa0cc056023411408403e0032f00ff07e83e81f00f1072035419a0b005101f00f20680308160070035bc03e00f207403881a00c205801c5301fa0f107683981b00d50660310144094030814009a0440067f83e81e80f306b8354164072ff07e83e81e20e406a83341600a203e01c35c1aa0b8050026410e018ff07e835c1aa0ca05d028013c0990438063e01800a804202000f2058026812408203801a80a4040008002fc03641ae09904381e40d006102c014009a04101a8013e01c00d404382000f206803081600a004d02080d40099c0c803701a00c205802b813c09200e0045241ac07603081600ae04f024805b3010e04c0025241f00c004202000f206802c011008203801a80c004000c0040016b482b014409c04900b004401e00e5001800b605702b010004101c00d4060020f106882e0132096044021c0f206102c013409204101a8060009fa0ec0708340188087026011401bf00c005402000f2058028012408203801a80c00520200070030011d80dc0680334118055026012408b2908003f41f00ec06e030010007c03c81a00b004101c00d4060020fd07883b409802ca483e01800a804001e40d005802080e006a029010002300150080034010407003501680a4040008b083e01800a804001e40d005802080e006a02901000235010e0540027f83f41e40f107403401600a20384001fe0fd07083401680ae04c822010e08402b00d405c018ee05f02c015e0a6047010407e037,0x25c724ae24312358230f22b821d22162207c1fe51f401ecf1e381d941d301cda1c691bb71b5e1a7919ee194a18c01884181317ca170b1681159b151d140312f612a01187110a10720f8c0f1b0e4f0dec0d620d0c0c820bb70b060a5509cb095a092b085207df075406890619054104d103f803bc030a028001ce019f012f00700000) else (0x1700a004c824c110018b404201e40aa04901e00e006a024006002000b820bf05a02a414e09c04c821c10803500c0016500d606702d815c0ac03c812408e03801a80a4011ac0ce05b012408e0368003f41e20cd05801e40d2049ff07e83e01e20ec06a03341820bc058026410e07c03c8130080035ff07e83ec1bc0be0500270132092047022810ffe0fd07c03c41a80cd06082f016009904381f00e804c0204a01fe0fd07883b019a0c105b02c01500a004381f00f204902000e006a02901200236014009904b022006a01800a80176818c0ba053027013209204702281100870037f83f41e20cd06082f01600a004e021c0f8040ff07e83e81e20cd06082f01600a004381f0081fe0f107603241600a902480a6900ff07883b01600a2050021810807003401600a00490220060011e20c105c02d81680b005702b01520a20440218108028e806082e016c0b405802b81580a9051022010c0840144001fa0f105f82e016c0b405802a414408804302100f206902480d6580ac035813406a03001780b7601440a004c82281100860420063601400990498220031fe0f107603a01600ac05401a00b0050026812408803c01c00d405a0290047f83f41e20d506883041600ac04c821c09a04902381000580189b02d812e08403c815c07c03801b8098031fe0fd07883a41aa0c105e82c015009904382100f807902c014009a049022010007003501480600100058003fc1fa0d506803301820bd058026410e084026812408e04001600626010e0180024001fe0fd07883b41cc0dc06a82f014408703e7f83f41ba0d506082fc10ffa0d505e02b414009d04cd3019806102d814c0a004d0220032c984001fe0fd06082c01500a00490228080028c460da05d016808403ad8c64d02162506d02e80854e06702b815806e02f014009e0460166b02d80f207703380da000fd07d03cc1b80d505e01f2000f107703b01d00c90587c02d815c0ac05402000f206802c01540700350148023fc1fa0f107683501820b0054028012408a04201d00b8058028013408804001a80a3fc1fa0d706a832817c0ba050026410e0189b02d80ec07501f00e006e03500b00575816c0ac03c81dc059ac0ce057012408e02ea483e016c0b405601e40e806a034016009a03c01c00d4060029012002000c004c9a0da02d010be01e20e906a03441700b405802b01520a20500270132087042016006a02800c4001fe0fd07d03c41de0ec06d835414407c8003f41f40ec07283701aa07cea067033019608a0278137a01ce0b005482901100870147f83f41e20e806082c0152099043821009a04001a80a0031980bd0560234114084bc83300d805c028013408800cd606702b00920470167e83741aa0cc04001b00c205802801340880200064001fe0fd07883bc1d80e406e035414407cbc03e0100079039816007003701aeb026009e0490238063fc1e20c105802a41300870170063f41e20ed07403501820b0054826410e08402000d40500188003a01aa0c105802a41320870420100050018,0x227d2234219d2106206120181fb41edc1e451d871c7a1c0a1b731adc1a4519e21909185817a716ce166a15fa15b114bf13f41369121c11361107106f10190fc30f520eb80e6c0e470e150d970d4e0cea0c930be20ad60a4c09ce0985093c083c080a070b0680061c05c6056304a5045c03f803af030b0280020f01c6015600980000))) else (if page < 33 then (if page < 32 then (0xbc03e01ac0b604001e40e406a03401980c805802101040140060026b01c80d4066032015808400a0030012b00e406a03301900580060027903b81c80cf0668318152096044021c09daa0b7054828013208700c5c01e008003881a00a004f017f802b010007103601a00a003c0168090019fe0d705f028013e0878003fc1fa0ec06e03041780ad050027812809204501f0039fe0fd06082a4132087042010006a02800c00166812805a02b80f206a033019009203c01c00dc06a03001680a4044012005002000c0048003e81f00f005f82d01580a904e021c10807e03c81840b004902000e006a02800c0012000fa07c03c01a80bf05c02d01600a9050027010e08403f01a00c205802480d40500180027f021c10807e0024b015806b01e00c005a0240066ef07f83f41f607203501980c9c0c1fe0fd07d81c80d40660325201fe0fd07b03d01ae0d5062030416009904381a00b005602a014009204000c0022da0ac0160018009aa0c105b826410e018ff07e83b01aa0c105802b413208703e0103c010e0840380012920ff07e83e01d80dc060827013208704001f00f206803081600a003801a8082000ff06082dc1600990207c021010007903401600aa04901c00d405a008002c001fe0fd07603541780ad050027813208703e7802a00f2069024d201aa0cd06281a00b005002480230017a0b4056027c13803cf806c03001680a8050026412808801c00625208402a812406a024006002000bfe0fd06a830416a0b004f026412e088043006002d580a804302100f206c02481040700350060022500fd06683041600a804302100f206802481040700350047f83f41f60f107482a4145fa0f106683241820b005481240832807f02a00fc079034010406a0059402a00f206802080d4052005ff07883b01a00c906082c0152049020d2419c09802800c005e02000c0030011d00d005e82e01600ac054828013208704200d4050018002ff83f41e20ec06082c015209904382100f8079034812406a02800c0017fc1fa0f807883b01820b0054826410e08403e01e40c2058026012408203501400600090007f83f41e20ec06a83341600a004e026411c08703e01c3fc1fa0f107683541820b0054826410e08403e01e40c205802681240820350140063901700ac05382941440a004c822010e08401a806000b0007f83f41e20ed06e035417e0bc05c02a41440a004c822010e08403e00a0031fe0fd07883b01aa0d006603041600a904c821c10807c00c4001fe0fd07603541780a004f026411808703e7f83f41f00f107603041600a904c821c10807e03e01e40c205802a013409204101a80a0030004ff07e83c41d80d506803341820b005482880f804d020c001fe0fd07883b01aa0d006682c01520a203e01c2000ff07e83c41de0ec07483701aa0a905101f2000ff07e83c41d80d506802f01600a9050026410e07cac05401b00d004101c00d405a0290040016b015006c034010407003501680a40180088003f41e20b005401e40d204c024d801fe0fd07d830413809904382000c20580280082c00ff05f028013e09904b023810e08003081600a002000f5801fe0e005f028013e09604702000c2058028008003df00c804001e40d005802a814009204101a802000be20d406882a010807902c014009804901c00d40100058003fc1fa0f107783b01aa0bc050026410e07cb8051028013208a0440218108018,0x26c025e7256a2507247d242723c3233922f02231219a20801f661e3f1e031d9f1d391cd31bc61b891b401ab61a7a197a1923187f17e717ab173a16e4165a15e9154514ae13ef1399132912b8125411d71159109b0fb60e9d0dde0cd20c210b210a6309cb089807e7074206aa05f8056e04e4047303ce030f025d01b9010800700000) else (0xfd078830416a0990207f83f41e20c105401e40d204901b809c00f6c08603c815c08c03e01c00dc04c00e004001e9210007f83f41e20e8067033015c07002e014009e04d023011007c030017809801c00cfd07c02100fc07c03c81840b004901a8060011f00f0074839018e068024ff83f41f00f006082e010e08403f01a00c2058024810006c0350140062000fd07d03e01d80e405e02d016607c03a7e83c41820b804382100fc04001b00d4050018f107482d01580a905282881080248003041600a803f010006c02800c7f83f41980c1054826410e084026010006a02800c7c03501a20cd06402e014009904a02200b0018f807003501900b8050026412808802c0063fc1fa0f407603541820a904c821810807c0160062c00e003c81840b0050026811408200db003fc1fa0f407203701780b0051024810c08403e01e40c2058028013408404101f80e80380060025241fe0fd07c03d01e00ec06a830010007c03c81840b005002080e006a030f806002a010007903681600a004d024811408203801a80c00520200070022181080139403fc1fa0a804c8218108079034010007003500451022810c084011d802b80e006e02000f807903081600a8050026010404001ca3035810e06602b013808e042ec06e035419a0c90460132c00fd07702f813007e03c81dc0c2058028010406e018b003fc1fa0f6077035c17c08003f01840b00500105802800ff07e83e01d80d406683041700b0056826410e07c03c81d00c205802801040700350185e01fc0f806b02d810007e03c81a00b0041b003fc1fa0f4076035418209e04c821c10007c03081600a0020b003f41ba0d503c81840b0050020eb83541820bd050026410e04100c74035416e0a904c821c050018b003fc1fa0f406a82f015a09904381f00f206102c014009a04202080fc07402200e0048014004ff07e83d01c20dc06a82f015a099049022810e07c01fde01f00d605b02000f206802c0104027fe0fd07d03d01c20dc05e01f2e20500180080016008b6057010407e023ff05b82a413208703b80fe9006802c01400920430045040a0030010002c011780a003fc1fa0f807803b01b80c004001f00f206802c01040700350180083fc1fa0f807a03c01d80dc06002000f804101e80d7fc1c20a004f826410e03f00f5e42c00ff07001f80f206f03681a80d006102c013409204101f80e806001c004001a800ff06002d81580a904382000de04101f80e006a0300105801c007903081600a004d021010407e03a011007002400a0030013fc1fa0f807a03c01d80dc06002f010007cbc81400600200058022680b403a00e006a024009d201d80dc06682300d005802a81400980490230022da05a01d008c03c01cff07e83e01d80e407083701a80cd06002f016807c03c81d00d006102c014008203801a80c2000ff07e83e01d80e406e035019a0c005e02d00f807903a01a00c205802801040700350185801c007903081600aa050021010407e03a011007002400a0030012f816808403f01d008803801200500180091c06f027010807e02200f004801e00a0030012da12807e83341780ad05401e40de06a03401980c804902080fc07003501800b00100060025802800ff07e83e01d80dc06a03341820b805802b413208704001f00e806102c014008203801a80c3d41680ac0528288108035016de01f00d605b02b0100079034016008202cff07e83b01aa0c1056827813208703e6a02e01680a004e026412c088042015406a018,0x27b4276b26e1264a253024992443235e22d3223c21cc215b20b720201f961ef21e741d331c401b4e1b2c1a871a4b198c192818d21820177b164715bc14f0147f140f13ac127811c7114910e6109c1060100a0fb30f690e760dd20d6f0c620ba30aca0a4009f6099f08fa08b0078a0663058a0501046a03430202019f011400970000)) else (if page < 34 then (0xa804280a000dfa0f8070032018209d04c823010a08003c81840b004d02480d405002000c001bf41f007e03e01e40c2058024810006a0180045c419c06e028013c0940460075241fe0fd07883b81a00c005801c00a0040017808001c008ff07e83c81e20ef06802c01520a20384a41f008003c81a00b005501a80a7fc1ec0f306d02e016e0a604f027010a036aa035013209504281d00b805802a8113fc1b40bf05b827010b700ad05482981100850147f83f41ec0de06782f815e07eff06d02fc1740b704e02481150007f83e81f00f607703581a80cf06402dc14009904281f80b0018d506482dc1400990428063a41a20c405c82a4128085e406a03301900a404a02301100850220012f208602300dc05e016004001e000ff07e83d81dc0de06002d815c09e04281f806e02fce057025c11e08a043003bf41e60d706a831013209402a6b835414009f04c8214031c0c2e00ff07e83ec1e008003901c40d005001780b7e01ea0f20758350168074a403f81ac0c803f01a00b0050024801ee016c0b005702a414009e04c8214050018003eb02d813c09704902180ae007ce03901a80cc064027010800c004ba05b027813808501b001a500b605602a00d003801a80bc052008fd076035419e0cd0428133c01ac070024811c00ffe0fd07d82dc13809904b824811564c1740ae051027813802ef004281c000d64c1500a20147c03c015c08003c81c40d0058028013c08403701a80bc05a022009002800c004f005702000e2068028013c07c02f0137f83f41e20cf06082f817a0a904281fbf41d80e807283541520850327e83e01e20d406803041780b404e826011807c03a0130031fa0d505e028013a085ff078830417e0ba054827013208502000d8050018bf05c02dc1600a9050026411a0850140062e016e0b00548290110028013f882fc1700b705802a414009904281e40d20490140063c41740b805b02c01520a004f027013208503c81a40920370140063581740b60510278138097049022810c0370037883241820a904c82381100850146b82e014009904a02200310006082c015007e03c810007203500c4001fe0fd07b03b81bc0c104e02140fd0007f83f41e20cf06682c00e13607f83541820bf05e82d813208803b015c0700370130062580ac036013407803501680a7f41e20d5049022810c085026001bf41d80d5068033410a04c96035815c0ac03c81dc0ea04d02100dc06a0300030012580d605702b00e4066032015809a04201a80c000c004ec07283701a00cd04602140999c0c6033015809c047021004800c004d4042815000de20cd060826411c085ce05f82b811e085,0x1e141de51ce61c4f1beb1b2c1aaf1a3e19b4193618ed1897183417d116f816a2164c15c2155e14ac145613f3139d12f612a01222118b112810b810620fe40f8e0f450ed50e7c0e4d0e1b0d1c0c9f0c220bbf0b010ab80a14098a09270876079e07070697064105c3054504e1042203be034e02f802460194013100b40085003c0000) else (if page < 35 then (0xec05e02c015a0a904280b2ca026012408a043006002400a0037f83e01e20c005602000fc07903881a00c8058028013408e04202080d406002d0100022c00ff07e83c41dc0ed06e035c1aa0c4051025010007e03081600a80500107e83841ba0a802600a3681a00ba058026411c08c042d2019c0c805402140d005802480a2900ff07e83e81e20ed06703201880a204c82500fc07703901a00b0054024811c08203f0160012000ff07e83e01e20ec07483341800a905101f00f206803081600a004101c00d40614806a033819008503401600a8049b005201fa0f4066032010a07903401840b0054026012408a04100c5801fa0dd03c81840b00540280130083aa0c40520264118085b003f41e20ec06682140f206102c0140098045020e7030016c0ae05602000e406e03301900a004d023010407003501800b0040004ac03901980c804f026812c05800600270833816e0ac05482640920470160062f014c07f83f41f00f106602d80f807903481840b0055026812408203501700b00196007f83f41e20e806e02c013208504001f80f807003201840be05802a0140058028010006000dac0ac030817c09e02cff07e83c41d00e105801c005c02cbc05302800ff07e83e01e20c005b026410a07903481840b004902080d406000a0035002000ff07883b01d00c005b02a410a08003801040700350180083581980b603c81dc099800ae03c81b80c204101f00e006002f013003b5816c0a803c81dc051780b003e01c00d606002d815807903601980c806102f81680b004f026810406a03000e00180096007f83f41e20ed07403701ae0d5058026410a08003f01c00c205802a0140040018ff07e83ec1da0d50500278132085ff07e83c41d80e806e035415208503e01c00c9fa0f806081f80f8079030816009203500c0022f205002380c004000c004001fb01b80cd0648214099fc0fd078837019208503f0132c20f004001c40d005002681140600200070022c00fd076034019a0c904281e40c20580280130083fe0fd07c03c01aa0c105f828010a07c03c81c40d006102c0140082035a484001fa0fa07c03c01b808003e01e40e206802c01400820350185e02000ff07d03e01b80db06a831017c0b704a02000fc0790340160082035b804001fa0f4078037017808003e01c40d00500187903a81a80cc06402100d404401200500180090007e83e81f00f006a82f00f807903881a00c2058028010406bfe0fd07883781aa0c105b826412e08503f01f2000ff07e83c41d20de06e035417c0a905101f80f9fe0d506082fc1700b604e026410a0180036a82e81700b605002781380990440214030006fd07883541a0085026001bfc1fa0c105c02dc15a0a0f806402a010007903401600aa050024810406a029004001e900c806281a00b005502801240110007f83f41e20ef06b83401600a904782140fc070a483e010007903401600aa04101aff83f41e20d006082d813208503c81a409c049bc03e01a80b604001e40d005802b810406bfa0d50608274132085f807803581900b604282000f207003401600a0049020ff83f41e20ef07603541820b805b82c013209704281f2e00ff07803bc100071034014009c030ff07e83e01e20ef068830413208503e01e40d205802701240310007f83f41dc0ed06f02f817a07ed706082c015209904281e40d204900c7f835c18209f04c823a5c0ae037010406e030017803800f2c06b02b815807203301900ac04d02080d400c004,0x2780272a26b7259e24ab246223ff238e225a214d20dc20031f851f3c1e971d981d1b1c9e1b911a5d1a1419a4189717be177516de16951561145413e4134d12b61252120911a6110e10690f840eab0db80d130c7d0bb10b1a0a7509eb095408fe08a807ea077906d4066305cc054104f8044703960318024d01dc015f011600a50000) else (0xe845a50a704d025c0ff07803bc1d40e806f035c19c0cd065831017c0ba05802a41440a004c824811c08a04402140e807003301900b4050027811808404101d80e006a030016808803c014007001c0094808003fc1fa0f0076032018008503f01f00f207703481840b0055024810406a02d00c0022680ff07803b817e0b0054828013208e04281e40e8070034812407803b01c00d405c01800a4d01720a904c81d007803b01c00dc06a014b005201fe0fd07803b81d80e806e03201800ba05802a411008504001f80ee070030816009804902201040500089a03c01d00b405802a411007403800f007603801a80b4050014f007402c015208803800d806a02d0140096900c806002000b0055028013409204101c00d406002d010002000ffe0fd07c03c40fc07c03c81840b004901a80600110007f83e81ec0ee05b82bc0fd0007f83e81ec0ee06d02dc13808503f52019c0c804c02140d005802481080314807a03701aa0c806202b413208503401600a80500248114051fe0f107603401920b005481c3f41f00f1076032010a07903401840b0055024810406a0310045801fa0f406a832413208503c81840b00540280107e01e20c906002d014809804400e0050018ff07e83e01e20ec06e03241800ad04602000f807903881a00b0055024810406a0300160082000ff07903c41d80e807203401600a2b005201f00c906001f80f206803081600aa04d024810406a0300040012c00fd07a03b01a00c904281e40c205802a014009804100c7a03701aa0c904c82140a9fe0fd07d03c41dc0ed06b833c14407e,0x12340fb90e920d6b0ce00b780aac0a22094908a5084107c3074506790616054b04a6041c02f60278019200d3007d0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2263 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (6076+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6076 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6076 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6076 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6076 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6076 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6076 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6076 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6076 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6076 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6076 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6076 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6076 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6076 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6076 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6076 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6076 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6076 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6076 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6076 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6076 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6076 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6076 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6076 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6076 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6076 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6076 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6076 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6076 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<6076 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<6076 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<6076 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<6076 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<6076 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<6076 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<6076 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 23, refAt (2240+i.val)<6076 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2263) : refAt i<6076 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases he7_8 : i<512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases he13_15 : i<960
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases he16_17 : i<1088
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases he25_26 : i<1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_31 : i<1984
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases he31_33 : i<2112
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases he33_34 : i<2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6076, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2263) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6076, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2263
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32506e1411fe01120a77039981c8c059708c505534022e189e06bd04428220c110e008b0399838f406ce0cd10165833e41126038d01ffc338405c1023b840881d6c116a020700be8036401ae00a5066081e1411060671044281a74168210bb03a781b84103a088703e382ae40f7a01e300fe8246c128608df01f980ffc08fe023a8266c20d400b611a100224132e00360cd08262c1e5400fe007d000d8002414d5047f840e807f41b8a017500bc8250c031e087501f9801f40c0a087d076a408ee2176076503e381d6c198207850441819c4110a069d05a081d3c0dc2081d044381c8c14ee0057011d8078e03da01e30727408ee116a08810441807f40476047f048d811a418fd0057801b802b400ad023b845a807f402f2091b04a18237c07e610810322833e2036f075b045a80274103a02a305558081c01aa00a5066081e1411060671044281a7416820c4f085d81d3c0dc206bd068082204110e023b03b28292c127204c902658131407e60723070b838e407f607c5027c82ae40f7a03fd046c81334036e0c17001381ccc06ce0317044980bc4213a0a5b03b9800dc0a0301e900f08393a036f04c9039181f1401ae0b7d00db81402099b072303e28081c038a00d7040e807f41b8a054b00c4812240a860443005c81dcc00a201bf83d1806fa07fb04c9039181f14040e00d701518207414ee0c6305be8276c0a01023b83ad822d4013a081d015182aac02fa00d7066081e1411060671044281a74168210bb03a781b841a02088703e382ae40f7a03f901fe824840e46023b00ba807b403c60e4f0263c00dc015a005281fec220c0ce20885034e82d0421760881044382044098d03f981fe80fe407e504c7868080274103a02a3055581f1c157207bd0103805f401b200a50130833040f0a074f037082034098e04cd070b838e402ea04f900f68078c1c9e01ef06778152c1b3e018f08d1420461106088701b5837a2101b07c700be833040f0a074f0370834040e460a77011d82df402ea114f04088078c0f3b00ad072740906013a081d015182aac051e020700958035c0e9e06e106808210c1b5e011b03b281e8401fa00f903d38292c12720773027f8140408060cf9046281c8c01720051065680904177a085f07848385c0e660639817e837e20a030773027f81d3c0dc20d0102648132c098a072308a7801541c2e00b1001c80f5e10be0ab280c6c46741f960c4f083b8085c217606bd010a8086404361143087d80a8c013a081d04428220c110e0843047b804ac040e018d03b680adc208603d70388822cc124a02e906138321c18460cfb053a80cc4065a0cd106d78046c0776037f03b2803f401f207a7052581dcc12d204410542839f419ee0973027dc13ec1c2d03d7842182074013a02a3047b8081c0eda10430147804ac01b6050101eb80ebc0876075b045a8413a0a0300a5040e80274054608f7010381db4208602b701478036c01aa074f068081e54077a043b03ad803b4211e0de700ef808bc128602f100fe8367c108e01db06438203413c9043b83b68410c056e10bb068080a8c013a081d077481f2c0f8e07c503cf81e740f86076503918292c09920921055381ccc08760281066a8098c07360d5b0211833e41836097b04b68140208770733026480a8c103a0a4b03b68410c056e0cc103c28220c0ce20885034e82d040e9e06e1004e8221c04da027103b9833e40882038f005a80e64084e009502038016c1206080104588393c18c601cd06cf40f5e21760d0106d78046c0eca07a107748430c0eb5018d883b843ec103a009d01518450c233a021707e5823dc051e020700d1804ac189e10bb035e8210c04c2018d01408043c1a4a0a330821807e41b8a0d9f065b806540e2201f50226819040c7201ab0004822cc0ee60c2301eb810ea1a4b0bb700e8833a6227e075a85dbc0a8c1b8a0d9f00fa8152c128e044d048d8122203f3020700d181d3c0d3a0d01015180274103a084305198410c1da20dc506cf832dc0eb601f5031c806ac109a087b00c283ba403f207c703e1807ca11ef0d0105558032c0e2200a906b6822cc067b092501964063604c2119d07e58313c20ee0217085d81d3c0dc206bd010a8084c0432021b087d8450c1a0202a3004e820741102088503ca8221c1086033d0388822cc124a02e905ed833ec14ea0331019683344015207330065800bc01ae00d9010380a3c05020f090136809c40ee60eeb04b4833e4016a0339039180e7c060a07c506f1832b411ee091301618254c12de0bbd05db810c40482002106d7801e4031a10d5070d425a61102088704b480cec0609033d8130846741f960c4f083b8085c217606bd087d8450c1a0202a3004e8207410860aab006b8081c051e028108cf81d6c116a0ed108d580cf411b208dd04658248407da0723044a803a40f8a0daf008d81d9401fa00f903d38292c0806077302658427400a203670296c02c40e65033d804e8207405460aab01038210c0a960d9f00e9807f4108e050d010b834042176119f03ad83b44116a0261014780a0402fa00d9006b833040f0a08830338822140d3a0b4107e58313c0e9e06e1035e8085404260219010d8221c0a5a033d03b28292c127203ed044b803a419a2011b08d281ccc0f4200fd03d3820141e1204030727823140166072308a782cd6195a0d24819ec210c1b3e01d3040e80a8c03fa0847010b81d6c116a00a50130833040f0a08830338822140d3a0b4107e58313c2176074f037081af40432021b004e8221c1b5e07c70674807bc03da00e900c781dcc1c9e03ed027f8236c119a053f0057846a4006e0a77002b80cf407260d6f08d381cca14ef0c170013835bc12e303670399414b60eb608b5085d82204110e052d0295825c4127204c9026280fb40e460897067d8334414ee030484b8c074c103a084300fe8211c0eb608b50441819c4110a069d05a082b7c19820785085d82cd40e9e06e103ca8221c0eca0daf007a81f1c19d201ed00748063c0ee60e4f054b80fb4100a0971046d823342359) (ReplayFast.packedGroup 2 0x885034e82d040e9e06e1040e81e54110e01fd06e2805d402f2060f00e58063c047203e90262801e410fa001b065d829ac165a02af058482c6415ee0b1f057882b841c5a0aeb0572408ee0eb608b501038036401aa00a50627842ec0d7a081d044082044098a04cd011d81d941496093901f980f940116047f05be81f340f9607c50021845d40e46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x18f02a58192403960a4b0244833e41c9e0443005c80c5e1a4607728022c1c8c0f8a00a5001b8015c008a0027060b8006c0e660367018b4063e217607c500528220c0ce2) (ReplayFast.packedGroup 0 0x18f8338822140d3a0b4103a781b84103a088700f1807f41b8a))))
def a0 : List (Nat × Nat) := [(34,0x25c12c07803a015c0ac0548264110070036010407603501800b4050007), (43,0x12e057010407603001780b404c00e), (69,0x3fc1fa0f007703a81d00e406f03681600a904281f80ee07001980a0030017), (198,0x1fe0fd07c03b00fc07c03c81a40c205802480d4030008), (199,0x1bb82c014e0a084d01fe0fd07803b81c80dc06803341960c4050026411408804282000fc07703a01c00cc06403081600aa050027811808a04101d00e006a02f016807001c007), (219,0xff07e83c01de0ea07403901b80c406002b015208503f01e40ee07003601980c806102c01540a004c023011408203501680a0030008), (223,0x15606b01780b0057029011804e007), (241,0xddc57d05101840be04f02100e804401c), (252,0xa083f41e00dd06483000fc07903b81c00c205802a812408804101a80b4010007), (285,0x14107f83f41e00ee07503a01c80dc06202c01580a904282000fc07703a01c00d806603201840b0055028013008c04502080e006a03001680a0030008), (288,0x3fc1fa0f807803a81d00e406683201800a905101f80f207703801980c806102c012408804101a80b4010007), (357,0x7f83b819e0b705802bc15202e), (395,0x14107803580e006101f007c01c007), (414,0x3b01780ad054829011802c), (491,0x3d81e607e03b81a80cc06402b010806c022), (508,0x77837019e0cd062023009e04c), (510,0x14107f83c01de0ea074039019e0c005802a4144099047023011008603f01e40ee07003301900c2058028011808203801680a0010007), (511,0x1b40ba05c026412c0940490228110018), (541,0x1780b004d81fe0fd07c03c01880c0054826411008503f01e40e006102c01500a004d02080d405a008), (575,0x3fc1e00ee074033c1600a904c82200ee07001980a004e007), (610,0x134066831016808804281d00aa03c01c00d406402d), (611,0x12e05701b808203b01800bc05a00e), (613,0xe805b82c015208801a80b4050025), (614,0x9603c01d00b005602a411007003600f007603501980c005a028), (637,0x3fc1ee0f207503901ae0a2), (640,0xddc57d05101840be05702100e804401c), (662,0x1e00b6038010407e02f), (796,0x3d81dc0e8073831816e0a9), (974,0x1bb8afa0a202d010808203f017808803c01c), (1032,0x3a016a0b0054826410a028), (1147,0xa003c01d80c0054821410007002080e006a020), (1204,0x1de0b6055829c10a026), (1208,0x1e00b905482640e0036), (1339,0x3c01d00b0054826411007001780a004e007), (1434,0x12e07702b80fc07203801bc0cc064027010807c030017809804400e), (1499,0xb003fc1fa0dc06482640f206102e01600a0041), (1652,0x3c01d80dc06482140e004c), (1682,0xb003fc1fa0f0076037019209904281e40e006102c01540a0041)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4b02228291401a6024f021983254221a02c9067c802d40e590205868080a8c108606f5010282f140492029d012b8333c231e01148102c210c0dea1043087f834040546009d040e80794022a011f08c782edc0f420ccf013182e1c053a024900a7801c203cb0d0101518027405220ccf082e4042e1a0202a3004e8207411020885044181e541086026105f180634051e0285014880a6c053a101d05558032c192a02490125829a4015200a705e2801c401ca00e901148041c147a0869008581e7c1d2a07c105d14042e013a0fdb0805837fa020f0843037381bc411660ed1001880fb4127211728038c0a8c1102088504418210c022a011f0018837fc0de2006383d3828f200630941089c40096011a10fb08a1846741a0202a3004e8207420ee0795042181af4114e010b05558032c0e2208b30083823dc1ada04af03ad806340eda0c2d00128321c02290025804e820740546010b055581c44116608a706808032c020e0d6d03ca823dc095e075b00c681db4185a04a1025682494192a10bb04428220c110e084301488082402420ccf013d8410c00e200630036807941a5a00350391800c4004a0ceb01cd81ccc1c7a0367071280d840936095301a140796013a081d015182aac0e2208f7025781d6c095a0d010065835b4192a08830338822140d3a0b4104538221c108601e5024d8258c12ce0965087580d9c0e661111005a8412a03cb009d040e80a8c15560711049283404019600a9018c8334403ca073280c6c0a8c17c60eef014880a6c230d0107804e820740546010b055581c44116610bb068081e54108606fb074683a24031a010703b680adc208603bd08b383094050a0ccf08c78356c03f30c5d03b94041e013a02a3040e81bec1d120e8d06808210c223e1187008381d6c095e0ed1080c406360df610bb01518027410860115008f81e9c147a026101318043e231e076c8085c42ec0546084300958081c051e0ccf05f181db4056e104308c78045418ba03bd0078c356c0ee5008d887d8450c233a0d01015180274103a107704428220c110e0843010d80864042e0213010a83f2c0d7a0671034e842ec189e0b4100c682f140116076d015b803c40e2208b3049280cdc095e04ad017481284190e0c27019a833ec19a207330017825a4011a02070102808240196010b008d8018c04ea07a5004740236042e021907e581c44124a0cfb0399800bc0eb6033503b680854042602a3004e820741086104300878098c04ea01e5006d804ac1b5e011b03b2803e40f4a0a4b03b980234088200b5073e813ec19f101e5866081e140e9e06e1068080a8c013a081d00658325419ba00a70058802cc0e460e4f017c807341c72103706cf4043e0e6602a3004e820741086010b009580a3c1b5e011b014081d9401fa00f901388292c0ee60cf90664824d4067200b500874042e0eb60cc103c281d3c0dc20d01015180274103a00cb064a83374021600a70059839ea01e3021708ce841dc21f6114300c68022c0eda10bb035e83f2c0432021b068080a8c013a081d04418221c108600f106f5820440eb6092107748056e0f8a07228078c210c21f6021708ce841dc2286018d004581db4013a081d015182aac040e104301478036c01b200d5005281af4056e0bc507e58313c0e9e069d010a8084c04360d0103ca8056c077a0c87021d81d6c01da0de700788077c05e2004103de8002c00f2026302108112420a5015b842181db4013a081d015182aac040e1043009580354014a06bd015b82f14189e10bb06808056c0eb604af02558127c07660de701788010414b607bd00c78098c231e0d5b08608046a031f076d035e80adc189e015b03ad8379c05e203b3045a8210c013a081d015182aac040e1043014780364014a10bb03a781b840d3a088303ca8221c05020079003f809040016087d08c78112c12820bb502768109c07e603e3043c8385c129a03c107104056e013a081d015182aac051e020700958036c0eda10bb06808210c1dd2043b03d080ebc0235008b85e28220c042e0671044281a7416820fcb0627842ec0d7a0215010980864043602a3004e8221c10860261004581c4411660925019b812bc095a02e9025080cd40eb60cfb06688074401ba07330017825a4021602070147837141b3e028102a58246c03ea026d01388151c0ee60cf90284814441c720443019c802d419da096f067a8043e0586039e8085c1d6c0e220925066081e140e9e06e1068080a8c013a081d00658325419ba00a7005a802c4016607230727833ac05f20d97070b838bc10be0af3057c82bf4165a0cbb00988056c0526020b01408371404e2010380f2833e20117026105e28085c198207850441819c4110a069d05a083f2c189e10bb03a781b840d7a021501098086404360d01015180274103a0887042182aac01aa00d700be8081c051e028100818043c021601f905db8072c03a201d303ad822d4128204af02558127c075603f30045824840e46004503e28393c031e00b703b28348c0ee6023b8222806de077e03e28045c0eac116a009d040e80a8c1556020700be8036401aa00a50130833040f0a08830338822140d3a0b410627842ec0e9e06e1035e8340411020887042182044098a04cd072781f0c031e0765052580f94036e047f004582df2036f03fb01fe4063e108601e300fe818dc0c5e01788081c027405460261040e82aac051e02810103804ac01ae00d505e28085c198207850441819c4110a069d05a083f2c189e10bb03a781b840d7a021501098086404360d0104438210c233e075b045a812bc07ee04ab024f80904020600e900db808ec11b208dd049080fcc0e4607c5055c81ef4008a018f03b28292c07ca031701928393c03c2084703b98367c0a960605822181222064b10bb03e28313c0d7a088100f48204c0ee60b7d027f8009c19f2073301b3843b4055e109c818bc1f14040e0cc103c281d3c0dc2081d00fe837140a9601cb02448393c088600b7018b4063e217607c50103805f401b20cc103c28220c031d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d040e8210c040a0e8d06f9804540482028f014280a7401960c9505518315c0492024b05348028c014e006d03d384214056e104301d78112c084e02c305e28409400e102c3822580adc114e088104428152c123609c104a38438c091205df0486810b4059902418080834040546009d040e8210c199e118f0842803d401f207a703af81da418ae) (ReplayFast.packedGroup 1 0x241815180274103a01e506f2831740f4206f706ad8333c051e029d05c382aac0492014b0083401c620ee10fb08a184674011a00250085834040546))))
def a1 : List (Nat × Nat) := [(18,0xff07e83e00fc07c03c81c00c205802480d4030008), (24,0xb003f41d80cd06482140f206102c0140098041), (49,0xf805402000f2074034016008e03801800a4010007), (56,0xb003fc1fa0f805402640fc07c03c81840b004902200d4030008), (69,0x1fe0fd07c03c01da0c004281f80f206903081600aa04902080d4030008), (70,0xff07e83e00fc07c03c81a40c205802480d4030008), (120,0xf407803701aa0c404a01c00ac054), (129,0xff07e83d81dc0be03f01840be05b), (131,0xb005201fa0ec06202a010a07903401840b004c0248104058028), (133,0x1fa0f8078030015008503f01f00f207103401840b0055024810406a008), (135,0x2c00fd07a03c019209904281e40e006102c01500a0041), (173,0xf005701c001e007), (198,0x3e018007e03c81a00c205802a813409204101a80c0010004), (199,0xff07e83e01e00ea07403901800b405482140fc07903a01c00cc06403081600a8049022010406a02d0158070030008), (219,0x7403601ae0d00678324188088), (242,0xa483fc1fa0f807803b01aa0c003e01e40d006102c0140082035), (252,0x2900f006b03200e006802c0140092007), (258,0x2c00ff07e83e01e00c0054026410a07c03c81c40d006102c015009204402080d4050008), (285,0x74035c1a00cf0648310132088), (288,0x2c00ff07e83e01e00ec06e03541900c406002a012808503e01e40e206803081600a8050024811408203501800a0010007), (353,0x7f83f41c20dc06a834c1920990428184092018), (770,0x8003841bc0dc06b8340140099)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe3035b8095c106e081d04428220c1086011708cb81e84171a014706cf8152c188201738649844b201fb0257042182074206a02a3014e8333c17c6009d013e809cc189e0173038582494095e0755007e80d84176e014705c681f2c0f8e07c503af81c74127604c904c482a9c0783111503b440d860546084305198145c0a220dc506cf807d40c82061302a1403f604ae081d04218045c18ba0d7b08b6803f40f42076905c68051c1b3e0cff06d880b0e0e3a00b10396409ce106e0c4f04408221411060887059c8421402e606a3033b838cc1685017381de8210c208602a3040e80adc190e118f02108356c1dbe01168077c053c006600250046843ec2286119d068080a8c013a081d083b81e54108600ef014780a44053a101d05558032c192a02490125829a4015200a704308042c0d520273019281c2c085603bd00b98052c170e07a1008b80eac028a0bb680a5c2184106e07c100a582e8401d90173834081b1410c20843040e8407405220837015183f6c0452014500a583714176e0b87040a8045c0f9601730806409ce013a081d015180a3c019600a705558210c203a029103ca806340e0e0229045a83b4420320ba308a083f6a01df0837068080a8c013a081d04428220c0f2a088704218333c17c6027d013d80c9404ba025f012a840b40492024b05348219401de06a3033b81adc17720b41082180ef4162e00ed071a805140f0a0d9f07ef8152c0a4d00ef842180a8c04aa024b0432829a40492081d0816804ac106e0c4f03ca809cc0f260bb90161803bc231e00ed00a28304c02960d9f05db81c2c1572091b0240822cc124a09948161c04ac106e081d03ca8210c022e07a1055c8052c01da03b908b5409ce106e02a3040e81e5410861085015b8410c231e03bd02108356c022e0449052183ff2029f003300128023421f6114308ce834040546009d040e841dc0f2a084300a78081c05360209012d82aac01960c95013e809ec205e011f01248092c14d200a904358097404be0bc5008581b141ff60bbd05df803d401f2110d0386808f4148a00b101394053e006600250046843ec2286119d068080a8c013a081d083b81e5410860361014780a44053a0aab006583254022a011f01248092c14d200a300548029c178a010b035480eac031a03250385810ac056e03af022582edc084e014f016182e1c0f42102481d5c00c40e0d0361801980094011a10fb08a1846741a0202a3004e8207420ee088104428220c110e0843066782f8c04fa027b012e8097c06c206a303588193c0cee06b7071982d0c167203ab05e28092404aa0257055580454023e06a90080803d401f204ad025081ad40d72093b05258380c148a049101dfc339c1c2d03ab844381ac40d4608830327822140cee0b41058b838d40f0a0881071982d0c16720843035b8410c1a0202a3040e80c9403ca0255008a8047c04920a69043581e8401ea0fdf055c81ad40a4e093b02a584614029e0d9e81b0c023421f602a305f18333c004a114308ce83404013a081d083b8210c06c20bc501248095404ae0c95008a8047c231e01010842803d401f2075f03b48292c088a0a45021980b240e5a00b1005a843a40e390361887d80274011a02a3013d8097c04ba027d05f18333c0066002508a1846741a02081d083b8210c064a012b012a840bc022a011f01248092c14d2118f0080821ac0daa108505de82efc0f4200f5007c82ae40ebe110d03b4824ec1496023d020182914230a08c904618231404e6014f05188436c0a960d9e8192c34040546009d040e82aac019600a9080f8410c049f070b0085c22cc00e3092505f9400ce004a008d087d8450c233a0d01015180274103a10770440822141106088704218042c020e0071035181ac40c9e0677035b81a9c1c661043074582d0c0d520b390459800cc049e028f014280a7401960c2504c680924015206ab05e280c5e123e032c8127c3404013a027b01928027404f6025f012e8333c1d160d01080f802a4062e00ca8019c02740546081d07468340410860115008f81e9c18ae00d301428093c17ae00328083c34040546009d040e8210c040e029b01048096c1d120aab064a809f404f6102f01248092c14d210ff03608097404be0bc5043282eec177a022900838047c0687113b03e381f140673110d011e4041e14d2024b007a803e40de6110d037b808f408e20a45005c833e200e31077087d8450c233a008d00128042c1a0202a3004e8207410860071008380904178a0249012a80a74049e00cb019ac2a9404f50241804e80a8c103a010b008383a3410860241008b803bc1a020335014280a7415460c570124800540672079f074a81f0402961167001881d52067308a704408221411061085015b8410c1bce0bb700a2837fa066b009d0151820740216010707468210c048201170745820dc1a020ccf013d8463c04ba025f036a842140066031780698095418ae02490125829a410d2079f05dd83a54029602288019c02740546027b013e8333c1a02081d04218032c192a00a900368407c00660a330127837141b3e024b00fa818f40c260641067c40906020e0d01015180274103a0843018b809ec0482032585e28092404aa024f05528032a062f009d0151820741d160837045383404110a088303ca8210c051e0285014e84074192a0bf905518315c1afa024b0027800540f4e0e77015b80ef4054e07c10463822cc1d2a068100b9837020483009d015182074020e0e8b045383404110a088303ca8210c04fa027b04358097404be024100658034c04aa102d05518315c1afa0a69000a81e9c1cee0ffb015b80ef418710241804e80a8c04f60ccf068082074108600a900368407c0066104308b48093c210a024903d08416a020f0d01015180274103a0843037a8410c077a024108c782edc199e028f014880a741556024905e280514020d0241837a80ef410861043015b834040546009d040e80904178a0249012a80a7404ae0aab0667846540dcd0241837a80ef410861043087f834040481) (ReplayFast.packedGroup 2 0x88504418210c01de0bc5012480954053a0257081a82aac01960c95066782f8c04fa00a300548029c04e6079105a0803f40d6e06a9058b80ef4116609250257831dc184602bb01b080fcc028e01cd05c681f1c0f8a07c3035a81aac174e04c901cd84134017903f3882180a8c1b8a0d9f00fa8152c088e0947089681224122a0c9281b0c0a8c053a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27b01248092c14d200a9012e8097c178a086500858407c1ff606c503858117c177a03430383402f6029e0033062780094011a10fb08a1846741a0202a3004e8207420ee) (ReplayFast.packedGroup 0 0x1df))))
def a2 : List (Nat × Nat) := [(25,0xff07e83e015007e03e01e40c205802480d4030008), (56,0x3b01780ad054823010a02c), (94,0x16007f83f41f007e03e01e40c205802480d4030008), (119,0xbc05c02c20ff07e83e01e80f006002a410a08003f01f00f207703881a00b0054028011408404101e80e006a0300160080010004), (131,0x5841fe0fd07c03c01800a804281f80f807903881a00c2058024810406a008), (133,0x1d80bc05682a410a02c), (165,0xc4036815008a02c00e0034014004), (167,0xff07e83e00fc07c03c81840b004902200d4030008), (185,0x8003fc1fa0f8078035417809e04e024811407c03c81c40d006102c0140082035), (288,0x2c00ff07e83e01e00ec06002a013208503f01f00f207103401840b0049022810406a008), (295,0x3b01a80bc05482140a802c), (353,0x1a80b6057015008203f), (395,0x3b01780af056829011802c), (402,0x5802800ff07e83e01e80f0076030015208503e01e40c205802a0140082035), (410,0x2f012807c02a010007903881a00b004901e80e006a029), (412,0x5c02dc0ff07802000fc07103781a80d0066028013806002e), (469,0x16007e83b01920ac04281e40c2058028013008202c), (479,0x3d81d40e607203781ae0d50648318144056), (480,0xbc03e01ac0d405b02000f206802c0150082035)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b048c80db4125209d301bb80dd417d6038501c383d7c06f2054d04218098404f6027f014f809b407fa0f01077e83abc092a031b01fbc29340e1901ff81988246406c2092901b682fac071209d301bc83dfc06ee037501c280e1c1ebe0889064981534108603f7014f807fc1d0e0f01052483bf41d5e0497024a82f3406360eb1052683a84192e070d075e809b41ea2093f008e83a8c0e1101ff81fb80a7c0662091901b0824a406da0beb01c48274c06f20f7f01bb80dd4070a038707af822241926054d042180ff41e020efd07578125406360eb10179829341d420c9702f381c3403a20ebd00ff824fc080f01e7038440ff604c2009b044482afc213a02e1068782264062a031b078f81254149a08df038683c4c04da04a5013f82adc052203ba81fbc026c0662091901b0824a406da0beb01c48274c06f20f7f01bb80dd4070a038707af8222419260a9b02a68210c07ee0407074383c041dfa0f45026f8136c092a048f018d8149c1f420fd30179813b407fa05e5070b8107418b50407848c80db4125209d301bc83dfc06ee037505f580e14070e0f5f044482a6c0712054d04218098404f6029101fe82afc083e0f01026d8411207fb0889042180b84077608990450824fc09720a4b05238325c11bd03f7804d80cc412320361049480db417d6038904e980de41efe037701ba80e14070e0f5f04448324c0a9a084301fb83a1c1e020efd07578125c092a031b0758829341d420c97038683af4146a0f5106d640fde06c2092901c280e1c0662036d07af8210c04c2027b014880a4c07ee04a902528288c1d4103f7849480e14070e036d07af80e240a9a0919042182adc07760abf020f841120777109d068782ab4062a031b008e8125407730a4d078740d860cae067f085c819f40caa0c208198c3d241351031f86b481eb4042e0a5f010d815341a9607ab03d7824641fa2018d01b68274c1b52037501bb83d741faa0f1507ba83a82031b0d6902a681eb40cae067f079f819f40caa0b3f06294009620ee10fb040e8027405461143001281afc114e00ef00a380c7c06620aab00c681c4c0fd2082f0416820a41a0208b301748129c190e072504c181dbc067611908198c081c0661018d80a3803bc114e02a3004e820740f2a0aab006581c4c0152092501748321c1406076f00c681d720663067304408220c110a069f044381d440dc60aff06bf81e141c6a0b3f059c80a8c1086012b01478333c17c6076f082180ef4056e118f019840c7e0d7e014700778229c0546009d040e8221411060887042180d84155603b9038981fa4105e082d041483404116602e9025381c94065a0983053a802a4063e0a57076980cec2322011503b780a44056e014f08b380eec041202a3066781dbc10520725068080274103a0aab03898129c105e07e9035f8210c208603f703b3824fc097e0cc702728259c05ea0e1701f98411a07ef076f041481c941a02081d055581c4c094e082f03e981fa415fe0d7f03c2819cc0d3e0b4103a881b8c0d7e084301fb80fec1b0601fd0639807540eea01e3022083374084a0735020383384132103fb84a58153c09c503f783b7812fc098604b707528385c0eea03f38220839f20677098f019d8331206c3020701b040ee6028e00ef015180274103a0795042182aac017a00cb038981de4015208b3049280ba402160a0305e281d740492018d012b81dbc022a03af81d78459a06c302a30421804ac051e011501a1c333c17c600fc80a3c03bc0ce608810441822140d3e088703a881b8c15fe0d7f03c2838d4167e0b39015180274103a0843037e83a2c1d1a0e890389822cc028e034303ae812bc1da203b9001880fb41af6093903b340d0e1166082d03398220411060885034f8221c0ea206e3057f835fc0f0a0e35059f82ce40546009d04218037401c6076f082180adc22ce0c2501428333c2306033186ad8433a028f06fd0416819cc11020883044281a7c110e0751037182bfc1afe0785071a82cfc167202a3004e8210c1be6011503d3828f404c20263007ec463c0edd00ef83398220411060885034f8221c0ea206e3057f835fc0f0a0e35059f82ce4114e02a3004e820741086021b010c8085c0dfa07790495803bc040e02090555802f40e2608290253822cc05d20331039280c6406760ccb066282a24127e075d03b3836bc190e03428077c19cc11020883044281a7c110e0751037182bfc1afe0785071a82cfc167202bb010b81de4043206fd010d8229c108600ef007e820ac0e2604a706438051c068700dd03b7403f60ef2092b03398220411060885034f8221c0ea206e3057f835fc0f0a0e35059f82ce40546009d040e802f401fa0ab906af84184028d02bb810b81de4043206fd049581f1c0f8a07670392824fc097e0cca80a3c45940eb900ef810b81de4043206fd04958086c0ce608810441822140d3e088703a881b8c15fe0d7f03c2838d4167e0b3905a08229c0546009d040e8210c01de082b041481c4c0e4a04a70459831f405d2033106c1807f419a20319039a80cec19960cc50544824fc0eba076700ea836bc03c6012b066e403be042e0779010c81bf41256021b03398220411060885034f8221c0ea206e3057f835fc0f0a0e35059f82ce4114e02a3004e82074108600bd0095803f401de076f015b8051c157207c100a781efc0e2602e901988309c19a20319008d836bc0f4e076704b4809ce127e0cca80a7c1d74128a108e80a3c1de40f8e07a103e281d9c02360725025f8331201fb077902588129c094a0d85038983ba40eb900ef810b81de4043206fd04958086c0ce608810441822140d3e088703a881b8c15fe0d7f03c2838d4167e0b3904218357c1b3e0a3300e881d74227a0945045a8046c1b5e0ccb01f681e840f4e0767025f81304112e072508a78334401620734805ec2aac019607130046c02a4006704a7008540096228610fb015180274103a107703ca8210c233a0d010046800940066014f041b802f4040e029b012d82aac01960ccf05f1803bc04f9) (ReplayFast.packedGroup 2 0x54d01988246406da0f7f04948210c157e109d017082f34059a0f8d07f3407fe004a0d6903d580cc4123207ad06a580d8406da092904e980ddc06ea037905f580e1c07120385018f815340f5e0f7f03ee81f5410860f5f0444841bc1926009b00ff80a6c0412042d074383c041dfa0eaf024b812540636011d075c829341e1e0ea1049f83d2a085b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x22504238096404a2015707ac804da0903107304d3411fe085a029f01988246406da092904e980ddc06ea037902a682fac10860f8d07f4410b61faa0a148166c0e24070a) (ReplayFast.packedGroup 0 0x1246115a0653033382744173610b70509824e418c609f900fe807ec1826))))
def a3 : List (Nat × Nat) := [(18,0x3f41f007e03e01e40c205802480d4030008), (25,0x3f41e20bc05682a410a02c), (70,0xfd07882b415208502080f406a02c), (94,0x2800fe07e83c41800a904282000fc04101c00d4060020), (119,0x1fc0fd060026410a07e03c81a40c2058024810406a008), (126,0x2c00fe07e83d019209904281f80f206102c01500a0041), (163,0x3f81fa0f806002a013208503f01e40c2058024810406a008), (167,0x7f03f41e20ec06a82140fc04c), (198,0x7f83f41600a80500124080009), (255,0x3fc1fa0f807882100fc07c03c81840b0049022010006a018), (313,0x7e83c41dc0cf05801e40d2049), (349,0x7f03f40fc079034812401e007), (358,0x16007f83f41f00f006a030417e0b4054827011008404001f80d006102c01540920350140080030004), (399,0x3fc1fa09904201e40d204902000d4030009), (408,0x4c0210030004), (413,0x1fa0f106482bc1560a905202200e0028), (417,0x1780b003f81fa0f8064826410a08003f01e40d006102c0140082035), (432,0xa80510210050004), (471,0x1aa0c90520264118085), (476,0x3901ac0ce05a02b014a0a2042012408e035), (477,0x5201e20ce05f82e01680b005602a41440a004c825011008403401600a004902200d4050018), (505,0x7e83cc1b80d706a8264128054), (507,0xe406b02d01580a505102100ac035), (509,0x3f41e20ee0760384160070), (510,0x8003fc1fa0f8078835017e0bd05c02d01600ac054828814009c04c822010e08403c81c00d005802a814009204401b80d4050018), (515,0x19c0ac030817c0ae02c), (534,0x7802100e0004), (575,0x16007f83f41f00f006082a410e08403f01e40c205802481000700350140080030004), (576,0x1fe0fd07c03c01820b805b02100fc068030816009204001b00d4050018), (584,0x16007c03c01940b005702b0140099046022c11008604202000f207103401840b005002200dc06a03001780b4040012006002800c004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8eb05f682c840efe0ae70333823fc11fa0da502168085c0546009d01b08210c04f6027d012e8097c02ba0e7904a08250c12720a1301f08082404b6011d053482f4a07c301fd00fd8211c03da0b07079d830c202bb00a504218304c044a0255012c8094404ae0ff300218034400360833063082c4c07c20e31008e82bd410d60afb04c282c1c10f201cd00ae40e16014a054d015180274017e03a101c280e1c01a2112d04d38285c04aa028f07848434a082b00a5048c83dfc1c2a09d1045780a8c013a0be3014780a6c053a00d101248304c13ba0bc5073c8344c1da2094104a180b6c213a0a97020a81142059b002503d581154085a0217019881ebc123207ad06a580d8406da0f7f00ff81534125201c904218222408ee037701d380e24059a0173874383d0c02e502cd801281eac03fe054d03d68352c06c20929019880db412320455023b80ddc074e038901c180724017e088902168085c0f5e0f7f0151802740fbe07dd04218098417c6028f014b80a6c053a0c3b012482f14200610490750839a403a2060905ec80654059a00090532411de1112002503d5810b4042e033103d7824640f5a0d4b01b080db41efe01ff02a6824a4039202a3004e81ea40fbe07dd0421812441d0e0fd9052483abc113e0315018d811dc06ea04f301d380b241e8a02550898411de12ba042d010b80a8c013a01ff042180bcc149a05e302f0840140e1a049b014780a6c194a096304b280b2403fa0709023b833e209230889021680cc41232036101b683dfc0a9a092901518027417c6028f014e80b2404920a6901d382f1406f2037501f28227c062a031b04ae80bcc149a05e3000f83f6c1cd20228822ac00940f56033103d7824640f5a0d4b01b080db41efe092900ff807240546009d03d481f740faa08430101811541b4a1059056583854167e08fd0475823fc11e606530333827441e72094b04a282524127e0781073c8284c15c60e690591827ec0922029b010580824199e027b013e8047404ba025f043582614025e015702548087c20c5049180fe807ec03da01d50510411fe1252038501c383d7a08ab002503d5807fc03920203019881ebc123207ad06a580d8406da0f7f02a6824a40546084304448115406ee04a7068580e9c1f56038301c483e741cd2094b031582f641c7d04558444800940f5601ff00e48080c066207af048c81eb41a96036101b683dfc0a9a09290151802740fbe07dd04218115406ea060901d380b24040e028f00fd8333c17c60a33074383e8c0a3904558444800940f5601ff00e48080c066207af048c81eb41a96036101b683dfc0a9a09290151802740fbe07dd0421811541d0e0fd9052483abc113e0aad018a80c6c05ce0495080280bcc051e0291014d8178c0592011d0821807f41e1e047708944115611120331048c80d8406da0f7f02a6824a4013a0be3014780a44059203a701bc80f94057e089904508227c058e0a37055680b9c0e1a011d0079832cc1e1d03e585248400205cf0315018d81254149902c9805f80e0c071200d1061d8028c014a0705032c81b140d020e29059d82c54167e078103be82c3c163e0b21058682c6c163a0ae7047781ff41e79020382a681eb40f560d4b01b080cc406da0929048c81ebc19320f7504d980f9404060377089080b9c1eb603a68101c1eb40f560d4b01b0824a40662091903d780db41efe0c9902a683dd4136603e5070a82744129606670329823cc042e021b061f8284c13f20a4f082c83694021202a303d481f7c0fba07cf03ea8210c13be020304fd82924179a0fc104e5831e418860f5f025e80b24143209f100f3826fa040700a50151802741086026100e88367c040e029b01008080c01a2028107f1827741bba03e9843e801fa07cb033107508227c149202e1074c83a1c06aa0c490108c2414157d01ff87f282f2a0393002503d580cc40f5e0d69048c81eb41a96036101b683dfc12520beb03d481f7c1086054d018f8274c070a038901c380de406ea037700ff820dc0392042d024080a7c0136049106d284164142e0e1504ef8194c13a210b70509824e413f20c13014e8094404fa0f0907ac809ac1a5501c98012807fc020a0d6903d580cc4123207ad06a580d8406da092904e980ddc06ea037905f580e1c07120385018f815340f5e0f7f03e781f541ebe0889083782a6c1926009b00e480a6c042203e50743829241e020efd075782f34092a031b075c82934192e070d075e809b4127e0a95038440f9601360843013083adc07d101c986b481eac0662091903d68352c06c2092901b682fac071209d301bc81ebc1efe037701ba80e14070e0f5f04448324c15360105008880c7c0a9a07dd03e781f54108603e5014f80fa41d0e0a49078083bf41d5e0bcd024a80c6c1d620a4d07508325c0e1a0ebd01368252c127e0709054a8079c03920a2681f4c026c06c2033101308037401d20ea1022a82514094a0d39054b8316409c60ab7024a80fa4118e0f1d023f82afc052a109d0687809fc0636026d01fb40f9601360331048c80d8406da092904e980de41efe037701ba82fac070a038707af822241536054d01f283a1c14920f01077e83abc179a089904508125406360a4d0386828d404da0299054a812ae1966070881f2c0d840662084301308037401d2027b075080a5408aa0945025282a5c18b203e901f28231c08fe04ab00c88193403f504ab855f80b6c213a0d0f022880c54063605e90836411fe094a094507d4834e409c60abf024a812f41a1e0177018d829340e1101ff8012835a40f560331048c81eb41a96036101b6824a413a6037701ba80de417d6038701c480e14063e054d03d783dfc0f5207df03ee81f54108601ff021680a7c0902009b023f80a6c04b6027b013e83c2404920a69012f809ac1ff6022502488285c1c2a09f907fa82744093f093905094124611120c9307f4411fe0662036101b68246412520beb01c2812040136042d014f8274c06ee038707bf8210c08fe0da5082c8285c1c2a09df0457822ac0921) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50505e2812bc095a0e170124839e410b6029d012c8094c04f60f0900ab8097c1fbe0233020ac21e400a503e181bb824641efe0e15015182f8c082a029d05eb8306202bb0e1503338194c11e608ff0475823f420b20acb059f810b4042e02a304218277c02ba029b014e8304c1cf20943049c80f841425015d84ef838540ca61059056582cfc11e6) (ReplayFast.packedGroup 1 0x2fe1c2a0b3f03298199c13a20e3503c28057406ee112101d38269c017e0387050b80f8413f603850896830640a06))))
def a4 : List (Nat × Nat) := [(95,0xad210007f83f41f00f006082e01600a20500264124088043021010007c03c81c40d006102c014009204402080e006a0300140080030012007003000c004), (185,0x8003fc1fa0f807802f015a0a004f026412408a04381f00f207103401840b0054028010406a004), (228,0xff07e83e010807e03e01e40c2058024810006a018), (255,0x7f02100fc004), (257,0x3fc1fa0f8078830410807903481840b004902080d4030009), (264,0x35016809504682100aa035), (356,0xa003fc1820bf056028812408a042020008203801a80c0040004), (358,0x1fa0f8060821c10807e03e01e40c2058024811006a018), (371,0xf105c02d01600ac054829814408804200d405a028), (498,0x2e01680a004e026412c088042015406a018), (500,0x13405a01dc0e807301e00e006a024), (522,0x12e05701b80d604b01f00c005e00e), (554,0x1fa0f8078830410807e03e01e40c2058024811006a018), (571,0x3f41f00f006082b010e08403f01f00f206102c012406a018), (575,0xff078830417e0b805a02b01520a20440218108028), (584,0xff07e83e01e00c1056028811008704201f00f206803081600aa05002080d4060028010006000c004), (591,0xd1066821810804e), (597,0x7f83c41b60c6056023809c02c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec9077883eec1b7e04df0272802a406fe00cb06498058c040e025501478200c117a02bf013d809f404ba025f0285813a4129601fd023c80b940a6205cd04a48047410d601b3029741736043a024d02dbc21d402ad052f841c81ea40f5610c9007b833240a2f066b07fe4142e10060535029980b9209cb04a70495815241f2a0fcd046682354129202bf01968047405d6030704d780f54055104df81518027410860aab03008180c044a0163010380954051e011d01268055c03fa027d041c8219c02d205ff00d9813460d2210868266c0a8c0c9a0e688264c3a840546009d042183a1c04c20be3073480744051e0297014880a4c0536063f06e282fec02b20153006583254032a0cb7008e821340f6e064300b380874014600a7040b81fac1829032b8253824ac0a92009d042180cac22de0d028195c129c12560549044582224013a0843075080a041d920fbb04cd8310c119a0f83029a814cc06fe0f708140c3a841256054901518027410860e87013082f8c1cd201d1014780a5c05220293014d8252c1abe03fb06e282fec02b200cb064a80654196e049707dd843d4109a07b70051802a4014e081703f58047410be052505d5806a4041f097700c240256094e092b02a48222c111202a3004e8352c0f5207ab03d681f7c0fba07af03ea8210c04360217008483dd418fa099b062182334097a032b010783e0c0152037f00658081c20860387078580bac0129020f82a483dd41d420217010d839440546009d042183a1c04c201d104f380b3403f607eb064a8083c0536020b0106832dc0502115d05fd8056402a60bfd043d802c410e606cb06ee40cae094e092b04cd823341d42054906218222c11120aab0166828cc03a20e8701c383e0c1e16037f01958025609e2031902938227c0a660bff06494019e004a07ad03d58352c06c2033101b580d9c125601ff02a482224017e01c90151802740f5207df03ee81f54108605d301c28035402560163010380954051e0095066782f8c04f6027d07438097404be1043025b8019c014a04c3076583a841df6051d0669825141f7603810274822e41ca504c38151809f4125601ff02a480894186a024d00218207c097a086503da821dc1676077b025f82514094a09ff0260c3eec09d104bf811280a8c1852015700e68075410760fff04c283bac148a07f903ff8151c1fc20e4e8033c00940fba07ab0198807fc039207ad06a580d8406ce07df005f80e140256020701478174c012a009d0151809f417c60e87025b8333c068a00670750412de05460843038084014140e0271016383bac1992039f86ae80f4c023903458495815241a720fbb04ff4019e004a07ab00ff80724014a084303ee81f7c0f5a0d4b01b0802fc0662036701c28081c0ba60095015180a3c17c60e8708218027404f6025f012e809f4199e012b006a80dac1256054903d481ebc0faa006701a28128c149a039f018c83eec091e04cf0258c395c08ef04f902a240e7e0946092b02a4822241136030107a3826bc1cae0c97027c8237c09a2054481a2c210c2086092b02a4822240546009d07648147419a60ab70281814140a0e0fbb01c083a141c260d5f06218239c12920ead00fe812ec023a01b3041c821ac2115006780528210c06c201ff01c28081c0546028f05f183a1c2086009d013d8097c04ba027d06678058c025600d502a480f84094604a905268010c0082015703da8019c1076087901a28125c1f76048f0267804741cae086b027c83bb41ffd03458251824ac0a92088b044483944063202f7044d80c041e8e09af072b824bc192e04f901c080d1411be04eb0473825240812039f008e8115601720f2481f0c1524013a0ec907dd80e1a012b07dd03ef81eb40f560d4b01b080cc406ce03850147805f402c6092b02a480a8c013a07a903e781ebc0faa084302e58086c042e0113008483dd41ca20ea1004a81c140cb206c5034081c040e120f0906ee804bc02ae00db8438805da012b03610495815241eea0ea1042180a8c04360217019880d9c070a02cd00e883a1c03aa01cd051983944042a021301038058c01b600d501b58163c111205d5004e8160c0b5600a5004a802ec0946049d02548293400860157018c81ed410460879041d8226c06020b3b059983d1c1cae077b03c28325c10be08df06ee84324129607ff01a3c078c03f900bb82c5816140b4605af0495839440b3a059b02c98165c0b8205bb02bc80dac0afe036702c0815241116088902c6815c40ba2056706ca8266c1abe0c430466816dc1f0604b3025a812ec097a0f0b02bd816f4129e04f102e28149c19a605070285814bc0a660381019380d1c1c2605cd02e4816cc0566057502be816641e56056102d4838340176031901548258405a60d28805dc2f1c060e089f02b6815ac0aca0558804ac029406c2092b02a483dd41d42021501098085c04360889004e80e1c0946049d02548293400860157018c81ed410460879041d82f1c06020b3b05998395c0ef60785042f802bc1bba0d1103f6802540d0d00af8057802ec1c9d038782a48310c1e160535078d40e16125602a3004e82aac192a0e9b0380802d4117e02f7025d83a02059b016301038054c03f6015d82548357a017f002503d681eac1a960361019881ea40f5e091901b683dfc017e083700ae8416415960e15059f823f411d608ff04798194c04a70173071882bd415f60b0703fb81ff41bdd017385f682c840efe0ae7061881fec1625015d8012802fc021a07ab019881ebc123207ad06a580d8406da0f7f00ff81534125201c903ef8210c1112015d0216811dc06ee03a701c4805cc0a9a091901bb80e9c071202a3004e8210c04c20be3006e80a3c05360ea1045d812bc1da20f9f080440576017e002503d681eac1a9603610494807fc0392033100ae803741d0e0fa707ce405761f5604a50750402fe004a07ab019881ebc123207ad06a580d8406da0f7f00ff81534125201c90151802740f5207df03ee81f3c0faa0843022a810b4042e02cd082c802fc1595) (ReplayFast.packedGroup 2 0x4b5025d8128c094e0e9b07028058c059a0eb5004ac07441d0d0067801281eac066207ad06a580d8406ce092b00ff81524017e01c9004e81f7c0f5e084300338129c012a032b045d825141df60c49028183eec063204e901758390a065707d503ee81f7c0f560d4b01b380254065604a7049581524111608890151802740f5207af042183a840992))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4c3024b8263c0f6a083b043c83a1405ee0e7d084683cd41ffd032b83d681eac1a9603610495815240546009d03ef81f740faa0843010d8085c02260f7506658266c1d42) (ReplayFast.packedGroup 0 0x261c12a41d960a4d07028010c02ae))))
def a5 : List (Nat × Nat) := [(51,0x7e83e01e20b9050021c10807e03e01e40c2058024811006a018), (74,0x1a8087030817409a004), (87,0xddc57d05f82880b404202080fc04401c), (93,0x4001fe0fc07603881b807f83f41e20ec07403701aa0cc064030017c0b905602a41440a004c822010e08403e01c00a804601e00a0030006), (95,0x7e83e018208403f01f00f206102c012406a018), (109,0x14e06701b40d6050027812808c00e), (174,0x3f41e20e807082c00e006d), (185,0x1930b260ba0510278138022), (263,0x15207a83cc0e405a02b014c084012), (297,0x2c983681740a204f0270084022), (320,0xff07e83e01e20ec06a03301800a9051021c0f807903801a00c205802481100820350180080018004), (358,0xa083f41e20e806602c010007003081700b0050026811004000c), (405,0x3fc1fa0f106c03401800b604a021c10807903481840b0049022010406a009), (418,0x1fe0fd07a03c41aa0cd05482880f8070), (419,0x1bb8afa160070028810006102c014009e04201d008804001c), (450,0x2800ff078830016c0ac054821c0f206102080d4060020), (451,0x3fc1fa0f107603a01b80d505f82880f8070), (463,0x2900f606f035c1aa0c704b021c0d005802b0140092044), (496,0x1fe0fd07c03c41d80dc06a830017e0a905101f00f207003401840b0050026810406a030), (554,0x6b033817e0ae024811c08203f), (571,0x8003fc1f40f307702f80fc077), (600,0x8003fc1fa0fa07883b81da0e605f02880fc077), (603,0xbc05802900ff07c035416c0ac04c821c0f207703401840b00490220104058020), (607,0xafa1780b005302000ff07e83e01dc0cc05b02880fc07903901c40d406803301900c2058028013408804101c00b4044020006002800c004), (608,0x4001fe0fd07d83c41dc0ec06802c01520a2), (609,0x5e02e01600a604b01fe0fd07c03d01e20ed07203701b00d5068033018a0c005b02d01600ac054828812808a044021c10808003f01f00f207703a81c80d006403081600a8050022010407803801a80c005a028010003000c004), (612,0x3e01e20d4066030010e07903881a00c205802481100820350180080018004), (614,0xf807883540f207103401840b00550280134082035), (616,0xce06301980ac04e023810800c004), (623,0x5201f00f106703301800ad03c81c40d006102c013409204402080d406002d010003000c004), (645,0x3fc1f60ef050027c12c08e), (651,0xd603901a80cc06402b010800c004), (731,0x14c06601bc0d806b028013408800c), (742,0xb8053019808003881ac0d0050026811006000c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d101678081c0536020b012d82aac0196027b013e81734049600a9012e8097c10ca032d020080c1c078902cf8421802741d42042d025b814a4042e0889048b8222c12260c93076480a8c12360e6901688234403ca092508218367c03fa01d5016a80b64051e029d05558032c192a00a300548407c065a04f1018380b3c1072074b008e8079c13fa0746816cc0274199e027b013e8147c04ba025f00548032c02c6025502e68092c10ca0400816ac210c05460217048d839a405b202d5046882324124a088b044480ce4078a0c13018380cb414ea051505f8833820a530ea1010b80a8c013a084305e280cdc04920255014e8096404b600cb064a8333c04f6015700518029c04ba025f03db820ec06721039081e8215410ae0400819cc02740546029d013e8095c04b60843016383aa41dd60a4502f2810cc037601b90190c04740c7601fc80b7c210c004a07d503ee81f7c0f5607a900ff80724017e006702168085c0f5e07ad01988352c06c20ea1029780184096e02a3004e8079402de054b0286839a40642028f014980a6c053a0aab00658325420860d9f00fe81734049600a300548029c102e01cd080f813c40a5202cf042981a340cca074b039482ecc194a00b1019c40b3e1d42042d010b8210c0546024906cf804f4039a01fd040b8180c194a01eb088680b3c078706690348817fa059f02cf01e1803ec023902cf84608249411120a850201823541276032d019783814060e097301548388c059e02d30304c2534084d0603834b81b640cd610208294c210c1b3e01cd0151807f4058e0ea9064883bac081e05e5021e828340a5201b50652804740bd20601833481a440e8e05ff83688298a0bd3093b0623417961146089d01e24178e10ca05e302f38179404ca026703974179e0e96026d0394417960a2e026d036581a1c0cbe0a6282f1c0a8c058e0ea9064883bac09fe01b90275c103c086d040d8652835e4078f026d039540e7e11160889015183aa41dd604ff01e340c861086021700f283a84096e088b044480a8c013a0ccf013d809f404ba025f01908058c040e02550821807f40b9a024b028f8219406fe0373020083aa41dd60a4500dc833dc058e039e8200c10040e960a070394410061ffe051705038197a07ab009d0151809f411160889075482914078f01b9067b40c8605460217004e809ec04be025d013e8333c108601e50750812dc124a0aab0065802a41e86101f05198410c08a60f0d01058096c043a0bfb00ac8092c0f6e086507ff83aa419220a45020c8102c0642030d018580cb4118e03c48190c0b1c11160889073a80f1c078a08a30190828a4087903c7846682304113a03e30864805a4023903c5816380aa41b1a03c5008e40c86060e030106a2824dc064201ad82758385a02df033101b0810b41d4202170297812dc0546009d0421805bc051e029b00658325401520fcd0401822f4057e039d07c5405be1086009d0750810b4042e0ec900f280cc406c2052f025b8222c111202a30667809ec04fa025d012f805bc02c60207012a8410c0b9a024901258407c10ca037f0649822f4057e01ad018580aa407b2011d041c8363401f6051680d6c0cc4057e08bd01b082494085a02170421806b4063202a90175826bc078e03d5008e406b6066202bf045e8142c1006084308218141c0a0a05030750810b4042e0889015182f1c05ee08a301808385c1cea03ad008e820e4035a0449052a811a405be0489029880e74081a093d021e84324216a0f2480d6c20e405460d9f00fe804f408f201710711810042191016f81518027404f6025f012e809f4199e0ea100658325401520fcd028e80e7414661043078683fc40416025b010e82fec02b2024b03db821941ffd0061875080a8c013a0e87013082f8c1cd201d1014780a5c051a0293014d80a741b8a0bfb00ac832dc01960c9500ca8092c03ea084d040b81edc0fe200a300538018402de0baf0531807cc104206cb00d5806b4011d052f842180b1405f603670297817861492103f046482364055205df818d8257420e9052f815183a1c04c20be3073480744052e091b00ca81396001202e0825bc085c0546009d042180cac199e0be30743812dc04ae0bd7082e412de042e009d01518210c0656027d01dc8081c04aa0c13025b40ee6042e009d01518210c0656027d055583254096e102304dd40cae0546009d014780a7405030c9508118092a00cf00bf001281eac03fe01c9004e81eb41a960361019881f7c0fba07af03ea8210c0a92092b003380cac09620ea1014080ee4094e0d0b0764826bc0993030104d8412c612560549044582224013a0945025283bec0a0e050907dd83384062a04e9044f8226c189203d38285836f20773002503d580cc40f5a0d4b01b0807fc039200bf003380cac125605490445822240546009d03d481f7c0fba07af03ea8210c1d420281026182324122e0913064983b24094604a90786812c4058a02fb081f826c4155a031b015483b141e8e011d01a980f4c079e03b88258c12a412560549015180274070a00d500958081c051e0ccf013d809f40a4604b700548010400360075018980e04091e04cf0497812c2050304c901404130e12560549015183fdc14920eaf01c28227c040e028f018a80c6c20860ccf080283eec0a460353017340a061d4202a3042183a1c05020be300e8812a41e21032b849581524111608890151802741a9607ab03d681f7c0fba07af03ea8210c0436021701098085402120c9907ba826cc1ca20df7075080bec113e0e9906658266c1d0a04bd02548129c10be116301c280294003609b88033c00940f5601ff02a48222c111200bf00e480a8c013a07ad06a580d84066207a903ef81f740f5e07d5042180d9c06d60067046d8245c1226091b016a80b641926032b02618129c1df60ea1076483a9a098703610495807fc0a92088901518027410860385006a804ac02c60207012a80a3c1b3e0ccf05f1809ec04fa0a3307438097404be05230293812dc13fe042100548128c0985) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2a301248088404960925004e80cc414920bcd015f82264113e0fcd018d8152c05da0d9f00fe8406c039a081702f18103c03ce0ca90886810742042082104128023c0d95041d832f802d40162033f032e4103e0e960602816cc3a8411160889066780b64203e0507028480dfc19c20903019cc0afc149102d584218410c042e01e5049280a8c013a02c7075483abc1dd605e5019c80b74119208d1046d8246c05520c1300fe80b3c051e00cb00548407c065a041d020780c2407c604390168c06d4023902cf813e82914037301b90219405be1086002503d5807fc039200bf0033810b4042e07d503ee81f7c0f5207af03d680cc41a9603610750814bc00c204b7029480794124a02a3004e805bc1192) (ReplayFast.packedGroup 0 0x433833481b442041008f82798098c085a))))
def a6 : List (Nat × Nat) := [(48,0x1f00f006a03301800b604381f80f207103401840b0050022010406a030010003000c004), (51,0x1fa0f8078821c10807e03e01e40c2058024811006a018), (71,0x1700b0055826c13407f83f41f00f507803b01ac0d505e02e016c0ad054828011008704201f00f206a03401840b0050026810407e03a01a80c005002000e006000c004), (183,0x3f41f00cc05c821c10807e03e01e40c2058024811006a018), (214,0x1f40f607a03a81cc0e406902c8144072), (220,0x7b03781b00d706302580ee05f), (320,0xb805001fe0f006002d81580a904382000f207103401840a004101c00d4060020), (359,0x2f00ff07c03781b00d70630258100079034017c0b0038), (360,0x2900d706401a00be05802b8140092044), (362,0x2c00ff07e83e01e00ec06b83541800b805682a413208804381f00f2071030816009a049022010406a030010006000c004), (364,0x17807f83f41f00f007603701ac0d506603001700b6056826411008704001f00f207103401600a004402080d406002000c003000c004), (400,0x2c014806b82000d006102f01600ae0500248118088020), (405,0x17907f83c01800b605602a410e07903881a00c205002080d4060020), (412,0x6a82e014009f04c822010e018), (463,0x2c00ff07c035c1aa0c605d027013208703c81dc0d006102f81600a004d02080d4040004), (476,0x29014007f83e01e00d506002d81580a904c821c0f2071030816009204402080d4060020), (481,0xce02d013808403a00f007000c004), (482,0x14806b829813208e044021c0d00580280124088006), (483,0x19c0b603c81dc0ae04e), (489,0x3fc1fa0fb0778334140096049023811a08a), (490,0x17807f83e01bc0d706a831817409c04c821c0f2068030817c0b0050026810406a004), (512,0x5e01f00d605b02000f207203501a00cc06402c010400c004), (518,0x5801c00d0065031816c08e04001e40ee06102f81600ae020), (519,0x5801c00d603c81840b0056028013408203f01d007000c004), (526,0x7702d81600a6047010407e00b), (537,0x16007003380f206102c014009c04d021010407e03a00e004800c004), (600,0x1fe0fd07c03c419a0c005c02a4144099044021c0f807903401840b005002080d4060028), (603,0x3fc1fa0f8078030016c0ac054826410e07c03c81c40c2058026812408804101a80c0040004), (609,0x3fc1fa0f807883541800b805602a41440a004c822010e08403e01e40d006102c014008203501800a0040018), (612,0x3c41ce0b8054822010e028), (626,0xb8050026412c08802a80d4030015), (629,0xf607a83781b00d706a825812a056), (660,0x3fc1fa0f807803b41aa0cc06002d815a099044021c0f807903881840b0049022010406a030010003000c004), (663,0x7c03c016e0a904c822010e07903401840b004d0248110082035014006000c004), (751,0x7c03c01d20c705c02c01520a604401a0092028), (752,0x7c03c01aa0b805b82a414c09904b022010e06802480a0030006), (754,0xa4035c18e099044021c0d00580280124088006), (755,0xd605b01e40ee043), (756,0x3b81bc0d7067832410e04e), (767,0x3380b404e02100e803c01c009002800c004), (768,0x67016809c03a00f007000c004), (772,0x6e036c1b00d50658310128054)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff00e481ebc0fba07df03d681ea41a960331005f80184021a0067082180d84125605490445822240546009d0667809ec04fa025d012f8023c029a04a7055a814740a4e00a901bf8141c1f7600cb0649833841b7e103f012a8200c117a02bf0285813a41296094506cf807f41d420145023c8038c049a02e5073a821940a62039904d780c041bf203d10200808c40466071a80a6c023c004a0061008681eac03fe01c9004e80a8c04fa0ccf042181ebc0fba07df03d681ea41a960331005f8019c2086036104958152402de025500dd80ed4128a04a50258827fc0a3a0cd301b583eec01520381027483b8c097a014d0126406ee011e002503d781f740fbe07ad03d581ea41a96033100ff80724017e006100868019c020a083701b081f3c0faa084307508038c086204db081f806ea08630ea1019880d84013a02a3013e805bc01aa027b012e82f8c199e104304958152411160889028e8149c19a600a90281814140a0e0fbb0670836fc207e04c3070980dac070208e70159834a41d5a042302248401420720e1d06cf807f4044a0c350021821240356081f03da82a0c030d008f801280184021a07ab00ff8072405460ccf042181ebc0fba07df03d681ea41a960331005f8019c208605490082804441116088901b081f3c0faa034507508038c011e04a7055a814740a4e037f028383eec19260ce1062180d8e117a0235815f8142a011f059101b0807fc05460ccf01a283a84013a027d05f18410c1256033102e98023c0952016f006a806ec05f60367081f80c6c1d86001b04cc406ee0662036100ff802740546027d00b7805f401aa0ea1013d82f8c199e1043049581524106e088900dd808d41296091b02248122408420a4b0775811ac05660dc50155804ec11be0179045f842340e550235804e80a8c04fa016f006a812a404f60ccf08218152403fa023508028010400360363028980ee4140e01e700f5809bc0e5603e1825c8151a07730d9f00ea80734054601fd012f81cbc04d6108d01388452c19de039f852581d8206c7092b02a48148c1e8e0fbb078b408d605460be306678410c013a02c7075483bac085202cf020480f441cad01bb815182f8c20860549004e802a4014a0f47080283b0c190101b581e8839ca02df009d064a840c40709008f81518333c068a0be302a48222c111205d5004e8160c0b9605ab028e8149c19a603e100548141c1f760ce1005d8130a00cf083701518027406c2084307438098417c600dd0072803a4051e028b014d80a741d420aab0065832541da200a300548029c00ce042d01248092c14d20d6701148407c1fb60925045d8312c14060bdb01f68367c03fa02ed0175824e403960817080d813d406421017042f808d4177500678151802741d960945025880fb406ce08bb01c240186017e002503d5807fc039202a3004e81eb41a960361019881ea40fbe07dd03d78210c00ce042d010b80184011e016f022f80b54036a0207014d8096c01960ccf06b3840a2036b045f010b80a8c013a084300dd80a3c05160291014e80cac155600cb064a8359c124a08bb05ed8028c015200a708278407c065a011d0131813b409e202ed080d806d406c6054b048d8250c1f9a08bd04f640d8e108602a3010b8092c10ce083906cf807f4108e081700b88443405ba01eb007d8329c0643066902ff40b76107206d903358290420a101b5822f8210c058e0eeb022081794036a01fd02a58246c050309430244406d604960867041c805c4036a110d07fc8421a0377045f010b80a8c013a08430667809ec04fa0281012e8097c117604af00f28407c209e00a9008e8032c10d60255053481004058e0eeb02f28291403760cc8816ac1eb40f560d4b01b080cc40f5207af016280bec06ce05e08140c085c0546009d042180b5402560257014040b5605460217004e809ec04be025d013e8210c077202550125829a410ca0401016383bac088205e5052283324059e01bb0190405be004a07af03ee81f7c0f5a07ab03d480cc41a96036100ff80724017e0067021680184011e021701518027410860e87013082f8c051e029b014e82aac01960c9507688092414d20d670051802a4014e101f00b780b1405f6036701cb80b54124a0a03063d80bac09ea02d9827b825e406c502d5815182f8c05360ed1004e80a3c192a02610382819640d8a068107ed840440452054b048d8216405c203570809405be05460843010b83a1c17c6029b076880a741ace009d01478032c0152101f00538028c192a0aab01458098406560925045d8280c17b602ed01758406c202604f502a58143412ea097700fe805bc051a01e700f5844340a7e02d181cd802d4017207148146c1d2c0db2066b0808405be05360291042180b1c1dd605e5021e810c4088a02d08047c085c0546009d0297812dc095e008f022f805bc040e029b0815405be08be021701518210c02de029d01248054403f60dc502a58246c12860ee080b7c210c042e04af00f28117c0546009d0667809ec04fa101f012e8097c0152037f01b98032c04aa02490125829a402a2086506e2810040bca039e8047c085c05460843074382f8c1cd201d1014b80a440536029d048d8250c0c660dc5065b8092c13da011d03f8820f41182089d0433805c4035210868030c00940f56006702168085c11160889005f807fc039202a3004e81eb41a960361019881ea40fbe07dd03d781f5410860ea10297812dc124a006102948079402de008f010380a6c0416025b05558032c199e027b013e81734049600a9012e8097c10ca101f02008114c058e0ea9075781794148a0ce1016e8232411a208db0154829d40832040b018480f8c086a01bb008e4023e0662042d01b08085c1d42052f025b814a4124a02a3004e8210c208602d5016c80a3c0516028d014980a64053a0aab0065832540b9a00a300548029c203e02630279813b409e2008f04648234411b6091b019680cbc03fa040f01768079c03d6101b0886810140e8e04328202c10140806097301e6c0f341c2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ff02a481ebc0fba07df03d480cc4039200bf00308043400ce08370445822240546009d04218410c011e028f0065832540152014d025381474191604f10283814241f760f0b0670813a41f9a08cd04a58200c057e039d07c440536013a02a300658029c01460c95055580e140cb206c5034080d9c1fee04b1048d840841d41008f8421800940f56) (ReplayFast.packedGroup 1 0x536057e039d00718384c11aa0e99054383cac1cea032d081c826bc060e085b020e8100410ae021d0531804c6026201548047c00940f5a07ab06a580d841256))))
def a7 : List (Nat × Nat) := [(48,0xfd07c021c10807e03e01e40c2058024811006a018), (51,0x7f83f41f00d4060028813208804382100f807903401840b0049022810406a030014008000c004), (71,0x2c00fd07c03c410e08403f01f00f206102c012406a018), (152,0x14c06601b00d605c02d814009a00c), (166,0x1780a603fc1fa0fb07c03c41dc0ec07503a01b40d506883381980bc05d02d81600ad054828013e099047022811008704001e40e406803201840b80580280134092045021010407e03a01a80b003c01c00c003000c004), (183,0x5001fe0f106002b015209904381e40ee06102080d4060020), (218,0x3fc1dc0e8073835c152087), (282,0x7f83ec1de0a004f826411c087), (320,0x4001c20de06e036019a0a0), (326,0xb003801ac07903081600ac055028010407e03a00e004800c004), (360,0xff05f82d808203f), (362,0x1f00f006a82dc10e0840340124030009), (364,0x7f83d41e60be05c02dc14c096), (366,0xd604381980ac04e023804800c004), (400,0x19c05a027010807401e00e004800c004), (433,0x3fc1f60ef050027c132087), (463,0x5801fe0df06b02000c205802b014009c020), (476,0x1780b004b02000ff07d03e01c00d606002d815807e03c81dc0ea06c03081600ac0500268108082035018008000c004), (486,0x3c81d40e4067831c144087), (496,0x8003fc1f40f6078837819e07e), (514,0x3c81dc0e406f034019e0ab051023810e04e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29b006583254014600a90053840841832091b022483d5a048709f904218129c0a92009d0778824ac1d920fbb06df8137c0a120507019780c7420b20da501518333c04f6027d012e8097c048602f900b1809540b9a09848197c199c0d1e0e14818ec194c20a902f9842d821ac1c72011d016ac0eb41ce902438509827e4094e105906d280a8c013a00cb064a802a4014e0c19028e83854167a1043023083c3411e2067b0347808340486021d06f782614102e086b00ba408be13f202a3004e827ec04c20be3073480744051e0297014980a6c1296091b06e280564032a00cb064a82744109e081700018028c04570ddf070a407b6094e092b02a48027410860d090509806ec1df609f9003383b2413f501bb8253824ac0a92050307dd8310c153a04b5003ac3b9c1c850067849580a8c10860be307348074405220293014d8357c1b8a0159024b8059c0239003d801281eac066201ff00e4802fc00c2008f082c836940546009d06a581ea40f5a07df03ee81f3c0f5e07d504218277c014a0aab006a80954051e0be3013d809f413f6025d012f807b4106e0105001e8019c13f203b50076806ec155d00678112830d4049a0043040f821dc17a9003d841b8210c013a02a304ef82aac040e028f05f1827ec2086027d013d8333c01aa00a501b0824ac03fe054901a2827e401c600670251812740952004300208006c00ea003d04d383344091e04cf077a400f61046009d013d8097c04ba0be304fd809f4199e09df0495841641b4a0a07013582864130a044106ad83d64007a042904708285c08120e15072b822b405f20cde8033c0a8c051e0ccf05f1827ec068a09f90103805f401aa09df0052824ac0a920ecd07dd8357c00ce0d9e80f6c02740fba02a304ef82aac051e025501038058c01aa07df03d781f5403da022f02528136c0455022f804e80a8c13be0aab010380a3c17c609fb0821809ec04be0ccf012a8058c01aa00a501b0824ac03fe054907668334c0a3a0fbb01158251409d204bd07858093407620225024583b8c06a603808115c0a8c013a027b012f8097404fa09df005280d84125601ff02a482b2c0ef60da504fc80894186a05cd01268207c003604bd043283344097d01ed804e81f74054609df05558081c051e0be304fd8410c04f6025f012e809f4199e0163006a8029406c2092b00ff8152420b20da503ef81ebc0faa034504fc807b40946049d02548010c0082015704118006c00ea083b043c8261410b6026b077a8269c099e0cd080f6c0a8c013a07dd04ef82aac051e0ccf05f1827ec068a09f9013d8097c04ba027d0103805f401aa00a504958152420b20da5019881f7c0f9e07af03ea82adc1d920a13028183eec1d0a02cd06218357c11b60067025d827c41072086b050b828641eb2044104c283d540ca60e148047c41641b4a02a3004e81eb40f560d4b01b081ea40fbe07dd03e781ebc0faa0843010d8085c042a010d0084810b40a92092b07ba8394413f20a1300478129c150e0a9d063e812d4142e0ee7009e80b3403f60aab0065832540416020d00518029c016e015300ac837341762016f8439808aa027b05490519807441e1609fa8047c085c085a092b02a483dd413f2021b082c836940546009d04218277c014a0aab006a8058c02fa0207014780b3400ce04a900218010402ae0823000d820ec10f20ddd066883c24134d006780ea810b41ca20a1306e68277c0a92105906d28310c1abe04bb025e807f4142e017705fa807b4027a004304118300200c300bf001281eac03fe01c90151802740f5a0d4b01b080cc40f5207df03ee81ebc0faa08430030820dc021a00670047810b405aa016f014780a6c053a032b05558032c192a02490534802a4178a0861018e8051403220ea1011480ed4045e00ec818ec07ec1b8a054b048d8205c204e0fcc80b7c10b4106e088b044480a8c013a033104218333c04f6027d012e8097c02de0207012d82aac01960c9501248092c14d200a905e2821942046101f02008249408a60a4501e48234419c2032f018e80f44206609850343802c40d0903d1832f802c40cb903c9820081104058e046102298222c11120c91020580c041f9a090301c880f4407aa098503438281c01620437050680f240d0903d583658281c01620437050680f240d9103d1832f8281c016204370506819740793052b045182274067d030181ce83fc202df02a3004e809ec04be0be30667810b4106e08430821805bc06020ea101da8312c095e00ed06cf807f4203e01df0423802a406fa01db006581fcc0fea080b006c82abc103e0825004040c061086104301518333c106e088b04448027401c60301080f82f14095a04a101248095401960c9500518029c2076104301518333c03fa03c9081c8103c140e06cb032f840f2079302a305f18333c013a02c7075483bac085202cf020480c1e07a20e168180c038c0546009d013d8097c04ba027d05f18333c106e088b04448210c0152037f01b98032c04aa02490125829a4028a086500fd837140802091b0224807d417de03d5048180f241fe210c901cc808dc0cba06c90342834aa02df0843082180a8c013a027b012f8097404fa0be30667810b4106e016f075080ed401da02e506b38095415560659036281a04155d02e581178407c015200cb006a809540492024b05348219404520bb900ddc207c1046004680b7c0a8c013a027b012f8097404fa0be30667810b4106e0e2903c182ba41116088904218038c029a025505558032c192a0e9b0588819640d8a0681038084014014600a701cd82cec1646102100598356c167e091b052a80acc1441014d86098092c14d2086507fd4023e004a07af03ee81f7c0f5a07ab03d48352c066201ff00e4802fc00c2010d0033820dc1116088901518027406c207d50421815241256008f010380a6c04160aab006583254199e027b013e8028c015200a7012e8097c02de1031025382ad40a3a0c8b05198114c08c2045f028283eec19c20c930750836fc1f2a0f830401822f40299) (ReplayFast.packedGroup 2 0x4e904a5808bc1a56025d013d80a3c052a029b0065832541b9a01fd00518029c201d022f810e804bc046210f90126407b61086033101b0801d4045e01ec803ac129c12560549004e825141df6050307dd813a4096a04bb003a408be094e092b02a480cbc063a105906d280a8c013a03310421827e4045e0ef1076483eec1b7e04df012180be6051e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d03d680d840f5207df03ee81f3c0f5e07d50421815241256003d0253801d413f201ed00828037c01ba00e304fd83b240a060fbb00dd836fc1cea0a13071c8390c10b6) (ReplayFast.packedGroup 0 0xf60546))))
def a8 : List (Nat × Nat) := [(30,0xff07e83e01e20c0051026410c08403f01f00f2068030816009204202080d40440180090028012004), (48,0x7e83e010e08403f01f00f206102c012406a018), (51,0x3f41f00f1076033015207903801a00c205802a813c09a049022010406a00c), (71,0x7f83f41f00c004c821810807c03c81a40c2058024810406a009), (158,0xff07e83c41de0ec072028810c08403e01840ba04d), (166,0x2e00f005602000ee07203881a00c805002680c000c004), (183,0xb603b00f8070036819009602c), (277,0x51022810c08402d00e803c01c), (279,0x33810007103581a00a004f026811806000e), (362,0xfd07603a01ca0d506482b4152064), (370,0x28a0ff07e83e01e80f007603701800ac04001f00ee07203881a00c8050026010808203801a80c004000c), (380,0x2f20ec06a83001600ad051026411008604202000f206102c014009a04202080e006a0300160088040018009002800c004), (384,0x1fe0d7050027c10e03f), (387,0x3c81d40e406b831c144087), (398,0x510218108023), (407,0x510218108043), (488,0xb6057010407e00b)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4b03d581f740f5e07d50421815241eea00bf00e48071403f602e9054e82a1c19a20319038c812d4151a072880fdc22041106088506ff807b4107602a3004e842ec03f60705025482aac083b016300ab407b6107a074900e882fec034e0cb680e2c0724004a003d005f80a8c013a07a903d6843fc042e10bb0495815241eea010900868085404360d4b0441822141102008f03d581f7c0fba07cf03d781f54108601ed00e280ba4094e0cd108a28454c040e104280e2c210c004a07d503d781f3c0fba07df03d581ea4007a07ad087f8352c1106088504408023c043602170086804242176092b02a483dd4017e01c900f680a8c013a021500fd812a4038a08230362828b401aa0aaa80e2c210c21fe0217085d824ac0a920f7504408220c110a0dff0254809d40546009d010d80714040e029b010582aac01960c9500a9845540d0200a300538073406ce0a63018a802dc068b02f5037f40716108610ff010b842ec1256054907ba822041106088506ff812a404ea021b0408807140689027583db81ed40cb2015700b0828b2038b0843010b842ec0a920f7504408220c110a0dff0151812a41e1a009d010d83944042a021303f681fac0fde0681034880294155600d5006c8058c038a02cd0516801f402ae01d1043c8097404ea1149054a8145a068b0843087f8085c2176092b02a483dd4110208830442837fc054604a907868027404360e51020e8032c01aa0163014780b3402ae01d108a480d140436004105168006c10f20cd106ee83c2418d2072e820ec210c042e10bb02a483dd4110208830442837fc054604a9078680adc013a021b0728802940e1203d500b180a3c059a015700e8804bc22920ddd063481c3207ab00a7005180a8c013a0c9508108246c08920a8f04c883a6a03f702a3004e822041106088506ff842ec1256114505198410c1e1a02cd010582aac02b20fdb00b7407b60546009d04408220c110a0dff085d824ac210a026100e880b34155600cb0054800cc2176092b04408220c110a0dff084280744059a00cb00538028c15560e51032c81b140d02070900f6812a402a601810105837341cce0dc480f6c24ac1ca20aab0384815241abe099b06218454c03f609e7046d812f406ce020d0004805d4213a115880e4c0094007a00bf015181ea4042e10bb03d6843fc1256021b0728804241a960883044282204011e07cf03d78210c220e091901b680c4c1122089301708072403da083b03a381d2c13e203c980f380eb6041a017880f6c0094007a00bf03d48352c1106088504408023c0f5a10ff010b842ec1256054901b681f74054607af010d80c4c11220f7506ff8044c0f9e0e51048c8224c05c201c9087e80b6c220e0451019b802ac05e202ef01748027410220109008681eac0fbe07d50421807b40952008101e480eb40d8a06d1036c80104040209f081e4c1edc196203b580b08055a010307df03ea81fac0fde068106e480202075b0843001281ea40f5a003d087f8085c2176092b02a483dd40fba08810441822141bfe07d50086802fc05460d4b004780db4123207af010d80c4c112602db08838044c0f9e0e51044880b840392045103ef81eac021202e90177807b409520f0d087e80cdc015602f1004e808540016029b01d64002e054610ff085d824ac1b3e01fd00058074401aa004108ad40eb60416020100ab80104068b07090386804bc18d20ddc819bc24641aea112701d34002e150202a3004e843fc2176092b04088367c03fa01d500e88002c22b600a5002080344010e10210121c20c4010101ed8441822141102008f010b842ec1256110702a483dd41bfe021b0728808540426084308a2831e413360c4308218442c097a0e4301068080402ea085f00f38422a0393094b0547843641bd900bf83d48085c21760d4b0441822141102008f03d6843fc00c20d688047c1a8c0d62064f033b838cc22f9006182a4824ac1552091901b680e8c14560beb01bc842ac071210a2801ec00941a9607a903d581eb40fbe07dd03d781f541086033101b0807fc039202a3005f801841b4a1059004780c74065e0b9d001e810b400ea09df0492806ec03da09f9045d812bc17b60243022f80874053a02490534808a610c2022880f6c210c05460da5082c80c74065e042d003a8277c013a0331006e8038c13f601ed05e280cdc095a0249012a80a7404b600cb064a8333c208600a300538417c204208e1017cc1124084101ed806e827ec108602a306d284164063a032f0216801d413be009d019880be40546009d0421809ec04fa021d012e8410c04b6024b0534821941a5501bb81518369420b2031d0197810b400ea09df049280274037608bb025782f6c03da0243022f80874051e00cb00548029c18320e15059e823e411d208fb047880a561bde017303fe83c82048702a306d284164085a007504ef812bc173a009d04fd8098417c6028f014d80a7401960c9507688092414d200a300548029c04521011042c8405203db02a306d284164063a032f0216801d413be04af004e80cc403da045f017c80876013a0ccf013d809f4203e025d012f8087203db02a3004e827ec04c20be3073480744051e0297014d8246c12860dc500ca8032c192a0cb704e88205c000600a30426808aa037702a306d284164063a032f0216801d413be009d0198827e4037601ed05e280cdc095a0249078680954053a025b006583254199e0be300518029c20be10210470823940892042480f6c0c74065e01bb04fc80a8c1b4a10590216801d413be009d019880be403d90223822483d5203db02a3004e8333c04f6027d012e8097c03da101f010ec02a4019602550125829a417a901ed81518410c1e1a025b010e82f54049501bb84fc841641b4a02a3004e827ec04c20be300e880a3c052e0293014d83714032a0159006583254109e081700018028c14c50075804e82aac04aa028f01248092c14d2027b013e8088c10ca112e801ec00941a960061019780c740f56033100ff80724017e008f082c836940079) (ReplayFast.packedGroup 3 0x12260c560625083281116112a03ec821ec1294128a054904958220411060d39027182adc1f7604bb087a84204055a052704ba810e6121e05428033c0a8c17c6029b014980a44052e026101b6824640a92092b0421837fc03a20e6900ca832dc02a60dc503158186c001204a9008e84274156e006700d481d82086f10ff0441822141102008f01b6824640a92092b05548321407460a2b05f580de4071210ab02148224c18c2031b0247810d6060a002b0219c19740d0a0431885e830220853008f084e8428405c1042580b98302203f70451016d407260ce6069f037181d4415fe01c5876e82ce2021b002503d481eb4007a10ff010b842ec1256010d010a8086c1102))
def a9 : List (Nat × Nat) := [(5,0x5801fe0fd07403801b80ac04c825010a07e03e01e40e006c03201840b0050026810808203c01a80c00500240110080030012006002800c004), (30,0x3f41f008403f01f00f206102c012406a018), (48,0xff07e83c41820a904c82140f20690248100050018), (51,0xff07e83e01e20d40660304152099049022811008603c81a00c205802a812408804101a8060018006), (58,0x7c03c018008003c81c40d0058028010808203501800b4044020009002800c004), (64,0xb405601b007803801a8090026009), (71,0x2881300920450218030006), (95,0xff07e82140f20690248100030009), (134,0x7f83f41f007e03e01e40d206102c012406a018), (221,0xff07e83e01e00c0054828811008604201f00f206803081600a004402080d406002000c003000c004), (226,0xed40a2049022810c0420110048014006), (228,0x3f814409204502180fc006), (246,0x1a80cc03081600a004d022010c06a00c), (253,0x7c03801ac0d406402e014009904a02200b0018), (270,0x17807f83f41f00f0076037018008003e01e40e206802c014008404101a80c0044020009002800c004), (273,0x3841aa0a004c824c110018), (276,0xb603b00f806d035013008a02c), (289,0x13405a00fc07803b01c00d4048014), (314,0x1980ac036014009a04401a80c001800b), (330,0x59306d02e814409e04e010804401c), (380,0x7a03841b80d50620264128054), (411,0x10007f83f41aa0c105e02e016009c04c8214030006), (418,0x16e0ac054829c05c02c), (470,0xb083380bc050027812808c00e), (474,0x9683300d8050026812808800c), (484,0x16106701840ae050027812808c00e), (490,0x2c014007f83c41d00d506002c015809904a02200f207003081600a004d021010407a0350180088040018009002800c004), (526,0xa083300d8050026812808800c), (530,0x32602e814409e04e02481140860110048014006), (532,0x2e81700b6051028013c09c04a024811408804300dc030006), (536,0x5d02b814409e04e02481140860170048014006), (537,0x1740ae0510278138092045021805c006), (538,0xe605d02d815c0a70510278138092045021806e006), (539,0x3fc1fa0f1060828811008502000a0030006), (540,0x8003fc1f40f605f027c11e07e), (542,0xff07e83c41b80cd054828811e08503f01f00e000e), (546,0x7603701a00cd04a823010a04c), (580,0x7c03c41d80dc06a034019a0c806082e0140099046022010a0710308160082018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa708108073414c6091b0224802cc13220700817ec2204110608850252837fc094e04a302a4843fc1256008f06678148c0a0e0509071c8338410b61147086a8130c200a0367017e80c520987009d013d8097c04ba00a505558035402c60255061a81734003604be8256c210c004a07d503d781f740fbe07ab03d48352c007a07ad087f8220c110a088100e48043400160d69023c81294095202a300478038c1bfe0f0d02538128c013a0549049583944095a0207014d8082c155600cb0667809ec02ae070900548148c04ba025f0097838e410b60ffa8256c00940f5207ad001e843fc12560d4b044182214110201c907288210c0faa07af03ee81f7c0f56010d0005835a408f204a5025480a8c011e00e306ff83c34094e009d0256802a40a3200cb006a804ac02c6028f00ab82f8c04f6027d08a48463c04ba025f008e83c3c10d6004100218006c10f204bf866881002095b0843001281f540f5e07dd03ef81eac0f520d4b001e81eb421fe08830442822040392010d0005835a408f204a5025480a8c011e00e306ff83c340a92092b02568252c1d0a04b7828183cca095b0843001281f540fbe07af03ee81eac0f520d4b001e81eb421fe08830442822040392010d0005835a408f204a502548129c1bfe02750151802741b3e01d5025680a3c155600cb064a81b140d0204b1805184082095b0843001e800940fba000b06b480a8c0f520d4b044182214110201c9004781f540f5e07df03d581eb421fe010d023c81294095200e306ff83c3412560e6908a4807f4094e04a3004e81524199e027b013e8148c231e025d012f838e422b6085b005282aac01aa012b00b18010c023a0157043c806cc0a2d04798441822141102008f007180adc013a054904958210c08f20945077d8379c0a060fbb01778462208f30883044282204011e00e30151802740a92092b0421837fc1d920ef1028183eec1b7e046f071c8390c10b60c430274825241296011d023c8081c0536020b012d82aac0196027b02e6802a404ba025f0245c042c1ff50479842d8210c013a08810441822141bfe0ec9028480a8c208601fd023c802a401960163012a80a3c0b9a027b013e8097404be01b3027e843240a2e00f700b8807bc0882024d067b8089406fe0ffa823cc22140a0e0883028483384013a10ad028e8324c199e10d5014782aac02160f0e8237c2164216100e38151802741102088504418210c210a0be3014780a6c155600e3006e837fc06e30e8f08b24038e013a02a3084282f8c051e00cb0053802a401460c95055580a6c05260291014b809840a92088104428220c1086020100858038c0cb206c50340840441296061101ac822d41da2101303238422206b30dff00e883714196e081707a08298a040304a902528288c1d1d00e3804e80a8c019600a700548028c192a0aab02a4824ac1086010b055b819640d8a0681080880fec1abe04bb024b83a6c22be011c8005c00940f520d4b001e8220c110a088100e4815240f5a10ff049580434011e07ab03ef81f740f5e0843048c80db4086e009d00338444c056e0a49053380cdc213a044901d0802ac06ee10b30256837fc06e200e3006f8002c0bba046f018a80c4c04020891026e8134c0a260ded02a280d641979046f81d080a8c0a920fbb026b811bc0a8a029b0316809f204031113015180db40a92092b018a80c4c05de02f1023c80a6c0402027d061a818b4200a070908958443c058201ef066b4002e1106088504408023c21fe036d03d78246414ce044900e4810dc054604ad06ff839a412560549088980cdc074202b70245812a40a320513028d8108c0016048f023dc133c1cae01e784bd81512001710ff04958152406da1113019b80e842166037701ba802ac0f5e0919053381124056e109d052480a8c013a07df03ee81f54062602f100408002c053602010020840140e12070d089580b04226601e7023d4002e0546000b0334832940cd5048b83d78220c110a088100e4810dc011e10ff04958152406da1113019b80e8412320a67022480adc213a0a490151802740fba048b07dd8123c08de029b0667809f40a4e0453051b82434058205430257c13e41d81048b83d78220c110a088100e4810dc011e10ff04958152406da1113019b80e840546031301778122a095b092b045a80ecc128a04a5022f83e6c07d90371801e800940f5207ad087f8352c1106088504408023c125601c902a48019c06da1113019b81ebc086e03a1085980ddc01560919053381124089602b7084e80a8c021a07df03ee8210c1bfe0371018a80c4c095a02ef0178812bc03fa047903138134c221104af810080824186a0f0f008e411e6054605490821807f41e16062702a08426412da0e3881b8c00940f52003d04408220c110a0dff03d6843fc1a96008f0495807240a92006701b68444c066e07af021b80e842166037101bb8246414ce0449022580adc213a0a49015180274021a07ab03ee81f5410860fbb0247811bc053602090667809ec04fa011d012e8097c1e1e086b023c844a40a4e090d02678395c224a04f702a2411e60546045307868087c146e02c10200411be074202a302a48410c03fa11290237811e4146d04ad84218019c004a07a906a5800f41106088504408023c0f5a10ff01b681ebc12320a67022480724086e02a30086837fc1cd2092b02a48444c066e03a1085980ddc06ea00ab022580adc213a009d03d581f7c0fba07d501898225c05de02f10245812a40a26051b013a802040942000b010380a6c040202090068809ec04fa0041008e8097422e1000b81518002c0da20ca5036c4128604be0b93013d4122e1106088504408023c03920549088980cdc06e207af048c8299c08920a490621812d4221e0f0b0721838e4224a0a330486826f4091304f902a14019e004a07af03d681ea41a96003d044182214110201c9021b80a8c021a008f087f81f3c0faa108505f180a6c09120dff006e8019a0913036d048c824ac108608b5084183ee4128a04a50768812240879) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ab03d48352c007a07ad087f8220c110a088100e48043400160d69023c812b409a608430252837fc011e00e30266812a405460f0d02538027412560ccf013d809f405fa1183012e8097c015205130065804ac02c60255008e8055c049a05cd0435805a41ff610c908c08130a09bb0275015180274051e029305558032c192a0153036281a040146) (ReplayFast.packedGroup 1 0x1336015204f900658151c01aa012b00b18081c14960eeb008e8055c1e1e086b0021821e4098710c900798145a095b029b026e40bf6004a07d503d781f740fbe))))
def a10 : List (Nat × Nat) := [(5,0xfd07c03c418207e03e01e40c2058024810806a018), (51,0xfd07c03c41a80c103f01f00f206102c012406a018), (113,0x7f83f41f00f106a030015209904281f00f2068030816009204202080d406002000c003000c004), (243,0x8003fc1f40f3077034c17c07e), (256,0x2980fd07883b40c2055028011005800c), (382,0x5e01fa0f807883a00fc07c03c81840b0049022010806a018), (428,0x2c01540a60350198092045021810006102c01540a0044021010407e03a01a8088038012006002800c004), (440,0x16007e83c419a08503c81840b0050026011408202c), (567,0x3f41d80e80728354152085), (572,0x1fe0fd07c03c41d80c0054828811008503e01e40d006102c012408804202080d406002000c003000c004), (573,0x8003fc1fa0fa07883b41d20e606982f814407e), (580,0x8003fc1f40f306f02f80fc077), (581,0x3b01780a904281c80d406603200b000c004), (592,0x7c039010007903601a00ca05802200e006a024), (598,0xbc83541980c0056026412808803c81b00c2058028013408804202080d406002000c003000c004), (599,0x7f83e01ee0e606b02d80f2077), (600,0x2c00e003c81840b0050026810808203f01e80d404401c009002800c004), (603,0x8003fc1fa0f306e035417807c), (607,0xbc03e01d00d605802a414808804001e40e406a03401980c805802080a000c004), (609,0x35819c07203501980c8049023810800c004), (614,0x8003fc1f40f307703301900c005e82b010007e03b81c80d806803201840b0050026812408804202080e006a030010003000c004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47088681a440da2004d00e9c2e7c04790193804e8098417c6019300e8c0a2c00f1013b81bb802ac0a9a009d085d80a7c108601a908218367c03fa013b00ea82f140a260249089a80954053a0251008e8034404fa01b3020781c34039708330021406a60536025b013d809f404ba0189812f8053202770843085d80a7c1cd2054d087f824a4110a104306cf807f403aa01cd009d8318406360967024d8256c12b2011102118149c0522029d0258804741826018780d481c320277009d04408221411060897017880444051e02870068832c4186a0817059c81b141d390111804e8333c04f6027d02118149c04ba018702584019e108607a9085d80a7c00ba07df084282f8c052e0291014d80a7404920bc50033820dc1072083d008e832dc03a2003103a24019e0f5210bb042181f7c053e005d084282f8c053a024905e280a6c052602970147802741a960883044282204011e07ad087f81eac0fba07d5003382aac01960c950051802a4014e010b032c81b140d020b39080882cfc0a96091b0088837fc01ba03588088c1b14013a0ed1077d8141c0a120f3903c082c3c16420b1b0082c0abc14e5006783d4842ec108607df014f80174210a0be3014e80924178a029b0130802741a960883044282204011e07ad087f81eac0fba07cf03d781f541252054d048c80db41592006700888041401ba00e906ff822d41da203ed04668250c12720b4508328367c15a20893015780624169a0c61018d82b5412ce0b53024d8382416b2094f04ac82b5c1692052705b18273c0a0e0c93056e8386c220a0b6b022882d4200cf10ff01b681534125210bb042180a7c210a0be3014e80924178a0a69012580a6c0522028b014b80a3c04c2009d04408221411060067063080c6c12ce013b06ff822d41da20031008e8126c188a0867042c8256c12b202a7054b80fb40a4e051d015a80abc05720943049c8141c192600ab003e8279c032e0e210401803440fde08250418821fc03a601cb00fac1edc14c1013b848c82f8c05360293014880a5c04c208430734807440c360629031183714032a0cb7008e8056403ea01670004806a40c2a0621084e82a140ec1006781b6824642176029f084282f8c0536088104428220c1086089104498225c05d2109d0033837fc1da20031083380fb200cf029f05f180a7405360291014b8210c1cd201d106098186c1b8a0cb70386806a40239005d83d4842ec1a960883044282204011e07ad087f81eac0fbe07af06b4824a40a9a091901b683f4407460a2b05f5836a406f6037901ba80e24224e10c708428026c08520261044980ae404f60c61018d80a2c053a09670182801e400fa02490125829a410d2002b0431801740e32065d06884002e004a07a906a5800f411060885044080724021a008f03d6843fc0fbe07dd03d781f54108605490005820ec106e083900338038c013a02a3009d808c40416049707dd804741d92016502548129402ad0231811881d12041702a3004e820e4106e083b04218082c095204a702528055c0e0a016305554082e013a054904958210c08de0ec907788140c023a0e430798404ee056e0839041b8152412560843048c80db422260a67084e80cdc0896044903a580e84023a10b30104832940e8d00e386a581ea40f5a07af021b835a200cf000b041b800940f5207ad001e843fc12560d4b044182214110201c9008681f7c0fba07d5042181d2400ce0d69004e80a8c17c6028f014982aac019607050100802a422fd000b801281ea41a96003d044182214110201c900868023c0f5a10ff03d581f7c0fba07af03ea8002c1ad200e3015b80bf4077a0c87009d83eec091e020b0848408c6128a11228105c0a8c013a05490421803741d9204cf072b8435c04160207014d82aac192a027d0802813e4041b039702a24082e21ae04ed01518410c084204230224825ec03fa054700f7c07ac1496015580f781d820277002503ea81f740fbe07ab03d4800f40f5a10ff06a58220c110a0881004780724021a000b06b48038c0a92092b009d82514094a045f0274811bc1e15013b801e800940f5207ad087f824ac1a960883044282204011e081103d781f540fba07df03d580724021a000b06b48038c05fa0c8701de80414022202b70151802740f9e084306ff8037401be04ad025480ee4040e029b01058083404b60aab006583254199e027b013e8028c014e025d009d8134c049a086507fd821d40462023300aa81bfc183a0a3305538356c2009013b834081b140cb2009d072881c241b9a0a63040b802dc02ea017908ab8219402760ebe81dcc22041106088506ff8023c21fe0c8701de80adc0546009d00e4815241256104301dc80a3c155600cb064a819640d8a068100518029c07aa102102698246c08921179055083224084e064b070e40ee6208604a9024e8128c110208830442837fc011e10ff064380ef4056e02a3004e807240a92092b0667809ec04fa042102118356c04ba044906cf807f4027601cd00c3812c40a4600a900658035404aa03b9026980934097e10050386838f403d60546825fc027404fa0865013d8097400820043000d821dc097d03b9804e80a8c019600d500fe822041106088506ff8152421fe092b07288456c1c1e0e1f00208006c19a20cbf015380ee4118e040c8258c140c0a0e0e1c80c3c1fc4035606d900c3819ac150504ad81de80a8c013a05490495822141b7e046f07648140c0a0e0e3907218216c188604e904a5832fc05e204ad010380a6c1556027b038480974045e0ffa8256c0a8c013a104306cf807f4028a0479028e8108c1ab600a9070e8032c01aa028f0020809f40356070c823cc367c03aa02a3004e8333c04c6028f014582aac01960c95080d819640d8a04b0817ec00940f520d4b001e8220c110a0881004781f540fba07df03d581eb421fe01c900868002c1ad200e3015b80a8c013a054903d78210c08f204a90253812941bfe0f0d02568333c17c6027b013e80bf42306025d012f83eec091e04cf0291813341cad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c9087f8210c02760dff06f380bc4009a0bc506b383fcc053a025b012b81c3404fa01fd00d980472009b08810441822141bfe045f01d9815342176029f084782a5c1272004d014d8333c17c605270211814140a0e04b1030f83882009b009d014f8210c1b3e01fd04238064c0222028f014380a44053a00d106588047404960a6907878219c02e2) (ReplayFast.packedGroup 1 0x4d83d581eb40fbe07dd03d781f541086004d041c81d2c023a029101048095c04fa01fd04f8809bc03d6110d084c4013606ee03750055802742176029f0441822141102))))
def a11 : List (Nat × Nat) := [(5,0x3f41f00f103f01f00f206102c012406a018), (38,0x4001fe0fd07c03c01c00d606a83201820bd05c028813809404282000fc07c03c81c40d006102c012408804101c00d4012006), (46,0x3fc1fa0f8078021410007903401600a004902000d4030009), (51,0x3fc1fa0f8078035010a07c03c81a00c205802480d4030009), (113,0x7f83f41e20850248100030009), (130,0x37019a0bc0500274132085), (136,0x17808003fc1fa0f807603701ac0d5062025012408003e01e40d005f02d01600a804202080d400c004), (170,0x1be0d606701840be056), (195,0x1ac0ac02f814c08e02c), (196,0xb803c015808003c81dc0ea07203881a00a004d01a80c000c004), (212,0xb083e01e00ac04001e40e206802c014009a03801a80c000c004), (229,0x12c05601b007e03c01d80c005a00c), (232,0xbc82d00e803c01c00d4048014), (233,0xee03f01bc0d4066027010805c022009002800c004), (247,0x2c00ff06f835810006102f81600a0020), (250,0x3901a80cc06402d012c08403a0110078038012), (262,0x8003fc1f40f607702dc0fc03f), (572,0x16007c03d41c00c005a02b00f206803081600a004d021010406a030012008000c004), (600,0x3fc1fa0fb06b034c124052)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5107b94059e1232092d037c826ac0cae067f037a81bc412960261068a831441edd0149800283b6414d9014584fd843cc20ad010d834c81b740e9a0cae8012c002c1ab2021b010c8085c004a0d6903a081abc13c206ed04a58246c1b6a079704958266c0e7e0d6107ba8394418fa0a8f025481ce40222073b038181c5c002e07c900868001413e6073c8086c03840f76094b072d82dcc08d6004d85ef8121a004b0217010c8086c00160d5906a08297c187e0f75008680444004a004d013c81be40cae067f035380d841f1e06f3037a8252c123a0d5f063e836d4063e07bb0070800141e5a06e7037b82714002e00f30226833ca0223083f042081d4a021b0d59010b8086414be0f75010d8350401fe0067001e819e4135206bb03288252c123a045706af82974090e04b5062883d1a01ff06f90353803b6129600df848e802ae089209c28012c085c04320a5f06ac80134213600248026c3564042e0219052f83dd400ce003d002680384066100678359841a413f1004d86ac8085c04320a5f07ba8086c187e02150109800f4135206bb019883c140d6a06b706af831f40f5607bb03e4800140d520017041383bfc171d003d86278085c04320a5f010d835041552107f048c80db41e2a0f5b05f540096042e0219052f8086c1ab20d41037c81a9c06c20f8f037a831f415520db5018f803840f760261000281b9c229a0021800b8338a00170843001281f740fbe07ad03d581ea41a96003d044182214110210ff00e480434001610bb014f80174013a004d00108081c0536025b05558032c04f6027d01248092c14d200a9012e8097c178a0865024540086009a0025001e81ea41a9608830442822040392010d00058019c108610bb014f80174013a008f03d6843fc0f5607df03ee81ebc0faa0021041b80ef4190e00ab06ff8037c1ace0255014e82aac17c6027b032c81b140d02025f05584037e110208830442837fc077a1043004e842ec053e108f04a18367c032200df014780a7415560249053483f6c045100df841b80274199e027b013e8097404be02e50076402ae077a083704218410c056e009d085d80a7c01ba00df0040819640d8a068100558333c04f6027d02108356c04ba04490386805341b3e01fd00f48078404aa01d505318028c019500ab844282204110610bb014f8027401020659059c81a04167e06c5041b80a3c053a00cb064a80924014600a9005384084028a091b06e2842b4102e0df08010c210c004a003d03d48352c11060885044080724021a000b085d80a7c00ba0067082180134011e02b7004e81eb421fe07dd03d781f5400420839005581d14116a03b306f38308c05e20705005282aac1fe6012b05e28413c023900ab841c820ec013a029f0421802040e0a02e906138379c023a016500f282f1402ad008185558095418250021842180094007a07a906a58220c110a088100e480434001610bb014f8017400ce104300268023c056e009d03d6843fc0f5607df03ee81ebc00420dff045a80ecc1846008106b380954053a025705558333c17c6027d08c1810841ab60edf008e40206110208830442837fc076608b504218410c013a10bb014f80794211e104f04a1824e4023a01fd004080a3c053a0aab0125805c40e110081804e8333c17c6027d06ad806cc1e1e0697036c819ac00e90021842180094007a07a906a58220c110a088100e480434001610bb014f8017400ce104300268023c056e009d03d581eb40fbe07dd03d781f5400420bc5012480954053a0259012b8032c192a0ccf05f1809ec04fa00a300548029c2306025d012f8047410d6008102a58246c0892112d04c881084228e03b304018435402ae01530200840e40f6e084b042b8298a0103086b06cf807f4039a081700d98103c1dd60d5b01d98055c0f6e016700f9807dc175e00ff01e581a4200430883044282204011e02b7004e842ec053e10ff0421800840a96091b022483b2413220507028483ce40f020081014782aac019600a900538042c215a0659036281a04161e0b390590831b20103084300f28410c013a10bb014f8221411060ccf05f1809ec04fa118301928407c04ba025f008e80954029a086b053480dfc010204008010c02742176029f087f8210c1b3e01fd073480754039a00ab076480444051e029d019282aac01960c950124813cc0a2a00208088c210c2176029f0734807f403ca1043004e8221411060ccf013d809f413de118301928097404be011d012a805340366086b0125829a4182608b3049280ba406fe0a75028b805c41dd6044105228432401a303cb067b402ae10860d9f00e6807542176029f0734807f4013a10ff005580a3c053a032505558032c192a024902798143c004300a3040b8088402160479032c81b140d0202f105d2800820157088502838220c0a120ce10421807942086009d085d80a7c199e027b013e8460c064a025d012f8047404aa01b30435829a4029a051706b98020621aa0c928026c00940f520d4b001e8220c110a0881004780724021a000b003380adc108610bb014f80174013a07ad087f81eac0fbe07af0494815341232036d089b8444c213a02db017080e9c08960449005580dd406ee004d004080a6c04b601a90667809ec04fa02490125829a41bfe025d012f82f1410ca045f0293842fc0801008181de820dc0a9a009d03d4842ec053e07ad087f82204110a088303d581f7c0fba07af03ea8210c20860d9f00fe80644108e00d106ff8379c05e20149013d8044404be0bc5007683fcc01020659036282aba02930837014380a2c053a0cb101248218401da01df00ed81fcc101609c9041282aba01a3084700c880ef4106e054d03d481eb421fe0929004e842ec110a07ab03ef81ebc028a0149012480a7404f6027d00888097401a20c61018d8064e12ae013b84b38126a01a307a9085d81f7c04920251041b81eb421fe07d5017780bc414120ff30040832c410ba070d0362809a41a55004d83d48352c110608850440807240a9a009d085d80a7c0099) (ReplayFast.packedGroup 3 0x81e031a076b0398807f61f860f7d069780dec1ae2072080fbc35041552092d048c80634039a010d00f5807ce1d0e09fa80f5c36d4125a091900c682aa404c200dd00f28269c20ae0a1900f4c0a141a6d01e584a582464158e092d00c682aa41ab2088904458077c136e0d7101d280e0c071209d705ec820041a8e044d016b8045414ca012100f0c2a7c218a06fe80efc222c1112091901bc828dc13ae01db84018295203ab088b044480e9407060389029a82f640a4101cd837c80d840dea094b06da8038404c2000508a6809fc052e029100ca804540367044d04e24064601ce014880b8c222c111209190496835041d42010d04a2812941a2a))
def a12 : List (Nat × Nat) := [(5,0x1fa0f803f01f00f206102c012406a018), (16,0x3e010808003c81d80e805802200e006a02d00a0030010005), (18,0x1fe0fd07c03c410807e03e01e40d2058024810006a018), (30,0x4001fe0fd078830415209904201e40d204d024810006a018), (38,0x14c08003f41c20de06802800d8060028013408800c), (51,0x3fc1fa0cc06082a410804c02000d4050018), (64,0x780300100071034014009a04101c00d405a020), (85,0x7e83841aa0d00608280132060), (104,0xf606f03601ae0d506782e813809904902280ac047), (111,0x3f41c20d50680304132060), (118,0x3f41e20e106a8304132060), (127,0x7e83c41aa0c10540180050018), (134,0xe005102100c0004), (136,0x6703300a2049), (157,0x3e01e00e9072032014e068), (162,0xff07e83e01a80a804c821810808003c81a00b004001c00d4052008), (164,0xf8054021010007903401600aa04401a80a4010005), (179,0x7f83f41f00f106a030415009904201f00f2060026010006a028), (184,0x7f83f41f00f106a030413208704201f00f2060026010006a004), (200,0xf8054021010007903401600aa04901a80a4010005), (201,0x3e01e00ed074832014e068), (217,0x7e83841a00c906082640c005d), (230,0x1fe0fd07c03c41a80c105b02a014409904201e40d006002c014009a04901c00d4050008), (234,0x10007f83f41de0ec07083041780b0050021c0f8040), (237,0x3fc1c20be050027c132087), (239,0x7f83f41c20da06082f4132087), (240,0x2500b605702b015006801c00d4052008), (242,0x1fe0fd07883841820a804c821c0d006002c014009204402000e006a029), (244,0x12907c01e40e806802c015c070037), (245,0xff07e83e01e20e106082a013208403c81a00c005802a814009a04902000e006a029), (249,0x6a02100a8004), (251,0x7f83f41f00f106a030415009904201e40d006002c014009a04902000e006a004), (254,0x3fc1fa0e006082d01600a805002100f2068030015409204001c00dc06a0290120030010005), (259,0x1fe0fd07003501820b605a02c01500a004201e40d006002481000700350148090018005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51c80afc098405de082d03d6836d4013a0d8900cd80a1402be0085009082f8c04fe02a1006280324143a0349080d832ac06f20a25013681b6a06f302ef03d6836d41232092d02a48027406a20a19013682944134e0365052983efc095203fb055b812ec17ba0a1281a8c1ecc0f9607ad08178252c12320ac70496822241116079700ef82cec1bda0b9b059f80d44094e04a50155831dc1a8e03598226829e206a3094b048c82b1c1b6a092d02a480fec156e04b3025d80d441cf20459068a80d5e0a66052081a8c1ecc0f5a102f048c829e401ba06170226837cc1c26048304e283c9417be0cb700ac81f2410e60851009b40d261b6a094b048c824b40a920369030380dd41ba20a7901d384544094a02fd868a814f407f502ef836180d82057b092d036f81dac021a0005015e80bf4066e02e5000880bba066f05490422820fc10820763084b81d6205fb06df008681dac01ce066f034d8392414220919049681f040f7607b903ac83a3c0e1e0fb904a28364c06ee0a03072682af411320ee304e340bbe06da06df008681dac000a066f034d8392414220919049681524002e001d038780c4c18be031b01bb8129c191a0fbb08328227c0a4a090501ab8271a05cb07ab00028039c013a0b71063582f8c0c0e00c507be40af60dbe010d03d58001401ce0261004e81be4056f082d000883b6414da0d81006283f0c143607db030383b5a054709190496815241a42021b010c8085c1eea0ddb00128252c1abe0c7d052e837640952027901b680c541efe0e15014fc227c189202e1014dc1f04051709050155409e604320f8f01b081bd40dce0d0503dd803840f560005012dc029404b30017004fc2de400810025810c8376c04360d21048c824b4142206f9008680db41f5a0315064c8128c094e0fa48011c002c1a820023035f819d40d420bcb00ff81ddc0e86107f048c803b41c9207ab04a5824b40ede0025012480db417d609b7064180dec06f2071307bd81ee4002e02e7004f83df2049301ff03b78001401ce026103a181ddc0aa207ab035f81bf421360011003d811340491007b83b781ddc03fe0dab04e281d74032a07bb05b7400960e86092d05e581afc04360219010b8357c1e0606fc8011c002c004a002303a081abc12360c75035781d041b6a073f04a583564049a092b06ac81d04129606af06da81cfc049a09e103cb835840e7a00050130822941236068b06a08095c00f6009f00508026c0e4e0a0f0162826b404aa02e0812bc2114107e0841039d8425c0e71007b86ac81d04129606af06da81cfc049a09e103cb835840e7a0005007380984114a091b03458198c1ad20d410128809fc04da026f03938283c058a036704d68059c05c2035b008a80e34072a0393012a80d2c024e0d9105ec81c5c0022007b03e681f5c090e05ef064d843da04ab0315018d812541f760349000e83284139610708128c246c052e029100ca826d40229024d84f081e5c1ac2073d00028039c04c206af045281a2c0e820d6903768027c00220ed9013f809b40e4e02c500b3809261dae0ce503ed807961f860d8080b3c246c089a09c104d18120c06a20ca28011c009400160d5904968059c00460679035d819440662094b048e8302c08ae0c9d03d582b0c090e06b9035a83144107e00f304db80e9417ce01170050814dc0d5a02910291809b4143d002380b3824b4004a000b06ac83504155209190076819bc0d360a110398804341c9201e5004d81eac1fda036d05f58274c19060da9075781c3c0e420d0703b8834c40046026d00fec025c212901e580058350402ce00ed008682aa40e620a11048c841fc125a002506ac8426c01fe018d0008807f40eb204a507eb83db40e1e02850024804840f7201e5012482114107e024b855b81d8a049300ed049681d64094a0fd703878117c128a091900c6803fc0d36069906a081b740e9a0b01071a82cfc155207310337819b41ab20fc901f683b8c118e0f6707d480dec181e024706c3809f404c6026d013883f740ee101fd807f8350401da010d000882464125a018d050882aa41ab2084103dd8038403fa037b01bb83d340e1e0f53011ec12a41bf501fd86a08043401c207bb0420800441232018d033781a6c1c9207310508835c4074a072101c58315400460097009082dd4022a000702258324405be01f787a781dc203cb0d41008680044031a01fc80b3c24b400160d5900f282114107e084100b3805c60d6a109703594059e03ca0841041f81f940fc207db04968009400160d5901048059c2136017100fb8360400220fc303aa808ce0ebe020b822c82b0a03cb092d00128002c03ca0c4f0104819e4135206bb019881adc1296091d010380984000a0dc7005080af4041607c103dd81ee40d5203770359842bc1ecd023181bb83fba04530c9302904082e06620005007381eac0d76091d049683564041603a501bd80ddc19fa0221800b81aa20417033103d581aec1296091d0563819440cf2038301c48275c17b2080106a38299415860487021f81aa40d6a06b9000b803cc16f6011e8104c313c125a0d410554841fc1232036d07bf8274c1906037b0103828440ed60731008681c3c01ce009b03d583fb4002207b9067e4081e125a09d301bc8252c158e09d1054d40796125a0025000583564213601cd00f2819e4135206bb032881a9c066206b3035b8252c123a07ad06d58129408b20d15076b80f6c14e20c5107718324c1ec901e584968246402ce018d00b883e1403ee0ac700f2827ec0eaa01df025283dca03cb092d048c8063401ce0ed700f2811341b5609f880fbc059c0022092d048c8063420fe0aa9050881d640ed60207025280984000a07d907b9807ae06f60a1a80b8c2aa41a82010d00b8836d413f609a7082b8286403d3026100f4407361ab201cd035d81a9c066206b7048e81eb40f7600e1000880984000a0ed706c883b6416de0da3008f809fc032e01af035c40736125a0d410554841fc1232018d00e6807dc0f7600e10103807ac03ca09fa8103c0044040d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x351062b405ae16d20adb056682b3c04c2009d05f1809fc018600c905b082d2c16ba0ad305ab82d5415aa0b5b05a682d7c15a20ad905b282d9c168e0b6d00b5806bc0ec10351822c80374105a07ad014b80a4405260351065b840bc1be60bdf00ac82e1c10a2086f03db821cc0717081905304076e11160889028e8149408b6053500ed8324a06f3092d015e80fec096a0d5f006e8252c12320ac700ef822940f2e088b01778057c001e0da700098207c04c2082d03d6836d40a92009d012882f8c04fe00c5006480de40c2e044d00b38124c090609c501628390c032a05e7042f8066c034201a705c28315c00fa0bdf00ac81ecc10da07ef01bdc21cc13090379808a81264034a095900ca80d2608ba) (ReplayFast.packedGroup 0 0xb5c0f641c2609d705a78121411320c4d0402805ac050a))))
def a13 : List (Nat × Nat) := [(17,0x7e83e01e208403f01f00f2058024810006a018), (18,0x1fe0fd078838018209904201f00f2069030012406a018), (61,0x3f81fa0d806a034018208403f01d00c00580220090028008), (79,0x5602100d804401e00c005a02400a0030010005), (175,0x3fc1fa0f807883841a80c1054026410807c03c81a00c005802a814009204101a8090018004), (179,0x2000e106a034019209904b024811008403000d4030014), (181,0x8003fc1fa0f807883a81d20e106e83681b00d606a03481a00ce06603241880c105e02c81600a8051028013809904b824811408804382100f807903901c00d006403001700b0055028013409204402080f006a03201800a404401c0090030010004), (184,0x2000ff07e83c41600980380138098018), (230,0x3fc1fa0f807883501820a804201e40d006002c014009a04902000e006a018), (237,0x8003fc1fa0f407783b01c20bc050026410e07c), (242,0xa804201e40d005502480d40600290120030010005), (244,0x2520f803c81a00b005702a80e006e035), (245,0x1fa0c105e82d015007403400e006a0300148090028008), (251,0x136070035816c09704201e40c003e01c00dc04c018), (254,0x4a41fe0d506082fc17a0b604c82200ec05701c00dc04c018), (259,0x3fc1fa0f107083041700a004902200c0040), (260,0x1fe0fd07883501820a904c82100f2060024810006a018), (261,0x3fc1fa0e10678334182060), (272,0x15809801a8094030005), (276,0x4001fe0fd076037017809e04e024811407c), (280,0x2000ff07e83b01b80c1056828013c09404902280f801c), (281,0xff07e83841a80cd06081800a804e), (286,0xfd07883b41580a803400f007002d0148090018008), (292,0x7f03f41a80d005802a010807e03c81a00c0058024810006a018), (293,0x10007f83c41d80e005801c00c004e), (294,0x8003e01a80d006002a010807903401800b0057024810006a018), (296,0x17908003f41c20d406802640e806803001600aa0500248110028008), (298,0x2000ff07e83e01e20d405c02cc1600a9053028812a09204402100f807401a80a0028005), (299,0x10007f83f41e20c00580144092040), (300,0x5602100d804401e00d406002d00a0030010005), (301,0x5602100d804402080d406002d00a0030010005), (316,0x10007e83c41de0d405802b01500a204201f80f206c0348124082035), (325,0x330158095046822810800c), (333,0x1980ac04a8234114084), (335,0xd006602e01600ac053828013208a044021c108018), (337,0x7f83f41e20d4060826410807e03e01e40d2060024810406a018), (347,0x1f00c105402100f207403401600aa04902201040700350148050010005), (350,0x1fe0fd07c03c41c00d4060826410807c03c81a00c0058024810406a018), (370,0x1f00c104201e40d005802a814009204101a8090018005), (375,0x540210050004), (382,0x7f83f41e20ec070834019a0bf05802800e0060), (411,0x7f83f41e20e005801800a2049), (420,0x8003f41e80ec07082f00f805d), (427,0x10007f83f41de0ec06f837017807c), (428,0x2900e106c82640d005802a8134092008), (444,0x7f83f41f00f107603501820b4054026410e08403e01e40e006803001600aa050026812408203500c0050018004), (445,0x1c80da066032012c084022009002800c004), (453,0x7203501980c805a0210104074022010807002400a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb10414828fa013308d5046683484021a0549010c81be412560f7503ac81eec04360217072881d8c066e07ab03b58001401ce0261050881e5c0d32066d033781a6c16820b0103a681b741bb6009d007b803cc0ee202c706c6839c4178e02fb039081cc4105207c90058803fc188600c3025e802a400a200d700cf80264171200cd00ca820641036027700e78024c057b005b0727403fe095204a7012d81c3a018707210621812f400a20b77000b8007400cb032d0387400960a9200230005824b400ca00250352819e4135206bb032880cc41296091d064e8302c08ae07ab035c82b0c090e06b5023583144107e00f300618045c02fe0121007f83c140f920175025e808dc18de03fb024783d1a01ff07ab007f800441b1100c3822b8252c0a92021b010b8332c1abe04b507a340096125a0549048c803b40cde069b036f82844004a0337072480af406da0a49044c8227c06d200c303ac82514094a0d93075e83e540e1e090901ba80b9c0bea0fa88061c28441232036d075781dc40cde06df034d839241492089f05e683f640e62010d00618004405460cb481b4c24b41b9e07208061c03840f76026d03d5824b4013a0aad018d80454003a029100948030c16f502bd8076828441fb20731036f804340f56092d019b8009412320549007f820b400220d810142804840546075904a28129408be0fc9077180fb4118e0fa901508281c199e077108208147205470121004b80a1414220fd9039881b7c021a07ab033781a6c1c920919004e81eec01c20b75008a8001c08960c91016f81dc4179a026d0061c281c04fe00c3079440196125a00230005801940d760331035b8252c01ce0005006280a8c06d206b3042080af206d3091d04a5824b41b560fb9068a80b96087e044e815ec24b4135202a30782820a4066207ab03dd80b94002e06a9025383ecc14f20f870150803241a120fb0815bc1f240d6902a381988001401ce026103d580274056e06a68062c1a940d4606b1033b8193c0ca2067905a082c5c1c6a0785019881eac12960549010d8085c0426021507ba8332c13360c7d0359812cc096a04a3035481eec1666082b00528005c16f20fe28032c24b40a920023004e8002c123202a3015e8252c1b6a0ac7003281eac018a0c4f01b6827441efe036904fd81da403be03bd06ba80e9c0e5a038301c4809b417b20ac3024381d7c0a6e083f029180eec04c603b98148809fa06d300c506278246406da0f7f049680af4129609d1003281eac013a0369070a82f3c1a920d1b06a9817c41ef9036980028039c04c20c4f048c80db41efe092d04a5827440f560ac706da8152403be0d7501d380e0c071209d705ec8351c158604870226814dc0a420523025181274094e04a5008880944022a0369013f836440f7611508062c01940f5602bd004e80f54135609fb04168004403220261000280ee4018a0375050d40f5600ca07ab015e8252c12320ac704968152403be03b9037a820b41b02012101de80eec108a083f042080f2e0ebe109703aa40ef61116088904a58152401c200eb07678129408b205210771829c4192503bb86da81da4022a011f0226803cc193e075e81dcc1eac1b6a094b049681524074a07db03f282114107e084101d980796002201e481d9c15240de61097037840e96000a00e7013081eac1232009d012882f8c04fe00c5006380e8c00220ed703038286a0747114d0608835d200cb02bd04a582464158e092d02a4807cc00ca0c4f01b6827441efe03a3070a8355c1b4e0bcf0243834540bda05f1022d81b3c1a8603e506a78242c140103a386278246406da0f7f04968252c13a202610563836d40a92009d00ef835d4074e038301c48275c17b20d4705618121c089a053702908148c0946049d02548129c094a011107508037406d207ad053c80a4402460be3013f8031421260f2681d0c09b40e010369862780e5c111a09b1018d8392c149a0369038680d440e0103978624824141a1d036984468313c023a03bb078782414189202e68032c07cc057a092d02a480194108a083f04208057c1426109704fc4057e129609190563824b403be0ea106d581294089a02e28032c0bbc057a006500af80da4094e04a506028277a06d307c103d68252c1232092d004e80da413f20dab07de81164089a0121088e80fb206d307c103d6824b401ba0d4f03df8277c191a001506c480a1402420be3015083d8202bf006503e080bbc0f5a02bd04a582464158e092d02a480274111a088904458229403be0ded044c822fc02be03690253812941d4207bf053c81bfc024210c501b2c0d941ae9036983d68252c05c602a1053680a4414f201150199c03a41d2d02e382a48357c07f604b500ed80ac612b2049880afc27040bb201668032c0bbc057a094b048c82b1c1b6a092d02a48057c002a000f06d38019406d20375030580e9c158a02b104ef8129c1df20333052c817ec1b1502b181ba8246406d203a701c480e0c1ba2082d03d6802741112088b04ec82f64100202b10171822dc15860a73038381c341e5e06ff03848037401920d8e8032c0bbc057a015f00078369c002a026103d6836d41232092d004e80194143209df01bb8129c14060c8d045b83be413f208cf055f8385411c60f7f04e080d9414f2037984d380d4605220d368032c0bbc057a015f00078004c105a07ad06da8252c12320549004e81e5c00ca04a90253812941d1e070d006e80d44089a0c9f024183c3c1b360bde81a8c037404c207ad053c828ec0522016500908117404fe0157062b82b0c10da026500b5c45840e110065815e8252c12320ac700ef8222c1112026102a4801941d4204590538814841b7a0a0a8032c0bbc0f5a00dd003281874054201150035c0a4414d90065806e80af41296091905638077c114a088b044480bbc02be000f06d38004c103e0261041681eb41b6a092d02a48357c07f60ab70259812d406f207eb00048000c00d6006500ed8256409ea097704bc838fc0932085f030c8116408b6044d04e080f7402d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x31906688002403160d11016982f1c0b02056102cf800e40aca056d01d3c15cc0aa90353810c8376c06d604ef064c80d4c0a45038384a58085c0432021b02a48027405de06f503d58098401ce0005013c81fa4124e06e7005281ee4002e0b7905b783df40082019502548117418860a6f02998121a04f30217010d8152418fa0a5d06af812a404f10099810b8086404360d2102a481dac021a06f90073800140f56092b07ba81d640f76009901bac266c094e00ff00cfc20ac0e1d0099810d80864042e0ddb0690804340ed600e7000281eac0a9206f9049583dd40eb207bb006180cdc12920099008d4030e0df2092b072881d8c024a0b7b000b800740e1e0319066882a74150e0bc7039881c84097a) (ReplayFast.packedGroup 0 0x1cc0d4c0afe09cb003c801fc1932))))
def a14 : List (Nat × Nat) := [(18,0xff07e83e01e20c104201f80f807902c012406a018), (28,0x2000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e707303941c80e307103801be0de06e035c1ac0d4069033013408003f41f40f307883b41d00dc06c82c01520a204c822010807c03c81d00e406903301900ba055024810807803801a80bc05a028012002800c004), (50,0x7603801780b005202300c002c), (53,0x14907c02000f206802c015406a029), (76,0x3fc1fa0f1070035018009904201e40d206002c0124082035), (97,0x2920ff07e83c41d00e004402100e0060022010406a02800a0030010005), (98,0x3fc1fa0f107082c013008403c81a409204402080d4030014), (127,0x1fa0f10768380108060022010406a03000a0030010005), (175,0x3fc1fa0f807883841820a804c821c0f80700340180098004), (181,0x19c0ac03901980c804d02580b000c004), (207,0xe00560180082031), (242,0x5402100f206802a812406a0300148030010005), (316,0x3fc1fa0f107083501600a805102100fc0790348124082035), (337,0x2520f8070035418209904201e40d006002c014009a04902080d4048018), (344,0x3e01ea0e90730320150068), (347,0xce04c00bc03000f), (350,0x1bb8afa0a202d010806e035019808803c01c), (369,0x7f83f41f00f107603841900bc05802a014009904381f00e0068), (370,0x7c03841be0d906a0320130058), (409,0x1fa0ec070834010e055026012408a00d), (424,0x14907c01e40e806802c015c070037), (425,0x2000fd07d03cc1b80b505802a413207c03c81a4092035), (434,0x7f83f41820bc05b82c0140099), (436,0x7f83c41c00c105302380c002e), (442,0xff07e83c41d00e006802c0108070030011008203500a0030010005), (444,0x5241f00b604302100f207403401600ae038), (449,0x1fe0fd07883841a80a8051028010807e03e01e40d206002c0124082035), (459,0x6802fc1700b0053828013a099044021c108018), (464,0x16c0ac03c81dc0ae02c), (465,0x7f83f41ac0c105e02c01500a003c81dc050018), (466,0x10007f83f41f00e106b03501a00c105e02c015009904201e40d006002c01540a004902080d4030005), (467,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681ae0d606a034c1a40cc065832802a), (473,0xff07e83c41600a80380138098028), (476,0xa483e00f207603a01a00b0038), (477,0x5201fe0f1070835014009903401800b00540280124088008), (485,0x2000ff07e83c41a80b0038015009c04c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf5506a38355c189a0e43055a813bc0449007383d6809841236009d014280a4404a20d89068b80454001200730213c11341f890423817781eb403e6091b054f804841a2e01150226817f41a8e0225855f83f12022701f3006e80bbc0f5a026106da8246c12960549004e8044c0e1a09df03cb80d4c05220165009082f8c04fe0d8901508099404d20013011283fec095204a505ef8055c1582012f038440d4e1b6a091b008a8047c089a0c9f0787408960cb206c5038281c340d0207ad004e8138c156e04bb025e81c241e1e06ff03e48047c0522017f0090809fc02ee0d890132809a4025e0c328089c044c03e600dd017781eb404c20db5048d8252c0a92009d054f83e4403360285002480484095202250113809fc1a2e0115008f80fec13a2044d0249821ac09760485024183d541aae045d070a8390c196e0797042f806bc2201011380f98037405de07ad0130836d412360549004e8044c0e1a09df032d81e5c114a03530251812a4094a0e1101ea804541476029100b28048408ba027f00ab836241582026501348004c02d5035382a48357c1b7e02a10787834cc04f5011383d6802941f2204a907a94014e0ace05cb00058008c004a003902a4819bc0d3606df03b5804341c9202610073800140f560113049580cdc06a6005303ac81294084607c103eb81f640f72070f02138113c13350427825281eac000a00e70130802740542027b07c380a5c087e118a8211c1d64094a05490089824ac066e06df008681eac0ed60005007380984013a03d9021181c3c0022001d045d8109c089f0497024a804541c3201a501f6810fe08ca01948029c15240226092b019b81b7c021a07ab03b58001401ce0261034d819b40cde069905a082c040e9a06dd004e81eec07b2070f02538108c0022001d02138125c092a0fbb07c380454054201a500928049c1a120a5900ca81d8c097604bd00ec83194039e07210537838fc105207c9005482aec00fa081900608393c106a00528213c24ac13360dbf027480c6419a202a103b1812ec178e0731013d81c8401620289814482a2a0847092b03d58001401ce0b71063580e0c17c503d9849580cdc0dbe010d03d58001401ce009d04158005c1f9e00ff063580e0e0542119281a9c002c0046054902b38172c004a00390089824ac066e06df008681eac0ed600050073809840cde069b07248027411b608d504a4825141f0e011503ac80a84034a029103dd8065404fe0d9105bd8076401860017000e812541f7604d9026a81c3c065a0a7505378149c06fe04f5055f813e420ca054502a380d9c122207310481809b408da07708089c1b7c021a07ab03b58001401ce0261004e81be4105a001100c8836040542019b07e1806540f8207db03dd81ee41dae0f8503ac81c3c1d1e0465049380fb407ba0d02801cc15240ba60d21010d80864042e0ddb004c8252c12360db501c1824ac1eea0e51063e829741abe0a8f06ec80444097a04a3025481084007207ab008481d540ea60757038383b3c000a0e45007981ee4002e0b7b01ea8046a021307ab00888252c1236092b06ec8376c0f7600e1070880f5402260109000281da40ebe070b0079820ac014a011b00bdc048c0081011383d58005c003a0709037f83c3c06320cd103e4820a402360bc703808049413a9010983d582dec16f2011b079283c3c10520998801cc348404320ddb004c8252c1236092b02a483dd4043602170728831f4151e0dd9021081e5c158e0a5d02598384c0b3204bd02de83a1410be0d5f02548167402220db502d480854042605a502c6816ac03e6026102e183a8400720c37006e81f540f9e07dd03ef8044c0212059702c98070c07b2017a80e1c1c241ff601c180978062e02ae018100bb405ee01ba02610281804441236009d00528010401aa016100bd8021c038600cb00a982f7c04ee048701a9811ac00f2017500c5807040ec10421870a827e4142609df050b823a411e207c903df80aac18fd003980f98348412960217010d824ac1d0a085f06af8128c14ba04bd0728815241eea0111063e836d41236021906ed80854042607970750803741c22003903e081f340f7e08df038483c3c1ff6089d0097805dc02fe0be1008d400e60a92092b07ba8085c04360d5f0251807cc1d4200dd0708830dc0f2e026102e18252c12360ac7010c837641ca20a5d02598384c0b3204bd02de834841d0a085f0254812d40b3a01110547831f41b6a05a906ed80854042605a502d580f540b2e0e4702ca800e407b20709078783fec0236012f01edc059402ad03d982818173c0af6057902cd8246c04320dd9010b817041bb60571010d816ec1a4205d7004e8160c0b6a05d106ca802940036058502b58326406320cd101b582f1c113e0c4902c0815fc0ada0565078980aac11da045b0482834340b5e04870291815840aea046b029e825dc12f205b102c5816840afa055a801cc36d40436021704958394414ba04b5010c8376c0a920f75063e8252c12360dd906af8128c03e60ea1006e8384407aa0e4702ca8165c186e07970445809840b860ac702598384c0b320d2107428140c0b9e04bd02de8217c151e057b0254815e40b3a011102cd816a40b82057102dd80854042605a502eb802740b0605b502e8836540b560569001c8059402460bdf0880816bc0906048701a98390408d6053d029c815fc139605a102d88162c0b920c99018c8334405ae02d305e3831240b02056102b2815b41e26058702918154c12f2057c81eac246c1296044d06a380f8c055603bd844e8237a0073056902a4824ac1eea0ea1006e830dc0f2e026102e18252c12360ac7010c837640436021707288297409660e1302cc834841d0a050302e7812f40b7a085f0547815ec1abe04a9025a831f40af2059d00888166c1b6a05a902e08376c0ae205bb010a8084c0bae009d02c1816d40ba20d9502d58165c02360e47041c83c941e1e05950414802940082027502c280584010e015305ef816bc090604870235814f40a7205b102c5817240071) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x44f84a582964097a04bb025a8129c13360d0900f98126412a2043f045280b8a087f02ef06d2841641432032f05098285c04ca00f303e48380417d102e382538252c13360a59025a8126412b20ab5048d8222c05c6037f01be8240c157e0803015f8295405c2039501b74089605de07ad00f98246c12960549068b8045413a2044d0249812140906) (ReplayFast.packedGroup 1 0x6f708a902268124c090a048307aa8355c08ba045905ef838541c860bfb00ca805640f2e085f03f581edc06f5))))
def a15 : List (Nat × Nat) := [(28,0x3f019807f83f41e20d4060026410807e03e01e40d206002c0124082035), (41,0x3fc1fa0f807883801a809904201f80f807902c012406a018), (57,0x2f210007e83e01c20d4068030015009903c81a00c005802a814009204402080d4052018), (132,0xfd07883a01c80e106b035019c0cc05702b015209904382100dc06c030016009a04902080d4050005), (137,0x3fc1fa0f807883841a80b005602a013208403c81a00c0058028013409204101a8060018004), (189,0xa482b00d803c01800b404800c), (197,0x6703300dc06c028013c09a04a023011001c00c), (224,0x6703300dc06c035814009e04d023011001c00c), (225,0xce06602b00e406e03601980c8050026811808802c007003000c004), (274,0x2900ff07e83e01e20ef07483841a80c005802b415009904201f00d006002c014009204401c00d4030004), (324,0x5e415c07102780f805e026), (369,0x7f83f41f00f107083681a80c806002c015a0a804c822811008704201f00e006802a80e006a018), (425,0x2900ff078838415809903401800b00500248110058008), (445,0x1540a604001fe0fd07883bc1d20e106a03401920a004c822810807403301900c005802a814009a0440110060018004), (449,0x1fe0f107603401920b005482040f2041), (478,0x34018e0b00500230110087), (490,0x7e83c41d00e106603241880b0056026411408804382100c000c), (492,0x1fe0fd07c03c41c00d005482100f206803001600aa04902080d405a00c), (493,0xa483300d8050026812808800c), (528,0x6803381980b005702b01440a0045022010c084), (529,0xfd07c03c41c20d406002b415009904201a00c0058028012408803801a80b4030004), (531,0x7c03841920c005a02a014009904a0220070018), (543,0x14e094035819c0ae054028810c08403c81dc0dc06803301900a004d02480e0044004), (551,0x14e09403fc1fa0f807883841b40d606a03201800b005682a013208a04201f00f207703801a00cc064028013409203801a8088030004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e08266c217c0f2e07f105418261404d6026900c281cbc12fe02c5017d80c9e06ce09ac816bc12740b36088d02d7815ac0b82059702bc815c4125609d102d4815240bae05d106ca812ec097a04cf010f843d40a72053d0299815ec0b7a0cd1018c80c4c0b2a05c902c58173c0b020bc7044f8312406d602d702b6815941e2602ab02bf815840a4608ed04bb825e4064e05a102be815d40aad04bf8446816bc0ad605c102cb824ac13a205a902a48175c0ba20d9504cd8138c092a0fbb0259812ec097a021f087a814e40a7a0e3f02e7829bc0a4e057b02de8165412f205c902c583c4c12ee057d062481684063604ad825680b5c0ac1049b80f980a4417c602a100b28252c13a20549022e8116417be0159025481edc156e04e3059d812f409350079804e807cc04c20a790148809fc12560c4f06da8246c0ace0079036381c3413be026d038080b1405f60367018a80b840636049501aa80bca00f3056900f9829e405220be3015081704013a0261013f8049c0246017f00d28165c1296091b0495827441b6a05a90563816e40a9205d702c1816d40ba205cb06ca820ac014a004707f18161419620041041182cec09520ab704cd8138c092a04b3025d812f4043e057b02de81654093605af02438355c08d60539029e814cc21ea0e3f02d8817240b1605cf05378149c10be0979080d801e400fe09770004820d40b420561025f8286414260d3f050b412fe0afa022702c7807cc04c205c302d2816ac0f2e04ad00a8832dc107a0b9904c2809ac00bd04ad82bf816740af205710495827440b360e1307898166411be0c49044c815bc05ce056501b3816040aa5049b80bf80594052201a501308274408ba0459022d82fec032a0cb700ac80aac0fd6000304288237c160e07cb057d82aec15ea0819071882bbc0f020ae302458286414260db706a64122e111a088b045e8044e16460c2a800ac014c1236056702e58002c00460025001c81524002a07ab008981f6c0fca083f042080c0c00220d8107e181d5408f30d3503af40c0e0de20d3503794044e002a07ab00058014c1b6a091b04a58159c0b9600230012800e40a92030300898039c0dea076903aa820b41b0204590227c048415820483021fc1d7c089a0a2e8089c00540f560053048d8252c0ace05cb00058008c004a003902a480274087e026100028094417c6027f01508044c124e04a7022783b1c1dae0d8102268066c09060395822e806520227043f000281eac1b6a094b0089820b400220d81009083f0c0f7203528089c1eac1bb609ab033f81b9c229a07b9008940c0e002a07ab00058014c1b6a094b02b38172c00460025001c81524013a07bb0070810fc04c20005018180944124e04a705f1809fc1d8e02a101ca8113e124e094b048d82b1c1b6a054906ed826ac0cae067f08a680b8c058a0166821fc1eac123603bb037a804841f690303807081eec0f56009d01308001404a2027f0181820b4072b001106aa83602060700e103dd81eac1bb609ab033f81b9c229a0113800b80b1402ce0c6a800ac014c1236094b02b38172c001600230012800e40a92009d00f980bbc0f5a082d000a8234c124e011303ed82114107e084102118129408b20ac1024180fb40d220a13038481d1c0cd206d10226803a41c32079700528003c153e085905ce8012413c9011380058008c004a056702e5800e400a6001504918249c11a608cb046b80bbc03e6091b04a581524002604230252811641a2a048301f68113401d20e1900398256c12be0be3029380a8401f7053306214004e05de082d03d6807cc04c20db5048d8252c0a92009d006e801cc04fe011303e681efc0e1a09df03418196c06a606ff01378099404d2079700bf80484218a0c5706c480b1406060013015483fec01f6022d025c80dea045b022d038440dee15820467022d8151c065b0cf901ca8324a022701f3006e80bbc105a07ad0130836d41236094b02a4802740226070d04ef80d4c0dfe0265013481e5c02ca017f00908431418ae0d89016280c0c002602a907fd803ec04720ac1038480ac60f92022c811cc117408b20bdf0112c21cc02b1021f825a812e41c8d011380f98037405de082d03d68246c014a000f054f83e440336004900908087c044e0cb10023840bc022a011f04118113410d60483022e80654196e07eb043d806bc130a0797050c400561236094b02a480054108a084102118129408b20d1506b28138c09060533025a8113405620526800ac07cc1296011303e0800540846037b0252811641d250015808981f340f8207b10177820b40f5a01f301308252c12360ac706da81524013a00dd06a781efc00e60be3013f80a84047204a706848296418fa04bb025e8089402fe0121062b8362417f2086d000a8004c1df2032d0227810fc06fe037d045482afc08a308df044c82702047302ef041681eb41b6a091b04a581a040e1a070503628277c06a6026d0132809a40f2e08a50624805fc024208df062b8362411820bf7000981c241e1e0ffb0116c04bc047201768089c0bbc0f5a01f304a58246c158e0db502a48044c08460459068a8120c14e2037b025282b04089a083700748039418960ee301f6822ac045a068307878240c022e0cd301488333c05420cdb027182564096a04988116c20b40f5a026102a480274014a000f054f83e44050a004900428048417c6027f002383f8c022e02a10411808b410d604e305dd814cc10fa0a6f003f40dee084602ef00f98252c0a92009d003982f8c0542037b052c831f4096a0c4b01ee8256c093104238750827e206f702ef03d6836d41236094b02a480dec1d1e070701a98138c156e0d1500bf812ec097a07090787811ac1e6d037b8177820b40f5a091b00528003c153e00490090832c41a2e011504e8811341676048307aa811641cf101138177820b40f5a01f301308252c12360ac706da81524013a00dd00898129c0846007305f1809fc05420a5904cd80894034a016500bf8048418ae0d8905fc821b4002a0013077c80dec089d) (ReplayFast.packedGroup 2 0x7610741821ac15250151813080654032e007d00e7805440fe2083d051681ed4106a0b9905418017c04da0184826fc1e5c111a059d02c7807cc04c205c304958313c13a205a502b3816ac097e049d02548384c02ae01530516809d40b32083b00e7821e405ae099702478395c10be04cd00cb81fac001209850135809a40e5e04dd81628134e06ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4bd087a814e40a7a0a6f02938217c12ee097900a881fac030a026d01af8197c09e5035f816280d9c06bd04f38134809b40bce072b04c2803cc1999018583cb81d2c2116) (ReplayFast.packedGroup 0 0x546189e091b04a5815240b06088d03cb8137c094a0d65027183eec0976))))
def a16 : List (Nat × Nat) := [(9,0x1fe0fd07c03c41c20d406002b81580a804c823811008403f01e40d006002c014009a04902080d4030004), (10,0x3fc1fa0f8078835015009904201f80f807902c012406a018), (60,0x3fc1c007f83f41f00f107083501900ac054826410807c03c81a00c0058028013409204402080d405002400c0030010004), (125,0x8003fc1f60f107603a01be070), (137,0xbd056905102781380920110078038012), (168,0x1fe0fc07a03c01de0e006f02a814e0a604d02580ff07e83c41c20df06e03681b20d606a03381900b005602a414809904382100f807903b81c00c805e02c01540a004d024811007803801a80c005a0280110060018004), (271,0x3fc1e20ef06b032018e049), (274,0x14c06601b40d605c028013408800c), (278,0x29c0ce05601ac0a004d02300bc05800e), (284,0x14c07e83841ba06b028013408800c), (344,0xa703380d6050027813408c02f), (363,0x7f83f01f40f407803bc1d80ea07383941c40e006f03300ff07e83c41de0ed06f83701b20d606803301900ac0548290140099044021c10807c038012405000c), (385,0x2000ff07e83841500a00300138098028), (403,0x7f82dc1640a9053026412c036), (406,0x3fc1fa0fb07b03b81bc0b704e024811407e), (431,0x7b02f816e0b2054826410e036), (445,0x10007f83f41ec0ee070833c16e0a004902280fc060), (458,0x2a80fd07083741a807402c0154088014), (529,0x660210098004), (543,0x14807083641a80ce04c81a00b005702a0140092008), (551,0x12908003fc1c20dc06a034014009903401800b005702a0140092008), (552,0x3841a00c90580280132094046022010e018), (572,0x2000ff07e83841a80cd05001800a804e), (581,0x5e82b4827011e0870110078038012), (589,0x14907f83f41f00f107083741b40d606a02c01580a004402100f206802c014009a049022010406a0300110030010004), (598,0x4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e407183881c00df06f03701b20d706903300f107503681b20d0067033017a0b905a02b01520a2050026411008704200d405a028), (607,0xff07e03e81e80f007783b01d40e207003781b80cc03fc1fa0f1076037c1b80da06c83581a00ce06603201580a9052028013208804382100f807002480d405a028), (614,0x7f83cc1ac0a904c821c0f207703501900b40530210088014004), (617,0x5b82a414009904b0250110018), (622,0x5b82a414009904a022010e018), (633,0x29c0d606702d80f207703901b80c805e02b8134092022009002800c004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x459022e80984013a00d5013f80a3c0a1200ad06e9403561e4a009d006a8374c206200d7805883dda01ab00d700b18068c007d001f82e98002c0046002502c68159c0b96003900298005400aa0d4b03d481f740faa01f301308252c1236092b062782744158e001f06d28277c167a031d019783854014a08f90474823c4052a008380eb8000c1349001f82e98002c0046002502c68159c0b96003900298005400aa0d4b03d481f3c0faa057100f98098412560c4f06da816a41296091b0563816e40a92009d02c1816d40ba203f502cb8020c034a029100b2805fc0246012705f1809fc054200d502c980684158204830243811ac02720659034081c340e0a06c50384809b404ca026900bc804bc0e020985016280bec003d013983ef81f5403e6026102e1824ac013a058302d5802940b0a013901fd812a402a101a182e08222c0af2058f02e18252c1236092b0627827440b4a054902eb8174c0ace0d9502d58117408b2045b05ef816b4032a059b0155812a4001208df06248266c09c60ab702b0822fc113208bd02b783eec096604bd087a816740af60565017080b7c17b205cf0709816f409f2036701b580c3408fa059902e4816040afe056b02d98150c0722092f049a824cc0b12058700d040fd61116094b048d82744089a050502418351c1132045905004020e0ba6000b0011800940b1a056702e5800e400a60015002a81f7403e6026106da8246c0a92009d02cb8047401060ac10787803540542027b016bc0a3c155500d580118002c00a60db502a48246c0b2e0083056083c3c014a058504a58121c08d605b10241816bc0ba6002502c68159c0b960039000a801541a9607df03ee81f540b1e01f301308170c12560c4f04e8816a4158e05b902d28175c013a058302da817441b2a05ab02e0804e40b7e099701fd80354091e0fbb024e812a4094a0e5702e3809fc1c8e05cf014780a1c0b2a0dd300208006c0ad600d902c58151412ea097b04be8148c0b42057d07898237c189208bf018d815ec06d604ac809cc11ac0b620d4b03d48163c1296091b04958313c13a205a502a48159c0966021f087a814cc05ae094f0252835941c320a6f01cd8231c07ea0139071040e6e12560c4f046f822e402fa02a9016980b9a02fb0c4f044f80c2c07c900d58787802941256094b02c681524013a05d304cb80fec091e0fbb02548395c09f20545006a8374c01b3039b022a4035601aa00d900b1805f40346015180208207c0032001b00a840b5e0b3a0d4b0495827440a9204b3087a814cc1c26094f02cc80b5c1e260c49003c8133c097e0a6f052640b5e1a96092b087a8253c0a6607d502a4838fc0a4602d702778401a0107088b02e98002c0046002502c68159c0b96003900298005400aa0d4b03d481f7c0fba07d500f9809841296091b04958313c13a20db502d482b1c0b72009d02da8174408ba0459022d80aac11be0c49046082274117e0899045e83c3c1e4a059502bd82f6419260805028482f8c04fe02a10041414261072028f014b80a4c1ba60195065b80564016e07eb000181edc10a204cd81908298c01e606d88041c02941072092b04a5816340a92086b00418265c07f6048f02548395c17be04f900b181514069f039106e94020e0b82058502e7815940b3a056f022c8166c08ba05ad022d815e40b1e057102e1807cc1296091b04958313c13a205a502a48175c0b0605d302b3836540b5604b3025e843d41c2605bd042f813e40b3205c900418006c0ad6031b01b380dac0b02057f055f8158405be047d02d980d3c0a85008382e4816140b9e056502d6815e40b1e05c306278246c0b4a05d702c18174c0ace05ab02b48020c00120561016f80b8408fa036701b5816cc0a86058102bf80d3e072209350499816240343057500cec15f40ab1008380ca8067403420fe3065880104010602270688401e60632031501a78293200ab01f301308252c1236092b062782744158e0db502a48027400f204a702668222c00aa07c103df8237c17b60899045e8141414f2029105f180a8418fa049501798116c0a0f0bd901f280c3414e90505868e8059a099b094b048d824ac189e09d1050c80d5414f20291013f809b4134e0d2701b383e0206ab091b04cf811341ead005580f9824ac189e094b002a8125c089a0c7d06a3818d40c1a0abf04e0803061142089f01f18389c131d005580f9809841296091b049582744158e0db5053c806940522016500bf82f8c05420d09052c831f4096604bb025e8087c092a02f3022e8116408b6023900ca832dc02b20bfb070981fac0006085103db82c1c16760afb057a838c415de0781002a81f4c10520f25038f81c6c1b6e0174802ac04940182082104118015201830ae3044582cfc163607b7009281e5c111a0b9b059082c8c026e077f059581f241576081900608288409160051015f839fa05e7088b04468129c129605490538835441c7d003f822e8116417be0239065b8056417f60227001f821440f6e04cd0410801560da206c903e48015200f301f30130824ac189e0db5048d8252c013a007903e081f341a9e07bf046f81c3413be03530460822fc1132089b03cb80a4402fe0f0f037f809fc045a026d0132809a41ff60701000fc216406ce02e1018d80d54003e02f2803cc252c1236092b0627827440a92007904cf8125c089a048307aa8351c08b20e15015580f5418920e11027ec2584131d007980f9809841296091b04958313c13a20db502a48027414f20291013f801e4103e04fd032c81b1c0d02070d03828277c0d060b3b0137809b404ca0269059f81c041c6a02c5017d80d9c0f0a09b1018a80b840636035d024a83eec0012035506508007c165e0ca30291825e4166d04fd803c8207c03e60a79014882f8c0542009d0130809fc024e012300bf80594034a094b048d824ac189e09d10563836d40b72054902da8172c105600a5000c8006c09360ac102418121c02a20d57026fc28641c2a026d07bf8061606ce09a680a8c11ac0b62058500f9824ac02a1) (ReplayFast.packedGroup 2 0x163822d8222c189e091b046382264117a0bdb0283404e608b6088b06278246c0272037d01b9805f41ed10151815f80aa20273047d02d98165408b2059b022e816b408b6057106278246c0b4a05d702e88159c1b2a058700ed813bc12ee097902bf82afc02fa05a102be815840ade02a905e680b1405a6056302c080c6c0aa602ed02b4403561e4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x58b02c3813bc12ee097902bf82afc02fa05a102be826740ac202df02b780ca406460bcd02b5815cc0ac6055c80d0c17240b9e059d02d48174c08fa013902a1803640b11) (ReplayFast.packedGroup 0 0xd0c0684090a0c2f0235831340a7a058102d880dcc156a))))
def a17 : List (Nat × Nat) := [(15,0x7f83f41f00f106a02b013208403f01f00f2058028013409204401a80a0030004), (31,0x1540a604b81fe0fd07983841ba0d606a033815c0ad054826410e07903b81b80b0055028013408803501800b4018004), (42,0x3fc1c007f83f41f00f1070835015209904201f00f206803001600a004d02481100820350140060010004), (60,0x7403901600ac054829814408804200d405a028), (65,0x6a02700e805802a813408803c01a808003a00c), (96,0x1e20e806c03501a00cc06482b4152097044021c088028), (106,0xff07e83e01e60e106e83581a80ce06002b815a0a904c821c0f206e03401600aa050026812408e04402080d406002d010003000c004), (107,0x6b033816c049023810407e02f), (108,0x7f835819c0bf024811c08203f), (156,0x7f83f41f80fb07d03e01ee0f407803b01d60e707283901c40e006f83701ae0d604001fe0fd07983bc1d80e907083741b40d906a03181600ad054826411c08a04382100f805501a80a0030006), (168,0x63029813e099047022010e006), (177,0xfd07603a41c20dd05802b4152099047822810e08402a80d4058018), (190,0x7482d01520a70500270132087042015406a018), (194,0x1720a904c8218108036), (206,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb075039c1cc0e5072038c1c40e006f83781b80db06d035c1ac0d506a034c1a40cc06583280b2), (208,0x2000fe07e83f01f60fa07c03dc1ec0f407803b81d80eb075039c1cc0e5072038c1c40e006e035c1ac0d406602000ff07e83e81ec0f307883bc1d80e907083741b40d606a034019c0c605802b41520a004e026412408e046822811008704201f80f806002a812408e04101a80a0030006), (363,0xbc830010004101c00d405a020), (377,0x1fe0fd07883901c20dc06d02c015a08a04381f00e0060), (423,0x2800ff06002fc17604101c00d405a020), (426,0x1e20e106482641140880430210050018), (461,0xf107483641a00cd06302d01580a9051028013208e04382100aa03501680a0030006), (614,0xd6067016809204702100e803c01c009002800c004), (623,0x6b02a41440a004c822811008604201e40ee018), (638,0x7883941920c50548298110028), (642,0x2000e106a034019209904b0248110084030015406a018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x549004e807cc04c2001f03d6800fc1432008905608120c090e0a1302268355c01e60e15008b83dfc05220367013f809b4134d008983d68252c1236092b06278274408b209f9006e80224022a0df3024b817dc01e600c187288284a0113045d01308313c123601a501488065404fe000901368269c06ce0f7f0170838540582098101c682f62007f0023000f820b40f5a01f301308014c1296091b000a824ac189e09d1000582b1c1b6a056702e58009400720549004e8223411160797001f8108c094a045905608120c14e2044d0060820dc01d200e5074b8312c1dc60a9706498240c0a420527053782014126200a9008e838840f6e05f906b28138c010a0311087a8045c07ca085f014880484024e02c50044809fa023b09550868402161e1e000f025281e5c111a07ad01308252c1236092b0627827440a920d65027180c44096604bb087a80f941c42085f016281edc1ef2028500248021404fe0fe3080d832ac17a500c1848d8152412960423022c8120c089a0a710560812940f2e088b044681eb403e6026104958313c13a20ac706da80274022a029100908049c17c6027f0150802cc1aca04e3024a80c441f7604b3087a838641c7e052705378217c1dc60a970054825e4120603e5071082014058a07b7041d802261e4e007f8007834f400fe101b06558022400bf0b99002f400fe111a001f03d6807cc04c2005304a58246c002a092b06278274400160ac706da8159c0b9600230012800e40a92009d001f8120c090e044d053c80a4417c6027f0150802cc0182070d0137809b40e0202c5017d80d9c06ba035b01708326c06960537055f8265c07f6090702478395c01af0979029140306013a0291013f8049c0246012103cb82234105a07ad049581524014a000f03df834f413260fe306588208410da04a901138266c09c60fbb025d843d40a7a05390293829bc12f2101b079183fac06bd003f80f9803740f5a092b06278252c08b2003f008a837cc092e044d07798040409460e62801fc117403e600dd044582234105a026104a58246c12560c4f04e881524013a01a5014880594024a019505f1809fc001202a100608129c1a120a59063e812ec097a10f5018880c3c1f7604f9016d80b8408fa0899015f8150c11be0bd90497824d40f82003f06a24030603e6045d013080374034a0195000181fac013a0291013f832dc08b6088b0446820b40f5a094b048d824ac13a200c1032c81c340d8a0b3b06db806c404da049b059f81c040f9a07d706f8840c40197080305c840306024201f3006e820b40f5a009d03df834f41042049a800fc07cc00a6094b048d8005412560c4f04e8800940a92002300058007c01d200dd02118129408b20d15062583b8c1aae00c1070a8277c11f20f7f005280dac070201388060c014c129601f3000f803a401ba042302528116407da08c700058246c0a92048302268345408d60d57053882b04152e0ee306258039404c2001504958313c13a20ac706da8159c0b9600230012800e4013a088b06498240c0a4205270537802a4125e0029041780a8404f6028f01488032c019a07dd008b83c3c200e00a3027481514092a00a784ba813d20147092b025d8135c1e4a0cd1006b400a60f2e04a504958313c13a20549004e8266c09c6017d0259812ec043e10f50154838840736085f05e680b140e1a0709078781bfc0e0201350058809b41522002907fd4007e03e6026100298252c1236001504958313c13a2000b06da8159c0b9600230012800e40a92009d000f8108c08b20d1505608120c1aae046b02268020c14320e15050983dfc01e6036701bc804720107044d022c824ac189e091b04a58020c13da0c4b044d839341c32095b018c4020e04c2009d004180a8404f6028f014880454023a07dd055583c3a010707970252824ac0a92099b0271812541f7604bb025e8087c1c320a6f01f68231c0736070d038483c3c0dfe011d002ac1f241cb9001f80f98098400a6094b048d8005412560c4f04e88002c158e056702e58008c004a003902c68174c00aa07d503ee81ea41a96001f06d282cf4063a032f070a823e411d208f1014a8029c0105001f800f8174c001600230012816340ace05cb001c8014c002a005506a581f7c0fba01f301308252c1236092b0627827440a92088b00b181164014604970226803040a0901638253824ac12960ac702a480274090e00b30150809ec051e00cb0054804e60a4200d587dd814cc09d100b38495831f4092a02f28051c165c1116001f02538174c001600230012816340ace05cb001c8014c002a005506a581ea40fbe07cf03ea8163c03e6026102e18252c1236092b0627827441b6a05a90563816e40a92009d02c1816d40b56045d022c8028c023a01a501488059402fe012500ca82f8c04fe015903f580a840f6e05c106848296418fa0b3b02ce812cc097604bd010f843d41f760b3f0709816f4007e04f902cc815dc02c600b30242830bc08d60175005cc0f1c0ec100b382e48173c0af6045b02e9811f40272054302c4802e4073a0391085e4028e00a60459022e8174c001600230012816340ace05cb001c8005400aa07a903ef81f740faa01f30130836d41296009d006a80a8404f60db3014780a5c052600cb00ca832dc02b200a3005381fac10a207b70059823040972046700b68068e079e04028059c24ac01b201a1005b802cc1e4a0df504fa40686107204cc806ac014c08b20597000f8129c0ba6000b0011800940b1a056702e5800e4002a005506a581ea40fbe07dd03ea8163c03e6026102e18252c1236092b0627827441b6a05a90563816e40a92009d02c1816d40b5605c106848296418fa059d0259812ec097a021f087a83eec1c26057b02de8173c0b3200d502bb8058c03420539027c814ec090a05c702c5804e20343091b06278252c125608df022c82b1c13a204b30709816640b9e0595025e816f40976057b02ce8166c08ba05ad022d8222c094e057106da816a40b4a054902eb816d40ba2056706ca817240341) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2bf052a80aa4073a0dca8044c1a5413f606d704958313c0a92027f0137809b40e5a02c5017d80d9c06ba02e1000380952007f0459022e81eac1256094b02a48098401ce000501288065417c601a5015080454023e0cc504cf8125c089a0101087a80f8c129e0e44800fc014c1296091b000a824ac189e09d10005836d40ace05cb0011800940072) (ReplayFast.packedGroup 1 0x4d6025a082903e48363c160e0819040d82c1416320af3071782bb415ce077f059082c74117a))))
def a18 : List (Nat × Nat) := [(15,0x7f83f41f00f106a026410807e03e01e40b005002480d4030004), (20,0xff07e83c41b40d906b034019c0cd06583201680ac054828814009c04c823810e08403c81c00c805e02c015409204101a80a0030004), (31,0xff07e83e01e20e106e835015209904401e40d006002c01540a004902080d4050005), (42,0xa483380dc05e02b813c09202f), (47,0x2c80e404201d00d8066022009002800c004), (63,0x4d02500b405901dc0e8072034010807803a01c00d405a029005002000c004), (65,0x1fe0fd07c03c41c20d906b035019c0cd06002a414409904382100f807903401780b0055028013009204402080d4050018), (66,0x1fe0fd07c03c41c20da06b033819a0cb05a02b015209c04c821c10807903801a00c805802a812408e04201e00e006a0300148060018004), (68,0x2f00ff07e83e01e20d4054828013208403e01e40e806802c015c0a803801a80a0030005), (81,0x1fe0f1077835819c0a905202200e2049023810407e028), (83,0x3e01ee0f50720350168074), (89,0xff07e83c41c20dc06d02b415208a04381f00e0060), (92,0x1ac0ce05b01e40ee04e), (96,0xff07e83c41d00b004302100e004e), (101,0x5240bc03e010007c02c00e), (106,0x4001fe0fd07d83c41d80df06802c01520a2), (107,0x8003f41f40f306e02f016607c), (142,0x1f00f50758350168074), (154,0x57d09703fc1c20da06a031815c0a90510280138099044021c10806e03401600ae0540278134096049022010808202f0110030010006), (156,0x10007f83f41e20ec06f83701a00bc05802a414407c), (177,0x3fc1fa0f807883841b80c005682a41440a0045021c0f807903a01a00c005802080d4060020), (208,0x6b03380b404902380e803c01c009002800c004), (209,0x7703781a00cf047021c09c047)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0b078c81c84015204f1041481f2401620cd3079581dc401e6011b009280144179209b3018c8054605d600ba8043c1b7c021a07590070800741256033702318021c095204a700a981c3c02c2082b005282a62010f046102298118c0dbe010d03ac803841422001d081f81cc412560e5103b181eac0f2e066d034c819bc0d360b41019b82c040dba0c4f02a48266c09ce08db0466812ec0e42082903e4802c4010e011b00b28030c1576107900ac8001c0002081905e4804b419220d99010f80542010f0c4f007b803cc0ee20c910757810641cb10053800e824ac0dbe010d00678014c010e0949024b8266c07b200e5825381c3a010f0053036f8043401ce0261000e824ac019e07ab019b80274022a008701dc4033e0dbe07c103dd81ee40eb2070f0747825141ca60a588043c007412560337036f8043401ce07ab002980454000a0a11034d819bc189e05490061831ac092a0fbb000b81c3c094e0c8b01b980dfc010e0f0b02938138c082e041f046d830bc192200c583988022604da07708043c114c0836041304818338400ff02bf016f4014e0dbe010d00028039c0f56001d049580cdc14220c4f02a48086c1eea075903dd8030c00a6011b04a480dd200a7092b072881d8c0dbe0c4f007b803cc0ee202c7022083954141a0e8502088236c19210049807b803cc0ee20039816382832003b06a7037c8005612360c748007c00940a92002300058003c0d7606b7000e8014c12560049035d81adc00a60219019881eac002a00390037c0a840bee0f868029c0cc40022082d010c81eac013a0d8100c883f0c054207db03dd81ee41dae06b303548312c124e03dd063e400760a9206a704958007400930845041f8210402e1001d835b80cc401ce06bb000281a9c125600c50627809840f56009d000a800e4105e02a1013d83e1c1f9e060d035484634094e001d05b881f040fae118a801cc24ac0d6e033100028039c0d760549001c81eec0f7206b30354834e418960497024a838620073092b019881eac0d760039024b831f41abe06a90254820ac04b50039835d8252c0a920a7104958193c0cee0651033c82d04162e033103d5826a40d4a011506358005c0d5200b3068482964120208ef056381ad4097610bd03f38007e10520dd4800ac24ac0d6e026100028039c0f56094b022e81164032a06b300d28069c052e07bb05ef8045417c604a901c14003e004a0549001180274001605cb02b3800e400a6094b048d836d4002a092b000f81f6c0fc207e303f282114107e084100448098400de000f00738001400220d9105b882dbc032a0197013f811741582048303b081134035e01188007c24ac0112094b048d8313c13a20ac706da81524013a04230252811641a2a0d39055b8138c14e20d57024b8125406220fbb034881d1c14260b030349819a40da204bb087a838fc05e60527053781e5c15ea0b3b038d8217c12f200a9038482e741c620b3f00078012402da012b00908048c019e0a7b001a40126001e02610074803941dc609e500b980a1c009200870402801fc04fd016d838d8284c013a0e19008c83b8c07ca02c507bc81cac02c700d30041c02c4019d006f849582114107e084100448313c0106006e8044c152407950083841f821140fca07e303f081f6c1296091b0495827441b6a0549004e8098401060ac100888284c0da604a5069c8058c1f760709053780294002e0f7c8041c001401ce02610420821140fc207db04958117408b201950088827e4052e0b6f068480bb404fd006f84a58246c12560c4f04e882b1c1b6a054900f98108c094a0459068a834e4156e04e302418355c092e049507dd8284c043e02f3053781e5c0e12039b046380fb4007f00e9070c4007e00a6094b048d8005412560c4f04e88002c1b6a056702e58008c004a003902a48007c0f56003f004181b5c0ed2008905608120c090e075f0226811ac01e601170148805fc00de07550252804d409d203fb07dd80a84199e0526809ac1d7c097604bd069f81c7200df0011041681eac013a091b02a48252c0906044d06da8020c0ed20ac103af803cc022e0121001a82f1c024602910095827ec0f7600e10635804d40542027b013e8445400de10310066404d60f760549048d8252c090e0db503b481b5c12560ac7004e80c3c016602630385809fc014a10930136812a40e5a04e30162833c201130db503b4827ec0f56094b048d824ac13a20ac702a48117408b2045b03aa81eec01c203bb014880594024a0bdf00ac812a4026a02a10667805b20107001103d5824ac1236094b02a48027404c200e700028094417c602a100418065408ba0483024381134022a0c6b009381eec0f720e8f04cd812541aae0fbb071f829bc01520cc28041c1eac125601a505b7804540f7607b9024b83a3c1de5003f83d58252c1236092b062782744158e0db502a480274007e0ac102418121c089a0d570041827ec0d2a076903af803cc022e029100918022404c60323005980c3c065307b9038540c8e12560c4f02a4802740542027d05038445404de02c5017d80d9c06b60315018d80b840a6e04db0003832840a41030f84958252c0a9200b30385820ac014a00170020812a413360fbb02934020e0a92091b04a5800fc090e0d5703d5824ac189e09d106da8027404c200e700028094404fe04df004e809840a92094b03d58039c000a0251013f8246c007e0483022683e1c0542048702358355c1582092b062782744158e0db5005980bb418d607bb03dc8020c0e0d02ed800b800740e1a026d038080b4e05f602ab81b380c6a007f07ab04a58246c12560c4f04e882b1c1b6a0549004e8117408b2045b001f827ec0ed2075503dd803840776029100b28049417be015902548022404c6016d009ac266c092e013480b6c1d540d2a009d0150830a404fa0a07088a81c2c04de02c5017d80d9c156a10e701ad404d601c207bb03c481e2c1296091b0495827440d2a0b4103b4827ec0dae07ab03c781e340f0e04e3055b812ec097a021f03af804d40e39) (ReplayFast.packedGroup 3 0xd3c022404fd016d800e824ac0dbe010d006781eac066e0a1103378313c0a92009d02c18086c042a0f75072881d8c02da094906628266c1d0a04bb0251812a4094e05030276805c60e42070f075d820a40f9200a5000b801e400820b8b03f38312202db06df008681d6401c20a11000e840fc0e62092b072881d8c019e07ab019b8313c010e016d0251812a4094e070f041580294002e0079002082f1c05ee0161002c8048c0e420157008d81f240162016980b48014202db06df008681d6401c2058f050880074207e07310495839440ec607ab03cb80cdc0cde0c4f02a48175c0b56099b027380e1c11b604b3025d812f41f06))
def a19 : List (Nat × Nat) := [(7,0xff07e83e01e20d404201f80f807902c012406a018), (10,0x1fa0f10708354132060), (14,0x3f41e20d50540180050018), (15,0xa4814009e0410178080018008), (28,0x7f83601ae0d2063026410e056), (31,0x3901a80c806282100aa049), (36,0x1fe0e006c0348132087030013c092047), (41,0x3fc1fa0f807883801aa09904201f00f207003001600aa04902080d4050018), (55,0x3e01e20a903c81c40d005802a814009204101a80a4010005), (63,0x6c028013e09904a022010e018), (65,0x140060010407803801b80c005e020), (67,0xff07e83c41d00e006e83541980c804c82100e0064030016009204101a80a003000c), (68,0x1c00d603c81dc0c0037), (98,0x1c00d605b01e40ee060), (103,0x3fc1fa0f1070035416007c038018001a005), (114,0x1fa0f107683800c002c), (154,0x29c0ff07883bc1a80ce02f015c0a8049), (168,0x8003fc1f80ec07103700ff07e83c41d80e807283701aa0cc064030017c0b905482941440a004c822010e08403e01c00a804601e00a0030006), (177,0x129060010407803801b80c005e020), (180,0x25c0ae027812c08e03e01800bc04c00e), (182,0x3fc1f807f83f41e20e006a830013208403e01e40e006903001600a804902080d4050018), (184,0x2000fd07d03d01d00e407003541a00cc05802b81580a9051022811008704201f00d8060028013c0820350140030010005), (211,0x5e01f00e006b01e40e80680300160070037), (341,0x5b82c01520a60520264110028), (361,0x5b82c01520a404c822010e028), (404,0xd4056015001a005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82d03d6808640a92009d06c080a14024200b1004b8211405420ccf0069825240896060d014b81d6408be03a9082783b8c0a3a0cd3045d80aa601520380814bc0864105a0d81000881eb4013a07bb007083aac16ea07e7000383f1204fb036f016d4034e0f5a06df0086802c40022066f034d839241422082d02a48005c022a075900758251408be0ee304ff80fb40a3a0cd3064982344117600a901c080afc069a0a488058c12a4094e0f9303874025e043206df0086820b41b0201210069828440a92009d00588025c0eb203a9012e4025e08960121004b81b7c021a0011033781a6c1c920a1103d680864013a084103dd8038416ea011f0003809f411b2092306488264405be072103b881cc4179a026d04d0409f608960949036f82adc09c6099b03b1812cc096a04930024803cc1c2e0263820481dc2016306df00868004414220797033781a6c1c92082d03d681524002e0759022f8097401d60fc901d8804640fc6083f019b83c2c0ec608cb04938248c188603cf038781c8409320dd304b3802c40552025f816281cc204bb045f04a28096e0a9203ed07718234411a601c7846383ea2002f07ad042081eec01c20dfd063540006001e002502a48008c013a000b000e80004066207ab00b882114042e082f0150806bc094e04a5035481acc014a0017061a839ac01c20161009181f9c18520a05008a406be02e202a104178085c0d76045704a581a9412560549006a8069c092e04470274829fc1e160533078d4069e042e0845019881eac0d76045700d381acc022e0fc901f68234415820c9d078381ad201ab094b049581524013a029107368333c0fce0527006a8121a034f02a104178085c108a06a5035181ac40c9e06770328819e416820b17071a81e14066207ab035d8115c013a00e1076d804540fce07d106b180a4415820c9d0667809ec0d6a06b902938097404be02690079808bc1fbd0171819881eac0d76045704a581a941256054900808128c093a04a90253812940d5206b30415802940f72001700208210401c20161009182de402a6015700028001c02da0115024b8111c140a0e51054783a141cfa07e7035a81aac1b1e06b880b6c1a940d4606b10327819dc0ca2067905a082c5c1c6a0785010d8084c042a0ccb0728812d40d6a0151809782cca020304570495815241abe0f9701fd40006001e000b000a8002c001e001d0627800940046009d036f82844021a07ab00008085c105e02a100b68112c0c1a010102518129c094a0e61038781d64131e07b90070839ac113e00ff03f383daa02030a11000e805b4092e103f0398825240dbe010d04958313c0a92010103ac8117c0752104f07718234411760f950054805420203054904a48125c125604e9025d81c8401620dbf03b181eac066e06df004e81eec01c20e5f03f383e54015200cd009580a3c023e0a070080839bc0ee1016d800e801b40eb204a5000e801b40eb2045f036f804340f56092b019b828440a92009d00b6803de022a00f703eb839b202db045f04a2824ac0a92009d03cd803ac0f3203ed07718234411760f950054805441f7609ff05378056604c601d10667405461256094502a483e5408be04e907d783c2c06d604f104f5403de00da0759022f825140dbe010d03d5824ac066e0a1102a480274022a012b014883a7c199e07e704ff814741fee0fbb005481cc409d20a570061c12ec010f00b10390401b60dbe010d03d5819b40d32066f034d82d0412560337050882c040e9a06dd0627802740f7600e1076d804540fce0819040d8358c0256029107fb8333c04f60731066e809b41c9e0771040383244000e02b306358005c00da070f052b82ad400a70301048140006001606df008681eac001e001d049580cdc1422066f062781524004600cf000082524092e0cc50742839441a72099b025d8253c0a0604ed03b1812a4094e01708000c172c0ba6000b001180094001e005300b680074125606df00868033c0f5603370000812a4094e04a5038781d64105600a5000b8010400ef00e10028c048c02290001800581b7c001e001d0495815240002075904a283e62000305cb02e98002c0046002500078014c02da06df008681eac003a092b019b828440d36066f062781524013a058302d580384022a0291000080144092a0fbb07858322c0a4e04e301318236c04fe0ff70398809b404e2077102a28151c1922092f0488811b4130d005180928163c0a92001d049582adc0ec606df00868033c0f560a1103cb8313c0bae0d39081f8266c09ce00c301c381cc411b604bb025e83e0c1e1600070390802a41922082903e4802c40ee20051007982f2406320151018a400060016000f000e824ac066e06df008681eac0b9605d300118009400a6016d00708045402ca0549055b81d8c019e0a1103cb819b40d32066f034d82d041602074d036e8313c013a046302158114c08c2045f00ac838dc025a0599058582be415e60e2f057682b9c0efe0b21004383eec191600a9003b8138c097610f503908217c105207c9055d81f9c1032081b07fb836640e6208f5045e80afc00020a4901be80c2c1cca02a907598087a00ef0023005481614001606df0007800741f7605cf02478117c0b36042b02e28118c0b5a046102298163c0ec6059d02cb8172c0ba600250029805b40b7205a3049580434019e05c103d5828440f2e0337034d819bc189e057102c6815240bae009d02c1816d40ba2056706ca816ac11b608cd026a83fdc0b7e0581039880004156a037d0481815fc1cca02bf02be81594191e030b0186815bc0552056b007b838340b260ef7064880c0408e6039900038102c0b1205b302a3815ec0abe0c6b02d0813fc085e001702e38169c0aee05528000c1b7c021a07ab008a8071c0522066d034c819bc0d360b41050881c3c002e0c6b00038000419220b1903b8809b401e6027f065c801dc1f8e0b1c8043c117c003a092b019b81b7c021a07ab008a80a4414220c4f004e840fc133600c3004381cc411b60007012f83244034d) (ReplayFast.packedGroup 2 0x92b055b81d8c0dbe010d0008820b40f5a0219008a831ac052201290090800d40fce08db055d8138c0f920069825d81c82006b0219036f804340022082d03d680274006a0bc70003824ac0cde069b0724828441fee0c91039881dc4196a026d0390809fc117e04bb00348310c067e0311005a8292401230bcd00484025e0cde06df034d83924021a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x700a980454023e046304a48125c08960e51074281d8c1cfa00b5807981dc2006b092b036f80434019e0337050881524016a0f63001a402d601c200eb012e81d62006b) (ReplayFast.packedGroup 0 0x1e000a))))
def a20 : List (Nat × Nat) := [(0,0xff07e83e01e208403f01f00f205802480d4050018), (3,0x29814807f83f41e20e006a83301600a905102640e006c03401800b0050026812408803500a8030010005), (11,0x6402a010806802c013409203801800a4048005), (26,0x7f83f41f00f107603801aa0a904c82100f807903801800b004902080d4052018), (40,0x9683200d00580280124088008), (41,0x1fe0da06b82e814009c049022810e03f), (52,0x1fe0f107783800c002e), (54,0x3fc1fa0f807883801aa0c806002a413208404001f00f2068030016009a04902080d4060018), (59,0x12d06401a00b00500268124010005), (67,0x1c00ae030010407e037), (72,0x26c0b604b82100ec03e01c00dc064018), (75,0x3fc1fa0f807883801aa0c0054026410807c03c81800b004902080d4052018), (88,0xfd07883b41c00a8034018008203801a80a4010005), (90,0x1c00d6030013c092047), (97,0x7f83c41de0e0030010407e037), (106,0xa483fc1fa0f807883b01c20dc06002a414408003e01e40d006002c010406a030), (123,0x10007f83f41f00f107603801b80d5064030015209904202000f807903401800b0050024811008203801a80c0030008), (128,0x1fe0fd07883b01c20d505482880f8070), (168,0x70307503981c8066032013c09a04b), (172,0xf807a82d0100079034016008203c01c00d4048014), (182,0x3fc1fa0f107503901a00b004c01e40e0069026812c092018), (184,0x7f83f41e20d5054826010807c03c81c00c0058024810406a018), (211,0x14808003fc1fa0f807603541a00c8060026010807c03c81c40c0058024810406a018), (215,0x1fe0fd07c03c41d80d506002a413008403e01e40c0058024810406a018), (227,0x4001fe0fd07883b01aa0cd0580280138099046821c0f8070), (301,0x1fe0fd07883b01b80d5068033418809904381f00e004c), (303,0x1c009904b821c0c0036), (305,0x1e60e006a834c0c0056), (318,0x7c03601800b605a02a014009904a0220070018), (331,0x1f00d806002d0150099044021010007902c013409204101a80a4030005), (340,0x6002f41740b40560270082035)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91901b680284018e04a90253812940e1e07590415802940f7e012101488048c17c60041006480bc415760c61062f81f2c09b20c0708324048601ba066d04408220c0d320885036e8319c167e0b39062981be41256033704538152414f2011f04a48427c198a00f9088d81dc2018f036d048c8002c0cda000104408220c0d320885036e8319c167e0b390629824ac066e076b013080274114e0549055b81d8c01ea07c70063803a401ba0759045a8420c1f72094501f684194022e04e3023280ae4034a029100bf812f422360199013f805d401ef01ab03b84031e001600010079819b411020883034c822140dba0c67059f82ce412560549055b81d8c0f8e00f501b68246418a6033703b580984114e0887008f8069405220be3006380324157607bf03ac8420c1f72043d08328119421dd00f383878038606ee010a8050c1be406da091903368220411060699044281b7418ce0b3f059c8314c125608a702a48086c1eea1107064c826cc187e075903b88224c05d202f103b1803e405b602e1083281c3c0f8e03df02ed83ecc0bd6082b005281efc09520b8100204026e000208a702a482204110a088303ca8002c01c6000704a58246c1b6a000d0495800441ac2073d039f8095c01f200e1010b80484094a04db039c8037401e6011f00508026c034a0165007b80c4c062a0727053882b04112202f5039d8237c0f8e02ac8090c2214114e0011039e8252c02420d6b006e81ce4025f08b5060f40486042e079504428229c00220d6106da81cfc01f2073d01308152412560257048d8252c11020883008f80a4402fe0121039c822d408b20d15046f80fb414e20ac1023581f2c055a0897039d8353419b2024506ce81c9a0243021702a4824ac110a08a700088095c0f2a0d6106da81cfc01f2011f00bf80594052201a5039e809841236094b0443803cc0142009b0393803dc090e0ac1023581cec0f8e0d4d025e80914046e04e9014181c5c1f76011981378466a01ef073d04958117408b20c3d04fb81c0c001208b301748342c18460c5f0703403ce042e0549049582214114e0011012b81e541ac20db5039f803e4023e017f014881cf404c2091b04a5809ec04fe02470122809b40e4e036700758121c1582046b05f281cea01d7016500d281e541ac200f9039e8220408ba0c3d05ef832dc0e0607cd00d8843ac01cf02ff05c14038600020795000582214114e00070006800441ac20db5039f803e40e7a026103308220c0d120b4102a4824ac04ae06cd039b8252c12360ac7007182204110e000f00378128c095204a7025281c0c0e7207bf006e8047c0522016500bf8055c17be04870560811ac0e7607c70097805d4097a0997024783eec1cae085f00548034c0142009b0393813dc0a8a10a901c980e34180611748069c09ec04fe02a5013482f020153001905cb401be1b6a073f007c81cf404c2054904958095c0d9a073704a58246c158e0ab704cd8138c0e760497025e81f1c1af601a50148805fc02ee0d4d0427811ac03e20b0702438345415f6045d022d81ce415ea00dd0715827dc196e0aed00048000c03560ae7058c809fc0efe00a1004d82c8405c20727016082c720023091b01b68081a001f092b0003836d41236094b0071815240f2a0887010d8084c042a0f750665801841ca20c7d06af82a3c1d0a0739025e81cdc0d9a0d61039e81cfc04ae073b0381812a40e2e085f006e81f1c0f7e000f06d7811340906048505ef811ac03020d4c8007c209c0f7e016500bf8048c1576015306a683d64101e080905e140036000e0db50071815240dda10ff037a81bdc125a0aa90130803e42136106b08a680034001e0845010b809fc05220299062e806f4089a046b053e4003e21fe0db5037b80034229a00f904968252c0a9208810007812a4094e04a5037381bc40f7e0841006e8004400470d33013f400461082092d048d8252c0a920881010d8332c20fa1117061f812f41a7607c7023582dfc0099000f84cd8138c043604bb013f843740dd10007845381524110e0741037c824b4086e091901b682aa4000b0beb06d480e242199000180058008c000206bf00ff81ddc0f56094b02a78246c002a076f00078098401ce0005010c801b4002200070422801ba000f092b00ff81dbc000a00e703bb8153c129607ab06af8138c092e0495070c8001c034a0d9100ca81f040f76045d06064004603fe0011010c81dbc000a00e7013081ddc123607ab004e83edc03360fc300ca81f6c08ba0bd1076b4003e0016000103bb8153c129601ff03d581afc0046009d03b78098401ce000500368003c108a021701508094417c5006d80ff812a4094e07130028c20ac014a002583dc80962001f01ff03b78039c0dfa092b035f81ddc1236054f04a581eac0cea06e503508392417960d5f02718086c092e0495070c8001c034a029100ca809fc08ba0e3f02418110c0eea026d039a80b1405f6036706d080b82000f0777053c804540eba083f022c82a5c1a3e07668000c008c00160025000780004043207ad000380cc400da017100d7821140bee04a90253812940d5206b300528038400a210928036c001c06620011035d8115c1296082d03d6808640a92009d06c080484012e006d01508069c1d22044703f3827a2012f04a9025383e4c0d51006d835d8252c0a920457053881a9400da044704f48236407f60d5f024983c2a00db045704a580cc40ca209a9033c81a940f5a0549000b81acc00da00eb07e480ec40232083f078581ad41182046700d1401b608ae094b02a480fb41dc608d306498357c1d62095904ff4001e0a92000704a5800d61236044904c54001e105a07ad010c81524013a06df0508804340022009704958001c054205f702f9801b40eb2094502528117c006a00eb03cc80fb41dc608d1045d83e540152038100ac8334a006b006d03ac8117c094a092b019b81524013a00f68003c24ac066e06df008680044105a07ad010c8033c006a04a90253812940e1e0759005280384008200ff00b08048c000d) (ReplayFast.packedGroup 2 0xc67059f82ce40df2088703988009c01920305002c8263c02e302f10020405660cda0881044181a64110a06dd063382cfc16720c53037c824ac114e099b02738236c129204bb025e8046c0e420125006481cc406ce0cd10090c224c20c900c984148440a018f000b03368000411060699044281b7418ce0b3f062981be41256033703b58026c114e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f1002080164033307e705c540166043608a70495833441126089101b382204110610a502a18237c05c2090d01564009e0e42070f0415819b411020883034c822140dba) (ReplayFast.packedGroup 0 0x13c2524198a0e85025a812ec097a05030013833441c7a))))
def a21 : List (Nat × Nat) := [(0,0x3f41f00f104201f80f807902c012406a018), (2,0x4001fe0fd06082e016c0b0054828013208502000a0030007), (3,0x1fe0fd07883801320850300100050018), (6,0xff07e83e01e20d4054026410a07e03c81800b004902000d4050018), (7,0xff07e83c41a80a904c82140f207003481800b004902000d4050018), (8,0x3fc1fa0f1070830415209904902200c0040), (17,0x7c01e40ec07403401600a00490230110070008), (18,0x2b010806c02200f006a0300168050010005), (19,0x2000ff07e83c41d40e8072038019c0c905802b01520a204c822010a07e03c81c00d8069030014009204101e00c005a02800c0038018008), (26,0x4001fa0e106a8340132060), (40,0x15808403601100820350168050010005), (44,0x8003fc1f40f6078834019c0b705702a414009904281f80f206902480a003000e), (54,0x3f81fa0f107682100fc04402080d4028008), (55,0x15f41fe0fd07c03c41d80e106a03001520a204c82200f207003401800b004902000d4030007), (75,0xfd07883b415009803401040700350148060010005), (77,0x3fc1fa0f8078835013207e03e01e40b004902000d4050018), (80,0x3fc1fa0f807883801a80c104c82140f207003481800b004902080d4050018), (84,0x14907201d00d8068032811006a02d), (99,0xff07e83e01e20e006a030413207e03e01e40e005802480d4050018), (100,0x9702b80dc04101b80bc01c007), (105,0x5e02000f803f01f00f207403901c00d406803201800b00570210100070022), (112,0x3f41d80c105682a410a02c), (115,0x2920b7054829c10c04600b0038010007), (117,0x14907e83841ba0d406002e016e0a904402140f807703881b00b0057028013409204402000d4050008), (121,0x7e83b01c00c105482140c002c), (123,0x1c00d603b81800be053), (140,0x2000ff07d03b816e0af03f01e40ee057), (144,0x7c03801a80c805c029414009904402140b0018), (151,0x7e83b01c20d0066831010a04c), (172,0x10007f83e01e20ec07403801a809904281c00c0058028012408c04402080a003000e), (184,0x2580ac054829410a06c01e00c005a00c), (204,0x4b41420500180038018008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88100638046c0436044d009b8351c09060485064f835dc1c16096b028882f7c08d606f3025a8151402c2018103e3805d4072210ed01c78010c0dd606e90025841ea006f083f042080c0a0033000904a581bd40016009b004e8000421fe011f0469803a4124606e903e28249c125a08cb03f4836d40dee00f9013081ea412360ac702a4822141106088700a1806940522017f00928048c0006027f08a6809a404de026500ab805641886037b0379805e402ea001902268123409260d47071c846620033087504428220c1236037b037980694025610ff03e281b9c0caa067d037a82b1c1102012d03788116407de03ed0538804cc07d603b7024c8254c166e001903eb81ef41ba600b70027802b417060bad00d880774196d001983608221c0dde0b07057d82bd41c620aef03c082b8c16520123087f81f140dce00a5032a822141106067d05a082b7c15760819040d82c9402ee0b27047681dfc15ce0e3b06f081e14006e0b31000c8011a025b0123087f81f140dce00a5032a822141106067d05a082b7c0dde06c1045381e54110e07bf009682aec160e0819040d82bec15ea0e31057781e0415c60b2900bb823b411ce02af022d82c94164e077f0573838ec1bc20785001b8011c145a0019000d83f7c054e014102938060e12be0e0680bbc43b416320cf9023482c7202b304b9025e8278a02af046b06db8054e08ba04868001c43fc0dd207c50373836d40dee00f9037a809841296091b056381524110a0883010d8084c042a0c43025c812f40de600c900bb805d40dd6046b0427807c4090e0d15022e8116c0de20cb700ca843b41eb201830001836ec14720dd680a1c43fc1b6a06f7007c81ea41236094b02a482204018e011b010d81134026e0c43064f804fe096a0e0a8074c03a401ba0c1f0378404de123608a7044082214089a048501f1811a4112a09c104c88432a023f0db5037b803e40dea026103d48246c1296054904cd8138c156e021b025e81bcc107e07c70063806940522017f013f805d408d601ab02438345408ba06f1007ac0374196d00c7848d83794023e044d006e845dc09050009804d802740002088104428220c0016066d034c81b740e9a076b037c8319c12560b3f019b8314c16720009010b820bc05420be3014780a1c05220293014e8016c095204a7025281c3c0eb200a503df8037414f20c3500218055c02a605cd008f818740032063106328073c01ea117b052b804dc1032083305d44016e0cda0881044181a64110a06dd063382cfc16720c53049580cdc0a920887002d81d64116a09450015803a418b203f100638125c0c620dbf008ac13a409660e208063c15241256033703368314c00b607590638835ec0ee207630238812e41b7e03e7024a8123c1f7600af87728385a0057092b00158045200b7092b006e829e40057011f024b803d41b7e07628004c002c0cda000104408220c0d320885036e8319c167e0b39062981be41256033703b5809840136009d04538221c018e002f00048128c095204a7025281c3c0eb2082b005281efc01ba00f701488048c0152027f002080bc4024e005b024b83314131e0cd1025a812ec060a0731001581c8200b704a503ac8129c0e1e07bf02548059402ae082b0091828b410f2076b00a98073c18ca012b025181be4125602610336822141106069905a082c040e9a06dd004e81524110e0e07001d81d8c09720e51024783eec1cae1181027c81dc40a8a026d005781cc41ba607e70872400ee0df204a7025281d640e1e07bf02548029410560123002080bc4145a017f03368220411060699044281b7418ce0b3f059c824ac16820b0103a6802740a92088703e382aec10320e4f001b800ec0e4204bb06dc81cc404d6026d01388099c0ee20bbd011f8016c09c20fbb08c08151c0253047500ba4016e0e4204bb03368220411060699044281b7418ce0b3f059c81be412560b4104538221c119a04d9065f80d04102202b9002d4049e125600f9007a81dc40ec604b907288045e1f761180807bc037412560337053c8047c092e00f50049c39440ec50009800580004013600c70017819b411020883034c822140dba0c67059f82ce418a606f9049580cdc0ed60261004e8229c0a920887055b81d8c01ea07c7000481d64116a0945069c8138c092e0fbb025d812f421ea0117039080a4402fe01250064809fc02ea0177027c8213c1a320093046f84204087202ac8049c1cc406ce08290095819b4110a0883034c82d041602074d036e8221c0fce0917048983384157610f1004980c24019b0a7503874024e1ba607bd003ec02dc0f3900098005819b400020881044181a64110a06dd063382cfc167206f9049581524156e076303e3803d4013600c700178314c066e076b013080274114e0795006e8047c02b201a50148805fc024a0497024a809fc00fa04e3025d812f40e42017500bb820a40192073101b38024c0fce08d1055d81efc027e070f00ca80ba400120143086f4024e1256076b04538152420ca088f015c8237c032e111b007b401f6110e06f907dd81254092e01a503368220411060699044281b7418ce0b3f059c824ac0ed608a702a48251409aa0e0700498224c056a02af015c80654032e01d902908149c09ea04f902a3815141222092f0481811b40ee2026d00d881cc41706036708534016e024e0125037c82c040e9a06dd04158029415760819040d801f41c9e005b039880d9c0726031b0390800b6005a00568049c236c114e10e10832400be0cda0881044181a64110a06dd063382cfc16720c53037c824ac066e0b4103b582c040e9a009d045381524110e021b07ba839440eb20763006e803d40f8e0159025181274095204a70387820ac014a07bf00138046c0256016500948048c157601570021801041032081b009680bc41c9e0cd1018c820cc106a07310066800bc04ee00928013c1be41256054907ba81d640e1e07bf0415819b411020883034c822140dba0c67059f82ce404360e5103b181f1c18a6033704538221c004d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d045381e54110e04a302548129c094a06e70378820ac014a00dd03df8010c02ca012305ef8273400820ac105388120c039e01d7000d81bcc089a0b0703e38381c15f60abb057a820641c620aef03c082b8c16520b1d058c8011e116202af01534010e094e06e7025281bc40f7e00dd02548152412360037087f836d40dee00f903d48252c158e) (ReplayFast.packedGroup 1 0x660f5200f9001b8006c00320217015084464018d001b82a48246c006e065504428220c0cfa0b41087f81ea40dde06c1037a8252c158e))))
def a22 : List (Nat × Nat) := [(1,0xaa053825c12c07f83f41e20ec070835015c0ac054026411c08503c81c00d206002c014009204402080d4060028), (4,0x3fc1fa0f807883801a809903f01f00f205802480d4050018), (12,0x10007f83f41f00f107083501a00a8050026410a07e03e01e40c005802b815409204101a80a0030007), (13,0x1fe0fd07883b41c20d4054026410a07e03c81800b004902080d4050018), (19,0xff07e83c41d40e4070032415809904281f80f207003601a40c004902080f0050018), (21,0x5202000ff07883b01c00a903401800b00500248110010007), (22,0x25c0ae053810407603001780b401c007), (23,0x7f83f41f00f1070035018009904281f80f207003481800b004902080d4050018), (27,0x2000ff07e83841500a00300144092028), (29,0x2920ff07e83c41da0e0062026410a07e03c81dc0e807003501900c005a028013c08c04101a80a0038008), (35,0x31014809d04c822010a004), (45,0x5201fe0fd07883b01c00a904281f80e206803001600aa049), (62,0xddc57d051016808404101f80bc04401c), (73,0xff07e83c41d00e005801c00c004e), (87,0x4001fe0fa07703a81cc0e406f035c14407e), (99,0xa404001fa0e106802a013206803001600aa0500248118050008), (102,0x7603801760b005202300c002c), (116,0x1fa0ec070834015008c02a812408a028), (122,0x15406a01700b00550290134092035), (123,0x5201fe0fd078838015207003401800b00550268124010007), (138,0x8003fc1e20ec07403681a00ce06582c011404a), (139,0x3fc1fa0f107703b41d20d706782a414407e), (147,0xff07e83c41da0e005482880fc070030012408e007), (148,0x29c0ff06f835c19c06e028013c08c00e), (155,0x2000ff07403841ac0d00648318132085030015c030007), (159,0x7f83c41de0d6067031c10c046), (161,0x5201fe0fd07883b01c20a804c82140f207003001600aa0500248110050018), (169,0x8003f41c20de06802800c005d), (171,0xbc05502000ff07e83e01c20d406802800f2068030017c0b005702a8110082035), (172,0x29c0ff07883bc15005e028011805000e), (193,0x1ea0d4066032018a044)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x10e044e004185ca801020033000b0004836d41236094b004d81524000210ff037a800640ded
def a23 : List (Nat × Nat) := [(12,0x3fc1fa0f8078835015009903f01f00f205802480d4050018), (32,0x7202b00e806c034019408803c01800b404800c), (33,0x7202b00e8068032813408803c01800b404800c)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  have h4 := step3 h3
  have h5 := step4 h4
  have h6 := step5 h5
  have h7 := step6 h6
  have h8 := step7 h7
  have h9 := step8 h8
  have h10 := step9 h9
  have h11 := step10 h10
  have h12 := step11 h11
  have h13 := step12 h12
  have h14 := step13 h13
  have h15 := step14 h14
  have h16 := step15 h15
  have h17 := step16 h16
  have h18 := step17 h17
  have h19 := step18 h18
  have h20 := step19 h19
  have h21 := step20 h20
  have h22 := step21 h21
  have h23 := step22 h22
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2263 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2263 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2263 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2263 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2263 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2263 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 63, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2263 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<447) : outRef i%2≠0 ∧ outRef i/2<2263 ∧ newAt (outRef i/2)=i := by
  by_cases he0_3 : i<192
  · by_cases he0_1 : i<64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases he1_2 : i<128
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases he3_5 : i<320
    · by_cases he3_4 : i<256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases he5_6 : i<384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<447 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<447 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<447 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<447 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<447 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<447 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<447 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<447 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<447 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<447 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<447 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<447 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<447 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<447 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<447 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<447 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<447 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<447 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<447 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<447 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<447 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<447 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<447 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<447 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<447 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<447 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<447 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<447 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<447 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<447 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<447 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<447 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<447 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<447 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<447 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 23, newAt (2240+i.val)<447 → wantedMask (newAt (2240+i.val))=get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2263) : newAt i<447 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases he7_8 : i<512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases he13_15 : i<960
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases he16_17 : i<1088
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases he25_26 : i<1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_31 : i<1984
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases he31_33 : i<2112
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases he33_34 : i<2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
