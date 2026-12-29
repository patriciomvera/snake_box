import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1af03771f0437b1efc37a1ae437648cc2cd0b382cf0b9c2d61f087bc0a6429a1f007be1ee07b51ed07b31ec87b107d81f807f46691ad8102041416e05b016905a06b41acc1651ac86b105906b019f80d4034c67419cc0d219b866c034066b03f4460057415c056440b02fc0be0fe40bd else 0x164c9ec16508be23209e7291455620e856925f456b20e083725e49781d589762595236109869e10c842810b09ed11746c211686c0256123525dc3cc19543db0f343d3103097f102840919f067b10186780ff4954254c6770e5c951253c94e48d03341a503480cf8336233037c1af4378) else (if page < 3 then 0xbb02fa0bcc31d0c5cb4e0c58b4d0c54b4c2d1cb460a742a03094c213078c19306126e499525c494d24648e023008d024308e8b3a2ddc10d061cb740614b732dc81842dc4b702d1405803900e32d0c0e22d08b410384b3f2cf9264496d252491523717045c62908a5b160059216608cb else 0x330c59b358459c32eccbe3579277156056f15c4c7631e8d2749f923c2d9843f10e8b883588b852e0ccf22e0928449f527148ecb2f0f903e00f884110e7039e33c0ceb4a0d27c49c123a2d843550d583680d783882e003830e08b7e0e18c232de83812de527b4999254491d2392cb02eb)) else (if page < 6 then (if page < 5 then 0x26709a226952994a2d2864a0127449ad262496124c48f891124689173968c912200875236c8dc23a4cd02374e2b2390cca23992964a392784904c421fe47ef21488542174c82214c85e2ff477e2fdcbf52fd928a4a1527f49cd24b48f4cde17945ec179c6033664daf1804db2160859f else 0x13304c83ef9074412d048417504541784433e14f8411c84714170f833e084704160f8041303e70fa041a1060f54411cf520db0300045805b3818afc37fca2a360529d4a692954a4928c4a1d28149d526c498d259493523f2878a0c285ca1139249c427e89f427dcd663af09f8359c9a8) else (if page < 7 then 0x26d49ae252894b258101d225889722a089e226502b23c50f840a50de401c8232068813218886440448634340ff71ea87ab1f790f643d0fb81c4871e1c6079e433d0dc43246aa1a986a71b586d53e406d93e3cf8e3e34f8c1978662197c6601a3cf611a410cc432c58a15744be13044d8 else 0x2d68b593d9cb5f3d991713d9116e45a90aa2b20ac62b0cac12c38b082c28b0c4484b0d2c3d0b3450ca5329b8a704258a7242611124450a75426911544f11474538a3e292d08b4414a4c423510744d510644d11462884a1f41ed07941f50eb41e907e43b107c27509ad26a49b626ac9af))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3564d523528d4e353106841ad1d83478d113464d14346105145d9053413d0523408d0147291c9338101e327cca032b4ca63354cd333611ad3160c64317cc884058c37467519b46691993ee4c013030c0b3028c053010c033024c08301cc022e48f9b2e40f9a3e64b8f3e60f973e5917c else 0x39ace6d445ce7244751c04809209483510944291ae397d10c46c11fc46bd2083944e3a38d10ef43b50f046510f14654e1942b8e0b383cda936e4dbb4274dbd427d1b736fd1b947790a146e909e477d1e6423d09046a909246b11d746ad1d635f4d7b420507f420d080421108246451e0) else (if page < 11 then 0x3c94f213c80f1f3c7915b457915c457d1f045851f245751f347d0efe3be8ef83bdcef53bd914f45411534545154455921c3b58ed945291e748312173b1cecf3b40ed14784ed24788ec144dd1d94768eb54480ea13a78e9b4710eb34715128471920639a8e6c39b911839bd11a46f511c else 0x2b94ae42b8cae22b84adf2b74adc2b6cad92974994264c98d261495c256c8eb233c84f213484c212c84a211484320f08361f6c7d41f4c7d11f407cf1f387c61ee878c1dfc77c1de47751dd07731dc876f1db87571cfc6cd1b206c51a286831a08681100c4023c9d163459116547dd214)) else (if page < 14 then (if page < 13 then 0x18e463718d8633129c4a612844a0127449c1260497124c489121447f11dc3b70ed83b30ec03af2ca03ac0ea83a80e9c3a619203ba0e943a20ae42b80ad82b50ad02b32c9c2ad0ab02ab0aa46470a9c2a50ee0cf83204bfe2fc4bf02fb0bea2fa4be82f90bde2f68bd72becaf92bb4aea else 0x323cc8c3124c4430f4c3b30e0b262c90b1d2c70a972a4ca882a18a842a0ca7927249c727149c327089c126f89bd221c88521f487b21e087421b486c21a08031ffc7f71fd87f41fc47eb1fa87e41f886fd1be86f01bbc6ee1bb46e51b906e11b746db1918644355c63f18f463c18e89d9) else (if page < 15 then 0xec43a90e843a0251060917e03120c2437f0dcc3050e3c37d0dc436f053c14c0c8830f0c1c30602cc0b002b82b20aa82a40a8c16f057814e052c0d503000b102bc0ad192418f03b0181058815205140df03300b6029c05e4b9d2e64b6d2d64b412cb39e0d3c34e8d083418d033254c93 else 0x1b306d22e306d12e2ce2c1a30b553af8e5838b8e1e1914b25190c6412c88c2830b0d8a30accf63620be52c78b1b2c64b1825687c41f247c828cc92a1d4074e20d48341cf48b922e074320b463518c863117f056616445990dc8370113436e363ca38168057528d83b4167459615b0563)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x40fd03d40e50383e8512542d50b03f04fc04061015403cfbc40d502d4094fbd402502c408d0213df8f7c3de9014403500b3d34f4b3d250013ffcffb3fe8fbf3d04f403dd4f913e20f863df4f7b3de4f563d30f483e2cf7f3ddcf5c3d40f463cc895e33f0cfb1f587d930c47d830c0e53 else 0x481120143111fe47ed1f846891d0467d1a1473d1a047391c3464118f46a51a846311b446cd18d469d14843ed0fa44b912443a50e84411103439510f44390e644050c042d107641d508941bd09341c50244185060408100e413904d4028fd2400900042810993ff50914230ffc421c3b9) else (if page < 19 then 0x19503bd2b246f51c7cf9c2af09d2133c70012a09cd0b0048d2a0071027304d222ac6a043c8e9a3a700d63550f190e382e313181741364caa3174832007d0781fe8c57207420f35ad130474d1d244c51d148550fc46951a448290e243850e0462120047fd0d3435917943511fa482d0c5 else 0x25c420e0cb869f3bc86051548972401819c0758d3d2224e7b325c9bc38e46fc352cc4627bc9a6209882722382d50facefc0470d09312cc3a3b6cca73b701183eb4a3d0f18d9c0b50ee03ebca98201061a2968fe33b7c8e82b00f9e2b3c2e119848cd21d83be18584c338148a021acedd)) else (if page < 22 then (if page < 21 then 0x3a34cb43c611973a4001c00acfa53eac8ed28c10423bb0a82318475b24404ad157c00d09ec6fb1938f231b70e8b1618d6a1a00f2d20f89c03fbc24227885ef132ca1a319401900a423c240c206283424606fca0b16245881960fee00509e327acecc366876835d89da0ba02e60b1cabe else 0x20a0d86361cd5c3488d2332dccb831c4f264b952e44b8d2e24b852df4b752da4b652d44b4d2d14b3d2ca4b012b6094c038429c99d20601a106809bb3a6001700a072f3a4ce6416b47602aa8408220464c1ce88940854668189494831b4b6042902442384ff610f88d23a44a921a6ceea) else (if page < 23 then 0x1964c0d1e9c326065412101801a606741a5069c12c04a012604cc07101b0068019c07001b807201bc06b3388b36288c92636447af36a85a40e442960e7c04603e4e733ae0eb93a94e143888e213858e52386c9b826dc9dd22c460d1cc057c18bc62d18b058d15885611370a3228c4829 else 0x2b1036d05e02e918d12de12e0f2e3e2411f347d0861d10ac22af44d4131c98a02203892064fec0068ff408d821b1cac4463c2c6ae1b50e6003c8624188c6221884620187461c186c61918600f10a4428f0a3028b00180f303d000400fc02e00b402c00a80260094024008c9471a8c65b))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x438e8e31bc62b07d01222aecaba1b0caa00d1c8df2abc075019496f3e7c7191c680c10638c6e3294c5e0810e1108644d531aca9d2228f78326cea33a8856a05d4d0f3bb4f7400d074819447652adc62a32604bd0b444ba313c8462a04220011080c2a8c4a5124048019a82e43cbc57d else 0x1b8cf0d34806061810c5512cceee2d700411c5c98b25d0b64201cbfc0464d4d22b46a80338ea406c0444070ce1f328cc941a74595388c98f076464b0aa033b18c045817783ea0fb09d52fe430106cc9003f4c9331d844b22dbc82503200bc2ac08163bd0aeb345cab82ad0d423bc489f) else (if page < 27 then 0x27809cb070455e406cfe608740f63458d1c41cc0870cb0bfa2fec80d3170fed22080001d2c74c2cb85f22474c5330f03e60cdc03212a8a8f1c809832324e8a2508751250c92c24c40800f0c2a10f446f33c74d44027070f2288883222c23e0278e7402dc0cd3f2c8980a04b8d39e8a39 else 0x6a00820440e662fe04d1043c11129a809f02142012aa48860c84939035d2e80634d601eb10a90368d132ad46f829580fa0e2c91c3e4c13600dc9df0dd067d3a7cd40345422f22a50c3020431e0d989412254e071fec4dd1d5498120905b508149b94214acb0808d4f06641c23a58ff2)) else (if page < 30 then (if page < 29 then 0x2a14115024c08a09401ae06e81c4435c0a6356870b089c11e152054d3f0857615dc20c1b88c6332b054f1554194154001b1c88c3915381b63304ad242a08a12b3035938bcaae2bc111f05ec60e13801820af0fdc091c42a2ae4ff525f88220ae90e32ac866d0198af2154c54c0308191 else 0x3afcec23198d0e3868e184014f7216e498603b888c06e408603781b802a406342f41b432701d8311c3c10af4e650fc80db3a5c54a0a6cf763f30c0642f0e7642e0cc042ecc7331f062718a0b162c54a772c5cff0303cc113048c10339cce63394b3242e8f2c3fe4b6d2da0b692cc41cd) else (if page < 31 then 0x22409407fc60f173c1dc125007d0944190295c0992bd09882cf45ce1c308f6176487c1f9caf13b544af01382fe25c0e77042411a12ec1ec12d40ef014808f161009b074005901f05bb01300c7022c19816e07f2012c1f107c01f2093805a08f4e8108e408e3ed88690700dac16883d0 else (if page < 32 then 0x12c07e521bc0dc03100c51c1848b3b90efd06ac762030c1ce3e54c743e285850b701aa11e01e50778f30092873b1fb02e201f81bb0318f8107682c901fca953b9896411e42dd122047d17d84a907ac92f23e478323dc22e17c41c51bfcf2431a003636c41e700e87e6012839a0e64090 else 0x4ba821236dc22208782112a502242d0022308942261abc1df07904b112fc701024506e1254fe4082c6e6083472c1c8c49601e407717ac4bc07a0078))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2cc032026c0c407c011c035820b0a0417001cc09c070c0ab03f003403901dd068420207a00c9058818c00e808103d024400601fd01a8278057422e03c422d033c08001f428106f80fe02601080054099030811e0a0010202bc21d04100ae04cc0a4000009d044002d08700d402780a3 else 0x4c1cc09381cb0120100054807a00f02810594101056c281072421b0a041550a042810a041b3019c11108dc1cd061c1e4062026402a8094025821e093c1ef0848164078c28105d0105025c25f05bc0da0048281042c10d025405201941bc0a0428107e809f007014204f018a02e40c1) else (if page < 3 then 0x6b40db0a0406605f810a06f409a098c07506001b708f41d807ac14300e021809d81af06fc08809f82240a04281075828105a0148080c0ba0a040fa0a040d509882810a042810a0423001e40de033802e060428107f02810a041ed08d008e007c1e103f40ff044c23103a428108cc118 else 0xa0407c084c12f0a042810a0406b034426c041c2810a0407702fc281000c00f011c068017807101bc14904c823801b00e50a04261002407604b812a067417f055c18f01e0258016428104980e60a041ec07000dd004407404f407e0550201094c1190534207038c0df04502810a0406d)) else (if page < 6 then (if page < 5 then 0xa042810a04281085425c08941c503702140a041c2048011d095407b0a0412d089c1560a0421007a820a0a042710448083012827407d001d014c21705f41e00a0419c0144036097823a038828103841de01fc14b05380bd03802420a041d10a041250a040a200c40c001c806905b4037 else 0xa0428102e00c8036001005100fb0a0428104840640a042810a040ea0a042810a041a502801fe06a82810a0428100582810a040240a0428100342810a0422103cc06e05041830814206081016a0a0422f0a041240658281011428104b028105442810a04281003801a065401b00a8281) else (if page < 7 then 0x2a0281075028100302810a042810a042810a0428105281930a0417a0a0415a0a042810a042810a041f10a0404e046c2810a041470a042810a042810a040550108216074c1230a040cb08f01b504a428108200350a0428107d428101802810a04281096c28101402810a042810a0420e else 0xa042810a042810a042810a042810a042810a0428105ec2810a042810a0428108642810a0427b0a0428104dc28106602810a04281031c2810a042810a0428108800bc05c82810a042810a042810a0428104542810a042810a040cd02842690a042810a041d20a041ae03a02810a04281))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa042810a042810a042810a0420d0a042810a042810a041b0012c10e05641910a040270a0414c05142810a04281087c2810a042810a0428102ec2810a041fb07e02810a0405609c02810a041bb0a0428109740900a041cf0a042810a0428107fc2810a0421109a02810a041760a04281 else 0x2d02810a042810a042810a0428101042810a042810a042810a04281008c2810a042810a041e60a042810a042770a042810a040f5009828105182810a042810a0428100f42810a041ce066c28105702810a042730a042810a042570a04281068801e08982810a042810a042810a04175) else (if page < 11 then 0xa042810a042810a042810a041c60a0423f0a04281002013800142810a042810a040170a042810a042810a04281067c1a000b00040a042810a04281088c2810a042810a040570a042810a042810a042810a042810a0419406e82810094086024828104a0281049c2810a042810a04281 else 0xa041a60a042810a0428104c41ee079408a04c018e032813b0a040be0a0423603dc00105e02810a0400a0a042810a04281010c12b0a040ee06342810a042810a0403e03e418505781ab024c28106b01030a040a90a04222011023200fc04d08a4007021c25205dc1820a042810a04281)) else (if page < 14 then (if page < 13 then 0xa0400b0a042810a042810a042810a042810a042810a042810a042810a0428102dc2810a0424c0a041340a042810a042810a0428104f82810a0402b0a042810a041e70a042810a042810a0428102102810a040ef048825a0a042810a0408d08e41b60a042810a0416608a804608b01a7 else 0xa042810a042810a042810a0428106c828109642810a042810a042810a0426a0a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a041d70a042810a0411a0958281) else (if page < 15 then 0x2c80060a0428100842810a042810a0419a00802810a042810a042810a042810a042810a040a70a042810a0428106100f009442810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a04281 else 0x82810a042810a042810a042810a042810a042810a042810a042810a040d90a0428109e82810a0428102080190a040cc06902810a042810a042810a041670a0413a0a0428102242810a042450a042810a042810a042810a0428104302810a0419e0a0428109500280a042810a04281)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xa042810a042810a042810a0428103480850a042810a042810a042810a040c50a042810a042810a042810a042810a0427c0a042810a042810a042810a041a90a042810a042810a04281083c2810a042810a042810a042810a042810a042810a042810a0426b035c1e204e42810050281 else 0xa0405807e4281029802f00cc0c30a042810a040400a042810a042810a042810a042810a042810a0428100ec28108302810a04281077c2810a0408b0a042810a0428109f42810a042810a042810a042810a042810a041090a042810a042810a042810a042810a0423e02c02810a04281) else (if page < 19 then 0xa040f20a042810a0428109242810a042810a042810a040540a042810a041900a042810a042810a042810a04281017c28107282810a042500a042810a0405d0a042810a042810a04281045c1920a042810a04281017028109342810a042810a042810a042480a042810a04091041813f else 0x9e4281062c1690a040ec0a042810a042810a042810a042810a042810a041600a042810a04140008828106a02810a041e90a042810a042810a0422b0a042810a042810a042810a042810a042810a042810a04281065c2810a042810a042810a042810a042810a042810a042810a04281)) else (if page < 22 then (if page < 21 then 0xa042810a042810a041c10a042810a042810a0428106c42720a042810a042810a042810a0428105842810a042810a042810a042810a042810a0410f06182810a042810a042810a041500a0428104582810a0428105b81dc058c2810a042810a042810a040d00a040d30a042810918281 else 0x3b41580a042810a042810a042810a042810a042810a042810a042810a041f30a042810a042810a0428106d01b9054c281068c28104d42810a042810a042810a0428104d82810a042810a041c40a042810a042810a042810a042810a042810a042810a042410a040e702d82810a04281) else (if page < 23 then 0xa042810a04281023c2810a0428109282810a042810a042810a042810a040a50a0428109d42810168281047c23b09b814f01301b803182810a042810a042810a042810a042810a042810a042810a042810a042810a042810a0417c0a042810a042810a042810a042810a042600a04029 else 0xe42810a042810a042810a042810a042810a042810a042810a042810a042810a042810a0428102d4281091c2810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a04281076c2810a04281013c1990a042810a0415f))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xa042810a042810a042810a042810a0428109942810a042810a042810a041d90a04281016c2810a042810a042810a042810a0428102c42810a04281018c2810a040620a042810a042670a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a04235 else 0xa042810a042810a0428102b42810a042810a0428107201f70a042810a042810a040700a042810a042810a04281099828109bc2400a042810a042810a042810a042810a042810a042810a041790a042810a042810a042810a041da0a0428107d82810a042810a042810a042810a04281) else (if page < 27 then 0x8002810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a0428103d82810a042810a042810a041c7 else 0xa042810a042810a042810a042810a042810a042810a042810a0421a0a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a04281)) else (if page < 30 then (if page < 29 then 0xa0428100c02810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042430a042810a042810a042810a042810a042810a042810a0428107c82810a042810a04281 else 0xa042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a041d00a042810a040610a042810a042810a042810a0426d0a042810a042810a042810a042810a042810a042810a0428108242810a041730a0428102b02810a042810a042810a042810a04228) else (if page < 31 then 0xa0428105ac2810a042810a0408c0a042810a042810a042810a042810a042810a042810a042810a04281092c0490a042810a042810a042810a0428105b02810a042810a042810a042810a042810a042810a042810a042810a042810a04281075428105c428109fc2810a042810a04281 else (if page < 32 then 0xa042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a0428106242810a042810a042810a042810a042810a04281 else 0x2810a042810a042810a042810a040eb03e02810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a042810a04281))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x1bc07e02f013fe02f013803ebc0de02f015ef01780ac01fbc07e02f015fe02f015803ebc05e02b013de02b013803e5a1299601b007803001680a804800c9602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800caf05580bc0575a0ab01680ae540aa03500e805802b011002a540aa03500e805c02b011002aac0d602f015d580ec05e02bab03580b40575603b01680af580ec05a02bab01780b4057ac05e02d015f602f01680ae5006801c00c00520260120022500a803400e00520260120022500a803400e00600290120022a4052027012d4829c0520279302980cc02e014009c0440069302980cc036017009c044006a701b809c00f4e02f013801f7017809c00f4e029013801e9c06e029013e701b80a404fb80a404e007a701780a404f9c05e029013de029013801f701780a404f4a06501a80969406a025002e501a809400b4a0350168097280d405a025d405a025002d280d4052025ca03501480975014809400ba80b40520258b02580ac01e00c005c0240069702b80dc02f2e03700b801eb80dc02e007dc03e017003ca815406a0159501a805400b5406a015002d501a807402ba807402a005,0xe310e030dd60da70d790d4b0d1e0cef0cc20cac0c480be40b800b1c0ab80a890a5a09f6099209630934090508d608a80879084b081e07ba075606f206c30694063005cc059d056e0541051204e304b504880459042b03fe03d103a203730345031602e802bb028c025e0231020401a001710142011400e700b80089005b002d0000) else (0x2080fc05e01fbf02080fc06f0407e03700fc101f80dc05f0407e03b017c101f80ec06f820bd02080f6780bc03e010007a03a0160072f407a035016fa0350168076f408203d01ac101e80d403b0407a035016fa03b01a80b6080f4076035b903c80e406be4072035014f902080e406be407203701acdc2533605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d8070037019009802d3605b01d807c03801b809802d6e07701f80dfb80fc06e017ee03f01b809fb80dc066017ee037019809fb80fc06e0339a84a7c81d40720359a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803801a80c80480149a02d00e803c01c00d4048014b503a80d402b6a07501e80d6d407a03500af501e80d402b6a03d01a8097a80f406a025ea0350198057a80d4066025d406602500ada80f406a033ea03d01a80cfd01a80cc04b3205901c80740360198088025cc076035019f301b80d4067d80dc06a0339784a65c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5c0ae03700f805e02a013003abc0de03f017ef01f80bc01f5e06f017809f780bc04e00f,0xed60ea80e790e4b0e1d0def0dc10d920d2e0cff0cd20ca30c750c470c1a0bec0bbd0b8f0b610b330b1d0ab90a5509f1098d092908fa08cc089e08700842081407fe07d0076c070806a4064005dc05ad057e054f052104f204c404960468043b040c03de03b1034d031f02f102c402ae024a01e60182011e00ba008b005d002e0000)) else (if page < 3 then (0x2980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d02200336817409a00dcd026811401b9a06d02681176813408a00dcd02e813408b7409a045006ed02e813408bb409a04b022dd026812c08b4a035016809c04c02581080154a06501a80b404e02581080159606b027812f5816c09e04bcb03581340979604f026812f5813c09a04ba4850692137a484d69212fa484b692129a401a00b00500248118088008a403200b00500248118088008a403200d0058028012408c008a403200d00580280124088008c9024811c08b920c7024811e8c0c6033015809c047021001b1c092047003e3815c092047ae049023801f3815c092047c7027812408f3c092047003e7027812408f5c09e049023e48314092045a203100c80540260114084004c5024811400b94092045002e28154092045aa049022801728154092045c5026812408b34092045002e5026812408b5409a049022d0426f4109ad0425f41096d0425340040010407c03c01c00c004140060020008203c01c00c00418204101f80f70417e04101fcf817c07e01f80e806c02e00f7e037017807efc08203f00fdf810407e02f,0xd7e0d1a0cb60c520c240bf50bc60b980b690b3b0b0d0adf0ab10a4d09e909ba098c095d092e090008ea08d408be08a80892087c081807b4075006ec06bd068e062a05fb05cc059e05700541051304e504b70488042403f503c70398036a033c030d02df02b10283026d02570241022b021501b1014d011e00ef008b005e002f0000) else (0x1be06102f813f0817c09e01fdf030817c0af840be05700fe102f815c09f840be05b027e102f816c0af5d0a2d701b807c02e81680a804c00e6102e813403b840ba05500ee102e815409b840ba05b026e102e816c0ab570a4d5c2535606b01d80bc05802b814808d5606b01d80bc05802b814802d5606b01d80bc05802b811802dae07702b811f5c0ee05f02bf702f815c08fdc0ae053023f702f815c0a77c0ae053023d5429b550a4d5428355094d501a807402e01600aa0520225501a807402e01600aa05200a5501a807402c01540a404400a5501a807402e01600aa04400a6a815408a015a903480e405a02a014c084012a903480e405a02b014c084012e605b02b814f9815c0aa053a785369e149a785069e129a703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ede05f027803f3c0de04f023ef027811c01f7c09e047007ef02f813c08f7c09e04b007ef02f813c0979e04f025811e7812c08e00fde04f025811e9a149a684de9a12fa684b69a129a603300d805c0280134094044a603300b8050026812808800c,0xd9d0d6e0d400d110ce30cb50c870c590c430bdf0bb10b830b550b270af90ae30acd0a690a0509a109720943091508e708b9088b0875085f0849083307cf076b070706a30674061005ac057e0550053a0524050e04f80494043003cc0368030402d602a70279024b021d01ef01c10192016401360120010a00f400de00c800640000))) else (if page < 6 then (if page < 5 then (0x7903a815406be40ea06501af903a81cc06b710b0dc429f710a6dc4293710a0dc426f7109adc425f71096dc42537004001c40dc06c03401400617007802000e206e03401400617007802000e206c0340140061e207103781b6dc0ee03f01c00de06a033013adc0ee03f01c00de06a03300badc0ee03f01bc0d406602700bb7819c09e02fde06b02780bfbc0e206f017f781c40de04fe206f02780bfbc0e206f033f1037819c05fc40de067027f103781ac05f6d0aedb42a76d0a2db42576c07601f00e006d03501900996c07601f00e006d03501900596c07601f00da06a0320130059b40ca04d016f1036813405bc40da065016f1036819409bb40d604d016f103681ac05bd20790348127c81a4092029f20710348127c81a40ca049f20690338126c214fb08536c2149b08506c212db084a6c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc0580280082c00e004001840b8058028008384102061010f082040c205de104081840bf0206102f8087841be06102fd781bc07e02f81680ac04e00f6f81840be01f,0xc9f0c710c430c150bff0be90bd30bbd0ba70b910b7b0b650b4f0b390ad50a710a0d09de097a091608b208840856082707f807ca079b076d073f071106fb06e506cf06b9065505f1058d055f0531050304d504a70479044a041c03ee03c00392037c03660350033a0324030e02aa024601e2017e014f012000f100c20093002f0000) else (0xd805c02801320960440063601700a004c8250110018d905c8264113b20b905082676417209904adc8284132095d905c826412f7209904b8257641ae09904beb02d813c097049021802dae09f04b821edc13e097043eb826412e017b704c825c02fae0b704c825f5c132097043db826412e0879f04c825c02fae09f04c825e7c132097043ec8354132095b404e026012a09204200535016809804a8248108014d504c825402b32095042805754132095042ea82741320959d04c825410b9c0ae04f023c1140860076602b013808d04502100198c0a604b023811008700362029012808c04402140090104081e40c3020790308106040f2071030de80fc07c03d81c80d405a01d5e81f407e03e01ec0e406a02d5e42e3790b0de42af790aade429f790a6de4293790a0de426f7909ade425f79096de42537807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071e40ee075034dd81ec07e03b81c80cc05601b7b81e40ee037f207702b80dfc81dc0ce037f2077033815fdc0f2077039f903b81cc06fe40ee07302bfa81e40ea035,0xd480cf20c9c0c6d0c3e0c0f0be00bb10b820b530afd0ace0a9f0a700a410a1209e309b409850956092708f808a2084c081d07ee07bf07900761070b06b5065f060905d905aa057b051704b3049d04870471045b0445042f0419040303ed03d703c103ab0395033102cd0269020501d701730144011600e800ba008b005d002f0000)) else (if page < 7 then (0x17a0b905a80d6d41660a501af902d81680b30510248065e40ba05a02cc1440920197982dc166033ee05f02c015e0aa053023af81600af055029811c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02eef05f82bc11fde0af05380bfbc17e0af055df82bc15608fef05782ac14fd80bc05802b41540a40467602f01600ad0550290059d80bc05802b415408c0167602f01600ad05202300597a0ad04680b6f415a0a5016de82b414a08dad055829405b7a0ad0558297a81740ae05602ac14408aea05d02b01560a204500aba81740ae055828811402aeb05682ac057d60bb05682aeec15e0ad055f402e01600a90530290111700b005482981480880147402e01600a90530220051d00b805802a41480880147482a414a029e905c82a414bd20b9054829ee41520a7052f302d815c0a8053828804dcc0b6054029c1440860137302d815c0a7051021804d6e0a7043809ebc14e087013f382bc14e087b7057829c04f6e0af053821f9c1520a7043db82a414e087af054829c10f680ac05402941440840127202d01580a80528288049c80b405402941440840127202d01580a505102100495a0a504280979415a0a5042d682a414a025e505682a414b6a0ad05482977817c0a004f825811c01edc05e028013a0940460072e014009904b0250110018d8050026412c0940440063601700a004c8258128018,0x1079104a101b0fc50f6f0f400eea0e940e3e0de80d920d3c0d0d0cde0caf0c800c510bfb0ba50b4f0af90aca0a9b0a6c0a3d0a0e09b80962090c08dd08ae087f082907d3077d072706f806c9069a066b061505bf0569053a050b04dc04ad047e044f042003f1039b034502ef0299026a023b020c01dd01ae0158010200ac00560000) else (0x1aa0c504281173418a085022f2833418a085d5066831408baa0cd0628217941aa0cd062ea832418a085e506a832418baa0cd0648316000c105f02f01700b00504001820be05e02e014004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820b9020e082f4142041c105e82c4083820bd05c81070417a0b9058e082fc172041c105f82f4083820bf05e82870417e0bd05cff02fc1740b6057027807dfe0bf04f80fffc17e0af01fff82fc15e09fff05f82dc07ffe0bf05b827ffc17e0b7057ff82fc1760afff06082fc07ffe0c105f827ffc1820bf057ff830417e0b7ff06082fc1770107e830417b800bd05d02d015809c01e7e82f415a03dfd05e82b413bfa0bd05a82b7f41820bd01efe830417a09dfd06082f415bfa0c105e82d7f417a0bb056fe82f41760b5fd06082f4177f00c005c82d81680a801c7c02e416c0b40540260071820b90548266e416a0a904ce082e416a099c105c82d4153720b70548267041720b704ce082e416e0a9b905b82d4133ec0be05c02dc14c09601b7a82d412a035b5052825406bea0b905a80d6e416a09501adc82d414a035,0xd4d0d1e0cef0cc00c910c620c330c040bd50ba60b4f0af80aa10a4a09f309c3099409650936090708d808a9087a084b07f507c6079707680739070a06db06ac067d064e061f05f005c10591053b050c04dd04ae047f0450042103f203c303940365030f02b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xf606f03601ae0d2063015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056f606f035c1a40c604b015b5c1a60c704bef835c1a6097fd07a83741abe80dc06c03541a40c402a6e03601aa0d206202500a9e80dc06c03541a409402a7a03701aa0d206202500a9e80dc06c035418809402a7a835418a095f506c835418bea0d50698257541a60c504aee83541a6095f306b834c0a7b60d7069814fcc1ae0d5069ed835c1aa0d3f0070034419c0cc0640143b81bc0d0067832818c08ede068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04edf067823c09f9e0c7047813f7c19e0cb027fe83b41ba0cddc06803341940c40460133b01b80d0066832811804cec06e034019a0c404601333419608d026e6832c18a08ddb067832c097d60db067832fac1b60cd065f5833c19a0cbdb0678334197d00d8068032418c0c4044748324112049e906c8324093d20d10648127641a20c9024f4832418a049d90648314093a20c90628127a41920c7024ec832418e049d1064831c093920c706281279c18e087023f3835c18e087cf063821c08fce0cf063821f5c19e0c7043e4831c10e047e7064831c10fae0c9063821f3c1920c7043f3833c1920c7,0xecc0e760e200dca0d740d1e0cef0cc00c910c3b0be50b8f0b390ae30ab40a850a560a2709f809c9099a096b093c08e60890083a07e4078e0738070906da06ab067c062605d0057a054b051c04ed04be048f0460043103db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3c41de0af037f883bc19e06ff1077833c15ffe0f107781bffc1e20ef057ff83c41de0cfff07883bc1cffe0f107783ae020fd07883b7f41da0cd056fe83b41ca0adfd076839419bfa0f107681b7f41e20ed056fe83c41da0cdfd07883b41cbfa0ed0758337f41e20ed075fd03b81d80eb06502a80d5f00f007483981c80c80347c03a41cc0e406402a00d1e20e906482a7a41ca0c9054f883a41ca0a9f10748394193e20e907382a7c41d20e7064fa03b01d00e506202900c90007083781b80d80680283841b20d1030f0837c1b2061fe070037c1b40d604f017bfc1be09f02fff837c19e05fff06f833c13ffe0df06b817ffc1be0d704fff837c1ae0cfff06f836c0bffe0df06d833ffc1be0db06bff83841be09fff070837c19fc20df06b827ffc1c20df06bff83841be0dbfd06e833413bfa0dd06a8277f41ba0d5066fe83841ba09dfd070837419bfa0e106e8357f41ba0db066fe83741b60d5f807003641ac0d40640163e01c00d906b0320130058e106c8324133b20d50648267841b20d504cec835c192099e106c835c133b20d706a8267641ae0d5064ff83dc1be0d7,0xcfa0ccb0c9c0c6d0c3e0c0f0be00bb10b820b520b230af40ac50a960a670a380a0909da09ab095508ff08a9087a084b081c07ed07be078f073906e206b30684062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401ce01780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x4001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff077837c17ffe0f707782fffc1f60df05fff83ec1de0bfff07d83bc1bffe0fb07b82fffc1f60f706fc041fe0df05fc041fe0f706fc041fe0fb06fc001fa0fa07a03b01b807c8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f41da0dd05efe83d41ba0bdfd07a83b417bfa0fb06e82f7f41f60ed05efe83ec1ea0bd8083fc1fa0fbfe07d83c81d40da05d01ebfc1fa0fb03dff83f41f60bbff07e83ec1b7fe0fd07d83affc1fa0fb079fc03dc1e40e606b02d80edfe0f705b81dffc1ee0d703bff83dc1ce077ff07b839c1affe0f707981dffc1ee0f306bfc03d41e40e406a02d00e9fa0f506a82d7f41ea0e506afe83d41e60d5fa07b03d01e60d205901ca000f107703b01d00d00584001e20ee07603a01600708003c41dc0ec06802c00e10007883b01d00d005801c3c41da0e9068f883bc1d2071f107783a41a3e20ef07682c7c41de0ed068f883bc1da0e9ef06782bc0dffe0ef05781bffc1de0cf037ff83bc19e0afff077839c0dffe0ef07382bffc1de0e7067ff83bc1d60af,0xeb70e600e090db20d5b0d040cd50ca60c770c480c190bea0bbb0b8b0b5b0b2b0ad40a7d0a2609cf0979092208f308c4089508660837080807d807820753072406f506c606970641061205e305b405850556052704d104a20473044403ee0397034002e9029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf706483040ee049020f883241820710248107bc1920c10378124083c20c90608184092041df06483040be049020ea832418205502481073c1920c102781240839a0c90608134092041cb0648304096049020f8831c1820710238107841920bf030812407fe20c905a81c4092035e106482d40c204901af8830416a07102080d7241820b5024810406be20c905981c4092033f106382cc0e2047019fd83c415e07b03880bf841820af030810405fa60cb056814c09602df106482b40e2049016f0832415a06102480b77c1920ad02f812405bae0c9056815c09202df106082b40e2041016e4830415a04902080b72416a0ad02480d405b920b3056812406602dfb07882ac0f6071015f8832415607102480af841920ab0308124057960c9055812c09202bf106082ac0e2041015f0830415606102080af241820ab0248104057820b5055810406a02bf105682ac0e202d015f8838415207103080a7bc1920a903781240539e0c9054813c092029f106282a40e2045014fb830415207702080a7c41820a90388104053de0c105481bc082029e106082a40c2041014e6830415204d02080a7241820a90248104053820b5054810406a029c705682a408e02d014f8832414e071024809fc41820a7038810404f960c1053812c082027f107082940e2061012f8830414a0710208097841820a5030810404b920c10528124082025c1054825408202900ae0829412a0410128057fe07e8083f41c20c18083f41e20c18083fc1fa0c18083fc1fa0e18083fc1fa0f1,0x1190114710fe10b5106c10230fda0f910f480eff0eb60e6d0e240ddb0d920d490d000cb70c6e0c250bdc0b930b4a0b010ab80a6f0a2609dd0994094b090208b90870082707de0795074c070306ba0671062805df0596054d050404bb0472042903e00397034e030502bc0273022a01e10198014f010600f000c00090006000300000))) else (if page < 14 then (if page < 13 then (0x2d806c023ae017008eb0058023a8014008ff813007e00c7802600e0018d604c0158031a809802a00633813004e00c6602600980189802180630013004000c5b026006c018ae04c00b8031580980160062a013002800c4c008c031fc07e009f801c0027ac056009e701380279804c009c9810f00080013b601b004eb805c013ac016004ea005001393011d1804e3009cc0060027fc07e005f801c0017ac056005ea01500179c04e005e6013001716043b601b002eb805c00bac016002ea005000b8b011c600b9800c002e2c027e20e106981c40c2053f107083340e2061026fb83c41920770388127c41c20c90388184093de0e106481bc0c2049e106b83240c2057024f8835419207102a8127841aa0c90308154093e20d306481c40a6049f106783240e204f024f883341920710268127c41960c9038812c093a60cb064814c096049f107083040e2061020f8837c18207102f8107c419a0c10388134083e20cb06081c4096041,0xb3a0b180af60ad40ab20a830a540a2509f609c7099809760947091808e908ba088b086908470825080307e107bf07aa0788076607440722070006eb06d606c306a1067f065d063b061905f705d505c0059e057c055a05380523051004ee04d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x6b03380ac04ed4067015009dfc0cc03f0133c01980700266b03300ac04cd406601500999c0cc0270133f80fc043f0038010f3809c043cc026010ff818007e0207803000e0040d60600158081a80c002a01033818004e020660300098040c00218103f816c07e01b7802d80e0036d605b015806da80b602a00db3816c04e01b6602d8098036b602180db0016c04001b7f02b80fc02ef005701c005dac0ae02b00bb5015c0540176702b809c02ecc057013005d5c0430176002b808002eb605700d805dfc0ac03f00b3c01580700166b02b00ac02cd405601500599c0ac02700b33015804c01656010c059800ac02000b2d81580360165702b005c02cfe05401f8051e00a803800a3581500560146a02a00a8028ce0540138051980a802600a2a0086028c005401000516c0a801b00a2b815002e0145602a0058028fe03f008fc00e0023d6051815b580ac023ce027008f30098023c0020008ed8146036,0xae30ab40a850a560a2709f809c9099a097809560934091208e308b408850856082707f807d607a707780749071a06eb06bc069a066b063c060d05de05af05800551052f050004d104a204730444041503e603b7039503660337030802d902aa027b024c021d01ee01cc019d016e013f011000ee00cc00aa00880066004400220000)) else (if page < 15 then (0x14c0279804ee013a804ec406342021c4043880361006e200f8401fe00d8f007cf017803e7807c01f7807c01f3c01e007bc01e0078d006cd01680366807401b6807401b3401a005b401a005e803400b2c0175802fc017a00b8e027003c700b801e3803c00f3803c00f1404a0058a015002c5006801650068016a00d002d1808e1c00f0a005860078c00f3003d801e180163002cc00b6005e005e2c703e046efc9c63bc48611bf45e7b4c593fe07801f80e1fc0d603f015bc01ac07002b7f03500fc054f006a01c00a9ac0d402b0153f819c07e0277803380e004e,0x6cd06b906a606940682066d065806450632061f060c05f905e805d305b20591057105500530051b04fa04d904b9049804780459044504320421041003ef03ce03ad038d036c034b032a030a02eb02d602c102ac0298028502730262024e023b02290218020801f001d801c001a8019001780149011a00eb00bc008d005e002f0000) else (0xce047013f7033809fb819c08fbc0ce027de067023f7037819f6819404bb40ca045f3039f581af9c0cfca065e6023e6043d6023ca023ca043b6053025df02d812fd81740b7740b604bba05b029df02e816f081440934c0872c0871c08714087ec076033ec06602bfc07602bf407602bfc07a03be2041018f101880a6080c4053c406202d82031016e202d014f101880be080c405f880bc053880bc05b5808e7011ca023c2041010e101080770808403f7c07e01fbe01f007fe01f007fe01f00bfc02e00fdb02ddd80ee7c03f3a01db603bb6013b601fec03fd8077e01d,0x6e406c306a206810660063f061e05fd05dc05c705b2059d058805740560054c05380524050304e204c104a0047f045e043d04290415040103ed03cc03ac038c036c034c032b030a02e902c802a70287026602450225020501f201df01cc01ab018a016901480127010700e700c800b3009e008900740060004c0038002500120000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x1a6093b3049cb824e54127a00b00500238118088d1058e88286c4143a2089b1044e88236c411b4208d8d044e8823ec411f4208f8f044c782373c15e08fcf04f823ebc13e08fcf047821ebc11e0879f047821f3415a08dcd04e8236b413a08dcd0468216b411a0859d04682172c1175608b8f045c6822f24132089c904482166411208599044821f1c14e087c704b821e9c12e087c7047821e9c11e08797047821e9412a085c504682165411a085a3043c9821e2c10f4608593042c582161c10bdc0e6033ee073029f5039814f5812c057bc0d602bde06b025ed03580af681ac097bc0da06b,0x725071006fb06e606d106880673065e06490634061f060a05f505e005cb05b605a1058c057705620540051e04fc04da04b80496047404520430040e03ec03ca03b503a0038b037603540332031002ee02cc02aa0288026602440222020001de01bc01a70192017d01680153013e0129010800e700c600a500840063004200210000) else (0x3cc1cfd60e7e5051f98397ac1cbce0e5fb06d832fec1b60d3db069832f7c1b60cbdf06d834f741b60cbdd06d834fc41c20d1f10688327841a20c9f10688337841a20cdd10668327c41a20cfe1068833f4419e0c9d10678337ec17e0bbbf05d82aef41760abbd05d82cfc41820b1f105882a7041620a9f105882b7041620adb105682a7c41620afc105882bec415e0a9b105782b6ac147c20c1050f08284133820a104ce0828413b4209d04ce0828413f4209f04cef827c11fbe09f04bdf827c12f3e097047ee827411bba09d04ade827412b3a095046ed02e813c09c049022b6c1177608bdb04fdd827e7c117b609dbb04ece822e7c13b26013,0x7ca07b507a0078b07760761074c072a070806e606c406a20680065e063c061a05f805d605b405920570054e052c050a04e804c604a404820460043e041c03fa03d803b6039403720350032e031902f702d502b30291026f024d022b020901e701c501a30181015f013d011b00d200bd00a80093007e00690054003f002a00150000)) else (if page < 19 then (0x7682d014a0a204200b4049700b405002701320960440210030014fd07883041780b80500103c41700a905302200d2028f107382e01520a604400a3fc1fa0fb073039010f0007f83041700b70580280081fe0b805b82c814c09601b6c03541700b504c8258110018a80430210051300860420062d810c08401b6a02700e805c02c015408803c010007402800cb805a829414009904b022006a018ec06e03401880c00460130081d00b805482981420880145b028810c08401b6c03541820b50500264110018ff078830414602e9b02d812e07602b80f80700370137d02f81780bb05902abfc1e20ec0740340160070fd07883b81d00d005801c2500a803400e006a0300148017fc1ec0db06c035c1aa09602b4001fe0fa07b036c1ae0be03f6802c014008c044003e580ac03600f006a03001680a4019b00b7050026412808800c4a015006801c00c005e029003ec02dc1520a004c8258031fe0ee06b834019e0c9047013bf41d80d5068033418808c0265c01e008003881a00a004d01800b7901a80cc064021008802400a0030013a01820b00548298148099b803f41820a304001c40d002cec06e03341920c40460133b014608f0164a00d003801b80d406002f01680a40117c0b805181e40ee057f306982cfec1e60d3f7079834fd41e60b3f5079834fdc1ea0f3eb06582afec1d60cbef075832fec1de0ebf7073829fbc1ce0a7e9073829fa41ce0c7f7074839fbc1d20e7e50628297d41ca0a5f50728317a41ca0a5f50748397cc1d7ce0a3,0x116b1115109810420fec0f960f4d0ee90e930e300e010dd20da30d0c0c9c0c390be30ba70b440b080a970a4e09f809a2093e08db0877082e07bd0767070306ad064a05e7057604fa04a4044003ea03bb033d02f402d202b0028e026c024a0228020601e401c201a0017e015c013a011800f600d400b20090006e004c002a00150000) else (0x17807c01e40ec07303401600700359401e409203801b80d406002f01680a4011600a7038019c06102f01600a004f026811808a0200075e026c0f805b01e40ec06802c00f807a03801b80d404d0007e83e81e20db06682f00f96f8b2609e04e01840436f8b2609e04e00780397807c03d40f20760340160070035fd07882f01600ad051823252050018008001c00c0045a02a00e806801e00e006a0300148090028008d604302100ad5c08604200bbc010c08403867021810804ec0054829c10804001b7c03c01d20e4064031c0d1fe0f407603701820bc05401f0051fe0d806b834818c09602b7e83e01e20dc06a034019a0c105e02d011807c03a0132f00f804001e40d005802b810406f0007e83e81d80dc03e01e40ea035ec06682f01600ad05200b3f419a0bc05802b414802cff07703041600af053021c05de00ac04001c40d806802800f006002d01200335016809c04a82100290007e83e81e80f106a83340f99e0c905302581100870036a0218108054cc0430210099980ae03881bc09e04cfd07c03d01e00e006e030015a0ab05282000f9fe0f106f034019e0c6047013bf41f00f407803b01c00dc06002f010007cd7067829812c08e044021c00da00cd05682a414008e0444001fa0f407603701800bd05a02b013807c01e70035010007403081700b00550280110040014fd06a834019a0c904601b40bb6c09603b015807c038019009803c01800b404800c8003f41e80ec05e02ac13c09c04902280f99a0c905802b414008e044600218108040ac04302100593303901a80cc064021008a000fd06082e016a0b0050010407ffe0da06082fc1380920454001fe0fd07a03b01cc0e406e021c0f9fc0de068031811c07103780bffc1820bc05c02c0140040d00580280116088fd07083041700b50580102980cc05401b00b805002200a0019fa0f107682d014a0a2042009338180071037810005f1e08702700bb041680a904e026412c08804200600291703901a80cc064021008b8419209904b0250110018fd07883b01d00d005802040f2061ff07703041600af053023805d620a902000ba000ff07e83b01cc0e406e02f010e07c,0x18a5183417a916f7164515e11595154914d81482142b139413651336130712d8128f123911c9117310c210510fe00f8a0f340ed10e3a0df10d8d0d370d080cd90c900bf90b960b0c0aa90a5309bb092408c1081c0791073b070c06dd0686061505bf054104de0488044c03f60385032202d902aa022d01d60180011000ad007e0000))) else (if page < 22 then (if page < 21 then (0x7f83f41e20ee07402c015a070ee06f033c1940c60274001fe0fa077036c1ae0be03f7f83f41b60d706a832a000f1076033c1600af0386901c80b40540298108044012005001800953021008802400a0030013401820af04f82301119e0cd058028013a08e0447603a81780ba05802b815a0a4051023011402fc9462105d00eb7019a0bc05002741290007e83e81d80dc05a81f3b01b80c406002c4098040fd07d83d41a00cd06202300997807c02000f206802c015406a029b803c010007103581a00a0030d806a82e01400990440214031b80c1056828013a09400e5a02100e804401e00e00480140060027203501980c805a02100e804401e00e0048015820b103800a2580ac03600f005a02a0124001fe0f3077036c1ae07eed07402f81600af05682a414c08701700a3fc1fa0f107703401600ad0387f838417c0a004f826410e01ec105f828810c08403c81dc0af520a50510218108035012f202d01580a50430213901680ac0528288108035016db023410c04c01b6d03041740a1049022a520c803401600a00490230022f00f803c81c40d006102b80e006f6007f837c19e08003081600a0020d505c02801320960440062f00ff07b835c1000790340160071fa0ec06d834019e0cd0460133180cc056027011c084022009002800c004a3810804401200500180097906401a00b00500248110011f00f004001e40e807103601a00b005001c00c3e015008003c81d00d005801c00c00520260044a41f008003c81d00d005801c52019006803081540a004d02480233019006c03401700b0050026812408800c0044a41f007903b01d00d005801c7f835c17c0a004f825811c01eff06782f814009f04b023803d3405a01d00e603c01c00dc06a024fd06d030417a09e049022b901980c804201780b4056022009002800c004bc03e010007903401840ae03801bf8828c08203f01bff83dc14607903bfe83740c205da001e40c204101f00f00536007002000c205e02e0163fc1ae0c105c028c06d2c05601b00d603501800bc05a00c9602b00d803501800b405400c9602b00ea06c01a80c005a0150064001820bb05c02c0140040,0x188b182817df177b173216db165115fa15b1155b14c41492144913f2139c133912c81264120111ab112f1099106a10130fbc0f320ecf0e6c0e090db30d6a0d070ccb0c820c1e0bad0b3c0ae60a750a120988093108cd0836079f073b06ca063305cf056c05090498044203ac033b02ff02c30294023d01e6019d012c00c800570000) else (0x17e8ba20ac0166ee36283680b5b1c1b405ad8e0d602b6c634e83500a9a7c1a8054d8c69d067013b4f833809d9dc19804ced60fe03f714376eee363eec362ec634fec434ee9e33be9c33ae4c312e4a311e222fde202fce102f4df82e8da42bec0a1f1e1c2d3b48110008ad00860420018009fe0f106082f01700af0506a02d0138095042015406bd80c105a82c015a0a904600b292050018008001c00c0045040a00300100038018008ff07b02e016e0a604b00fc06d0007f83c41d80cf05801c3100c80540260114084022009002800c004a281080440120050018009e20c905c02a414c028ff07883b01d00c905801c2000ff07883b01a00b003801be800c004001040700350168083901680a80528288108035014ff83c41820b704c8102f00f804001e40d005801e80e006a015cf05f02c015e0a604701bc05d2805401c40920380148092580ac036013407803501800b4053fe0ee06d02c015e0a604e024811c08a0174a015006801c00d405a0290045000f207703a818408203701a80a404e025bd81c80d40660320108045f40f205f02f01760b605a02a814409201976037019a0ca06201329009904481a00b0050024811a000fd06082f81700ad05055c19006802c01400920460045c01e008003881b80d0050017ff83f41ba0d506082fc12408aab03580ec06102c015c09e04900b53819c06e02f014009e046017ff83c41d00e105802bc0e10007f83f41e20e806082f015e0700204b815c07102780f805e0268003f41e80ec06e030415a07c,0x118911571125110010db10a910841052102d10080fe30fcb0fb30f9b0f830f6b0f530f3b0f230f0b0ef30edb0ec30eab0e930e7b0e640e400e010dab0d550cf20c9b0c440be10b8a0b000aa90a600a0a09a6094208df0896081807b5075e06ed066305ff0574051d0493044a03e6038f032b02c7026401f3018f013900bb00640000)) else (if page < 23 then (0x4a41c807403601a00ca0440124a41b407a02f01700b605202552417407a01f00f00760320155c413c05e01f008003e0160074e01700a003c018008003a01400700300110c05002300c004c02000b0038018008003c20140088030012008002800e006002000b7102800c004000e00600225a050018008001c00c0045840a00300100038018008bc8140060020007003001149043011804c016007002000f2f043011804c016007002000f29043011804c016007002000f79043011804c016007002000f710420110048014006002000b490420110048014006002000b2d0420110048014006002000b290420110048014006002000b610420110048014006002000b4f0420110048014006002000b790420110048014006002000b550420110048014006002000b410420110048014006002000b0d08160d00287c43b90620113b81c782e0071c70d941600308bc43506e01736419d82a805517c1bc05ece861e0a40500090041650ad209804900600255f012408a009002ac915a4124012ad008a04200280095a0114086005001ba083c81e007203876a3a083c80e5d0c1e4072e860f003870307503981c806a0330193a11c5c1d40e6035019ba01c541d40e6035019ba11c0c1d40e40350193a01c5c1d406ae2c6ed072019327188c1740b601d00db2618841740b601d00db1d189416c036c205fb05700baf416f41500a2014008af31744150028ba05a5051027804401ebd05bf051008af316f4144022ba05a7051008ade169c13c01eb7859304e0072d315f413801cb2457d04c006327189417403ac9862305d00eb08179c15802c,0x1287122311bf115b10f7106d0fe30f590f020eab0e540dfd0d990d350cd10c6d0c090ba50b410add0a790a1509b1094d08e908b708860855082407f207c1079c0751070506c606940655061605d705a50580055b050204b6046a041e03ec03ba036e032202f002be0272024001f401c20190015e012c00fa00c80096006400320000) else (0x8003f41820be05d82c0140040ce05f82b811e08a043003a500a803400e006e030014801e980cc02e01400880430064a015006801c00c0052023d88675d706482e0140099044021c0319e0cb06082fc15e0ac04e024811a08a0426b832415e0a904c821f5c18c0a604f822010e006fd07a036c1b00d706a83100a96f0b2609e04e4b815c07102780f806e02f014fe830417c0b805802800810006082f016e0b00500103601ae0c105b8264110018d506482e014009904a02200317807c02000f206802c0154082035b0821009a0440120050010005ae043021009e00ffd07602d41600ad0548230059fa0e106e82e813c0920457703901a80c8047021008802400a0030013fc1fa0dd06d03341820bf049022a9006802c015c0a004f02481100112805401a008203701780a4011820a304c80a25c10801800bff021810807ea704200a004f520a7042009ff41da06d8e03901a80cc064027010805c02200f003c014006bb81c80d406603201080456f03901a80cc064021008ada07203501980c804201157c0e406a0330190084022ae81c80d406603201080454703901a80cc064021008a8a07203501980c80420114fc0e406a03301900840229581c80d406603201080452703901a80cc064021008a380b404e01d00b803c01c009003c014006b6816807401e00e00480155d02d00e803c01c009002a8e05a01d00780380120055140b403a00f007002400a8e027010805c02200f004801e00a0030012da08e02700b803c00f005001ade08e02700b803c00f005001a300980420160088038012006802800c004b6823009802c00e0034014004bb810804401200500180096f021008802400a0030012da042011004801400600252c084022009002800c0049e8108044012005001800933021008802400a003001256042011004801400600249c084022009002800c004bc83c80f407603a01cc0a40329483980ec06e034019c08c026a483900e806c0340194088024,0x1688162415ce156a151314bc14a4144113b7136e131812b51283121f11c91172111c10b910480fe40fa80f450eef0e660df60d850d210cf20cc30c940c650c360c140b700b190ac20a6b0a1409bd0966090f08b80861080a0780072906d2067b0624059a053604d2044803e4038d033602df0288023101da0183012c00c800640000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x14c096047022010e057024811c00dfe0f107603a01820b005781c2c98330099b1cbcc59306d0288138022e006402000d006102c015c0a004f02480800116c08603b011807c03801b809802c00e004001e000c105f02d41600a00204001fe0c105e02bc140040a704200dc04f0007f83681820bc058028013809204501025c0ae03700ec06603001780a801d0007f83c41d00d005801bc09e02f8003fc1820b705482800819008403401600aa05002480d405a014006002000b9008403401600a0049022009002800c0040016f00f804001e40e605802b80e006bc20cf058026411c08c0447403041700a90520220051e20c905c02a414808801452019006802c0140092015002d2019006802c015c0a0049003fe83b01d60db068033418804cee06d834019e0c6047013bb01b60d0066831011804c9402a00d003501800a404c008e060e607201c80d40660324a015006801b80d405e029004548224031fa0e1066831015a04c8003681820bc05782801380920450103b81a00be05802bc14008c04380bb401600a7050023010fdc0de06b834019e0870274001e20ee07603a00e1fe0f1074033c182070a0020008203e01c00d406001d9702b80dc03e01800bc052007f406c035418809302a4001fa0f407602fc1780bb03e6b832416e0af044021eb402280140060027302d815c0a8053828805e0299602b00e204d01e00c005a024e905b02a014e0a204300dc0530006082e016e0af050010325164c1740a204e008bb81bc0d0067832411c0870276c030416e0b104c821c0312c05601b00d603001780b404800cd805b82a41400990438063b01b80d0066832410a04ca603300e205c028013408802dec06e03541a00c906002300980409402b414a08503400e006002900459204902281080120050013b01780b0056822c0590007e83681820be058028013c0920450103c01b00b8050025811007000c6b030417205601b0063041720b70140062e01600a9053022006a02d0140096580ac03881b007803501680a4019980ac04e0234114084bcc5a7051027804401e,0x17c1175116ee16c9167015d9154214eb1494146513da136912f812a111fd116610f5109f10490ff30f8f0f2b0ec80e720e1c0db80d5f0cfb0cd90c900c120ba20b590b030ab90a700a0c09a8095f08fb08b20873081007ac074906f206a6064305ed057c052604d0046c03fc038b033202e9025e01fb01b2017601060095004c0000) else (0x6002dc15e0a404c81000510007f83d81dc0be055827813809204501fac983500a96f0afa0db0308086de15f413c09c0308087b01a00cd06203041740a10490228099b00d705002641280880438062000fd07a03b01b80bb03e7403601a00c9063022008b2e05701c80dc066032010807c03001780b404c0220090028009d00b705802a41480880145e01f00f504001e40d005802080d6f00f807a82000f206802c00e006b4e06701b80d605e027813408dd80bc05a82c015a0850167e83c41dc0d005801e40d2049c605b82a412c08e044021c00dec0de06b835418c09602b78833c17c0af05300bbbc17e0b6053828810c0269a02d00f205501e00e006a024002f0307801c20009e04902080f807803801800bc04000c0046b02d812e092047805ac205002680b405202000700238b83c00e4070035019b781b60cf066831811c04e8003fc1ec0ee06f036c19e0c603f013a920e603b01a00ce04f02300bc04d5606b01d80b0057027811806e01fe8471707981a80cd5406a01700b0055029011006bac0c803b01a00c205802b813c0920160044a00f204901b80bc0520249602b0078030012002e5c0ae03580f806002f013003a680b403a00f0070024011eb02d815c097017005ec00e004001840b00570278083741a80b404a8248108014d405e829412a09200a7f83bc1be0b805b829812c036b805802a414808803c81a4093980bd056023411408400650409e04901800bc04000c004500180079030810407c0380187f83f41f609e04e02481159804c018f482d01500a5051021006a029d706a8280132094044021c031ac0cc0278130092047ef076030417e0b905802bc15a0a40166882e016809c04c825810803500c0016e014009904b022006a01800a8016000ef06082f01600af0558280081fa0f106082c015a0a404600b2000fd07d03b01aa0bc03e5e01f00d606602d81000790340160098041f306e03601aa0c404a0153fc1e20c105c02bc140040fd07883041700ad0500103d81bc0d7069029c10e0568003fc1fa0ef076037017e0bc03e7f833c1820b0057829811c02e,0x17ff17a9171e16f916ba166e15f1158e153714e1141513bf134e12dd1279122311c0115d110710be10680ff70fd20f3b0ef20e8e0e420dec0d6e0cfd0c8c0c4d0be90b5f0b080abe0a5a0a0309ba0956090008b7085407f1079b073706d3067d065b05f80595054c04cf045203e20371030e02b7022c01d60180012a00d400630000)) else (if page < 27 then (0x5e01f007903a01a00b005701c00df04172099043021006d29030814006002d00e8038011fa0d505e028013a0990460073781ae0be050027c13208eff07e83ec1be0d704e02481152805401e40d003701780a4011c80d4066026812408a0420110048014006f406d83601aa0c404a0153d01b00d506202f413a0548003841bc0dc06a8340140099a0821009a0440120050010005a081840ae03e01b807c01d4609903c81a4093e20a304c81e40d2049fd058028c11802cec06e033c19a0c40460133f41ba0d506082f413c0920457f83041600a303780baf00f804001e40ec06102480e00532e057021810806e02780f806e030014cb81fe0f1077828c10c08401f00dc060029a4026411206802c01400896007f837c19e08604202000b00500105c01fe0ef06782000e206802800c3f41d80d006783341820bd049023c11808a0267602d014409504302100aa04cdd05a025410805500a4b815c03b01b80c005e02d013003b901a80cc06402100cc0140060025f82e014e0a004c825011008400c7c03c01800810308103c41ca0b805802b41520880145e01fe0f807b835c1800740340160080035ea05702ac14408a01d80bffc1fa0f106782c015a070ae05602a00635c0ac01880a7f41e00c005400c7c41de0a803f0104063e00c002080c6d010807902a811007803801a8090018008002f0035010007903081600aa050026812406a02000a568045021809e049023802a680b705a01dc07803801b80d4048014f0058029814807003480a3fc1fa0f6077037817c07ef606f03601ae0d506302e813809904902280ad48078034419007003401600ae050024802000b6a0ad054829813208801475832c1600af053023805de00ee05f02c015208703800bbfc1600af05502a411c0870175201e00c8063821c0e00580280124088008a403f41e00d006402b40e006802c0140010005f006482e415e0a904c821c0f20770386402100d0058024811006202400a00172010806802c0154092035018809000bb40ba050826412408aff05802bc1540a604700bb700f805d02d015009803a00f007002400af0063821c0e0047fd07883a01a00cd05802040e19dc1b403b,0x18e31872182917c51762170c16a9164515bc1566151014ac144813f113b5136c133012da1277122e11bd113f10b4105d0fdf0f6e0ed70e740e2b0dba0d4b0cdb0c920c2f0ba40b4e0af80ac90a9a0a5e0a1509e6094f08ab085207d4077e0728069105f905a3054d04ea048703fc036402e7026a01ed01a4014e00c4008800250000) else (0x5240c205002080a401c00c0045240aa04401a80a4018008002ff02dc15209904701f80920470037f023c10e07e03881bff81700b005202200fc0790348126c915f41c20d505c026412c08800c7f029813209604702200fc049023801b5c14c099047022010e0470037f030417e0b603f00fe900fe07883440fc06802c014001000584028011005e02d012008002800e0040016500a803c81240820290120022000c105e02d41600990207f03b81600aa05302380fc02efe06782c014008804201f801b6007002000c205c02c00c6500a803c81a006a0300148017b51c0e900c8034016009e049003e8033c1940c604701840be057ef05d02b81560a204500abfc1fa0c105e02e016e0b00504a01e00a803801a008203801a8017f41b00d50690310128054ff07e83041780b00578280081e00e805c02c014c08803800a3c01520a704381c008203fad00c605b82bc13208a044002800de00e004001c40dc06803081780b0050007dc01fa0ed06682000e206802800c3d81dc0e706482a410fac08603c81d80bc057024809802c00e004001f000800060025e01f00f006001e40d006102b8100070037c805401a00b004902200e0052024007e002a414a04001a8097f41e20ec0740384160070f606f035c1aa0c904b021c0ade80dc06b835418809402a7c032010007903a01a00b00500248110070008ff07582f81600af056823805dbe0a39482100aa04d01a8090018008002fe83c414604d006d3819c06e02f015c09e0490075c028c063fe0b0051823805dc20c1054828c132061cd054828c0da02cd806a82d41520a004c8062820fd07882a014606803080e006a029f105180f406bd80bc05682a814802ca0030014608001c00dc06a0300105c415006801a80c00520260047f83d814609903b80fc06dfe0fd06d030414609e04e5181025006801c00d405a0290130023d81bc0d706a833c19209602b6601b00b8050026811006002000700300115005002680e006a03001680a404c0200070022000fd07883a019a0b00387f83f41be0cf06082f412408a,0x17a3173f16db166b162215b2153f14c2145f14161398130e12aa125311f0118d113610d210ba106310000faa0f470ed60e800e1d0dba0d640cf10c670bf60bad0b160ae70a5c09df0996094008dd088707f0078d0778070706cb06670645060905c00584052e04b00481043803c70363030d02b702a2023e01db015100ba00630000))) else (if page < 30 then (if page < 29 then (0x7f837c1ae0c002701033012408a043013000d7906402a00d00580280124070030014802000b900a803401600a004901c00c00520150040016900d7063821c0d0058028012401179028013c05e0290100030011580a803601a007803801680a404800c0045e40a004d01680a404000e0047b03b81d00e7063029a5807203601a80cc06401e00e806002e016808802a00c00500172683580add00b805802bc1520a2049022810e028a401e40b0050024811808802900467832416e0a604c822010e006b260ac051027005802200f0072c983681740a204f027008402200f0073401820b0051026412408e046022ad382a014405a01d00a004401eb4e0db0540288074028011007a900c805401a00b005002300a001164c1500a204e00ec051d80d5068033419408c02677035c1a00cf065023809d88cafa0ba05402880b403a014007803964c1500a204f027007402800e5840a0030010002c01144093045016807401e00e7903901a80d2049021008802400a003001264112028f106881380995007203501980c805a01d00a003c01ca4814009e03001780800180088003fc1f40f605f01f80c205f027c001fe0fd06082dc16a040ff07e830416e0b50580283fc1e20c105802bc14c08e0174001fe0c105e02dc1600a902053819c06102d814009e04d023003ae00f004001c40dc06c0347e83c41820b505482800816004001840bc05c02c01400830007f83c41d80e806782c2500a8034010406e029003f601f00e407003681a80cc06402100b0045c20d505a82a4132018a403200b00500278124088007cc05701b80d805c028013408803e01800bc04c00e0067f837c1b40cf05d027012408aa403c41a206803081540a004d02480226c0b603c815c07c03801b809802d0007f83041700af0500103fc1fa0dd066830417e09204558028c0da03d01afe83c41820a3016430210017f00f00748320151fe0fd06082dc1600ad0500102b010c08401a80a404ba808403a01700b0055022009002800c0040016c00e003c81840b80580280106de15f41b601e00e64a2be82e814403a0110078039fc09904a81f802a005ed4148064021c0f206802a81400920420110048014008,0x190318ba187117d9174216d1166d15e3157f1536146a144513c8135712f4128e120e119e113810d2106110150fbf0f690ee90e830e390de30d5a0d380d090c8c0c280bb70b600b0a0aa70a4309d2097b092508c1086a08130789074006dc062b05c8054a04d90482041f03e303a70385034902e6029d020601a2016300fd00b40000) else (0x1fe0fd07d83e01ea0d406282d014a074ff07e83ec1f00f50720350168074ad20cc0490132b48350124054fd07603a01ca0d506202b4152064fd07603a01ca0d506202900c9fa0d505e028013a0990466302bc152096044021e9210007e83e01d80dc06002000f8079034016008203801a80c0041f00e004001e40d006102c01540a004d02080d6900d7064029813208e044021c0b00500248110010006ee05f02c015e0a9047021c05da80c005b02b810005402781240820380100030011c00d406402b810808003c81840b004f026812408202400a002000bc80b4056029414408401a80170010004f02481040700370178080018008c005602000d804101c00d405a0200060017e010808003c81d00d005802a812407002400a0030010005fd07903c41da0e60517002000c205802b814009e0300178080018008ff077035c1a00cf043813aa814807f83c41ae0d404c821c0e807103401600ac05502801240880140047f83f41e20ef076035419a0a204601f0099c00d406002000f206102c014009a04402000d4040014a484001fe0fd07883a019c0cc03801780b8050027813408c0440070032000ff07883b01d0070037eb8300140088043810006a01800ad501a80c003c81840b004d024810006a005ff07e83c41d00cf05801c37715f414405a02100e804401e00e56809403a01700b0054829014409204502200d00380180090015d00d706a83341920a2049022810fae0d506482bc15a0a9051026412408ae606b03381900c7024ff83c81e20ef072028a000fd07883b01c80dc06802f01600a203e01c3fc1ee0ea07202dc145d40da067032c11405b027ff83f41f60e6072028b6819c0cc065822809e04dea06d033019608a02d813777164c14404201159505101080459d8c9a042ce864b0216763258300084040c9e042e805c02c01520a6052028812408ada067033019608a0257503681980cb045012ba81b40ce0658228095d40ce066032c11404af206d03581a60920297903681a80d3049014b681ac0d406982480a5c80d40640314108044f207503981c80a2a2049022810c084ea06d03381980cb04573035819c0c8063811b9819c0c8063821808dcc0d6064031c10c046e4066032018a0840226701b80d005e02c014009e049023011001c008,0x1a1d19a0193018fe18cc185c17f917a3175a168115ea153814d51431135912f6126c11e2112410db10440fee0efb0e710dc00cda0c830c130b880b320abf09f10981090408bb087207da0791073b06f2069c0646060705d505b0058b054c053404c4047b043203e903a00357030e02c5027c0240020401bb0172012900e000970000)) else (if page < 31 then (0x5e415008403c81a00880350148050010005c805402100d005802a814009203801a80a4010005c805401c40d005802801240880380148090011dc07e03c81d40e006f0350198084035017008a5210007e83e81f00ec06a82000f807903401840b005002680e006a020f806c030015008704202000f2068030816009a04902000e006a0290108060011f00d806002e41680a8050026412808801c0063f41e20ed07483541980a805102100d006102c014009a04902200e006a02d0148090018008002d201aa0cd06403140d00580280124011da82900fd07d83b01cc0e406a833419009904381e40d005802801300920420110048014008fe05f81f808203f8003f41f40f807883b01aa0cd06401f00f2068030816009204101c00d4010005b003f41ba0cd03c81840b0050020c001fa0fa07c03b019a0bc03e01e40d006102c0140082035d4066021c098049022fe83c41da0c0043820009804101c00d404164c1fe0fd07d82a01380870144001fa0fa07c03b01aa0c003e01e40d006102c014009a04101c00d40616007e83741aa08003081600a004d0107f83c41de0d402a00baf00f806b02d815808003c81a00c20380165801fa0dd06a81e40c205c02c0140083f00f707903981ac0b603cea83401700b0050026411808804380626010e04200c0012000fd07d03d01aa0cc056023411408403e0032f00ff07e83e81f00f1072035419a0b005101f00f20680308160070035ff07e83e81e20e406a83341600a203e01c3181800a904c8238110087042010006c006c605b829813208e044021c00dae0d505c028013208700c6b032012e08403b01a00c205802b813c0920180046a82dc1520a004c822010e018a4035c14c096047022010e06802c01400920080035e01f00d404382000f206802c00d4052004f806002a010808003c816009a04902080e006a029010002000bbc0be050027c13208e043807af20c803401600aa050024802000b9c0c803701a00c205802b813c09200e00466021c098004a483e018008404001e40d005802201040700350180080018008002d001800b605702b010004101c00d4060020f106882e0132096044021c0f206102c013409204101a8060009a00cd05c02c014a0a004c825812408e044021006a018002e002e014009604402100f206102c013409204001a8090030008002fc030015008003c81600a004902080e006a030014808001c00c0044a42000fd07c03b01b80c004001f00f206802c01040700350180083f41e20ed02600b2c00e0056026410e07903081600ac050027813408202c00c0012920f806002a0100079034016008203801a80a4040008c005402000d004101c00d405a0290100022c20f806002a0100079034016008203801a80a4040008a403fc1e60d706a826412c08703401600ac05002480235010e0540025201e20d103401600a00490220023fc1fa0f207883a01a00b005101c2900ff07e83c41d00d7058026410e08403801a00b00560280124088008e005402000d006102c013c09a04901c00d4060029010002000bd00d506803341920c604c8223fc1dc0b0057829811c03f0177f83f41e20e006702a410007003081600ae04f02681240600200068023f81be07e030817f7715f42c0140070030014409e04e02000c2058028010808203801800880413405a010407603801b80d4048014,0x2623259824f4245d23c622e021e1214a20171f991e701e341d341cc31c041bbb1b311acb19e51967191e1893181517bf17421706166e158814fe1474141113bb131712b4120f118410b910560fe50f5b0f2c0e530dc80cfd0c3f0b670a8f09b6097a08ae07fc077206c0060e05df056e04fe0418034d02ea028701a2016600710000) else (if page < 32 then (0x5c02dc14009904a022010e018d605601e40ee0370166b033815c04902380baa80d403a01700b005502200d400bc80bf05c02d01600ac054828814009c04c821c108035014006000bc80d105c02d01600ac0548288138099043821006a02800c0016e01600a9052025c1100870147c03801a80c805c02d014009c04c822010e08402c015406a0188003fc1fa0fa07883bc1d80db06a82880f90007e83e81d80e506e03540f92906602040d806102801340880300070030011fa0f107682d014a0a204200d4053fa0f106082c013008c01a80940300058003fc1e20ec074033816007003081600ae04f024811001c008ff07e835c1aa0d1065030417c0bd043f503381980cb045013c09bfe0d706882f813e087ff06b82f814009f047021c03dc0c1fe0fd07d03c41de0ec07203541980c105602880f806603201840a004d02200c005a02400666032010206c03401840b004d024811006000e0060023fc1fa0f107403041600a904c821c10804d02000d40500188003fc1fa0fa07c03c41d80e406d83541900b805a02c01580a2050026410e08003e01e40d006102c013409203c01c00d406002900c0022000ff07e83e81f00f107603901b60d506402fc1700b405802b01520a2050026410e08404001f00f206802c014009203c01c00d40500180046602f415808d0450212900d4064021c0d006102c01340920089602b00e204d01e00d406002d014eb033815804902380b2580ac038813407803501800b405200c9483e015808404001e40d806802c011007003501800b404800c0040017f41e20ed07403041680b0054828813208403400f007003501800b405200c0047403901a20c105a02c01580a9051027013208704200d4030005e806082c01520a404c825c10f0007f83f41e20ef07603a01aa0a204c022010e08003e01a00c205802781340920300100060011fa0dd06a833010006c03081600a004d02200800197107c02b010808003c81b00d005802200e006a0300168090018008002c001fe0fd07783b01aa0c105e02c014007c0204001fe0fd07883bc1d80e406e035414407cbc03e0100079039816007003701ac001fa0e806a03441820b405802a4132087042010006a02800c4001fa0fa07a03b01aa0cc06082b00f806c030814009a04401800b404800cff07883041600a904c021c05c0188003a01aa0c105802a41320870420100050018cc05701b00d6050027813408803001780b404c021d505f82e014e0a004c822010e08400c7e83e01e20c005802100fc07c03c81840b004901c00d40300088003fc1e20ec06802c010c08402080c6000fd07d03e01d80cd06001f00f206803081600a004101c00d4061fe0f107603a01920b005481240534908003f41f00ec06a83000f807903401840b005002681040700350187c03200f206803081600aa04d024810406a008b003fc1be0d704001840b00500106002000a004d02080e006a030016808001c008e605b02b814e0a204302100510007f83e81e60ee06f035c0fdfa0ec068033418809d0265802000fd07603541a00cd04c81e40c806102c014009804502080b00440060024001c20dc06c034014006102fff83f41f00f1074830015008704201f80f8079030816009a04902080e006a02900c0023e01a80c0054021c0f2068030816009a04902080e006a0290040012f00f806302b014c099047021c100079034018408e0380165801fe0df056026410e079030816009a049023810405801800276a2b48288124042011004b8115a41440920210088025f00c8060021010007903401600a004d02481040700350180080010005,0x290b28a8285f281627a526cd2602259f24d4244923e5234d22dd22602194211720c1207820151edf1e2e1d701bba19f719ae193018bf187617f817121613154814e513b1130d1227118f110410930fc70ed40e640dcc0d280cab0be00b620a890a190933089c082b0794073106cd06770577051303fa032202630197013e00e50000) else (0x2f010007f83f41f00f406a83381880c105802b013208a04382000f207203401900c2054027813409204202000e006e02c01480880300120050018009fe0fd07c03c41d80e806a83041740b405802b01500a204e024811408404001f80f8079030816009a04902280f007003501800b40520088003fc1f40f605f027c0fc05fff07e83e01e20ec07403541820b605802b01500a204c821c0f206102c013409204401e00e006a0290045241dc0be05802bc15008e04381a006e03501800a4011fe0f107603a01600ac05401a00b0050026812408803c01c00d406002d0148023fc1fa0f107603a01aa0c105e02c013208703e0103fc1fa0f807883b01d00d406082c015009904382100f8079030816009a04902000e006a0290046a021c09a049022de01fe0fd07c03c41d00d406702d81600ae04c821c10808003c81840b004902200f80700350148022000ff07c03c41d80e805b02c01580a804001e40b0055028012408803801a80a4011f00b605702b015008003c81a00b005501c00d4052008b605702b0058029013ff81fe0fd07c03c41d00c105802a013208704201f00f206102c013409204001c00d40500180045e41a80a8050026410e07403401700b005002781240880350140060011ae0c9050026412808804380635c1920a004c825812808800c7302d815c0a80538288108028fd07c03c41d00d406082c015008403c81840b004d02480e006a0280040017f41aa0d105e028013a0998003fc1fa0ea06b835419c0cc06082c013208a043813c09a04000c7f83f41f60c105f827012408a8003fc1e20ec07403041600a803801840b00570248110050008ce054015c0920470145802900ff07883a81b40d0066032015008e04502000d006102c015c09a0490140022c983f41820bd054028805164c1fe0c105f82a014409c04902280510007f83f41ae0d506503041600990438100031fe0f807883a01b00d706a828013208704202000f2068030816009204401c00dc048018006002000b4907c03541500a004c821c10808003c81a00c204401c00dc06a0280120060018008002d801fe0f107402c015e08003801840bc0580280083fc1fa0d706a832817c0ba050026410e018fd07c03c41600a904382100fc07c03c81840b004d024810007003500c0022920fe07c02e0140088043821010007e03c81a00c205702200e006a02400c0030010005,0x1b3e196117ac174815fb1549144a13a61273123710f60fe90f380eef0dbb0cd50c720c0f0bac0aba0a64098b0928085c0813070606ad062d05950455033b0296020c011a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2082 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (4843+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4843 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4843 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4843 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4843 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4843 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4843 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4843 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4843 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4843 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4843 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4843 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4843 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4843 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4843 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4843 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4843 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4843 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4843 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4843 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4843 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4843 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4843 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<4843 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<4843 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<4843 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<4843 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<4843 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<4843 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<4843 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<4843 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<4843 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<4843 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 34, refAt (2048+i.val)<4843 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2082) : refAt i<4843 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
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
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<4843, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2082) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4843, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2082
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69d042982aec14de0c1882c5c400c0e62081d040d836341f4e058702c5819dc0c7e065d034781bc415da06a50457820cc1bba0229038c83ab416760c2f008f81d4c002e080d0273813940d720a9f073980a741b560b5b01d6802b40e12000705f180a64193a0c01836d82aa6051a070c8406c18fc10360731032e820741b1a06f1034782bb41bba0719075682cec185e06a50114819dc115e058703e88203405760987061e821ac1bda014f054f8377c0d7207ad01d480d6c192606ca8406c1a940c7e081b039881974103a0d8d037881a3c15da0ddd038c83ab416760c2f000b81d4c023e0229033b820cc115e058703e88203407520be301f481b6c15520c01014e836ac16b60a1503848001c193a070c8600c1a94154a0c4b028e830f40d960b89843580d9606ca035a8554c1a94153e014f06f68051c0bae051c8406c1a94002e0753035c82a7c0f66014f07e3837b4046a051c82c5c400c103a081b07d381f440b16066b033083d3c0452011f03a98005c101a04e702728138c0cc60a9f03d980614029e0fc700bf8399c05760feb076382a260322066e8406c047c0cc200170405808a40fa20a3d033182034153e098700a783c4a147b0d8d02c380ea4191e053f02a08150c147e0fb906438383c1b9e052301ce8199410d603810536420360cc2001703a98047c04520663054f81ecc053a0b5b0554840e21017075303388202604fe01e900028382a0b17100303988206c1f4e058703e88162c115e0aab0814808a4147a04dd02738139409c60f3b040581f240242011f008d8203405760ec700348192c0cf6062d0354841140d620a7307f0840340d6a028d00fb82024035a014f00a48238c12a604f7027c824a6151206a68404c13941d8e06b1035a807dc0c960d8d02c381f44189606a7027b80ef410a20c7104c28254c0a9a032901938238c0afa0c4f076d805240eda07ef0494806c403c60e3500dd8077a00d30ea30114822bc103a081b06c681f440eb20a9f03d9800541ce6006f003480eb401ca074b03d48373c07d20b3901df80ee4069a0809032781b4c0d760b21060042026115e03ad01f480ee4077e03c106e781ea40e9601ad011481cc4103a0d8d03e8835fc1e1e06c7032681b0c1712013100fb8017410120ce48787c0364053a00290735827e6051a09f88735c39ac0cb206ff05818300616760765056c81c4413da071303cf830021aff014f014e8206c05c204850806839dc1d160beb022a80a041afe09da8406c202c023a011b008f804840f920fa708018162c20520a3d079d8138c09ca04e7026e808a4155608af03988206c0b0e080d0325819ec0c5a06a9062180a741ab2029507da8285405160281035a835c4090a100d05f58057c1d390c438271813941036058703e88310a101b0229041982aac115e0731040e8206c1b1a058703e881d64153e07b3000a839cc053a00d900378099c00d203ad06ac80a540e9607a906e780fa404f60281004f80f04101a0c3b046c8214c04ca0e5f03fa82024058a089707a6824ec111204a1064e811a40a7a077f074b420360f52074b03988206c101a064f036981aec1fc2004f0806824ec14eb0289036b420360e62081b050a80a2c101a06c3080d81b1a101b07a903a5800a4009e00d703bd824ea10170fa708018162c20520a3d079d8138c09ca04e7026e808a4155608af03988206c1b1a058703e88202c05760ec7078781ab40c96067b031681aa4208a06b1073383f84055201b100a78078c201a0c4b035a81a9c051a01f700ef813dc077a0851063880a64101a098502a6809fc0652032702be8313c00920edb03b68005c12520e35053a43c3e1b1a058703e881d64153e0015073980614029e03ad00bd8051c07d20a0f04718254c1e22056f04a0c149c0ab9080b879d8138c09ca04e7011482aac115e0731040d8161c0fa2080b03548250418870c4b0353813dc077a08510638826140a9a0fd10194815e40afa0c4306278120411ca08e3046c81dcc0d6a0c77035842506155606a901148161c0fa2029d00a7828541cce0147035a8411411c60f0f027a8214c0c1e09408405c08a40fa20759054f81ecc002a0fc7073980a74030a00d900378053c00d203ad06ac80a5402fe0e6703a581ea41b9e03e903fd809ec04fa009f03e68202c0782093b03bd819340c9e103380148035a1e77103302718139409ce0229041982aac115e058703e883cec05760ec7081d81aa40d6606b1013f807a4207a03ab01d381534158a1043062581a9c09ee03bd042882a1c12a6057904c2815f411c6082d02408124c060510438763808a4053a014f014c8399c051a0f0f07e5440f604520dcf01f4834d40d4e03c103b2835cc0052018500498053c0306008b00c78399a2077022903e881d64153e07b300c28053c1fd6017b00bf8399c03d2103580c881bf21e7702290555822bc103a081b06c683cec0d660a61081680aa410a20c7100a383f4411c60e5e879dc1d64153e07b3000a83f1c053a0f3a851ec162c1f4e10030814840d4206e03a907d38400c0b161029081a840dc075a05870716808a415560d8d03e8840f4207602bb04c38360c187a0c7d04318238c208606a7035484114147a0d728821c34d409e604f1008e8047c024207c9081b80e84074e03ab01d68161c1c5a0833055581cc4103a081b06c681d64153e00150739801bc029e0cbb018d805ac045e006b00a483bd41d3207a9075d83edc201a07ef024a83af4112a02d9016180cc40ffe0c6f0820c193c1275103b87d38363420060aab02c5840a4206a103701d6840f4074203a701d58161c1c5a0229040e8206c0fa21043027b80ef418fa0851029181eec11be08e3082081aa4208a103b00a4441160d62081b07e5804dc026202e102428403413b60e9f80ae823bc1d3d104387d38363420060aab02c5840a4206a103701d6840f4023a011b008f804840f9203a101d380eac0b0e0e2d011481cc4103a081b069a841040c96067b031681a9c0d5206b10014835cc1452029d013d80a042085) (ReplayFast.packedGroup 3 0xf0f880781c4c11120ad9058cc2b740e2a0ad5058c8382e161a078703c28340615f60ce785818339615ca0c93857083aa215bb0ea3056e82c141a020ea88406c1a440eb20661055581a54115e062b0324808ac0e62081d040d836340b0e07d1040682cec185e001d051684024029a014704718132c099e0eb3064780eb4192607b7011a8183418560fb1014f8339a19270661040d836340b0e0abb028f83d240d3a0fef009883ac4201a06a08516c20240d3d080d8330822bc0456081d040d836340b0e07d1080880fa4201e080d06478128413ba0529014083acc052a04cb0516420360cc2083303e881a7c04fe01e9014a80aac204e))
def a0 : List (Nat × Nat) := [(52,0x10007f83f41f00ea06a83381980c406082d81600ac054026410e08403c81b00c205802a013409204202000e006a02d0148060010004), (434,0xef07602fc1780b005782b411802c), (709,0x3f41f00f107402c010e08403f01f00f206102c013409204001c00d4030008), (1028,0xd404201e40c205802a81340880350120030010005), (1029,0xd404c02100f206102c01340880350120060010005), (1030,0x1fe0fd07c03c41d80e906082c01580a8043821010007c03c81840b004d024811008003801a80a0030008), (1172,0x29c0ce05702b00dc05e028013c08c02c), (1184,0x8003f41f40f306e035417807c), (1276,0x2f013607c02d80f206802c015c07c03d01c00dc06a026), (1302,0x1a80a804201e40c2058026811006a0280120030010005), (1310,0x3fc1fa0f807883b01d00d506082c015a0a804c024811407c02000e006a018), (1338,0x1ac0b603c81dc0ce036), (1348,0x19c098025811c03000f), (1364,0x1fc0d603f01e40ee037), (1390,0x3128368174042), (1420,0xc465a706d02e81500a204f0108050022), (1476,0xef076034417e0bc05802bc15a02c), (1536,0x1fc0d605b01f80f2077), (1569,0x4a01fe0fd07883b41820b0054028010e08404001f80d006102c012408003701a80b0052008), (1609,0x1a78c9a042), (1650,0x1b18c9a042), (1651,0x6c631182e808403a), (1664,0xc460da05d016808403a), (1727,0x4a42000ff07e83e01d40d706a83381980c406082c013208703c81a00b0054028012408003801b80d4030008), (1797,0x188cb785a706d02e813c042), (1845,0x569094835819c0ba051027812406102b01400740300178088018008), (1871,0x34c19c0cc065822809e04d), (1927,0x179cb4e59307f830417e0ba054028813c0920450108050022), (2073,0x13605b00f807003701900bc052016), (2074,0x1a80ce02a012c08e00f), (2077,0xd4067033015008103c81b00c2058026812408803801a80b4052008), (2078,0x8003fc1fa0cc06082f01600ac05402800f206c02e01600a004f026812408804001b80b0052008), (2080,0x2d80e406a0330190084036011002800c004), (2082,0x10007f83f41aa0ce06603041600ac04c821c09a0490238100058018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x704718109c099604cf028f80c0c1d660fef016c828621c53001703a9808ac0b0e07d10405822bc0d660e730273820cc002e0753011582a7c0f66006f00a7836ac16b60fc907338051c000e0abb021381bf40606013106f0c0b840e0901e3800b81d4c04560d8d03e88078c1a7604e5027183784115e0f7103314378609ca0d8d02c38373c07d20d35040682544151a014f02658051a1a77081d040d8161c191e054102a1828fc17c603e501f4820340aae05290295825d4073a04cb07bd83c4a1703014f05524078e002e075301158161c0fa2080b045782aac1b9e03e901e08078c008e07ad040481b1203c70833000b81d4c045600d900a7836ac16b60147036a81b14000e0427001480c0c179202e1006780a340e09002d80ae8162c04561003040e8206c1b1a0fa703e882e0408b208af0555820cc005a04e502718146c0d5201e301d580e9c1fa20e5f0413821440d4e0c4b00a78051c17fe0427078a82b14060501e3827281ab40e62067b03168192c145e04e30273808ac1b1a058703e88373c07d206a706258053c1cce014702048132c03c60f150662c2034151901e383e88373c0d4e0c4b00a78399c053a06ad013f807a40532103d014680a2c0281002d87d3811641556100302c5805741702022b040e8206c1b1a058703e8800b40f1603ab01d481aa40c96067b031682ce416760bff010e8053c03c60d730353813dc10a2098502e282454065204d70627823dc0ee607bb055d8147c0d6208e5046f83f84208a100d035a807dc051a0cc50109807b41cc50bff8115836340b0e0e6700a38238c099604cf0759822740c1a0f48844ec0ea4103a081b06c683f44208a0853072f41e2e155608af040e8206c0b0e0f1306478373c07d202bb03dd81504101a09a102ab81e3405960281052d840ac1451002d87d381164155608af08018162c02ba0b8101158207410360d8d02c383c5404fe01e9001680eac075206a90325819ec0c5a0bff059c813dc077a0851059d817141f9e01cb01548053c037e029906b98000c051e036f073181e3c19f905c5840e8206c11c6051f072f818341fa10459833583d3a005b0f1500f482e041b1a0587045782aac1bce0dcf01f480efc07720bff001681d6c03730c9f01ac400b61e2a01e905ff809fc04560731040e8206c1b1a07d100168072c0552018d00a780554037e0cc1053080a640ef2000303e780aec037207a5000c8006c13a2017b00c081d3410060b91011d406e6101e07cf06c68011c009207ad03d3818bc0d760b39053982e34051a00c5059d81b1c01760711007881e2c0f0a01b905868116406bb0b11002dc2b740e260715058d400b61e2a0bff0419809fc04560731040e8206c0fa20e6700a381f2c084e04cb0267825d4155a055f02ad80d6406ba052d044e81fbc12060ac501a480c0c0e9607a902e280b8416720abb07fd81eb41a76005b06bc8011c189e0c4b000c800b420810d79813f839ac038e029d06608074c05310cf3814a80a7405660de1002342ffe1066027f011581f440d5206a70816835cc057601c700a782aec037e0e6700a383f2c00120427067942e0604560d8d02c381f440eb20a9f000a80614029e0e6700a38238c084e042902658133c12ea0b8102738139409c60e7300bd80eb4141e01e9054683c52170307cb07a7801bc053a07b303ac8207410360d8d02c382e041e960c8f01d680ea41fa20fc9072f8147c109e0bcf87f782862170307cb07a782aac115e0093014e8071c0f660759040e8206c1b1a0587078a809fc03d20a6100df83304053202bb00048074c1576051f0181813dc09f202e1016c818ec0d8e06d7037f81a241672002903b28351c01160e6b01e082ffa02bb058b01158400c0e62081d040d836341f4e058703e8819240cc2062b0457820cc1e1e0b3b061781d4c023e015d02738139409c6051b028881a44003a0a2d05c080eb40a9a0fd107a88397c07a608530428815f40af2069d069b8120400ca06a100a882f3a1703062b040d81cc40c92081d02c381984115e0f0f059d830bc023e0753027281a44003a0a2d02718139c09c20aab034a808ac1b1a07d106e780fa40d260d37040682a340fd604cb00a38288c05520151080482d7c03ce01ed0501828141fb20b81014c8013c009a076101428390a151b04e1076d825d41281080d840e8206c1519015d8801818ac103607310324820741f4e05870330822bc1e1e0b3b061782aac0d2a058b011580574075203e901df8203400460c8f0663c328c16af078d0424835e200470753034c819e40fa2069f0516809fc03d2000500df80094004601cb00e680abc13a2014d04ca80a540532018103fd80aec050a0afd8401838a2101b03a903158206c0e620649040e8161c0cc208af078782cec185e0753055581a540fa2001d051683c4c057605d708048051a02bb100303158206c0e620649040e83e9c0b0e0661045783c3c16760c2f03a982aac0d2a058b0115836340fa2069104068007405760a2d055d81a741e2603ad01d580e841e760afd028f813dc09f20693069b81d9402ba06a10098807dc1d01015d83a9820cc115e0c9d080680b4402ba0b5705b98081c03490afd834e81d4c0d22001d051681a540cc20833040e8206c0c560649059e81a640cf2022b03e88218c11be08e3028b8051c0552018d00a88078c16be0007000083274161206a1058780a34026201f7065f83314162e029900ef82f240e26027b013e8029c15b20adb075382b7c15c6053b02be814f40a7e0541059881f741cba0afd038c8331c14a7022f0029c014c14a50cc7838d81a740d42013100ab81a540e62081b0593823d41d7a0b2b016182f14066200d5066381f0c0696036e83eec079c0fba0180829dc244409ae08f9029d43cee074e03ab02c382aec0d3a0661045782074103603bf01e98268419460f4307f781a840a3e028d047183d04192d0f138457820741036058701f483ee4191e03bf028f8407419450f0f834c819e41b1a0711080882c3c07d20b1701df80ee41e1d) (ReplayFast.packedGroup 2 0xe730756801bc029e0fc90273808dc0e320e6700a382aec11c604cb0267819bc0a3e0eb307a4804cc1fb50bff81d480eb4002e075301158363417fe0e73027383a0217ff0aab01d4808ac0d520bff00a78011c00920d73069b83cee065209cf827b8273a1d030833045780ea4075a001703a98207410360587054f81ecc00de014f05ad83f24028e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2810513400b602ba058b01158400c103a081b06c683e9c0b0e07d1001681c7c0e420723039281d4c002e0b3d00f180eb4074e03a90696838a417fe0663058382a7c0f66) (ReplayFast.packedGroup 0 0x3c5c074c1ae2004f03634078e0b0e08af01f4820341e26078b02ab80aec153e))))
def a1 : List (Nat × Nat) := [(17,0x7e83e01d80d405e02c015a0a804201f00f2068030816009a04902200e006e03501600a0010005), (22,0x7f83f41f00f1058021c10807e03e01e40c2058026812408804001c00d4030008), (41,0x9602b00d806b01e00ec05a024), (45,0xbce0da05d02b808402e), (174,0x7f83f41f00f1058021c10807e03e01e40c2058026812408003801a80a0030008), (220,0xec07482f01680b005682a014408c04200d4058029), (241,0x1fe0fd07c03c41d80d506082f01600a804c821c0f807903401840b004001c00d4052008), (430,0x2de83681740ae051010805c022), (556,0x4c021c030004), (669,0xf807b83a41ac0c805b02a00ec068), (738,0x8003c41dc0ec064830417a0b0056028813208e043821009a049), (965,0xd605701dc0e40660298134092047022810805a02b0110048014006), (1006,0x14c06601840b6053028013408800c), (1030,0x3fc1fa0dd06a830417e087), (1102,0x2000ff07e83541a00cc06082f4160099043821009a0490238100058018), (1255,0x7f83c41820b0057829810e02e), (1321,0x9602b00d604d01e00ec05a024), (1350,0x8003fc1fa0f107683981b80d505e028810e07c), (1406,0x3b00f807203801b40cc0640258108058022), (1451,0x3f41aa0bc056828013a099), (1472,0x52415007102480e0052024), (1511,0x4001fe0fd07d03c41de0ec06a830417a0a204f024811407c), (1535,0x1fe0fd07883a41aa0c105e82c015009904382100f807902c014009a04902201000700350148060010005), (1634,0x10007f83f41e20ed07303541820bf05e028810e07c), (1635,0x3fc1fa0fb06a82f015a0a004f026412408a), (1657,0x1f00e005402000f207403401840b805801c00a4048008), (1693,0x3fc1fa0f807883b01d20d506082f01600a804381f00d0058028012408804001c00a4048008), (1724,0x15a42520f806b035019c0ba051027812407903401840b805802a814008e04401d00e006a0300178088018008), (1776,0x1a809904b821c0ac054), (1927,0x2c984001fe0fd06082c01500a00490228080028), (1929,0xff07e83c41d80d506082f016009904381f00e0040), (1949,0x7f83c41820b0057821c05c027)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22904788053c0126029d03d9811c407520dcf01f483ee4191e09e701e080efc0772054102b8800a415ba0715056a8091c089608e302eb82932048f09e7002780244011e0765012382aec13c5047184b6800540f66075904e28161c115e0d8d05558257c045208f100a78030400de029d03e88281c075a03a70032801ac1f92022f03d482aec13c60a1b05be8238c084e042902678147c13320fb70746811c418690b7d8709805241bb608f70099824ec0c460e8c850dc09ec14350a0784b681ecc138a05870457836341556095f0114823c4029e006f014e8373c07d20fb906478279c077e03b902a0815c415ba0715056a81db4089609ff82658133c1d65044b84b6800a4045207d100a4823dc1d1a08410442820f40c4606290589827ec13c608d90225423de0c8e08f683b6c1d64045e0a0682c5c161c12d608af06c682aac12be096d0114823c4029e00c1003780a740fa2058b03e480484023e011b008e83a8c138a076d027381394134e075903d98005400ca0a0501d6803940f520dcf01f48279c077e03b9002782c140e2a0ad50589827fc11c608390246826641d1a0879043f8374213ff096d0014808a40fa20149047b83a3410820885041e8188c13f609e3061d8236409ea02bb07298285413d109fb84b681ecc0fa2076506ed83614159209f584fa82cea11ef09c50709821e410fe088106e88121413d20c57009c80a3413fe093a83b6c25b41c260d8d02c3838b400aa09e301d680e9c075209a703ac81ecc002a0065003583f240636022f03d482554187a0ef5047183aec02920ddb03f7804cc12760d4503bc802f20b170d8d04b582aac12be08af03e881db40b1508f184b682a7c1ae609a704f38202607520c708403c25ac028e0d5304718109c1332061e83b6c25b412d607d102738139409c609a703ac82a7c030a014f00bd8051c1aa601e90471827141332048d030fc3a340b8b0879043d80c0a0b17096d002a80eb4075209a7027fc1ecc2071005582c3838b413c6096d06e780fa413ce03c103d68312c0052076500498022c15060ecc8016c36341f4e07d1040d820740e62100302c5808ac005a063f032e81a3c0de20aed0352837740e320ead059d830bc023e0753000b801a40872005502728138c1ee206b8821cc1a940c7e081b039881974103a06f1034782bb41bba0719075682cec185e0017033b820cc115e022b01d680e9c07520d2d035c82a7c029e0b5b0733837b4028e000702048109c08420c9d06e880c0c0e1a0827016c804c41cbe0a190381832a402bb08eb066540156005a063f040d81cc40cba081d06c681bc40d1e0aed06ee81c641d5a0b3b06178047c200606a5000b801a41f4e067704578162c0456058703e88379c07ca03e905f1837bc0db60055054f8377c1ae60aa5002481ae40d960033053b8057411c6017782678147c155a0c9880aec1c0c0d96076d033b820cc0de2068f03e88051c1a1e02a900d88001c193a070d0098807dc1e66028d00d4813fc100e0f79014c401a60ea60809038440156002e0753008f819dc1066022b040e8053c1b560b5b07338051c0e120007021381084191e0c9d01818374411e208d1049581c3405b20e9701e8804c40c220a770381400b60b16022b08018207410360d8d07d38161c02ba002d03e480484023e011b07a783c54115e0833003480ea400aa04e102718146c0a22054d02aa815441fa20e5f07a88213c07a60a1902be815e4122208eb026b8109c08dd005587d38400c0b16015d0016801a4075203ab008f81f241e9e0aab008d83c540456081d040d836340b0e07d1002a81aa40c96062d059c82cec036e017104718132c099e097500bb81a9c1896029d07bb83d2c0576025b87e883a0202ef04f704288171202e30d8d01d580ea40c96081d008f8206c0c5a0b39059d806dc02360f1503e483d3c0456058703e8801ec042e014f00a4805d4113a017100bb8096c09ee051f015d80bce0c3e020e812dc207410360d350353827b40ece0765072f81ac4087204f5020781132036f067b03d081e7c1cc5017582c38237c11b21044803dc047c0f920f4f055581aa402360f1501158206c0b0e07d106b981a9c09ee085104c282454065204d70627823dc0ee6076d03dd82aec0a3e06b104728237c1fc210450806805240d6a01b1010e807dc13f5005587d38400c0b16015d0016801a4075203ad008f8046c1e2a07c907a7808ac10360d8d03ac82a7c0f6600150037839cc19760c2b00ba82ce41fa20e8104718145c11ca086301d480eb4002a075903d9808ac153e006f003581ea40b0e0c2b055d839cc045e016b00ba805b41976014f010b806b40756011f03e483d3c1556011b078a804740e62081d040d836340fa20149017983d0409ae0ebd047c823dc1d32100d07a9815f41a46054102a28328c0f1e04bf010981dac0f42007b01b78015404b6013100db4096e0cb206ff05c9804cc04b601a4803dc1ea4035a011f03e4801ec009a01a5037f806de0cae013906b882964036e0b7c87a0c24441226091503c543af61556022b040d836340b0e04d7047c823dc1d32100d07fd83af41ea60c2d03c543a060756081d040d8161c0a3e0e5f0427838a614320ca307f741e2e10660731040e8206c10c605170161815f40e9702d9065140bce0456014f03e880524075203ad0037801ac0f520cbb006080a74074203a701d583d3c115e0731040e8206c077e03bd01e98203419460f4302b083fec0a52028100268135c053200bb073581fac05060d448034c047c0f920f4f041982aac115e011b078a808ac0e620d8d02c381f4407ca0dcf01f480f04101a01e3026e8139c09ca04e3028d82a340fd608ff04898245409960069035481a9c18960029006c8053c029210450429837c4058606b50178c2f241c390069869a8047c0f920f4f04198046c1e2a012103988207410360d8d03e881d64153e0069014e801bc029e08530502805241cbe0df1016181d2c0f5202c5017880bcc1112046d023383a5c0502077f014c8203c0f15) (ReplayFast.packedGroup 2 0x4290265826641db60e8d0293830d20baf096d0014808a40fa20149026b823dc12260e8d042082214107a062304fd811c6089a09e28123c27140b0e08af06c682aac12be096d0114823c4029e029d03e88091c134e03a9060883a3410f2087f06e88109c090a014904f4804c4142a09e30225c0aec1575024784e28161c115e0d8d05558257c12da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11f008d804741d4609c501238138409ce04e5028d81444134e075903d98005400ca0a0501d6803940f520dcf01f48279c077e03b903b682c140e2a0ad505898175c084e) (ReplayFast.packedGroup 0 0x91e115e058703e8825b4045208f1014e801bc029e058b040381f240242))))
def a2 : List (Nat × Nat) := [(22,0x1fa0f807882c010e08403f01f00f206102c013409204001c00d4030008), (42,0xff07e83c41d80e806082f01600a8050021810806802000dc06a008), (52,0xfe06a02100fc079030816009a04401a8090010005), (61,0x12807f83f41f00f107603a41900c105802b015008703c81840b004d024811408003501600a4030008), (174,0x36c1a60cf066831811c04e), (184,0xff07e83e01e20ec07483201820bd05802a010e08403c81840b004d024811408003501600a4030008), (186,0x7f83f41e20d506883041600ac04c821c09a0490238100058018), (187,0x8003c41d80e906803241820bf05c82d01600af05682a014408403800d4058029), (219,0x164c1580a204e0184058021), (291,0x3fc1fa0f807883041600a8051026410c08403e01e40c2058026812408003801b80d4030008), (301,0x1fe0fd07883b01aa0d0066030417a0b0056028813208a04382100f8070), (376,0x4d816c09704201e40ae03e01c00dc04c018), (377,0x5801e20cd04001c40c205c02c014009a020), (540,0x3f81fa0f107483541820bd05802a014408704201f80f2058028012408803801a8060018008), (549,0x10007f83c41d80cf05802040f2061), (568,0x7703401940c6047021810804e), (639,0x3fc1e20ec07402c01580a803401600a004d024811007803801a80b4052008), (738,0x1b00a004c824c110018), (783,0xd8051028013208a0440218108018), (933,0xff07e83ec13809904b8248114087), (950,0x9602b00d604d01a80c005e02d), (965,0x2000ff07e83d81e20e9068831817c0a604e026410e07e), (1027,0x5201e20e9058028814008604201a00b00500248110030008), (1028,0x8003fc1fa0c105782b4140040), (1144,0x9404001fe0fd06082a014008604201e40d004001c00dc06a008), (1274,0x2df15a413c09c0490184042012), (1279,0x3fc1fa0fb07883a41920a2), (1293,0x13405a01e40e603c01c00dc06a024), (1470,0x5e02900fd07c03201880a204c821810807903901a80d006402c01500a004f024810807003701a8088010004), (1812,0x4001fe0fd07883bc1d80d506082f414409e04e024811407c), (1856,0x3fc1fa0f107603541a00c105e82c0144099046021c0f8070), (1952,0x8003fc1fa0f1074839c1a20be04e026410e07e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7650027831aa160b0713040881df41d4600c3004a80314160a07150580833b4163505e1846f8161c153e05e103548147c1ae602bb03dd81a9c1452085107bdc0ca413090ed5846f822bc0b0e0de7062e8128c1aff084b04ec4167608260fa70016810c404520aab0457836340b0e07d102ce8005c1afe08df074980a74029e014702138132c099e042104ba82e4c1e9603ab01d38239c1d9b000704e543a4e11be022902c382a7c154a05e1028f435fe086200170114820cc155608af040e8206c1b1a058703e881b44147601c7014e8053c028e08e302138133c1afe06f500f180ea41fa206af072f81d44104e0e7b87a682d6a1aff07d101148051c11c60e670204809fc000a0a61014c80aec051a051f037b83aec05c209db022d83c5c0381059d820983e9c005a04310114820cc115e073106c68161c0fa20f31046f818441cce014702138132c099e042104ba82e4c075603a701d48239c0c2a0f15024f827241e920f4b021d82a5c0a4e0281015d81eec053a085b0747828a4153e042f02ce8326e1be20fca830ac2b140c2a0f488473c25d4106608af040e8206c05fa030301e980b6414320497062a81584152e0e8f04918187611da057a8308c237c155608af040e8206c0b0e02a900a782a7c0bc2051f015d81eec052a0a61062780a041e2a01e304e480eac07520541065181aa41342084f06b9831bc0bd3036d03534178609ee0c9901d481aa40a4b0d7303534104e1f4e002d0218808a410660aab0457836340b0e07d102928137409ce04e5027183c841e6206d1051d81d44003a0e73014e8053c075a0dcf01f481b0407820029029882d6c1ec60125009582034151a041300a48238c091a040706774104e09e608ff03608024c053a0aab0368836340b0e07d10209817841e2202bb054183dec142a08530224812d40ded05e1855581b440b0e08d90722835fc193505318798820cc000a0007005681bd4193a0299014681bda0a4b0fa70016810c4045208330555822bc0e62081d040d836340b0e07d1071682acc0bd20ed5000b81cec0256012902988049411c60ecd04aa8261c0a4603ad01d380ea40f760aa50278813cc09ee031b04f580a740182027b014080a5c1ef600bd0264818740bc20ebb04ba814940ac209c903088239c0d8a0e93050c830b41cee0bec8298c3e9c005a05e9045782aac08620229076a804a40256073b000b8161c15660e2d040e8206c1b1a07d100a483df41d9a03ad01d580e9c0752031b07b882554130e052303dd82a9409e204f3073d827ac042e02970140813241d760975029881584141e0f7b024b8126c13420a19081f8282a1ef707d1036881bd41afe0f79850a81bda1ee30229041982aac115e0587046f83914194206d1037a828ec0262013704f581bdc050202e106bf83274090a09db029f83d3e08ba05608766c161c206e0ecd07b183c2e11be0522876ac36340b0e0f31046f8261c0a4604f7064c80e9c0752102d078a8127c07f20fb703f483b061dea001b018d417a60b0e04310559838b4045208330555822bc0fa20e6700a38102411c6095504c38148c0f7605e9027b83b04002e0ddf014e8030414c20ecd01d680ea41daa0f0b011482984052e0017041981b5420620a15006181c14017a02e1024483d36000e0302876ac1b440d5e06f5050a81d44091a100b037b43b36115e1037064c81bd21d83058704718148c10660aab045783cc4193203a9081783c2c1e290ebd8246810aa1933058701f4815bc17250ab3811480aa4029e0a3b046f8360c130e052303dd82a94052a0a610279825440032001b014083c541392097501fa83bd214770ca104a883cc208630aab045781cc4103a081b06c68161c0fa20649031581a6c1e1e0695046f8138c16760c2f0559808ac18ae001d0218804940e76012b034f8127c0876085b042583174075a03a701d0828ec193204cb0267825d41e9609c901518343e050200b4864cc326402910a3b82718237c115e081d040d8161c05520155005a80a04139205410651826840f1e02d90184815b4096e051f051d81a82193304e3046f822bc103a081b02c3832640a320d0f048a820b4195204d701de8241413920ca303c780c24096e04bb074cc40540d410d0f841981cc4103a081b06f881a840262013d034e8314c19b302c30665c0b6411290ca9848a8408219330833039882aec0a3e069d0279813dc0262102106f881a8218bb081d040d8161c07d2101905c94315e1b1a069101d4827441bce0c3b8483830d6004a03168218c1a6c1566022b03158206c0e620649040e8161c115e0f0f059d830bc09c608df055581a54106607d103a88007408620147050382d7c05760005000382aec0a3e069f064e81a7409ee04f9035081a4c0eca0f328218c18ac103607310324820740b0e08af078782cec185e001d03a881a6c1566022b0271820cc1b1a042702658133c0842097505c980eb4074e0d2d034f83d24093e0f4b04e482a5c16aa0527000383a3c193a0dd10218818441d2d0b938271820741036058701f48156c13ee0bd08559c18ac103607310324820740b0e08af078782cec185e04e3046f82aac0d2a0d8d04aa8261c0a460e2d034e82d4c003a0ab30092804ac0252069f081b8127c074e03a907db82df606360ef485a9c22bc1b1a069101d4827441bce03e9001280c5c0ade090b02af42ace044e0833040e8206c0fa20751000e8281c029a0147009881a8405c20489076080c0c0d3e0007013f82d4c1da90a07880482d7c048f0005034f400b61b1a0fa702c381f44005a096b05e3822bc1556095f01238312407360e3104bd80f9c19120c8701d68279c134e07ab03ac810a40bae0015049880a7400de00c100a781db412920fc900358286c09ce023703d4823dc157607c900908047c023609e305be827ee09aa0fa0847bc051c100e0ab282ebc162c099a04d1052283e5c067d058b862e80cf4148a0bc5047a80cb20853022b01148089c12f20cab05e283364148e0993061e4091e1b1a096b05558091c12bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9c902b7815b418d70ca30616c1e3c1e6d0bed879881f2404520731054f83a4c0c96067b031680064157101bd81148078c075203a701d68237c10660aab045781cc41b1a0587013f806f40bc2029d006082984053200b5005c80aec002a0abb028f81aa41f9604f3027b8031406620df0858dc3cc411be07c90114820cc155608af03988207410360d8d02c383c5404fe0123009383b54075a03ab01d380ea4074205e1014e801bc012600c1053080a64057607fb055d8147c09e604f7027c834dc160a0015035883f2c0d4e01370170830b417da02c3050c8216c18a10b05875181cc4103a081b065d832dc017600b5059c81df410220d45000182cec16160b11038982b64160a06a9036981aec1642) (ReplayFast.packedGroup 0 0xf978108808540f4207d700f743cde093e081d040d83edc120a))))
def a3 : List (Nat × Nat) := [(22,0xfd07c03c416008403f01f00f206102c013409204001c00d4030008), (222,0x1fe0fd07c03c41d80d506683041600a804c823810e07c03c81840b0055024811c08a04001c00d4052008), (291,0x1a80a801a80a002a005), (521,0xff07e83e01e20e805802a013208704201f80f8079030816009204001c00d4030008), (532,0x10007e83c417e0b805b02d01600a9051022010c08403c81a4092035), (536,0x1fe0fd07c03c41820b0054026410e08403e01e40c2058026012408003801a80a0030008), (658,0x2500ae05602a00f206801b80b0052008), (664,0xbc03e01980a004c821c0f206802c013007a03801b80d4030015), (709,0x1d00c105c02d81680b005702b01520a20440218108028), (718,0x1fe0fd07c03c41d80b0054026410e08403f01f00f206102c012408804001c00d4030008), (747,0x1e20c105c02d81680b005702b01520a20440218108028), (752,0x12807f83f41f00f107603341820b605802b01500a004381f00f207403401840b004001c00d4052008), (756,0x7702f81600ac053023805c02c), (776,0xa483fc1fa0f807883b019a0c105802a013208704201f00f2068030816008003801a80a4010004), (778,0xff07e83e81e20e406683241680b0051027012a08403e0154092035), (782,0x8003fc1f40f606d832c17c07e), (1139,0x8003fc1fa0ec07303901b00d006683101820bd051026412808703f01f0098018), (1147,0x14807f83c41d80b0051028010c08403801a00b00500248110030008), (1277,0x7f83c41d80c905802a4092029), (1283,0x14907c02a01400990438210100079034018408803801b80d405002400c0030010005), (1309,0x12806602a010e06802600e006a029), (1369,0xa484001fe0fd07c03c41d80e805802a010e07c03c81840b004c02480e006a029), (1410,0x26812e09603381740b605a02b81580a204e021c10807703a01b80cc06402a810807803801a80c0048004), (1421,0x1fe0fd07c03c41d80d406082c015009904382100f80790308160098049023811408003801a80a4010004), (1449,0x10007f83f41de0ec06683041600a804c82100f804001a80b0050005), (1470,0xfd07603a01ca0d506202d01580a805102100c8024), (1481,0x7f83f41f40f106683041780b0050021c0f8040), (1526,0x12807f83f41e20ec062030416c0b005602a014008703e01e40a804c024811408003801a80a4010004), (1558,0x37817c0a004f826411c087), (1562,0x7202d01500a5051021006a005), (1565,0x7482d01500a5051021006a005), (1579,0x2000fd07483341820b0054026410804001a80b0050005), (1582,0x7f83f41e20cd06082f01600a004e021c0f8040), (1589,0x7f83f41f60de05f02801380990490238114087), (1612,0x7f83f41e20ef06683041780b0050021c0f8040), (1613,0x3381580a604c8238110087024811c058006), (1620,0x7482d815c0a80538288108028), (1637,0x6d02e813809904b8248114087), (1644,0x6d03181740a604e026412408e045022010e006), (1671,0x13407a82d00f203c01c00d4048014), (1727,0x1fa0f807883701a80d006683041780b404e81f00e804c), (1853,0x2520d8050026412c088042011006a02400c0030010005), (1865,0x12807f83f41e20ec066830416c0b0054028010e07c03c812408003801a80a4048008), (1868,0x1ac0ce054012408e028), (1886,0x7403541a00c90630310132088), (1888,0x1fa0ec07403941aa0c405a02b01500a2042019006a029), (1894,0x35016809c04a821006a005), (1898,0x3fc1fa0f8078835019a0c105e02c013208703e01d0098040), (1925,0x4001e20ee07603a019a0b0), (1947,0x8003fc1fa0f107783b01d20d5066828814009c04c823810e07c), (1958,0xd8050026412c08801a806002a005), (1959,0x10007e83e81e80ec06a834c12a07c), (1976,0x3fc1fa0f807883b01a20ce06203041680b0054026410e07c03c81600a8050026012408e04001e00e006a0290120060028008), (1980,0x5e01f00d606602000f20680308130070037), (1981,0xff07703041600af047021c05c027), (1995,0x1600ae03801b808003e01840bc05802a014009804b)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81d040d800b41b1a0fa702c3806f4008a066d022c8237c09c602d501758133409a204d504ba8182c10ce08a9032a8127c1f6e0c8f072a80f54143206eb8476815e20cab066d03e8819c404fe0005009283a44028e043b00e58283c037d060b82c380b5408b20d8d03e8838c4172603ad01d48198c0ea2001d0105819c413920f4b0140814c6054602a90218c3164016902eb83368138c11be045907d7836340b0e07d107168261c0a46066f03b280bac0eea0867045983f9c1da60671013f80014024a0deb04d98198c15860a0f01d48276205d70faf03368138c0b0e0e2d033781d9411be0523027c813c41b0602d5022c8207410360d8d071883264075a03ab01d48198c0ea2001d0105819c4093e0fb70769814a407ea085b02b082a5c0a820ca302b7815b41d36078f01848182c05d60f3303394082e024a0d2c8022c06f4005a0d8d07d38161c115e0aab01cd838c412f603e706448321c075a03ab00228138409ce04e30790832841e6206d1036081d44003a006507fb801bc13f90045840e8206c1f4e08af00de80e6c12f603ab02c380f9c077e0ca304d080eb4190e0c89071882aac005a0d8d03e8801140416033901a6834d4086204cd0268813540a62049702b080a040b6a0f4307f783d2c0a4e0f5302bf80a74055204b10310c0824029105b5800b8165c028e0c590092802d40daa06c502d7c030419790597800b80aa4029e0155014c8012c19ae00bb006281b520a630017069a81b440d8206af04fe80304029e0cd7062c81bd4016a080d04ea410c60b0e0fa1049c83b8c12160561024b820340d5e0f63037a81d441bfa014681a6c31241fee04d1019e40ce6073608af0624820b41a86020d800382632041708af07188161c04560229011383eb41f6609548022c2074103608af01cd825ec0756058701f380efc194609a101e080eb4190e0c890500838c415560d8d03e883cc411be049702b080b540a62004507f78149c0a520523028f83d2c099a04d5015483a3c028e05af062a4011605aa0281046f8312415960acd03988206c0fa20f15056280bf4060a0bc9041380b8410ee075b02cb8134409aa033902968124c0fde09030493816d40986034d028f813e4008a0abb03e48048c041600150354810c40d69020b869a8082c053a006f004980304029e029900a481fec1609020b869a8012c0412014901548054c02a20155014c81ff416090209869a83f2c1ff609fd00abc1b4c026206d68022c34d40fa20e9100a38072c0552015700a78055414c2029901068082c04120ac10660806fc1686074903bf81f3c168e0b4f056782d3416960b49031080054008a00a3006b81aa20c430d35065b8012c01760b4105c580314168a06a9035d801340135059787d08360c0b6a04928298c2074103608af01cd825ec0756058701f380efc194609a101d68321c1c620aab06c681f4409220fad07f7814a409aa051f015d83f4a09230c49078a82b1405fa030506a182f2405c2033d055a80cfc092604d1018a800840b2e06a9035a82aec0863028d065f81ac205ab022b01138360a037b081d040d800b41b1a0fa702c381f44037a06250320819840cda0459059e808a411be04e3000b82c1c0862049f0298804940e76012b039c810ec10ce084d04258198c18ba07b3054f80eb4074e014f0739827ac05aa031b032a80a04139204670234836cc0a7a0541021383a5c0ce6049100a4804c40c420685855d819ba0a63049f033081164002e04e3046f808a41b1a058703e8814c4075a03a701d48198c06360751054f839cc053a014f00a380fbc0caa04cb0267825d41e950655824f8138c11be0d830291808cc0b3b0ef507db414c61b1a0587069d8155c0a46052907db410c60cc2001703368138c11be022903e8833ec04fe000507be804941efe0a61015d8261c0a3e0421027b819940f5a0ddf00e382d6c037e075b0209c283c087501bd840e8206c005a0d8d07d38161c0fa208af0555810c40452041300de8139c09ca04e3028d83c840caa0aef0342818d4194206eb079881b4414760751000e82cf41d52029d006c839cc075a00ed0072814c41b9e03e905ad81b04078203bf01dc83d8c00520b03040682b64151a07130489824541622059d0162833dc1ee30e5f030ac1d9c13d9059d8368820cc0e6202cb064e80c1c0dee085b00f8c0a3405860bc90067406f608260fa70016810c404520aab04578207410360d8d02c381f440b3a01bd038f81c840e460017039c804940e76012b059e807c411be0e93010b801bc0182014f030a8078c093e03ad01d580e9c0752043b054b802d4017a085b014083cdc1392051f029f81504194602bb03dd826840f1e02d9052580c24096e04bb025f83a6c04220215030581e840fae014900f783f2c174a07c50035418561f4e08af0555800b4086201bd000b816740e460739009281cec0256081d040d81c7c0e420b3d00f883a4c0182006f014e8237c025207c90209808a40b0e06d5030880eb4075603a701d48286c139606b303d9839cc00d6080507b88147c135e06150279813e41772028b07cbc00cc17050f7181d5820cc115e081d040d8161c05760519014b82854051e0705017080c1407a60bed82be82c6e1aea0d22830ac1acc157609af037e804cc1771061184578161c18ba0ed5025180a040aad01f183e4810c404520aab040e8206c1b1a07d10577832840da20a3b07b183aa40182014f00f180eb4075603a701d480e841fa200bd004a82c0c15b207130588807c41cbe07670427833dc13d901f181148238c11b20f7100a4406f60b3a041307d3800b4086202290555822bc1b1a058703e883cc411be061100de80524084e04cb02678108412ea0b9301d580e9c075208e7030a83c5417da029d07a5406f61e6208df03e4808a4155608af040e8206c1b1a058703e882c6c03c6049f01fc80eac0752043b054b8216c037a0bed014e8085c1e6e051f015d80a5404fa028100968272403e2053f02a08328c1342078f016c8292c061204bb025f83e5c1d35) (ReplayFast.packedGroup 2 0xf6d050c8245c05b20df280dec01140c7e081b039881974103a0d8d037881a3c15da0ddd038c83ab416760c2f03528005c1f4e0587001681bec05aa04e3046f81f4404fe000507be804941efe0295014c80aec130e04270267806f4075a03a7010581dc413d501bd833b820cc115e0d8d02c38379c17c60eb9036d83524051a0303017081c32008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x91b018d80bac091a03ef0215811bc1dea040701eac24ac1d1d02eb837d8127c10660aed037881a3c0cba063f0398820741036014700a4804ac08760a97077a8216c11e6) (ReplayFast.packedGroup 0 0xbae1b060987029182a94053a014f014a809f40502055702b080e9c0752))))
def a4 : List (Nat × Nat) := [(34,0x1fe0fd07c03c416008704201f80f8079030816009204001c00d4030008), (171,0x1ac0ce05b012408e036), (222,0x3f41f00f105802a010e08403f01f00f206102c015409204001c00d4030008), (248,0x9b031816c0a6047022010e08403c815c07c03801b8098030006), (260,0x12806b033816c0ae05601e409204701c00d4052008), (261,0x5a02100f205502480f00700350120030010005), (262,0x6082d015209c04c825812a08804200d4030005), (362,0x8003f41e20cd05801e40d2049), (373,0x4001fc0fd07c03c41d80e806e03541a00cd06082c01500a204c822010e08403f01f00f206803081600a805002601240700350148090010005), (412,0x6082fc1680a9053827013208704200d4030005), (422,0x1e20bf05c02d01600ac05482981440a004e026410e08401a80a0030005), (490,0x1f60ea07303901a60a2), (521,0xfd076034019a0c404601840ba04c), (536,0x29013406402d00e806802c014009203c01c00d4048005), (584,0x10007f83e01e20ec06a02fc1700b605a02c01580a9051028013809904382100f206803081600920350140060010004), (664,0x17906402d00e806802c014009203c01c00d4048005), (715,0xa483e01a80b605a01e40e806802c00f007003501800a4010005), (718,0x2000ff07e83c41de0ec07403701aa0c405202880f8064), (727,0x4d40f204901b80bc052024), (730,0x3e01a80c805b02d015c07903a01a00b005002480f007003501800a4010005), (776,0xff07e83e01e20ec06a03341820bc058026410e07c03c8130080035), (778,0x4a411e0500180080018008), (784,0x148094035819c0c805b02b815807903401600a004901c00d4052008), (834,0x10007f83c41d80b004c01c009c018), (885,0x8003fc1f40ee06d832c17c07e), (1421,0x3fc1fa0fb07b03b81ae0be04e024811407e), (1526,0x4001fe0fd07b03b81ae0be04e024811407e), (1976,0x2520d006082c014409904902301140500180080018008), (1995,0x12907301d80dc068033811806e029)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1505ee80acc05520f31046f820cc115e07a302c381f44028e012707c982ab415960f6501ee80e9c07520ac5017e80c14105a0827016f80b84205a049302ed838e2159708af040e8206c0a820ca304d081e3c109e02d90561c292c15670309025f80842155b081d040d8207c0c92062b059c82cec20220f5f07b2410e6057a07a302c381f441c5a043902cd825540a4605fd011381ef409ee0605034f81bf40d8a0951055981d94028e08f3839c827b20e9700f905f3418161e6a0bdc82e3c1a6c1efa06f482cdc237c11c6069b037a808a41ef90439815e81e8c0b0e07d1079883c5411be02d506c182f740c0e05fd03de80a74055202b300a3805241c12021100938283c0876075b042682dac0336069d0040c2a7c0d61004587d3822bc103e002d02c380114010208df03018360c0a3e056d01d583a0410b60f368040c3e9c005a00450419822bc10360439011580204023e01690495822bc057a07a302c381f440ada051f02fe8051c0552021d0674809961eb6055680b4c047c103a081b015e81e8c0b0e07d1047181d2a01030fa7001680114106608af040d8171c125605c7021c808ac1f4e002d0022822bc103602bd03d18161c0fa20c8f02b6814fc0a82051f0303817f40f7a08f302cd8155c19d20281048280aa4056602b50514825d4028e01490704808441222091300b7805b402d2060505b5809941d3a057703b38066c0102044d01de81b0a0b3707bd02fe820cc0e62081d040d81e8c0fa204a107ad8328c042e021d042780b64189e014902cd817b4058508f382c38323c0a82053f0419822bc103a081b015e819240c560367059c8216c16760f5f025080b2c0aae0c9d067481a84055202b308094171e0872022b07d3800b4008a083304578161c10d608e301b38171c07ba03d701d583d0c1e560f410416820bc05be04d703c58177611f20f5282e3c236411c6086b0431810e404560fa700168011410660731040d8207c057a07a302c381f44191e053f02a083a2c0b8e05570674814ac120a029d0154825d4155a0a9f00a48245411e505c782a18236411c6086b04578161c0fa204a1040683d6c1e821005010b8087412ea0a9f00a48241c0bb90367840e8206c0c92062b01b38304a08730fa7001680114103a081b015e81e8c0b0e07d1021c8289c11c605c7008f81d2e028e02a9010e833a41eb6055702b080f74075603a703a58325a144f083304578206c0b0e052302b6824ae07ba03a9048dc3f441ea1056d82798207410360c8f02b6825d4109e05290486c328c0cab04a102ab4171e008a05c703dc820cc115e081d040d8207c057a058704718195407ba00f301d580e9c075203a1079580b64194608950481c3f54092a0fec832ac238c10d6086303dc8161c1c5a00450419822bc0e62081b040f80af40fa20c8f029f815040a860e8b02b6830f40bca065502ab833a405020529014e80aa414520aad054f805240b3608f381ac8326a0cab08e30435822bc057a07a303e8820341eb61005010b80874153e0de900a4816540bbb035907e5415b6191e053d040e8206c103e056f02b683aec0a5205570250831aa0b8f081d040d8207c0b0e0649031582ce41676101101b38323c10d6053d07af8148c1d7604a1029482772087305870716820cc0e62081d040d8207c0f4607d101148089c0c92062b034e831f412aa0c3d03498218c10d608e30279834c40eca0367059d830bc023e0753080b82b040d42014b0242837c417c2102081b3c22bc103e1011064783bcc1ebd0045815e81e8c0b0e07d10022808ac00aa069f078a81ee4023e0753000b8377c13da0dbb02fc817f41e1a0361855d81bf200ab02bd03e883bb40bf20f9c8022c0af40f46058707168011400aa069f078a81bf40f720f0d0303836da00ab02bd03e883bb41f3a061b06db4011610660731040f8161c0fa20229011381a7c203e0c7d04aa836dc187a01e9008d8218c11c604f307048405c043a06a100a580b841be20f2b060484082005b0fa706c6800b4008a096b05e38270c115e08df002a831240736033184cc80bae1d1a01bd843c821ec0609005586c6825ac1556095f02c38270c05aa04e3046f822bc0fa2096d047880a74012600c100a7806f4138a049f002a8201c07f2043b041d821341d1a09a7043c821fc002a046903058152c120a0f4a802ac237c09c6096d02c3823c4053a00930060806f4138a049f06c68261c0a460055014a83edc074e03a9013e80fd41d8101bd82c3809fc14c20299015d82aec0a3e09e3027b813e413ce07ad06ab80f0401860c7301f480eb407520e0d005d40116005a0d8d07d38161c1036081d0398801140cee063f032e81a3c0de20aed037d822bc10660ddd046f8138c05aa0719075682cec185e01bd01cd838c412f60a0101f38321c075a03ab035c80ce40ea2001d010581c24093e0f4307a881c3410b6023f049c813540662073b0095825f4152e0bc9016f80b640db60def01e880a3417e202ea8198c1c340cee0833045781f44028e0b5f08008001c05760305028f82f2405be02d9036d837bc07a2028d027d80bae197e0702811fc20cc103a081b07718242c121a0f2902b082a5c05b208f3044a406f6008a063f040d81cc40cba081d06c681bc40d1e0aed06ee81c641d5a0b3b061783e9c0b0e002d037d80b5409c608df033b820cc115e07d103528005c037a0709024f80bac0c1603ad01d580e9c075203a1035c81ecc0ea20a9f0739810e400de00c100a781fc40e76012b0035827ac017a043b054b82014050207c5042d8158411e6091f050c80b6412fa039101e9808fc091a04cf026580f5408dd023f836d81ae40d4a07b3003581bec11be068f031f805241be6091506378135c066208f902a3808fc0a3205c702ee80dba047f006b028f826bc06ce0361011f801720c1702d502718237c0aae0281048283ae405760a27055240bae0df60709024f818fc10360731032e820740de2068f0576837740e320ead059d830bc0d4a001702c380b5409c608df041981f4405d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8af03988207c057a07d102b68155c0c16051f067481e94002a001902fe80aa405660f9100a342bbe06ce084b05564176e093e08df02c38360c0a4605e5076983edc109a07e9029480fd409920595018d410e6045202d5034d41086008a081f001680af40f460fa702c381f440872022b02ed8166c159e0421034f81ee4002e0951014e8085c19d20f6703058239e0ac203ab0565410860456081f015e8161c0fa2027f05ee80014024a06050157806fc0bfa05e302108109c099e04cb050783e4c1d720ac5047342b3e0d3606f5051d82b36053a0bdc82edc3e9c005a0045021c808ac103e058703e883cc41e2a08df02ed8178c0842042702678132c1f26097505628239c1ec905db821c808ac057a) (ReplayFast.packedGroup 0 0x160b))))
def a5 : List (Nat × Nat) := [(22,0x7e83e01e20b004201f80f8079030816009204001c00d4030008), (34,0xff07e83e01e20ec05802a013208704201f80f8079030816009a04901c00d4030008), (42,0x7c03040f206803081600aa04d024810406a008), (64,0x2500ce05602a00d004e01c00d4052008), (180,0x3fc1fa0f807883b01aa0d1060826410e08403e01e40d006102c013409204101a8060010005), (222,0x1700a004c824c110018), (287,0x8003f41d80dc06803341740b805a02c01580a50510280138099047021c10807c02600d4030005), (306,0x2c010007e83d01d80d505e02000f806102c014009a020), (373,0xb8051028013208a0440218108018), (408,0x1a00b805802881400990440218108018), (432,0x10007f83c41d80d405801c00a804e), (435,0x2000ff07e83b01aa0c1054026411808704201f0050004), (528,0xff07e83e01e20ec06a02c015009904382100fc07c03c81840b004901c00d4030008), (540,0x10007e83c41600a803c81a4098049), (694,0x8003fc1fa0f107783b01aa0bc050026410e07c), (717,0x1e20d406882a010807902c014009804901c00d4010005), (739,0x1a80cc06402a010806802c014009804901c00d4010005), (749,0x7f83f41e20ec074035419a0c105802a014408403e0130082035), (750,0x3e01ee0e6072835816c079), (770,0xf806402000f206802c01540a004902080d4010005), (773,0x8003f41f00f1074837019a0bc05802a014407c03c81840b004901c00d4052024), (810,0x8003f41e80ec06a82f013a07c), (933,0x9702b80e204f02080dc05e029), (1139,0x16008003fc1fa0f407603701820bd04c821c10007c03081600a0020), (1145,0x94814008a0300100038010005), (1153,0x10007f83f41f40f807883b01b60d506402e01680b0056028814009904382000f807903401840b004d02480f007003501800a4030008), (1158,0x8003fc1fa0fb07a03b01aa0bc04f024811407c), (1165,0x1aa0d006602f41700b0056028013208a044021c108018), (1173,0x3f41aa0d0066030417a0b005002641140880438210082018), (1299,0x7f83f41e20ec07403541a00cc06082c013208704201f0082018), (1366,0x10007f83f41f00ec066830415009c04382100f807903401840b005002080d4050004), (1369,0x2c00ff07002f814009f04b023810006102c014004001e), (1377,0x5801fe0be050027c132096047021c10006102c014004001e), (1381,0x16007f83f41f60c104e026410e08003081600a0020), (1382,0x12907c02000f206802c0154082035), (1383,0xf806a033015008704001e40d00580260104070035), (1399,0x2000ff07e83e01d80d5066830415009904382100f807903401840b005002080d4050004), (1410,0x2000ff07e83e01e20ec07483701aa0d006683041780b0054026410e07c03c81a00c2058026012408203801a80a4010004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfc30250c0eac1de502c5827181394073608af06248206c103e058703ad83f44058a03ed025083ea4151a04cd049c42d1e07360c49028d83f041e5505a5827281384073608af06248207c168e0f51028d816940676033d04b2c3b8c105a096485a3c138c09ca039b0457831241036081f02c381d6c1fa202c501f68128412070fa904bb82a320b4b0c49028d83cac06c3082d019e402ce09ca04e7002a8207c057a0f1503598047c0ea607b500738007400ca029f00a882d74052a0fcf00598168c13260c5a80b4c3e9c005a0045016b80e6c1892036102d5816840b4605a505a382d3c02d2090285a7c0e6c115e0c49040d8161c1ea20b0504444240e0f7208af040e8206c103e02bd02c3821ac1e5602d905a6803cc075603a9050c8328c12050b4d840e8206c191e0b4b87798328a168f0587055d801540fa20f1505a583f3c0dfa0753028f837fc0eca0f5881b0c3e9c005a0045016b80154073608af06248206c103e0587028b80d8402d20b4681b0c1d4c023e02d7002a80e6c115e0c49040f82d2c06c203a701d481acc003a0b4d0268813541dc60fcf019f82d7c105a0c9485a6c0e6c115e081b04aa80cf40c060fd1062040d8605ae0b4b002a80e6c115e0c49015e81e8c0b0e03ed056380f040d8a0361069f80c2c099a04d504ba83f3c0abe02a9067440c2e073608af062480cec067a030b0620821240671036183d781d4c0d6600e7000e8043c02260ca7061580d82169702bd03d18161c0fa208e5047183f3c0552021d067483824141e0b4984738155a0a2f039b0457831241036081f02c383c540a2e0b4787a88222413920b0581d483f42139305870301826f6093e0d83028f8246e09a20fb68444c323c0ada052302f7c133409a20974828bc0e6c115e0f43062482074103605870795820b405be02d9019e825dc09a2051704ba8323c07ae0a1902be812541ea6058d84918158205af039b045783124103a081b040f80af40f4607d10115808a4044e09790655839a4105a02ff018280e1c05ae05ef02708139413260ee302c9816341a560f1482f7c3b1c057a07d104aa836dc11c60f2b008f81d4c004a0007077282d640dfa005780f483822008b081d040d8207c005a02bd03d183e9c0b0e07d10022818940c820661022c82cf4045207b9000b82544160e0111014e801bc17ba0ce903388015c18f60b0502718127c0bb609c903058150407ae00f301d482864021e0663042781d4400d609ed003a8199409ee051f02dfc16fc06dd0057822c819840f72095100a78085c0f4607d1008f81d4c028e014d04f68238c0bf2040903b383c340422066f02fb826f2008b002d07d38161c008a04e702728138c00ae0439079081a6c1e6204b383a88144a00af004502718139409ce083307d3822bc005a02bd03d181f4400ae005505a1812cc023e075302f781ee4002e0951028980a74029e09ed05ad8051c029a076700038123408120f89041680c0a0bdf0753008f820cc115e07a303e881a440f6a00e7000e80194030e021900a882d7416de017f00a380534000e076702f78064411c605f90204832740d3a021106ec81a820967002d00228139c09ca0fa7002b80154168604e30419822bc1036058703e882d1c0966088901ee8246a111308af040d8220c180608330457820741036081f015e81e8c1cbe0f5103b382144109e0391065182d2419d2055d07ad8085c199e088885a4c0a741ce2088983538221e179a06a88441c20741036081f04438220c11120ef303ad8144c1603067b03568192c0c5a0add059c82bfe0e2a0b3b058081c4416220b0f058682bfc0f0e0785068082b620a2700e70482412ce09ce04e5002a82d0c10660731040e8206c057a07a302c381f4410d608e50471823640a2607ff010882d2407ba03d702a683cac0af202d9025982862169308af077982d220fff07b9010d80acc042e021d072680a5c052a0047062782fdc153e0149013d802a40ffe06ad032581ac41f960131008782e54146a00c9014842d26057a07a303e883d6c1596055d067480a7405520a9f00a481ac402620f1e85a3c139c09ca005505a18138c103a081b040f80af40f4607d10324818ac0d220b3903da8039c0eb20b3b038882d1c163202c5072b8397c0ece084f05b582dbc1c9e02950501807b416ed0b19833c82c3c162e0713056c81a64110e0883044482c62168f081f0808822bc103a081b02c381f4410d608e50471823640a260ef3034e83d7c201e0c770240c15f40af20481035042d0e0d66069f0543c039c0eb20905800a839ca00af04e302728139c057a07a303e8808ac04520227034883b1c0f6a00e703ac81a740842069f002b8047c003a006500c38086416de017f03b28065c200e0692802bc13940452069103ac818ac0d320679032480894044604dd0270820741036081f02c381f4416720b3b080883ab40e3200570670813cc09ee0b2d054681a4c1eb6021903b64015e103e02290808808ac044e0ec7034e813940d22062b034c819e40c9204e7026e81384115e0731040e8206c0b0e07d10431821ac11ca0513077983d7c201e057d02bc83adc090201ff034a81a8404220ed90159808640d26036f07da8281400ae0e488210c1e8c0fa201e9008d826541b0e021f03b283824150e06928022c20cc1f4e08af040e8206c103e002d015e81e8c0b0e07d10022810840872090505a18237c0bb60b4501ee80eac074e0f51042d83cdc0a3e05fd07b482b2c1946021d016c8316412f90b45824f822bc057a07a306478155c19d202b3056580b2c14d10b4382c3810e4106608af040d80af40f4607d1034d832841476029d010b833a4160a092b05a0c323c0aae04a1056542c16029e021703e88239411c60e4501088051c0292019b0479424161f4e05870022810e4084208330457820741036081f001681f441e6208df02ed82bbc160a03dd01eb80eac074e0f51042d83cdc0a3e05fd04828328c05b2097d016880c12120b09c902be82414122204d68582c3cc4093e08df02c3810e41609) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x39b045783124067a095506208350c0bca0897019c424e611be08e3030281bd20b2b039b045783124103a058701158089c12f20cab061e820b4060a0a3701c38001c19620caf064180fb2058b039b045783124103e058703e883cc411be02d5016282d141ea203ab01d380ea410b60593051b820b4067a033f02688165406290593846f8207c1b060f37028f40b161e62039b045783124103e02bd078a809fc17ba02b307b3805a4075603a7056280c1405fa082d017080cf4156a033f0249813440b2603a9018a405a611be081d040d8161c07da0f6501df815bc1946051f04258179413b100b3802283e9c073608af06248207c005a02d700b48138409ca00b302d2816841fd202c507a88146c168e) (ReplayFast.packedGroup 1 0x5bbc1f44057a02c502ca824e4073608af02c380fb4168e04cd02688135412ea060507b281bd2168f))))
def a6 : List (Nat × Nat) := [(34,0x1fe0fd07c03c41600a804382100fc07c03c81840b004901c00d4030008), (43,0x16007001e40c205802a814009a041), (89,0x3fc1fa0f807882c013208704201f80f8079030816009a04901c00d4030008), (180,0x7f83f41f00f107603701a80cd06082f01700b0050021c0f807903a01a00c20580280130082035), (354,0x1fe0fd07c03c41d80c105802a413208704201f00f206102c013009204101a80a0030004), (363,0x3fc1fa0f106082c015209904382100f2069030816009a04902080d4030008), (389,0x1d00d006082fc1600ad054826410e08401a80a0030005), (432,0x7402e01600a904b822010e028), (528,0x7f83c41d00cc05802a00f207003601840b0055027813409204101800a0018008), (576,0x10007f83e81dc0be05401f80ac028), (592,0x3f41aa0c1050027413208c), (601,0x2b015006c034010407003501680a4010005), (649,0x2b015006c034010407003501680a4018008), (651,0x7f83f41f00f107603041600a904c821c10807e03e01e40c205802a013409204101a80a0030004), (710,0x8003f41f40f707983b01b807c), (713,0x4001fe0fd07883b01aa0cd0580280138099047021c0f8070), (714,0x1fe0fd07883b01820b0054826410e08403e01e40d204901a80a0030005), (722,0xff07e83c41da0d506082c015209904382100f8079030816009a04902080d4050018), (735,0x3c41dc0c105f02c015e08e038810405c02b), (759,0x3fc1fa0fb07883a4152087), (1023,0x2c20ff07c03381900ac05402000fc07903401600a004902080e006a029010002000c004), (1089,0x1fa0d505e02b01500a004e826410e08403601a008203801a80a4010004), (1091,0x2500b605602a00d004101780b0052008), (1092,0x2000ff07e83c41d80d506802f01600a9050026410e07c), (1153,0x8003fc1fa0f107683701aa0bf05e02e01520a2050026411008704201f0050018), (1154,0x2b015006c03400f007003501680a4018008), (1165,0x8003fc1fa0f107783b01d20dc06a82a414407c), (1180,0x3e01e20d406882000f206802c014009804902080d4010005), (1202,0x1c80b8056029c14a0a2050026411008704200d4030005), (1246,0x10007f83f41e20ec06a834019a0b005482880f8070), (1252,0x1fe0fd07883b01aa0d006683041600a905101f009a041), (1347,0x2b015006c034013408203801a80b4052008), (1407,0x31215a41b40ba056028813c09202100b0044012), (1408,0x1b40ba056028813c0920450210058004), (1410,0x3f41980c105e8234114084), (1420,0x5a7054028813a028), (1440,0x16008003fc1fa0f407603541820bc04c821c10007c03081600a0020), (1441,0x3501580a803601a00a804d02080e006a008), (1442,0x4001fe0fd07c03b01aa0cd06082f013208703e01e40d006102c0140082035), (1443,0xff07883b01d00d006082fc1600a904c821c10804101a80a0030005), (1444,0xb004001fe0fd07a03b01b80c104c821c10007c03081600a0020), (1445,0x3fc1fa0fb06a82f014009e04c824811808a), (1446,0x8003fc1fa0ec06a82f014009e04c823010e07c), (1447,0x3fc1fa0f107603541a00cc06082c015209904382100f8018), (1467,0x7f83f41f00f107603501820bc05802a413208704201f00f206102c013009204101a80a0030008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1504ad82f2c1b4a0da903d74147612d20e8d041f814740f7205ab030380f5c075209a703ac81ebc13ce0839827b80dba0f5f076504f6827f20c0f0587064780fb40ade0603861e81336099a04d1075941476107e096902c38147407ae00f301d48269c0bae07b503ac813dc06de05ed86538179601f2010e828ec0fb4158e03c104f38175c0f5e0c11007381d6419a5032d81cd80af40f46058703e883594045602290113825e41c5a0db7063e830f4178a091704f18279c065a07af0171827a41e0e0ed881cbc25ac07360c49045780af40f46058703e88271404fe01e9008d801541aca022b01148089c12f20db704aa831f4187a0bc5048b826cc11c6032d000480d2e128e0265818280bbc092500f7802282f1c12d6002d07d38161c12da0229002a82714069606810437803dc10f2087f01328180c093e051f07db814a407ea0468807bc20e410ca085d04b681a040f72022904578384c057a07a303e883a340c4606290319803dc072e00f301d48269c0eb20015054f839cc13da029d00a7808dc045e0d59014a82a5404f607fb03a0824ea072f0e8d0420825b40452005504e280af40b0e0c8f01f68375416ba056f04b4827a40a3e060702f2823ec06030e5304f1403de12da06810746821040b0e039101cb80f7412d200f704f78278c09ea0abb072981134122605ed0742403de0b0e0e2d028e8278c0c0e00f68132c25ac1072096d0340808a400aa09c5045780af40f46058703e8821e410f6026501808122c090a09e9063b8278c15760b5d007980ea4134e0bd383ac8005416ef0235073942d7612da058701f682b1c1baa0a4904f3825a4052e02fb814e82f3204cb087f043c820e40f4607d101ee80bec1ba2012107418354c0a52021d0132421be12d608af04cc821bc1d19068183dc808a4057a07a3070a836641b360a9f008780a7414260d590340814e41b21086f84b6808a412d608af05e380af40f4607d1043c821ec0b8a030502468122c090a039101ec827a412d20c7704eb80a3413c602b3027a838b41472053b02bb40d2e12da0229002a8271412d608af015e81e8c0b0e07d10435821bc11ca08e3046c8278c18ee09e902428257417c2096902e2823ec07ba03ab01d4828dc134e034b016d82a7c12030ca307bb423ee12da0229007b827bc11f60901026b427be12da0e8d041f80d2c193e035e81a5c18cc0c52062304b6808a41c2602bd03e88269c01ce0759000a82a7c1ce6029d00a7808dc045e0d5907da805241bb60bd2807bc25b4045207a303e8803dc069609ef02e7c30441d19034b84b681ee40b9e0759054f831f417b209ec807bc25b4045207d104d38039c0eb20015054f813fc1ce602170059c05b41c110045801680af40f460fa703e88207c1036081d0398801140c7e065d034781bc415da0b3d06ee81c641d5a0b3b0617802cc09ba04e702728138c0d7206fb03da8039c0eb2001d00328047c0226018705b782d74021e017b03b3800040212079900f383b140f2200f5007b81f0c0db606cb01a581806064603728059c01140c7e081b039881974103a081f037881a3c15da0ddd038c83ab416760c2f033b820cc1f4e08af001680af40f46058703e8802cc0df608df016a818041296039b026a818140e120f5107a1828dc109a070d05e4820b405be06b9036d81ed401ce09d7014680a9c05620a8b008781c0c021200f902fec336c0d9504d582c3813540bfa0d8284a5c1a94127307b906ef418060cee0833045780af4053a021705ee833a41ece070902ab80f741e860a37038680b7c0be309d7036d402ce008a063f040d81cc40cba081d040f81bc40d1e0aed06ee81c641d5a0b3b0617819dc10660fa70457800b4057a07d1008f802cc0736020d002a81c241e860a370386820b405be06db04eb80aa4028e05ef82d182ad2041b063f040d81cc40cba081d040f81bc40d1e0aed06ee81c641d5a0b3b06178047c0cee08330114837dc12f200250416828dc00d100b383a98047c057a07a302c381f440d4a022903dc8005c12a20069014e8085c029e09ed067483d6c1bda014703b38155c0be20b05072f40116005a02bd07d38161c0fa20045005981164041a066d046f8138c05aa06350302819c41ed2049f029e814fc0a8205ef046f8206c103e0e2d04aa8148c1d7603f5054b818041d350635826a817f412a9020d801683e9c008a00b307d781ebc08b2081f015e81e8c0fa2075301068138409ba04e702728198c01ce001d00328044c04320b6f008781d94021200f903378199c09ea0a39075b8348a041b045903a98047c1f5e07af06248206c103e02bd03d18161c0fa2020d002a819c40c6a09c9049c8133409a204d504ba8051c191e0ac101f080ea41fa2094a849cc207c1c5a052307df819ba0c6b08e3046c8051c0b1f0e4103374083608b20753008f81ebc1036081f015e81e8c0b0e07d101158089c05aa0e2d04aa830f41b6e066f0435813c41fc20ed903b283f9c0ce60b6d040583d6c1f6e052902ab80f5c1fc500b3802283124103a081b040f800b4057a07a307d38161c115e039b00598083409c204e702728138c1e420635077d832841e6200e703a88007400ca011300378043c021209a301f683b8c04160fd1065583b0c0dea051b07a840836073608af062480af40f4605870106808a40b5605a302d38163c1e860a37041381684169e0f5104258164a0b4307d1046f8391418ee06f682c7c1f44057a05a30114816ac0b4205a705bb818140b0e0abb01cd822bc189207a3049c81bd40dfa051f04aa831dc09e604d10382825d405c20f65018280eac0b1e09ca85bbc0e6c115e0c49040f8161c1e620d8302668134412ea0f4907b283c5407560ff08106c0e6c115e0c49040f8161c058a05950106828dc105a033d055a825dc09a2097507b48323c169e03ab01d380ea41fe9020d816281654073608af06248207c057a07d1049c82ddc075603a701d482e2c09a20ee3019f820b4041a030485c5c3124103a081b019d80cf4105a0829062083ca41fa1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2fd043d80bbc1d1a0da102494176e1f4e05870022803dc138602d5046f825ac115e0bc7001680af40fa2096d034082174053a021700a782f741ece09c502ed821bc100e0865047dc0fe40875085d84b682a7c1bd209a703dcc006c0a3b03a904e8403de008a0bc704b5800b41f4e058703e88147412da00f7011481ee412a20681008f80154029e09c506a98051c11c6086e828ec25ac115e02bd03d18161c0fa20c4901cd80e5c146e087b0196814741f4a063504cc83a341c2a095b05e5836641b520da102d582aec13c60c77073a8329c0f5e09e906ac828d41b220a0c828ec25ac189208af01cd828dc065a087b015e81e8c0fa2086304728238c11b209e3063b827a4090a02e306ce825a40a3a) (ReplayFast.packedGroup 0 0x340c2b14060a))))
def a7 : List (Nat × Nat) := [(34,0x7e83e01e20b004382100fc07c03c81840b004901c00d4030008), (89,0x2c00e003c81b40c2058028013408a041), (123,0xfd07c03c41d80b004201f80f8079030816009a04901c00d4030008), (262,0x1fc0f105c02c01520a004382100fc07903481840b004d02480d4030008), (306,0x7c03801b20d406402e014009904a02200b0018), (381,0xbc82a00d004101b80bc052008), (384,0x77035c1a00ca047021810804e), (406,0x7f83f41e20ec06082c015209904b822010c08403c81a40c20580268124082008), (421,0x7c03801a80c805c02dc14009904a02200b0018), (459,0x7f83f41f00f107603501820b00548218108079030816009a04902080d4030008), (614,0x3fc1fa0fb07883a41520a2), (618,0xfd07883341920c105802a4092041), (654,0x3f419a0c105802b414802c), (711,0x2920ce04c014006002f0100060018008), (720,0xf107003581a20c804001a00c20580260124040008), (743,0xec05e02c015a0a2049021810802c), (749,0xfd07c03c41d80b005402100fc07c03c81840b004901c00d4030008), (754,0x140040010407803801b80c005e020), (758,0x40013c09204101e00e006e0300178080018008), (759,0x7883241820b80548298092041), (760,0x5e01fc0f805b02000fc07903401600ae041), (766,0x3f81e20cf05f02980fc02e), (768,0x5f02dc1600af055023810e02e), (769,0x2000ff07e83ec1e20ee07602a4144070), (771,0x1fe0fd07883b01aa0c105e02e01600a905102800f8070), (794,0x1fe0f107603401920c105802a4092041), (832,0x3e01a80c806082e01680a9050027013208a044021810806102c015406a018), (983,0xf2050027812407003701a80c005e02d0148080018008), (988,0xfd06683041600ad01a80b0052025), (1052,0x7f83c417c0b005782a811c02e), (1070,0x4a01fa0cd06082c015008604201e40d004902080e006a008), (1149,0x7603701aa0d00668230098045), (1152,0x25210007f83f41f00ec06a827813809204502000f807903401840b005002680e006a020), (1180,0x9402a00f206802080d4052005), (1189,0x12807f02a00fc079034010406a005), (1467,0x5602a00e206802680f007002d0148090018008), (1477,0x3a01a00bd05c02c01580a9050026410e08401a80a0030005), (1513,0x2b0150071034013407803801a80b4052008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8af035180aec117a069301de831c4075a0405050a80a8c0566099f005a41016091a08af040e8206c0d4202e102028276c08aa0a1903c78287a064f0661001181a6c008a06a3015d818ac10360731040e819240b0a08af078782cec185e0691027781a7c093e0a97046181a54148a0f93021d8216c143a069d03e880c9c0292079f05094299e0d4a05850330822bc0d4602bb040e8206c05520273014b80a54142a0263014780a040d42025104ee815841e8603d3058d4284e0cc208af07238207410360137009881a8405c20c9d02428276c08aa046104d08284c13b903278708819840046069b002281a8c0576062b040d81cc4103a064902c2822bc1e1e0b3b061781a4409de069f024f82a5c11860695052283e4c0876085b050e81a74003a07d104ea80c9c02910a1d82c2822bc103a081b02168268407d20a1903c780b641439032783158206c0e62081d0324816140cc208af078782cec185e069103a881a8c0f6e081f045e81a4c077a0327063982df213ab0585015480874052a099f856582752064f0661072381cc4026e0131035080b84193a048506f88276c064e046104cf42916093e05850330822bc103a081b03e88236c11a6069d05228052405520295050a80a040d4209dd02b083d0c075603d307ef8328a148b066104578391c103a081b009b804c40d4202e1064e8121413b602cb022a81184134209dd07ef8286213df002d033081a940046069b002281a8c0576062b040d81cc4103a064902c2822bc1e1e0b3b0617813bc0d3e049f000e81d440f6e08c3034a8391c0fa20a0700a380534091a03ef046d8102408760f93054b810ac10b609ef03cf8291402620a15034e80ad4085a0d4f04d08112407d20a65825d82862148b058504578391c0e62081d040d8207c0d4202e106f88276c1952045501de831c414270a1f050c427be093e06950352816140d4602bb0330801140fa209ef01de8284c02620a15034e80acc0a120acb0516c28e40af10a1382c281984115e0e47035080b84193a09db01688118416b20acb02b0427be0b0a0e47035181cc4103a081b040f81a4c195208bd016181a7405b2042d0651825ce14320c8e8461c22bc07220972845ec1d9410db024f028ac2dc404c504ef800e81d4404fe0005076e4008e0c56081b0398820740c920585045783c3c16760c2f035180aec008a07d1008f81d4c00ce03a9070780fa40d2a03bf0195828b4003a00228195c207410360c8f05a6821241945006783a981a8c0d2207b7000e808d41f7602608022c08a4044e06a28016c00b4118e08c90461801141352096d04d381e8c057a0229078d40116005a08bd046182324118e086103bb821d410e207d1002281e8c057a032b02778139c0a2a0f6104368019c1e360f19078e83ce40d720663035383e2c1eb6075503b283c9413de048d05098399c02de0e0907c7838ba1427066303e8804c41f0e04c7078f427be0cc607d100a38052402de0f8706b5838220eab07d104f781ac200cf086d015e81e8c0fa20649033c81a640c5606a5034881a4c155e00e703ac83e641dbe0113008a8086c054e006500338329c052e0295000f801d400f20071034e809ec19da0a39014481d5210db02bd03d181cc40fa202290324819e40d32062b035281a440d260aaf03ac83b7c0226021b01538329c0eda069d0724828e418c20755861f81a8206570045015e81e8c005a08bd046182324118e086903bb821d40fa2032b043681d5414260f1b078e81abc093e0a0c8509c1a940d360581024f83bbc141b043b0504c0fe407de01468436c0cac008a02bd03d181cc4005a08bd046182324118e086103bb821b410ea07d101bf828241e360f19078e81ae40cc606a707ad816041f1a0f2307ae837a4189e0bcd000c8006c005e06a9016f80b0c1cee06b5009e8399c02920121020383bd412e90a0983d180af406fe07d1035281a440d260581055781d641f3e021b065381a7409ea09ef851c8112412b704030437c103c0291032b802280af40f4607310016822f4118608c90463821a410c207770436821d40fa2086f03aa82b3c100e0f1b078c83c740cc606b307b3809fc205a043b051480b7c0656012701618051c12a30143073341d56057a07a3040e8206c103e07d10115808a4044e0649031581a940d360691034981604155e00e7061e8086c09ea0f67034e8329c0ea20755059c82cec0e220b19072b83d7c1c9e055b05338251e111a03b48437c0af40f46037f040383ce41f150807834881a7c0f6b0aaf028dc0a9c17b9037f8115808a4044e06a5034881a4c0b020aaf03ac830f4194e00af827a81a72008b073100168230c119208c703bb821b410e207d10374819a40d2e06ab06df816040452001506ef81d4400de014f003e81b8c008a04e70271825240dbe011f00a382d6c091a000700578061e1ee602fc8022c1cc41b7e0777034b808a41bbe007d03718053c10d2086d043a821c40fa20045036f8127c14ca0c17007bc04ac028d007d80028049416b5004580a78071c0d2e02290398836fc0cd207d1008f83b24028e0b5b02468001c060602fd04a380b64073e037f05a6400b60fa20fa7001681e8c008a096b05e3803dc09ce04e502718269c138607b5007381d640b560c4900c3827140a36095b05e58358c12920113003782dbc141a007d06c54146e1892096b045780e6c146e0bc9043d8138c138604e504d381d6409c20e8d0445826640a3605db0522832ac1f8a033a82edc21ec115e0e3b04ae8121405d9018781cd8270c134e0759007381ed40fa201e9008d8015402f60d6506558061c148e006482d5c269c12da02290289403de1f4e004504b5822bc178e002d015e81e8c0b0e07d1007b8270c11be02d507d28176c1892039b026a826640d020a37043d83a341c2a095b05e5836840b560abb028f8278c18ee09e905048284c13fa009306aa41a0612d608af062482664073609c3015e81e8c0fa209c505ee80a9c055202b300a383d9c024e0f93021d82134134e00e700878268c0d01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x238352816140cc208af001681a8c0576062b0324801140e62081d040d8207c1e1e0b3b06178008c0d36014501d48379c07d203bf019581a7c04fe00050092813bc052a09d1015780094062e01bf04858283c13b90145833081a940b0a08c3034a800b40046069b03158206c0e62081d0324822bc1e1e0b3b061782cf40d4602bb0723801140fa2069103db81d44003a04ef034f8127c13de012901fc81cec152e0a45021d83e4c10b60a1d034e8299c064e048d00a282574133e076b03d081e7c16120a1301f480eb4080a0a1500fb80a7c055a0da70035806a4049e025102e08287e06de06928509c1a8c0f6e0679040e8206c103e03bd04d081a4c1cb6024f004a8039404c6026d005e4267e0b0a) (ReplayFast.packedGroup 0 0xa2c047c00cd))))
def a8 : List (Nat × Nat) := [(17,0x7e83e01d80c105802a010e08403f01f00f206102c012408003801a80a0030008), (22,0x1fa0f807882100fc07c03c81840b004901c00d4030008), (34,0xf005401e40d2049), (51,0xf807802b015008404001e40d0058028013408803801a80a0010005), (62,0x12904201540920350120030010005), (87,0x1fe0f107782a009c028), (123,0x14806403140d00580280124010005), (162,0xf807802b015008404001e40d0058028013409203801a80a0010005), (195,0x3e01b00c005a02a014009904a0220070018), (405,0x8003fc1fa0ec06a82f015a0a004f026410e07c), (447,0x3f41e20ec06002b81580a804001f80f2069026812408203801a80c0040008), (514,0xff07e83541920c105f02f4150099047021c0ac028), (631,0xf804202000f206802c015409203801a80b4010005), (650,0x3c010007103701a00a00300100038018008), (653,0x14107c02000f206802c0154082035), (725,0x5602a010c08403c81b009204101c00d4018008), (749,0xff07e83541820b505802781320970440218030016), (832,0x8003f41f00ec06a03401900c105802a410c08403c81a00c2058026012408203801a80c0030008), (938,0x1600a403fc1dc0d0056023810e08003401840b004e02480b0040008), (986,0x7c030010007903401600aa04101c00d405a020), (1027,0x1f00d406002b015008003c81a00b004101c00d4050020), (1078,0x7802000e2068028013c06002f0100038018008), (1079,0x2900cf064031c10e06802c0140092008), (1118,0x3c0100071034014009e0300178080018008), (1121,0x4001fe0c105b82c0132040), (1187,0x30017a0b4056027c13803c), (1192,0x2900c906381e40b00500248110052008), (1197,0x148067831c10e06802c0140092008), (1209,0x4001fa0fa07603681aa0c104f024811407c), (1258,0xa483fc1fa0f8076037018209c04c821c10007c03c81a00c205802800e006a020), (1284,0x14806a833418a06802c0140092008), (1286,0x14807603701aa0d006682300d00580280130092008), (1294,0x7f83f419e0cd065830416009c04c823810e040), (1295,0x7702f81600aa054023805c028), (1302,0x16008003fc1f40ee06782f810007e03081600a0020), (1330,0xff07e837c1b40cf06082f412408a)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x261052f837140472080304cfc2304075209d28401c18b40d5a064b05c841f360c7a07bb00228011c00320c4f05fb80aec08b20833039881f441ab20295053081ff404f60281078a80594064e062d03568192c0d52093b06258285418de0a5f035381ad404e6080283d4c1eec05760f31002281cc40fa20015054f80a74035a021700378099c1ab2029505308098c14be0dc5013d809f4050207f503c4818fc0cba068f0378824ea0f130f31078a8127c115e0731040e8206c0b0a016502ab81584075a03ab02a0832ec19460acb04d081e3c109e02d901848292c097604bf03b781dac0f420215003581ea40f1207cd03e5806a40dd9078985da824ec0f1201ee8017c008c005a004503e8800bc0576070f033a818f4115e00690474c377c087f0a9f011d401a60c7a0753008f8005c0cea0833045780a7401b2014f06d582d6c1cce014703838001c091a0327064e80c0c0db2070b05e4820b4104e0131014681c04053200a70068800a40d9208bb0640400be0046002d002281cc4103a081b040f800bc0cee063f032e81a3c0de20aed0387822bc10660ddd03dd81c641d5a0b3b06178005c023e075306ef801a4053a0b5b01938001c0db60c9d050a81c32005f004503e8800bc178208e9000b810fc133e067503dd8098413bb026705524267e0ea600170457808ec1bbe029d0133836ac052a0261014081c1c12bb0165035b410fe023e004503e88057c087d08e9801782f04008a073103e8811640c7a083303dd8196c04c202b50133809cc052a0a61062780a041e2a032700b281aa418960c6f050a81a9c0d6a0803842880b841e790165845781614103a081b046080ea407d203bf0406815741946078d01658296a005f05850022820741036081f03e880594005e071f039081c8c0e4a0017008f81d4c167a015f0401819d40cc60b0703dd82a9407520ead014e8053c04ce0c8f038c83564052a0e67052f814f40a7e071b013d809f40ff608cf85988202e165608f505934200e002e0585002281f44115e0833011d8377c053a014f05ad8399c028e00070204812340606082d041380b641f1207cf81d480caa02bf0753000b82a7c0cb6029d00a782d6c0cea0d530003822bc064e0c9d036c828540e15002f80b2801140e6207d1022c818f40cb6015f0430823041176067b031681ab40c9606a7001780c9c0d520c4b014e835641f6a07ce8193c20cc115e032683e7c1eec008a0c4b01458099c14be0d708017c1eec10660045039881f440f9e029d01548313c1ae60e6700a3800bc0d52040907a241f3e0c9606ad0316819ec0f760045039881f441ab20295013d809f40f9e014f01398313c14be07fd049d41f3e008a0295013e809ec1ab2064b0356818b40cf607bb039881f441cce0147020481fec1f12093b00178364c14bd015f83e8801140c7a065b022c820cc115e016502c281cc4103608c30346819ec0c5a06a903568192c0efe0d59014a828541f6a028f0145809f40d6a093b017083274201a048503f68253c0596015f074e83a6c10a60a1c83bfc1eec053a02b50627835cc04c60c6f035381bbe077a0851003341a36115e058501d480fa4077e032a832dc1eec153e0267049e418f60dde081d040d8207c0c7a065b0346833540eef0f83059c417061d5a0b3a80b2c01140fa20165000b8047c0ea6080b0457810fc04760047014e8053c1b560b5b07e781acc000e050b04608383c0ae30705050a81b520a1708330812410fe008a07b3054f813bc04ce093d038340596008a07d1022c83c54115e0833013f807a402360a61015780aa4038a01bf07338002402ca08c1045d840b4055b039107ff40596115e0a61014e82a7c047605850461805920477058503dd81eb40d6e08090364405960f9e077f053080a74153e02b50155807a40b0a0731040e8206c17ee0047000c8006c010603a906cb80fa413a20359046780efc0eb6084900c081f7402f60ca3044a81d341006055b05c882e3c047608e901318063c02c90083813f828a414c2029d054f80ad40d6e102d013180ef410a2008301948019e0a1a036c8011c00b4008a0731040e8206c103e07d10351819240cf20661031581a9405760b3d04578161400460bc1003381a6c088204ed026f81a440f6e0261015a809a4052e0295013f80a040d3e02ad043a8218410d208bb03498142c16760c2f03a880074140a0a0300328013416c203ad007680fe40aba0ef3021f8150419460b0904d081e3c05b20309072e812ec1d6a069c8285c1614103e0711080882c641ebe055c8156c1a440b0a066104578391c0c56064903988207410360f0f046182cec0d2a0c2f050a80a3c0ea2001d03508019405c20c9d024280eb4129e02cb06364019e0b0a0661045781a8c0576062b0324801140e62081d040d81f44055a006703488230407520e0f07878373c07d20695059d81a4c101a0c2f03d88047c04c202b5013980a5c052a0a1500a380534051e02810350812340812055d0170815c408f100678330822bc055a06a3015d818ac0d3206790324801140e6207d103db81d6404c202b50134809cc052e0295013d809f40a1608c1045d828140d26004f02e0835c400ce093a82e0c19840ff6028b00a481a54091a0c208285c0ad40eb205850330822bc1c8e062b032481cc4103a081b07878230c16760695061782854003a011f035082d84000e0c9c8156c1a8c05760661002281f440d3e027f00f48046c052a1027015480acc056a069d07e7809841c660853046a8100c0ee6050b00a2c28e4089100238352816140cc208af001681a8c05760e47002281f440046087503bb821a4118208bb034881a4c028a069b015681a7c06ce049f03a880074087603f901f78051c140e06950193c0e4405be0a368156c1a940b0a06a3015d818ac0c920045040e8206c103e07d1013f813bc052a0b39015980ad416760263038884044049e0253058c81a741ebe100f02ad815e4141e049b025e80852028b069102c281a8c008a0235013080ad4052a027f034f8051406cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x705073b81cc4028206fd00a48235414cf0d4f076b429160b0a081d040d80944049e06c501de8214418e2036f069180eac096e0cfc8156c20cc115e014f014e81f44028e0b5b00038142c0e0a0a15015681b5214270833045782074103607d1038781be40e0e058501938127c0db20a15014781c2c05c20c9d0242839dc129e047901658281e096e0a03850c81ea61946055c8023c00bc0046081d040d8207c005a0459031e81ea4008e09ef831f819740d1e06f105768274e1f0a0b388023c18f40f7602bb022c83cc4008a073103e88011c053a0267014a8298404c20a5f06e2809f405020f15011c805940f9b067b04014011e0c7a07bb015d83cc4008a073103e88011c17ee0019000d81f34056a) (ReplayFast.packedGroup 0 0x2916148a0ac7845d81b12152b))))
def a9 : List (Nat × Nat) := [(17,0x1fa0f806082a010e08403f01f00f206102c012408003801a80a0030008), (23,0x1fa0f806082a010e08403f01f00f206102c013409204001c00d4030008), (35,0x1fa0f806082a010e08403f01f00f206102c012408003801a8060010004), (51,0x7f82f81600af05302380de02e), (52,0x4a41fe0f8078030410e08403c81c00d0058028013409203801a80a4030008), (65,0x7f83e01e00c105b02c01580a804382000f206802c01540a003801a80c0052008), (162,0x16007f83b81a00cf063023810006102c014009c020), (175,0x1f00f006a830415008704202000f206803081600a004d02200e006a02d0148060010005), (178,0x1fe0fd07a03541820ad04c821c0f8040), (285,0xff07e83c01820a002000c4058029), (342,0x2520f806a030413208704202000f206803081600a804902200e006a02400c0030010005), (403,0x1aa0c105b826410e018), (543,0x2500ff07e83c01820a805001a008003801a80c4052008), (645,0x35c1920a004c825010e018), (696,0x5e01f00d606a02d810007903401840a8038), (736,0x1bb8ad20a20490108044012), (798,0xf004382100e0004), (813,0x7802a0100071034014009a03801a80b4052008), (838,0x3fc1fa0ec06a83041600ad04c821c0f8040), (887,0x7f83041600af053021c0de02e), (955,0xe040a204902281080420110048014004), (959,0x5e41fe0f006082c01580a8043821010007903881a00a003701a80b0052008), (964,0x2c014e09603fc1fa0f4076030413208704001f00e406a03301900c205802a014009804001800b4048004), (980,0x4001fe0fd07a037017809e04e024811407c), (998,0x16d05600b000c004), (999,0x8003fc1fa0ec06a830415a0a004f026410e07c), (1025,0x2da0ac016008800c004), (1029,0x1d08e2e70307501a80cc064), (1127,0x38b9c0c1e40ea03901a80cc064), (1140,0x4a01fe0fd07803041500a003c81a008003801a80a4010005), (1198,0x7f83f41e80f006a830413208703e01c008002c), (1231,0x3f41d80cd06082b414802c), (1257,0xed40a204902281080420110048014004), (1262,0x5c415007102480e0052024), (1271,0x3f814409204502100fc004), (1281,0x8003fc1fa0f406e036818209e04e024811407c), (1283,0x10007f83f41e80df06e03681ae0c104e024811407c), (1289,0xbc05201fa0f807a03c018209904382000fc07c03c81dc0e006803081600a804c02480e0030008), (1314,0x3fc1fa0f606b83501820a004381f80e206f02a013c08002e), (1331,0xb803fc1ae0d0067821c100071034014009c030), (1354,0x5c029014607f835010e08003881a00cc05802b01500a004e0248108060008), (1379,0xd406082c40a802e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b053080bf4060a029d015480ad405de0827041783f3c1cce026301048108c0b6605b106294151e103a081b040f827ba008f073106df81164115e08c501cd82f940c7a02bb011383124103e07d102c28266c077603c101de80eac074e03a900238137e1f5a0f43051b83ea41792033f048380c5400420027035481a9c0c5a06ad035a81ec4142a028d015280ad4019e037780698098c14be07f9015fc025c1a890047822c831241e2a0ac5013f80bf41a860295019e80aa4084e0fce8011c1cc4005a07d100228008c1a8206e70374836fc1a66069706ef80a74029e026705308098404c606e305e08011c0dbe049f015f8219c10e602f784b18305c1edd02bf8011800b41a820697002281cc41b7e0d3306ef80a7414c206e3037381ba40fa2026701318011c0dbe049f000b81a0c0dba04a9014a809f404f60a5f06ac81fd4177a09a5013082f040502014f0060801bc0cd20833040e80bdc0b0609bb0077811840d9a02df029c80a44057e03770426812fe097e08db060b412fe0dbe014700a4804ac0262041d84b180e3611a606e081bbc1b340cd206e3051b80e3401de0751034b8005c0d060651003580ddc05a202cb005e80ed40f8a04be81bbc1b340cd206e3051b80e340dbe0697000b81a0c0ca203030246839e4028e0149005e804ac026207c5054b81b840136042d01bb81072057f06cd0334820cc05be0a3701c6803bc0d060651076580afc017a0791025fc232c01350461834b81cc41b7e00170334820cc142a06e50765832741e860383069380e7a05ef07310011836fc005a0697000b81a0c0dba06e706a0801140dd20d3303e88377c04ce02630023812a40ea2029d053081b8c0dbe049f014a809f404f60a5f06ac81fd4177a026105e080a04029e06690419820741036055702b0833c401de053d029f8150401a206cd016f814e4146e029101c680afc083a02f7016880b2c16b603b50651804ac0f1e084f01e380c2408de0a97025d83a5c0bb20e9a820ec0c0c091a014700a4804ac03a603db874b811a2057f0833064e807640596014902e880ed201a30669041982074103607d1050a80a3c0dca02e1064e839dc19ba02cb06ba4011e0d2e073106df8377c053a0a61037180a540502026700a78085c002e066903e88047c0ea60e6700a382d6c0812048d000383dd41eb609ed023381d9c033a041d0370800be1a9e01448011c20741036081f001681f440046002f00238005c07b602bf015d81c3c0cea06f90457803440d6e08c101d4813b4109a09d101f48379c06b6031701df8242c135a04a302ab403460cea08af037c820741036071f039082cf4002e07250391801140f660a9f03a880a7400de014f003e81c1c064e049f022180a6404f6027d01408059401a2013901d6831c40aae06c905e08307a027300650402801aa01a3070700b281b640df2049f054f8078400de00d903d9822bc103e013905e08137c09d20e7301d6803b401ca009f0638815740d92053d02a1800a4166a00d1006a82c940f2e0b23070280c6e15ce024385fa83a9a027306f903838127c115e081d040d8207c0ac20557029f81504075a03ab01d382864135e09a1018d81e3c109e02d9012182ee4061207eb025b812fc09760975038581c0407ea0ef5009c82a5c1c2201df074d83ad40c1201ba8221c19d4064e06d90419822bc103a081b014680a3c0e1602e1064e812141cee09db066e8253c05960461050340f6e00460047000b81c940e46002f00168011407b604a90221819d20953004503e881eec154a029d013383564052a026101318297c04f6027d05e081fd408bf0bb9011c4110e115e070f037c81adc047608c102768377c0d1a029d053081c1a07b7081d040d8011c0e3e0721059e81c940e46002f0011800b4008a081f03e881ecc153e04ef014e8099c1ab20295013d809f40502019f033a819dc0cda0b0703388098c14be058506e28127c1d5a07f502b080ede0e3202b9829e814fc119e071a80cfc0a74052a0281013e809ec1ab2026700a780304042e04ef03a881ecc103a081b038f81c84167a0017039281c8c0e62081f001681f44115e083305098098404c60a5f05e081fd4176a0a9b05d98067c15da06fb0384837e4093e0327036d82854051e070d0170832741e860485073b8337407060e030165811ec05860f0505ad8115408be0457054b82ccc0572058901db80844042a055903d0807bc123e07d903eb8151c1d36088d02218234c19ee01410588805240e260cef056c8245415b60b29075382bac15be0ae7057140ae61e0a081d040d8155c0ac20cf101d682864123e0547005e812a40f8e02b903ec80852033f029d014a809ec0e460d5903e881ecc005a026702778053c05020a13013181fd40e4a027d052f82ecc176a026105e0820cc115e021700d681d44002e081d040d81614148a032700cf81b44093e055702b080eac0a820ca30565826840f1e084f016c80c24149604bf03b581e84146e04b7025d80854181606d300f7804c4035307d700d44067e053a0295013d81c8c1ab207f50392809f4176608af01408053c09de075103e882854051e0b1b043a821a41176019f009580f6c127e06f681edc1614106608af0170832741e860485073b8276c07b60b6f822e8155a033f083300a78005c0e4a073107338051c16b6040900a08067c000e024f064e83fea1637016502c281c8c0e4a0bb300a78030400de021703a881ecc002e0721038f82074103607d1058d81cec02560b5d037b8127c0aae0561054b80eb4075603a7029f8150419460acb005e801ac0f1e084f03d081f14143a0a57075a81bfa16bb05850419822bc103a081b017083274090a0e7705f583374059609a1025b8303a1637083304578053c002e072503988399c028e0b5b020480504033e048d000380944049e0c9d018183fec105a082704c2429160b0a083304578099c029e029d039280ab40e760a45036a825f607220e3d01dd80b7c060a097d044c80faa148b07f503e882854051e0705054a8093c1489) (ReplayFast.packedGroup 2 0x81d0398836fc08b208af01cd82314133603ab040d82f94077e0ca3050c80ea4074e03ad01de80f0407760585031e8089c189207d100238108c1e860a37040682f240b62029f0152816240d5206a7035a816ce00520e1c82d8c1eec0576029501408158417820261013483d5c0b1307bb07e64108e0c7a07bb015d8089c08b20c4903e883c54158a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2bb011381164073608af046283124103e07d1026f8130e0a8e0459062483c54158a02fd01828350c05de033d019f8109c120e0493026c8130c084709110487815fa008f) (ReplayFast.packedGroup 0 0x137e0a8e03bd01e080eec0c7a))))
def a10 : List (Nat × Nat) := [(17,0x7e83e015008704201f80f8079030816009204001c00d4030008), (23,0xb805801fe0d0067831811c08003881a00c20580280138060020), (35,0x3fc1fa0f807802a410e08403e01e40c2058026812408003801a8060010004), (104,0x2f014807f83f41f60f806a830014008704001e40ee068030816009204001c00dc030008), (156,0x9602b00d603c01800b404800c), (207,0x9483f41f00c104c821c10808003f01f00f2068030816009804902000e006a02d0148060010005), (212,0x14e06701780ba05b028013c08c00e), (289,0x1b10c96042), (348,0x38183fc1fa0fb03901a80cc064), (351,0xd4066032010806e035019802800c004), (379,0x5201d80dc06a834019a0c004601a00b00500260124080008), (397,0x1bb0c96042), (443,0x17009b03c016c08003b01c40d0064028010807c03801b80d406002700b002800c004), (454,0xd1066830009c040), (475,0x37783fc1fa0fb03901a80cc064), (493,0x3d01e40dc06d03581aa0c404a02480a8052), (526,0xec06e03341880c00460138098040), (529,0x4001fe0fa074839c1bc07e), (545,0x5202000ff07e83c01b80d5060821c0f807903b81c00d00580280124030008), (559,0x3b00f807203681a80cc0640260108058022), (560,0x5e02680f806a83001500a004382000f2077034018408003c01c00dc06a018), (596,0x3f41f00f005402000f807903881840b004c024810807003501600a4048022), (607,0xa403b01b80d5066830011806802c015c0a004c0248100010005), (609,0x4001f40f8078035017e0b805a02c01520a004e021c10807e03401840b004901a80a0030004), (623,0x8003e81f00f006082fc1680ac054827010e08403f01e40c20580248100070035014006000c004), (675,0xfe04382100fc004), (708,0x9602b00e204d01e00d405a029), (728,0x2f010007e83e81f00f006e035816c0ac03e01e40e206803081600a004d01e00e006a029), (729,0x26c0b603c815c07c03801b80bc052016), (1214,0x10007f83f41820b705002641100870420100030014), (1454,0x14807f83f41ec0f406b83541880c1058026410e06802c01580a80500248100030008), (1463,0x10007e83d01d80d506982f012a07c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x273004f80dec140900d1824f8089c052e07d102ae8155c01a206ef8139837120a1f0c49079f40dee0dce022706a080a5c0cd20c49040e8206c103e07d10366836f4051e06e5017083274090a0f17073b8253c08f20ef1016580dec096e0567035e8225400a3005104ab4110e003a075103db8047c046a093d0405802b416c1033783738089c1a8207d10371809fc09de0125014a81aac055e02a9015a822fc1d920147036f826ac10a60851037081af405a7024f05474067e008e072503918008c1892002d03e88231401320337000b8067c0cee070f045780e6c057607bb05f28233c064e0f43051b81b6c1bde070d05e482854051a029d015280ac4056a00d30025832f415160263052f8025c006606cb03818143c1bc60259047a804a41775019f802380cdc002e002d001180264118a081d040d81f440b0a019f015d819d4115e039b046182f9413360e1b036c80efc075a03ab01d481b2419460d35035b832f40ea2029d00378053c00d2007d04a481be40e0e0bc1024f81584088609f080cfc1614008e0337000b800b400460099040e8206c0fa2019f033a80b4c0eea085f0439822cc115a08a9065181f14075a03a701d480e841432091f0331819c40ea208488169c19d40f760585000b823140fa202d3063380eb4075603a701d48199c123e0663033881d4410160bc1011a819b4093e04c1014e80ad40096093101318010c0dde06648260c1614103a081b014a828540502067302b081504194609a101ca4067e0b0a0047019b8005c005a0023004c823141892081d040d81f44115e039b046182f9413360e1b01df80eb4075603a701d48328c1a6a04c1048f8067c1e860a3704068209c0c4202a3015a80984178205610140802d40e6a073b047a418860fa2062102d883de40da1091f800b8298411fb02a3066b4067e066e0d3500238005c005a0023004c81f440d6606d5036281d4413fa080b011a8067a098308af0011823140736099b01d4816141c3608c3002380cdc002e002d004c81f440db206c9035b832f400d2019e819bc00b400460047004c8231418920731040f81f44066e06770387822bc073602bb05f28233c064e0fa907a1828dc0db60def019e80cfc0e1a0bc90413820bc05b2028d048380094142a02a5015880ad401a600cf05458025c0e060de3047a8047c0df608d304db81ae41dc609970260423d605520b5500a38001c17bd04c1838181c3c0e4a072303db8098404c60a5f049e808cc0ff20bab037d8010411a6025304ce8314c1e0a04c08467c19dc0fa20709013f813bc000a0125014a81ae4055e02a900df8051c029a01e905f981bec0e1a09ab00988232e10a60702819bc00b400460047004c82074103607d102c28118c0cea02bb019b81dd410be08730459822b411520ca303e280eb4075203a1050c8198c0ea204ef000e819c410930495040582f04046a05610336833d4050203f901f7836c2101707b704e641f160cea02bb040e8206c0e3e0721059e82c1c0b0a08c503e881f14191e0bc102208157405020295015a809841c6607b103ecc19940f8f031d02868261208830bc103e8811040cda011f03a983ef20f8b07d1067d809fc09de000500928198c13660a0f00f48156c09da066c819bc207c008e07250391820741036071f039082cf400460463058383ab40e32071b0016819d405760585004c823140fa20c67033380b4c075a03ab01d380ea40cc607b703a8813bc003a0671019b80a7c054602a9015a8019418560139050d8098c1782023303368127c0ed60561029e814fc19460b31042782c9c11ea0b2b0125809340f2f0665018e826120ed7028102948149c016a0b31039d82c9c029a08fd03fb83132066f03a9033180eac0b0a0c49040e8206c052e0295050a80a3c05020673019b80e540d070a19065182532072b078f042783f72066f03a701d581614118a081d040d8207c07a603bf04d082034194604af022a81584190a097f019f40b4e0b0a0c670333819d4057608c5040e8206c0fa20c7104cd80fa40cca039501df80ee40f6202d3040680cdc19460c8f02ae8119617820281051540cde0cea066503d88207c0e4a0723040e8206c0e3e0721059e82c1c1d5a07190232821240d0602b501308098c1782025301278323c0aae066f029f815ac0a520a6d04ba80cdc066606dd8206839ba0d070675014b80a54051e028102ab81574178204ed0275815bc04c2066d04ba809cc023e0dc300a3411960cea07b1033181d440d0602b5049e8098404c6066d05e08093c14d2084b02ab819bc08ca0d5e8341c1ec40e360297014a83ed40516027d01408155c0aba0bc1029e814fc04c20b31013482814009e080a8169c19d40576081d040d81c7c0e420b3d0583816140fa20cfb013f813bc000a0125014a8198c05a602af015a806fc04c20a0f00f582f040ca3055b052d8328a08c708c506248207c115e039b05f28266c075603a701d480ce41fee033d01f3c241c067d009984628312404560229011381c3c0cea0585045780e6c07ca03e7019e80eac074e03388023c008c18920731040e8206c005a07d106df811640c7a08c5045780e6c044e02bb05f28151c0b0a099b01dd80efc077a03b901d680eac074e03a9050c8328c008e0f31024b8137c0f760099078a83d0c146e0827031080a74053e02a3015480ad404c20263052f837140ac20651014081eec044e001506c5808cc197600b5065b81fe40ef202d102ec80bf40d9e048d023182adc025a01468310c1eec05760227040e8206c103e07d1014a80a040ac20bc106e2809a40c420e5f03ad830141ead062181398099c11b608d30310402660c7a07bb07988089c0e620a61014e80a7c054602b501308098c14be0dc5004c819460d5206a7033d8200c197a0609800c808e20133027f03dd8089c0e62081d040d8207c002a0d8b0119832ec016a00bb065b81fe416720779000182cec16160b11038982b640bb206cf0751824ec01320b2082ecc005413fa0a1b02e8c1afc127504df83988137c1b7d) (ReplayFast.packedGroup 3 0x26d840e8206c0a92083104158102c0dc2024f012882a840d7900d1862480cdc0cd206e701138143c0d9a0dbd03728327405960f4301c183b2c05c20d41014b80a3c05160295013e809ec0e4a0723038f81f440d5607b703a880074088606df0068803bc101603b5011681e44119a0bad03e28098c04d602690136809cc00d600bd073b80174018600c5066e83bc415060e7e83e2c1aac0f6e06e502a4839dc081601510370801ac049e005c82a4c1b9419ba0ef1025a80dee132206bc8068c127c0dce06ab03db819a4044e050f0366836f40dca0f4306248327407060d41014a80a040fa200d102c18152413760bc106e28202c04d2))
def a11 : List (Nat × Nat) := [(35,0x7e83e010e08403f01f00f206102c012408003801a8060010004), (40,0x7d02f81780bb05900bc05a02b), (76,0x1fa0f006082a410e08403f01e40d204902000d4030005), (104,0x2f00ff07e83e01e00c005602a414008704201f00f206102c012408003801a8060010005), (207,0x7e83e018208704201f80f8079030816009204001c00d4030008), (310,0x7f83d81b40d706a83001600a904e025811008703881bc0ac040), (361,0xb803c0100071034014009e02f), (411,0x1f00f006a03001520a0044021c108079030816009204001c00d4010005), (445,0x19c0c005701c40de040), (458,0x1fe0d705f028013e087), (499,0x7483941700b00548298110028), (544,0x7e83b41ba0d504c02000c20580248080030005), (545,0x1e00ac04202000ea071034014009a04901a80b4010005), (561,0x7f83f41820a904c821c10804001a80a0030005), (562,0x1fa0f807a83c01da08003c81c40d005802800e006a030), (608,0x17807f83f41f00ec06e030414009c04c021c10007c03c81a00c205801c00dc06a018), (623,0x2000fa07c03c017e0b405602a413808704201f80f206102c012408003801a80a0030004), (647,0x35416e0a9050026410e018), (744,0x2b80e406a033019005c022009002800c004), (748,0x26812805a02b80f206a033019009203c01c00dc06a03001680a4044012005002000c004), (772,0x2d80ec03e01b40d404c01a80b0052025), (784,0x17808003f41f40f807803701ac0c105b02c015c0ac04c823810e08003e01e40e2068030816009203c01c00d4052008), (808,0x4001fe0fd07603701820bc056828013c09404902280f801c), (833,0x10007f83f41ec0d706082f817a09e04e024811407e), (878,0x3d81dc0e8073833c14c087), (887,0x14907e83b419a08003881a00a0030), (949,0xe0614809a03f41ea0d505a01e40e406f03501a00c8058028012407803801a8090010005), (971,0x1fe0ee06082c0152098047021c05c018), (995,0xff06082c015e0a9047021c0de02e), (1004,0x1fe0c105802a413008e04381bc05c018), (1029,0x3c015808003881b00d005001e00b404800c), (1125,0xfe047821c0fc04e), (1127,0xfe07c03501700b0050022010e08404001f80f2068030816009203801a8060010005), (1146,0x2f20d505c028013208804201a00b0050024811006a02400c0030010005), (1150,0x17905a01e40aa03c01c00d4048005), (1167,0x7c02d010007903401600aa03c01c00d4052005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c3817c8275c0d2a03b5854f81aa205f306a1054f81ad20597049f02c2818f40f7a02bd03d181cc404c60a5f06e281fd40aae021f057780ea4042e0a9f00234034608b2063d011380af417ba0f15019380a5404fa027b014b833a40b0a07bd03d181f4401a2027907ad8087c05f2012101d180b2c01e603a902a6816c40767069504eb81a82059707a3078a8087c178205850457820740aba053d02a082b2c05960b570233811a41106048b074b81a8403a301d1010840e8e0b0a08af041981e8c193a0f43016580f7406cf0acb02ae40be604e60267013c809c4057a07a303e88051c029a05f901088075c03aa06a1036b837a4153a0c4e810fc161411ce0b408068c18f4044e02bd05ee83c5419d20585045781ef40f460731040e8206c103e07d101318297c04c2093d03fa82f04008e08c101d482d140656055705a080efc109e0a0f024c8087c042e0e4d01ca803441cbe075b017a80bde0f920bf8817ac067c13ae01dd833f84102033f06590344824ea01a30585045780ea40656078f042780b64077e0309025d8230410d6045301b380d640b220de88023c19ec0c5a06ad0325824ea0047002d03e88008c1892004700cf835040dce06e903348089c01a20775042f8219c10e608b1007780774055202b301078283c05ea07b703d881aac0d7a03a3008f804ac0dbe04ed04b140bd6056a02a9037381f4404c6026105e080bd405ee06de817ac0acc055207d1008f81d4c028e03a300a682dac0d7a019d02048094c028a06e080eec1ba40eea08b1007782074114e081b04558328c10e6087104338217c0dce022706a080a5404fe028100ee81eec0f6e07b1035581af4063a0d0901a18342c092a09bf019f833fc05ea02f90366811ac1b7a04550372407760dd200ef01da835040dce0227014a809f404f6027f014b80774076503b583738089c1a820297039881f4404f2027301088075c0dca0dbd00ea832cc0d9a09e100a4839940dc101d78170828d41cee04b900eb83372076706df024f81b9c0e4a072303e88098c14be026106e281fd417720bb5060b810ec047203f903a880074028e0b5f010e800040422020f015bc1f4c03dd01dd83738089c1a8202970374803bc0fa2011f03a98077404f2027305b880844028e014d00cd807540dc206e5051c80b84146a0db480eec1d4c023e0d4103738089c052a0281013e809ec052e06e9007781c940e460721038f81cc40fa20263052f80984127a07f505e081aac153601dd010e82b040422020f07ad81e6c034207d300f681564177e0a57015b80ecc074a0079004282dec014a00a705af407760dce0227039881f44028e014d00a180ccc0dca0dbd07a3403be0dce022706a081f440dc6027f000280494052a0ed1015780aa4056602b5036f80704029a021101d18073c0d7a06e503d88117404c500d183738089c0cd20d41062481cc40fa20337006880aa4056600ef045f807740ee607b1035e82144063a03a3008f81b7c09da049f0426826ac0796014906f881b920747085103e88051c029a014305f781b94026206e1028480d1611aa014480eec0ad405520669037383124103a081b03e88098c14be026105e08076c023e023501188051c029a014300ee80ec4074a03330372804c40dc2085306a782354066b04490629838820667081d040d8207c1d7e06bd01298093c042b06e100fdc23541dad01dd833480aa40fa20c4900ed8047c028e048d06ce805340fee014303a980ad40566050f036681c940e460721038f8207410360b5700ee81b94026206e104298353c11aa04490629812ec03f60a390255822540f42079f010a81e4403ce0a57004b8283c11aa081d040f81f140ac6056502b3815641b860529029383a3c068a0a9880eec22fc0cd20c49040e8206c103e0ecb075f82d540d7a002501298093c06b206e1043583b5a03b706df024f8213408ba03cb0372403be01a202b5015980ac4055202a3033483124066e050f036681b9c044e0d41039281c8c0e42071f040e8206c0fa206ab03db813bc003a093d01318297c04c206df05e0808cc093e045d037280a34078600ef01e5821ac10b6084b019982f24105e02d9054581b841a9e04490629807ec147204ab044a8077403b607a103cf808540f2203a303fb81f5414360a568199c212c10b60869014f81aac003a075103db803bc00d60669028781b340fa20c49011380aa408ba06e5014680a8c146e039901da8286c119a0333068b81af20667088d03c88212c10b6086b03728127c056602b1015480a8c044e081d040d81c7c0e420b3d039281c8c0e62081f03e88094c049e024b003c81b8416d607a103cf833dc14ae0b1100f981c4c15b20adb075282b8415ca0ae9038c81dac19e20583010a81f5403be013d016181134066a03210199810bc086e0ef5059640f2e097e06de81e1c1f44189206e703348350404c606df022e81b94093e026105e081c840e3e081d040d8056c07860bc90413820bc05b20a8b065181b84191e0d4f04698160c08920c5300fd828e4112a01dd010a81e840f3e079103ea8341a078706df024f820741036081f04188260c0d7a0851018e814341de2036d009e80f2c0786014d00a48328c112a012b046d8101c0ab20c550459c14a4109305270747420c6093e06e701298093c0dc208d303e28160c1376052902938256c105708d3042981cc4103e02c3022680c840faf042f074741f1610a6081d040d8155c0ab605290651825d40976040d82068112208bb02e1073b83bc40d7a0253012781b8404ef04b50136c234c187d015b842583bca01a30669062480cdc0a1e06cd03738089c1a820725039181c840e3e081d040d81f44052e0295013f809ec04fa0dbd014580a3c0dca02e1064e81214129e02cb0068822fc04da054903d88098c04ee02790139839dc19ba047b025b812d4094e04b9022e822540dc20211010a8371c034a079103d081e7c0fae0ba5052b8056c03dd0549845f82074103606bd042880c741a120343044a8102e079603948136c09b40dc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x909053182a5c10c608db046983a6c0586014900c7816641452069c8124c089c0fa2024b03fc81fdc049a02490514805240d3a098f046d8114e14720c228141c1f441ece0f15022c80af40f46073103fa80a0c085d023385e081614044e081f03e881fa4024607f301198051c1bd205e3055681a44062e03ab0143c230413a1028382c2822bc0fde0285014180a1c101e0453036b8302c05f203bb05494114e103a07d10170839dc1f360479023b812241d2a08ef00a3810de024e0a968217c0b2c1bd20a9f000d8011c079708c1028e40b2e0c920679034c818ac127500d1831e8089c08b202bd03d181f4419d20bdd014b80a541e2a027b013e80c9c01a20f31024f80b2c04f20267010f80e8c09da) (ReplayFast.packedGroup 0 0x63e0a5a))))
def a12 : List (Nat × Nat) := [(17,0x3f41f008704201f80f8079030816009204001c00d4030008), (35,0x5601c80d406603200b000c004), (104,0xbc03fc1fa0f8078030415008704201f00f206102c012408203801a8060010004), (119,0x7f83e01e00e006a0300152099044021c0f206102c012408003801a8080010005), (173,0x3f41aa0cd05e028013a099), (199,0x5201fa0fb07c03d41e40ec07503701b40d406683181820b4054025811808a044021c10007903a01bc0d0058028013009204101c00c0010006), (207,0x1ac07203501980c8056021002800c004), (232,0x2c00e004001dc0c205802b814c0a0020), (235,0x1780a403fc1ae0d504c821c10007903b81a00be0580280124070008), (237,0x14807f83f41d80d506002b4152099044021c0e206f03401600a004c0248100010005), (238,0x16c07203501980c804201b002800c004), (253,0x3fc1dc0d7067832410e04e), (266,0x7f83b81ae0c9060021c09c040), (271,0xb003fc1fa0f407603701aa0c104c821c10007c03081600a0020), (281,0x5202500ff07e83e019a0c1054021c10807c03c81c40da06503081600aa04902080d4010004), (292,0xb005201fe0f806682a010e08003c81d00e206f03381840b004901c00c0040008), (310,0x3b81bc0d7067833410e04e), (315,0x3fc1dc0d7067833410e04e), (321,0x58029012807f83f41d80d4066830415008703c81dc0de06a03401900c2058026012408203801a8060010004), (323,0x3f419a0c105e02b414802c), (347,0xae03700f805f02e815009801c), (357,0x5401c80d406603200a000c004), (378,0x17807c035816c08003c81c80d406803301900b0042020802800c004), (379,0x2980cc02e014008600c), (380,0x12806b02b015006802b00e006a008), (409,0x7f835c1aa0c906002b415209904381c40de040), (410,0x3fc1dc0d0067831817409c049023811404e), (418,0x16007f83b819e0c9063023810006102c014009c020), (435,0x16008003fc1fa0f406e030417809c04c821c10007c03081600a0020), (465,0x16007f83f41e80dc06b835418209904382000f806102c0140082018), (473,0x5e01f00d605b02a01000790340160082028), (474,0x2500b605602a00d003801b00d4052008), (481,0x5e02500f806b02d81580a804001e40d005802080e006a008), (485,0x1fa0cd06082b414802c), (517,0x1fe0d7057828013e087), (518,0x77039c1bc0d0067823810e04e), (535,0x2500fd066830415007903901a80d0066032012408203801a802000c004), (539,0x76037019a0ca02a8130092045), (553,0x2c00ff077034019e0c9047021c10006102c014009c020), (676,0x3fc1b40d706002b41520a004e021c08002e), (1003,0x3c81cc0e406783341960a2), (1045,0x3c81dc0e4067833418c0a904b022010e04e), (1060,0x3f41ea0ea07303901aa0a2), (1113,0x1fa0f507503981aa0a2)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31d0784409261e6207bd011380af40f46073101248152a094f0f31024f80af40f46073103e8833a4052e0295030981fd404f6027d0075804340222015903e781f24094e02cb03db82fdc08bd04a783e881f24093e0459015e81cc40f8a048b04588160c11ba0c1d02638129c05e907c583e881f24057a0297022c81e8c1c12021100eb81f120f9307c903e5805320f9f074703a482afa0f8b0459039880bd4033e050f00ea8219c10e609b100a441ede1e3602ca8118c00b400460459031e8151c01a2001903de8089c057a07a303e883d6c0462076b813880ad40c87010d067480ca601d606128118c1f44004607a3015e800b408b2063d02a38034400320f5b03de8089c0e620263052f80984127a0231032180a9c194a010d03df803ac01d20613014080ca402f208b102c180cac095b078f01e7c213c05b204ad01e780c2202f302a9015e81e8c0fa20e0901088079c02da017903ce8053416d607f700cc81d9c0e92008505cd82ea404b2050d032640ca6057a07a30086803a401d60ca503df811640e62081d040d819ec0d5a062d032582ce4170e0b3b019481dac0efa048b045883074010f0f2d045c82144063a008703c8c14341e11077d815e81e8c1c12021100f38159a0ed70a29034840ca60cf60731040f81fe400fe06a7042881434065203cd001f80db401f60871043483bcc1cc5064383e881e8c057a0f5b03988207410360ce9014b80a540fea027b00238184c01d603b10086805640c86048b04588160c1eba0ca302568131c11ae08e100a38052402da0e2f00eb8066403aa06fe8321c0564057a07a3039881f441c12021100b6805e403ae014d055f81f2c03aa074900cf4184e0aae058304dd4179e057a07d107768184c1f39001983de8089c057a07a3039881f441e2a027f05ee80a9c054602a9015980ad4155e0ca500868098c14be026103df803ac01d20bc1000c808141e620f6702f3822fc109a09d105eb80c3c061a05a702c1838241376021100f2814b40f3a07ef009381f2c0fee05f303f0818840b22062783a381d2416d5062183bc81df4016d05f3811c817ac1771012780a680524024e093482f5c190c0c4e0ba682f3c1f44057a0bdd015983d9c178207a301538043401d200eb065281efc155e02a9013f819ec0d5a062d03258200c047207e900918051c0b2205e702d6c160c0b4f0fa302ccc3bf40aad0591815e81e8c1c12021100f28159e0f3a0a588247c141c0a6a0dc28102c0af417ba02b3015482074103607d107e7807a41dda0e2f04588123c0b0608e102f581864040a079d02b2c292c0af2042f82638150c17a9001985e081ef4057a07a3011383c5417ba02a70086803a401d60ca5055780acc0552029d013f81cc40fa20019021782b3c0492084d02a581f7c0fc2012303f9805341bd20649031582e6416d6076700ce81e640ac7008505cf4152e1782023902a2c15140fca07e702a5837a4189e001b003f82744116e064d031782e420a970649031582e420a8b02cb06f48313c17ee001b003f82ee413a20493845b81afa085f02bd078a82f74056602a9015781cc40fa2011b07e7807a41f16014d0717833040c920679034c818ac0fee040900cc8073c1461001983d180af41e2a0bdd015382abc053a07310403819ec10060de9000c83e2c047100d18011800b40c7a07bd01138116410660547015e81e8c0e62081f03e8822bc0b0a00d101cd810bc054e02a9015880acc056a0263052f8098417820493019383d0c146e018f05e4820b4104e04e907988127c168a021f01eb80e9c0a96052902a28290c0ab303150013c19ec10060027011c41516118a033f01a08168c0b5204d90488815f209d302bd011381f440f7a026103d1824f40d5206b5014682a2c0d620d4f03aa8235411ae04b980598051a09270bc1022c80e6c118a08af041980af40f4607d1078a809fc00aa0f3107b380e24092604b900918051c029a08db02fd82fcc08120fcb02f9812fe10a6014481c4c1614115e07a301d48156c0aae03ed029e82b2c02120a69008780e2401ce052d04858274209730f1505e0811640e62049303e6808e20927039b046281614115e083303d18207c0fa200e7008780424134603ed01d582b2c158a0561017e80c14105a02e1025580cfc0b4605a70249412ae12160a428217c1164005a002302a380344073608af031e8089c106602bd03d181f4419d20bdd014b80a541e2a027b013e80c9c1e860a3704168209c05b202830138809e404d2042f07988127c043e0455027481174044e02bd014b80e6c118a0585045781ef4106607a3040f8039c021e010904d180fb40a9a0a43019f80d040b4605ad0310813640933050502be410be057a0ce901cd82314106607a307ad8087c178204550217811760d5209d7035a411560b0a08af01d482d5c06cd042f807381d6410160589060340a0e0b0a07bd015e81cc4103a081b01318297c04c207f505e08059c008e093d07988127c168a05610126c15041431016782c2822bc0f9d00d182c2818f40f7a0227022c80af40f4607d1006880a74056602b501318297c04c20bc100b380c9c031e0233054f824f415de0f308119c0a740d52069105e681dfc036b08bb03534063e0b0a08af01d482d5c15960c8e80b3c2f04056602a9014e81ef4044e0459015e81e8c0e6207d1078a809fc00aa0acf07b3808cc05060249021781fbc0fca07e700c7806d4075201670350819640c760a9f00e1c2e44047101b583f381f44056602bd078a80154159e0f67013f82f04053a058503d181cc405f2016701d582ab4153e0803011c4059e1e2a01b503f381f940fde02b3015781614115e0731040d81f440ab60557029f815040a8a0acb05c28212c14d2077d01c4800240a5a01c304848079414c60a97046d8237411a60e9b063b81d34171e016680c7c015404fe08af041980b84031e03dd01d580e9c04970ac501824063e0fa20e77017080af4159e0f6702c2822bc106607a303988206c0ab60557029f815041596084b053480e24031d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe77008083bc40cfb093b0253c19f401f2067e8066c0b7c063e053901c980334157901018113820cc05c20a35073b83bc40c9a024f0129804040cae030f825a8348a049302b3014a809f404f60f190165408c6005a0023022c818f40a8e00d1000c81ef4044e02bd03d1808c41e62049f03b583cc4093e063d03de8089c057a07a3040e8206c103e07d101318297c04c204a7015380a8c05520aaf06528043401d600e90309814ac05020627059c809240fc207f303f881884028e0b3b01f78236c1f26043b03ad8213416d607990731409260fa207a303de8189c044e02a903e480a8c053a0f310398808e40f9a084d0124822fc13a2030f031082e44172e0b6b03b381e64010a0b9d033e809440a97) (ReplayFast.packedGroup 1 0x493061700a4404060f7a0227041980af40f46073103e88086c0566021d013c83934194a0297014a81f2404c60a5f03fa809ec04fa0249006680bd405c2))))
def a13 : List (Nat × Nat) := [(12,0x7f83f41f00f006a030013208703f01f00f2071030816009204101c00d4010004), (19,0x7602b014a07c03681a8098035016009400c004), (67,0x5001fe0c005b02b015208704001bc08203f01c00d4060020), (102,0x3fc16e0a904c821c0ee03f), (104,0x7e83e018208704201f80f8079030816009203801a8060010004), (128,0x5841fe0fd07c03c018009904381f80f2071030816009204101c00d4010004), (147,0x148076037019a08c03401600aa050026012408c008), (179,0x1fe0fd07603541820ad04f026410e07c), (188,0x1790b003fc1c007e03c81bc0da06a03401840b004d024810407e03a0180070010006), (199,0x5801fe0fd07603541820ad04c821c10007c03081600a0020), (218,0xc105882b005c02c), (225,0xec03e01b40d40640260108058022009002800c004), (258,0x3fc1fa0f806a026410e07e03c81bc0d006102c015409a04902080fc06a008), (280,0x16007e83e01d808704201f80f8079030816009203801a8060010004), (281,0x2f20ff078030416c0ac054021c10808003c81c40d005002080d4058008), (292,0x5201c20d703401840b0057028012408c008), (293,0x6a02e01680a004e026412c088042015406a018), (294,0x7f83f41f60c105e827812408a), (321,0xb803fc1fa0f807a03c01aa0c104f026410e07c03c81dc0e407103401900c2058028010406a004), (391,0x7f83f41ec0ee06b833c17c07e), (404,0xff07e83e01e80f0076037018008003e010407a035), (452,0x1600a003fc1fa0f807603701a80cd06082e01600ad04c821c10007c03a01840b005002080e006a030), (487,0x7f838414009f04c821c07e01e), (535,0x8003fc1fa0fb07083781b00d0050027812408a), (554,0xb003fc1fa0f406e03541820ad04c821c10007c03081600a0020), (558,0x5e01f00d605b02b0100079034016008202c), (583,0x3fc1ce0c9054821c0ee06f), (585,0x5882b408602e), (588,0x8003fc1f40f607382f815e07e), (595,0xb6057010407e023), (597,0x7a82d01580a5051021006a02d), (598,0x3fc1c20a004f826410e03f), (604,0x2c014807003200f206d03401840b00500268124082008), (607,0x16007f83b81a00cf063021c10006102c014009c020), (628,0xb805802ac14807f83c01ac0b6056023810e07903881840b004d024810402c008), (674,0x5b42500fd06682f015a0a803c81bc0d4068033019009204101f80e006a030016002000c004), (677,0xff07702c015e0a9047021c07e02e), (684,0x3b01c80b4056029414408403e01b40d404c01a80b000c004), (689,0x4701bc09c04201f808803c012007802800c004), (690,0x8003fc1fa0ee07083781b00d005f0280132092045021c0fc01e), (691,0x17c0b404201f80e804401c009002800c004), (712,0x16007001e40c205802a814008404101f80e804401c009002800c004), (716,0x10007f83f41f60f807603901b80d405e02d00f8074), (723,0x4001fe0fd07c03b01c80dc06a03341800bc05a01f00f207403401840b005002080e006a030), (726,0x3fc1fa0f807603901c20dc06a03341800bc05a01f00f207403401840b005002080e006a030), (755,0x7c03540f206803081600aa04d024810406a008), (757,0x2da05a01d008c03c01c), (761,0x1d807c03901b40d4066032016809804201d00b003c01c), (777,0x3fc1fa0f807a03c01d80dc06002f010007c), (784,0x4d016807401c00d4048013), (787,0x2f20500180080016008), (801,0x5e02800ff07e83e01e00ec06e030010007c03c81a00b004101c00d4060020), (830,0xb605701c80d4066032010808203f009002800c004), (958,0x16007001e40c2058028013408404101f80e804401c009002800c004), (968,0x7f82c015e0a604701bc07e02e), (996,0x5200d00580280124086008), (999,0x2820500180080016008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19001180af40fa20dd3035180a74029e006905308356419d20a128000c207410360019038f81c84167a072503918008c057a07a303988207c005a07d10115808a4044e0223011280114165e0cd50387819d4189207190068834bc0002021b011082abc194a010d035b81efc1b9600e9045f834941b9a030d01c981b6401f200fb007e81b241d8a0d190428834240a02050502868142406860e8f03808381403ea0ea7056f82b8c15ce0b2306618058403560df10047c04c40e15000183d180af401a20d2f0113833540e3200450624819d40452022b040e8206c0e3e0721059e81c940e46081f03e880004054e02af055783294021a0101035b81efc1b9600e90383822fc1b9a027f000280494072601c100df81b640faa0013807d83b12000307a3015e803441a5e004506248089c0cea02250111808a40456081d040d81c7c0e420b3d039281c8c0fa200b900808045c0232015900f581b641f6a0001035b822fc009e029b013f80a04027a06f9024f813b4109a061305eb80ec4074a008f0036803d40025006d807c801b410a206c88047c1be4109a04ed024f822fc1a5e07a3040d81f4402560739062382a5c08760abf01088218c11a6070107708065c03ee06c9038580c741a36048505f583a6a002706b7037c821340db20159008c831240cea07a303e88004c052600a7039a8023c022b0767055f4029e0df201af008b804540e4a0cd5038c82ba415ca0ae10754820741036071f039082cf40e460731040f82d441e02076903a782c0c16120ad9038982c44014e0321016183bc410c608530427839540e020b0d00b1807f4034a0255036440c8605c202d903858359c16190293837c8341402960417020a810ea03930801040280232014f0bc3018e8017e197206c88009c1b6418920725039181c841756098b002f81cd4014e0012802fc33340e4a072305d681adc117e0117008a820741036071f039082cf4103e0b51078081da40e9e0b09058782b4c15ae0a6b075382b7c15c60ae7002f82c8c061a0d24802fc2bac0d6e0b2f019082f0c063a06c900488017c068e0b2b059482c8c11f20b34809ec22fc0cea01eb036c8056402320d2f062481e8c0fa2011f03a983d6c157e076700368023c00c200f58012802941a4a00d585e180352011f06d9033a81cc4000e00a7006a8034c178a0bc90161834140296048d020a8119a00db08bf06e5803e401fa0d25036480dcc149e034f03094004e157e0767036c8056402320731000940186023e0d688027c0114044e06b7045f808ac0452067500f581b64044a02bd03d18207c0fa20293014680a3c0392070b008f81cf4025602e1024283e6c0df20201023c811f4093e04ed0426803ac08220457077b82a5c06b60041849083a3a000302bd0113808ac04520045033a831240f4600d1005c807ac0db20fb503e881c8c0e4a081d040d81c7c0e420b3d008080564022e0113069780894044600e703a880074157e0767010080a0405260001009c822fc00820dcb007c803f41a4a06c901a880dca00830751000e8044c027208bf008a801040df2049f02768184c06aa0d2505e180c740d92004f003682004011d004183a88007402260139036c80464023e022f0118801b4014e00610027803540d920bc50684400061a5e07d103d181d44157e0767007381b64022e0113066a81c64103a081b038f81c84167a0725039181cc4103e0bb905d582eb41316013d01188010400020799007c803d4177e0e6d0762807d41782023d00f3838ba027b001d03a881c8c0e3e011f039d804ac0df2049f009e82f0409da0ede809ec1be401ce0d2f011e826bc00da084d030980184087603af046983c040e020ee1002e401060ea20abf03b381b6402b20119039181c840e62023100538004e01aa00d305e2801041792079501618329c0026013d038080e660806014a8100c31240cea029b0146807240e16073b017081214016a01f981cc825ba03d70c49018f80e4c12c2050e80e4c1f44051a028f038580b84090a0f9b023c836d41a2901018697833540e3202bd03d18207c155e0ca5008681adc0f7e0dcb0075803a4117e0d2506e680c34072606d9007c803ec01fa06c9076283464149e05050284825d40e020c8f00fa8160c042100b986978089c19aa07190022808a40456081d040d81c7c0e420b3d039281c8c057a07a303988207c0fa20707013f80014024a029b008080724046201bf035b8283c03d601e900f2822fc0df204ed042682f5c017200e3007583b1413a206130186814b40a7a092304928156c0b06021100fc807f40402070b03808321405c2085304dc404061a5e00450113808a4045602bd03d182abc194a0101035b8372c019a0155045f834941a3a06d9001281316018600b6805cc045c000a027f066a81c64103a081b038f81c84167a072503918207c19ae00b9039b80094157e0d25067580c740db206c9004a80e1e0ec20ec48118c1d44003a0b508080c34bc057a07a3039881f44155e0ca5035b8372c019a08bf06e681b6401f2028d036481c2c10a20d11077540346008a0c490113819d40452022b040e8206c103e07d104578161414aa039b065580cf41cd200250416820a4064206c90606828dc060a0707000380e1c04fe01250562832bc1a920897062081314136601e9037c829bc0e02076506f581adc09da030d04c040066004602bd03d1820741036002d03e8811640c7a0547011381ef401a200190080808c417820261013880ad404ce0273055783294021a0ce9014b80a540f9207bf0075803a404f6027d00548075c04920b39030b81f8c0e2200cd03a48117409da0efb03b5c0af40f460731040e8206c1eb6077d0256c22c40b06055d05ab812b41945074983278275c0cb10711815e81e8c0e62081d040f81f441bd20649034882cec09da0711077d82c641eb6077d07af81d1e0b06055c830bc1cc40c2e00cd017a80a2c14e9061786f481a84051202ca8124c1d1c0e920b7080ebc1f4405c20a35073b8075c1f360211066e807640491) (ReplayFast.packedGroup 3 0x29e0cea083303878000400320023015e81e8c103a081b040f81f44115e00a7046280e6c01a202a5015480ac4056600f5019383d0c146e06d9038582f24104e082f014682a2c0e020a3900808397c089e044903ad81424123a06c9007c8033c005206750419822bc07360a37041680acc118a07a3040f81f441b9a033f048380094121e08f5026c83a3c023e05e3029381be4062a049f022a4040611aa0d1e807ac0af401a202b3015480abc0cea08af041981e8c0fa20707013f81814000a012502fc82fcc029a01c101088073c0e1500d1833a822bc17ba0707019383d0c017306d904eb81c2a014f002d033a81c3c0002))
def a14 : List (Nat × Nat) := [(0,0x3f41f008704201f80f807903481840b004901c00d4030008), (9,0x1bb8afa0a202d010808203f01d00dc04401c), (12,0x3f41f008704201f80f8079030816009203801a8060010004), (32,0x1e40e6072032c1560a2), (39,0x5e02c014809a03fc1fa0f8078035410e07903b81a40c205802481040700350160060010005), (47,0x12e07802b80e006b01f00c004c00e), (48,0xa0821009a0490120050010005), (54,0x3fc1fa0f807a03c01d00dc06002b415208704001f00e006902080fc06e028), (71,0x1e00d6038013c092047), (83,0xfd07c03c018208704201f80f807903801840b004901c00d4030008), (92,0x5e01f00f006b02d810007903801a00b0041), (104,0x2f00f8078030417008704001e40e006802c010406a018), (106,0x26c0b6054829c10807601f00e006e032), (138,0x50411e0500180080018008), (228,0x9702b80da06b01f00c005e00e), (235,0x2f01600a403fc1ae0d504c821c10007903b81a00c205802480e0040008), (245,0x74035416e0a904c821c050018), (252,0x6c035416a0a904c8258110018), (256,0x2f01600a404d01fe0f8078035415208704001e40e8070030816009203c01c00dc06a0240100060010005), (280,0xa082100880350168050010005), (292,0x2e20500180080016008), (451,0xddc57d051016808403a017808803800f), (460,0x2900cf063821c0b00500248118088008), (598,0x1fe0fd07a03841b80d505e02b4132092045021c0f803f), (610,0x2680b403b81d007e03801b80d4048014), (931,0x7f83f41f40f4070837017807c), (932,0x2f00f806b02d81000790340160082013), (949,0xb003fc1fa0f406a82f015a09904381f00f206102c014009a04202080fc07402200e0048014004)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bd015e81e8c0fa200f303628093c04a606fd0429828e402fe06f507e7809560806023d846a8112202ff02bd07b380e2201e708af015e81e8c0fa20055030280014024a05f905f980534038201bf01088283c039e0389037b4001e0b0a039b045780af40fa207bd013082f0404c608c5040e8206c103e017f01f6803cc075603a7011981acc127a000700d281bd20467039b046283124000a091f066b82634035f002507f94001e05020c49038f813bc003a04ab077c802d41d860007062c80646084e02fc80bfc1ef4057a07a303e880424077a010f007381acc0d4e005503028093c04a606af046d81ac410a60754802ec029c0046003f03de80004103a081b000c81c7c0e420b3d039281c8c057a07a3040f800b40fa20ce905ee80a5c052a027b002e819dc160e067102c283ab40e32071b00d780ea402fe049f0220804640cda0c8f010e809e4023e053d029f8098c14be0147059881fd4091e0b2a80bfc155c0aba0bc10276813ac04c2066d04ba809d404e6011f03a9814d4028e014d00bf82dc41b8601910281819ba035f0585015e82f740ce20295014b833a4103a081b03e88198c01ce0751000e8110c1016066d05e08127c0aae056101f080f7407ae03ab02608328c0cce031f0174814e40715005d80008008c057a0ce90053823141892003f000c820741036002d045780e6c035e032707a1828dc104e02d9003b8161400ba03a905ab80fb4045b0ca3010cc20340ab9005d815e80a5404fa027b014b833a40e4a0723038f81e8c0e6207d1022e8039c0ea2001d04058017417820220803bc1b6c13ae070c802ec202c045a07bd010d80864043a027905b68043c00d6026303cc801dc0f8607f505df82eb4033a005d02dd8052204430585040e8206c043e0d5d05a0406be014e039b04578008c057a0001014a80a5c17ba0ce9046283124007e07bd000c820741036002d038481614035e03a906ea80fb40daa03bf04eb81c1405c20bf30182808840aae055f044d8328a044307d105e0813b404c206f5013983f3a035f027d013d823140f7a0725039181c7c057a07a3039881f440d6600e703a8800740886080b037a82f04045a01a5010d8086404f20b6d0087801ac04c6076703cc8042400ee07f505df81b1404a20ee880d2c1614057a07a307b382d22014f0023001f81ef400020019015e81e8c005a07d1005380a9c053a029f015480acc056a094b06ef8098c04c20585033082f04106608af00d280c9c031e0233007381d44003a0c2b008782dac00d6069b0084801dc0ece0b45034980f7407be050d01b6806ae105a0a3680d2c0af40f4607d1034f801540c0a04ef009282b3c0bf2069100a6808441182019904d58214c0d3900a78011800fc0f7a0001000c80af40e62002d03e8833a417ba0297014a809ec04fa00a7033b819840ce20585000b8377c042e026701318297c04c207f505e0806940752011902ab406960e4a072305d6801bc042e0111038f81e8c0cc600e703a88043c13da006b003b81d9c0f3207c3002e82efc0b7a010780d080842014f0001001180af4052e0bdd0674800fc0f7a0019001681f44106608af00538252c0e12014f013380c9c04c206db05e08275c051e070d017081214193a0f43073b80f7407c60b6f023d4029e115e0023015e80004052a02970674800fc0f7a001903d1820741036002d03e881614014e032700b18377c0d2a010704eb80a3c07520b57035083d0c07b2039500b38328c1782057b01308065e04f20f9a80b1c1ef4057a07a3010b8099c04c20bc100b0c087c02330a0f07aa4041e064e0585045780af40fa20691034a8039c0ea2001d02218275c1016069b035082f04168a010181ee83d0a014f058500008008c057a0bdd0674800fc0f7a001903d1800b40fa2069f000b8377c042e026701318297c04c20bc1005380ea40aae055f050782b2c093a0e088053c1c94057a0295013e81c8c04f6029703fa82eb4175e00c100378044417ba071f03d181f440d6600e703a88043c13da006b0156804240f86007703cc801740e76010702dc8012e018600bc801fc0004103a081b000c81c7c0e420b3d039281c8c004602bd03d18207c005a07d1066a81c3c0cea0719041983ab4014e0d2f0080800fc054e02af015480acc155e0ca5008681adc0f7e00eb00748012c023206d9016f80e4c0a1e0df504558229c1e050119845f8372c19aa071903d1820741036081f007c803ec01fa06c907628346410a20d0903c981424068607010685807d416ae02110525822520097081d03908207c0e4a0723066a81c641d5a0b3b04198206c0e3e0b3d039881c1c04fe0005009280534038201bf068281f5400870ec5007f803ec0d920dc9036c400fe0f4602bd0080834bc103e07250391833540e320ead033a820cc103a081b038f81c84167a073103e882f74052e0707008c8005c007e013d0088805640436004b00eb8010c0e1609d7036c80b7c0726050f06fa8217c10e60cb301618344c00e304030380400fe002e02bd014a809f404f60bdd038380a5c1a5e0725039181e8c0e6207d1035b82abc01ce075100888044c02b2021b009c82afc00d6004b00eb8010c0ffa0071038582eac13ae003e808cc0af417ba0707014b81e8c020206750419820741036071f039082cf40e4a0723039881f440232013d00ac8086c03ae070b04eb81b6405be031f0287807ac10be087301618106c1a25013d845f80af417ba0707014b834bc19aa0719033a81e8c103a081b040f83294021a07bf06e58033401d206d904eb803e401f600fd038581b241d8a0d190428834241b5e0793028480d0c0e020d0b075a84012023302bd014a809f404f60bdd038380a5c0f4601010697819d410660725039181cc40fa206b705578039c0ea2001d00898056404360abf076f804e403ae076705e081c2c13ae0289036c82ee405be031f00f5808f40586041b07c0404061a5e0dd3035180444053a0f1b053083ce4021a0ce9035b81c1c0df200eb024f803d609da06128053c00b4014d) (ReplayFast.packedGroup 2 0x81f02c28087c09d2052b0140814a41dc6033f02d18005c18b200b501d68039c168a06ae8003c029c073608af001180af4000207d1001f81ef4005a005d015a8098417820263015980aa40546029d015780a9c118a0c49000c82074103608cf02c28001c075203ed01df80ee401e6028102ab8283c04a70bd50704403ce0b0a08af01d480fb4077a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29f0153823140f4600f3036d81c340d72028d05458039c0ea2001d003581c0c021e0b6b003a8042404eb0aa70365403ce0fa2011901cd80af40f7a026105e0823140f46) (ReplayFast.packedGroup 0 0x3ce04c602b3015880aa40546))))
def a15 : List (Nat × Nat) := [(3,0xfd07c035018209904382100fc07c03c81840b004901c00d4030008), (31,0x3f41f008704201f80f807903801840b004901c00d4030008), (33,0x1bb8afa568078031814409904502200e005a021010407e03a0110070014006), (37,0x2680b403b80fc07803801b80d4048014), (46,0xbc03f41f00c104382100fc07c03c81840b004901c00d4030008), (56,0x1e00c9063821c0e004e), (59,0x5e01fc0f806b02d810007e03c81a00b0041), (83,0x7e83e01820a804382100fc07c03c81840b004901c00d4030008), (121,0x2f217007e83e01e00d606a830416c0ac054829813208e044021c10808003f01f00f207103401840b005002481040700350180058010005), (122,0x7f83f41f00f4078037019a0c005e02b410007c), (128,0xd706a830417a0a004c821c082018), (131,0x2c00e004001bc0c2058028013c04000f), (140,0x16007e83741aa07903081600a0041), (158,0xafa1780a003fc1fa0f8078030015a0a904381e40e0068030816008404101c00d4044018), (176,0x16007f83f41e80ec06a830413208704001f00f206102c0140082020), (177,0x12907f83f41e80f006a830413208703e01e40e206803081600a0041), (191,0xb005001fe0fd07c03b01a80cd06082e01600ad04c821c0f807903a01840b005002080e006a030), (200,0xe906482e014009904a0220092018), (203,0x17107f837c1ae08003081600a0020), (210,0x5801fe0fd07a03b019a0c104c821c0f807903081600a0041), (213,0x6a82e014e0a004c822010e018), (215,0x1700b0054825c11008701a80a004a005), (268,0x4001fe0fd07d03d01aa0c105f82f010e07c), (272,0xb003fc1fa0f4076035418209e04c821c10007c03081600a0020), (278,0x2000ff07e83d01aa0c105f82f013c09c049022810e07c), (281,0x4d01f00c105a02a4138099043821010007903401600aa03c01c00d4030005), (286,0x3b81bc0cf064831811c04e), (297,0x16007e837417409e04902280f206102e01600a0041), (298,0x3b81bc0cf064823810e04e), (314,0xfe06782f81600a604701f80de02e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef85048311a03b302950056802a401d60bdd0384809f404f60297067481ef40e4a072303988098c14be026103fa82f0417720bb304dd808e41162011f03a983e040a1e0f2f00a682dcc0812007700ce80764028101d7845f80af417ba0709014a809f404f6029703de81c940e4607a3039881f44155e0751008b8056404e20abf01318297c127a076703fa81bec176e0bb504d28213403ae0dfb00a48172c013501d7841980af40f4607d1036d801dc13ae028f0170839dc19ba0ef1078281b2c0422024f062f81c0a01a70709013e809ec0f7a0725039181c7c057a07a3039881f440d720aaf007381d44003a044300898056404360271009c82afc00d60119013181d9c00f207f5036582ed41172031d015282efc0342025100ce8084401a60de480eac1c940e4602bd03d1802740d49005d801180af400020295013e809ec052e0007001f81ef400320725039181e8c005a07d1014f8017405b201ef01a180b64057a0295013e809ec052e07bd039281c8c0f46073103e88046403ae015901388098c14be026103fa82f0417720bb3011c8047c0ea60f8100a682afc091a040900ce8050413ae01d50108822c40b0608e102878131c147206d280ebc1f44023202bd014a80a5c19d207bd03d183294021a00cd0075802a4015a061305e0813b404c2027300eb80c84191901ef845f80af4052a027d013d80a5c19d2083303de81c940e4607a3039881f44155e0751008b8056404360271055f8075c02320263052f80984127a076703fa82f04176e0bb305da826940c2603af01ab8026c033a035501a880b7c063e0c7e804dc1f44057a0bdd01528007401ce0295013d81c8c0e4207a300a6805240e7605d5005e83824042205c903e98174c0342020300f78275c0f06009a81aac1fd40ece0833015e81e8c033a035104eb807540da60c5f010840d460e6206ff02078050205b302bd014b820cc0f7a07a3039881f44068e02d9010d80874194a00cd022e83cb405c20e77077840b66057a029703de81e8c05b2027101398329403ae00cd022e40b660fa20119015e80a5404fa027b014b833a40f7a0725039181e8c04c60a5f013081fd417820bb90309808e401d6011f03a983e04021a0f2f00a682afc03ae040907e5806740ece02d881a3c0af4052a027d013d80a5c17ba0ce903de81c940e46071f03d181f44155e00e703a8800740886011300ac8086c04e20139076f82afc00d60119013182f040ece007903fa8184c176a02a505df80684033a021100a68122c1c4e05830174c04ac1ada09b48152c1e1c0f02079b00f7838ba00bb029f015e80a5404fa027b014b81ef40e4a072303d181f4400ba02a5017480d0e0436027900868098c14be02610054802b40fea0bb905e0808e40647011f05ed40ba6057a0295067481ef40f4607d1008c80ba404e2026700868377c01d600a900568184c09da069b0190c047c0ea60b608174c0af4052a027d013d80a5c19d207bd039281c8c0f4607d101318297c04c207f505e082ee40c26023900758047c0ea60f81079c804341e5e014d055f81024033a0767034e80b6614720d4f011e40a960f7a02bd03d181f44155e0f1b00ac8086c04e201d7008c80984127a06a105e081a6c109a02a50156c0fbc126902a5834d81f441cb2014700ea804ac188e0210802ec0a7c0e4a0723015e81e8c054a005d034840a96057a0295013e809ec052e07bd039281c8c0f4607d105578039c0ea2001d078d8044c02b2021b0138804e4157e006b00eb8098c0ece0079035081fd40d2609d705dd814340d2a0259019180f14033a0cb3006980daa053f02bd014a809f404f6029705ee81e8c014e029f015282abc043602ac8152c0af417ba00a7014a809f404f60297041981ef40e4a072303d181cc40fa202a5016f80c7c019a0ca500ac809c404c60a5f013081fd417720bc1011c8047c0ea60f8100a682afc138e019d037e40a96057a0bdd0053820cc0f7a07a303e881b5413ae0705017080a9404e202730652839dc01f20ef1036240a96052e0bdd036a80a2c052a027d013d81ef40e4a0723052f8098417720bb305e0808e4023e0753079780a92055b08bf015e80a5404fa027b014b82f7419d2083303de81c940e4607a30398820741036081f03e882abc0ea20159013882afc04c60a5f0130824f40ece07f505e081bd417660f67030980d54054a02df018f80e4c05860ea1019f8167c083601488152c20cc0f7a06d504eb81c14152a02e1073b83bc41dcd029f83de81c940e4607a303e881acc155e00e703a88007402260159010d809c4157e013900358098c0ece007903fa81b14177608b9018e8143406e2025900d080674051302110069c170c029100a7839281c8c057a07a3034f802761e36005d800b83ce4095100078011800fc0f7a0001000c80af40f46081d040d8207c005a07d100538231400ba02a3015480acc056a0263052f8098417820007033b81614013a0119006980ea4191e0557029e814fc0a820543029580a040a520e8f051f80a240fd60507014f8375407da066702b58370c012d029f83f5819dc0f4607d101c780f640cce029303398025c0bf20dc30203832cc0ad2066f005bc214c04790097839281c8c18b20147008f804a40e7a0239005b8025c1771029b82fa8181205270f9b013ac14cc0aed010b833b80af40f46028d0147819cc01e70f9b06914034e053e02a704628198c01ce0751000e801ac021e0b6b003a81d9c0fb1009d82c280af40fa20671013f801540c0a04ef03368178c11b60663042683d9c0752043b01ac8155c1dfe055a8003c008c057a000103e8800fc0f7a002d002e80ad404c20bc1052f8098c056602b101538029c118a0c49000c81e8c115e039b000380c9c1e860a3705e4820b4104e00f300c781b6c0e1a028d054581c0c1bc600d300878039c013900d38084803e404e9009d8457828dc179202a5039281c8c021600d3006780274012e07f9047a8047c0252045e8144c039c003a05cd0218403ce0fa207bd015e80ad401e5) (ReplayFast.packedGroup 3 0x2038349830c40d4101d984198207c01f600f9072e81a4c161208b70428822ac135501d7839281c8c08bd00d383b3802140f32019d05d440176000e0023001f81ef400020019015e81e8c005a07d105ee80a5400ba070900ea8034c04360279055780434015200ad00ec8127c064606fa8069c00b4004600190000800fc000e02bd05ee80a5c052a005d00ea8034c0e12027d013d81ef40e4a072303d181cc40fa2011900eb8080c021a015901388098c14be026103fa837e417820bb905d9808e4023e075307c080534157e040906fd806740db609d700a04080e17ba0709014a833a401d600a900568076404e60321037d813b41376))
def a16 : List (Nat × Nat) := [(3,0x3f41f00c104382100fc07c03c81840b004901c00d4030008), (46,0xbc03f41f009904382100fc07c03c81840b004901c00d4030008), (75,0xa404d01d80c805a01f00e806d03501a00cc058028012407003701a80b0010005), (77,0xbc05802bc15c0a404d02640f806e02d015a07e03e01e40de06803081600980490230104070035016803c010005), (78,0x3f41f00f006002a010808003e01e40e2068030816009204202080e006a0290110080010005), (83,0x7e83e01e00d406002a010807c03c81c40d006102c015009204101c00d4010005), (91,0x3b81bc0cf064831810e04e), (105,0xde05a02380fc07401c009003c014006), (121,0x16007f83f41ec0ee06b82f810007e03081600a0020), (133,0x2c00fd07702f813007e03c81dc0c2058028010406e018), (234,0x7f03f41f00f006002a010807e03e01e40e2068030816009204101c00d4010005), (235,0x1d807c03901b40d40660320130058005), (236,0x15f419a0c905682a013208702d010407e03a01b80a004401c), (247,0xa403f41c20d506682b40d00580280130092008), (257,0x6482dc150088043815805c028), (314,0x8003fc1dc0e706f035c17c07e), (324,0x2c014805582000d006102f01600a004902300ac040008), (329,0x16008003fc1dc0e706b82f810007e03081600a0020), (333,0x1f00d506082000f206802c01540a004902080d4010005), (338,0x1600ae037010007c03081600a8050026010403e00f), (342,0x3b01b80d5066832411804c), (372,0x10007e83d01d80dc06c03541800bd05a02b00f80540248114078005), (400,0xb8821009a0490120050010005), (419,0x2f00ff07e83e01e00d506002b015209904201f00f207103401840b004902080e006a02d00c002000c005), (424,0xa3035810e06602b013808e042)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d700648051c07f2012d054b82ec4108200f58399800fa019307a303e8817e40bf605ff0108817dc1a4500a584f280aec044e07d103de8098417820297013181fd414be0295013e809ec17ba09c50674825b4007607a307098196c006e0f1d078c81f240232061300758043402220c4f05fb824ec0e8a073f00a68026e02e60f24801dc19140c4608810746400de134e027d013d825b413ca07bd03d180aec044e07d1045781614118203a9001b809c404ce0de90627802a4021e01090064835f407d9003784d380ea41182058504b6827940f7a02bb07098098c14be0261049b81fd417820c1102ab83a340232087b043e822040c8e0653010b824ec189e0e2b001b8257c072209708017c27940576022704b581f441b1a09a9045781614011a0297014a800ec04fe028104e2800bc18920c67046280e6c12d2099b051b82854075a03a9043d827a4134e04430746812140ea2001d04e182104133202fd04058127c11b602d105e08318c012f012b054b400be138a0d8d04f28089c12d6096d003c8008c0f76014f0133824f404c209c305e08127c005e012b054b821041d1a0879043f811a2011b09a902c2825ac115e0d8d04f280a74056a00790624823140736099b070d80ea413ce09a703d8824f404c609c301278278c11a60330803cc26a40b0a08af06c6825b411e20a9f04af8269c00bb08c10461400ee1352058504b5822bc1b1a09e501138384c052e0295013f809ec04fa028104e28017418920c67046280e6c12d20be504cd828dc1c36028b01e080eb40752087b05e48279c134e0e8d03d88188c0c52063304cc800ec138608d3046d8278c049e07650131809ac04e6008d06ed8285a007709e503d88269c12d20e1303ac824f4046a026f0134801941292076d0523802941276033f001d8035a00bb09c506c682794044e096b04b681eec0046065b054f8270c029e026706e28127c0f920263052f81fd4005e03f9009682a5c17620841001fc191c1d19002f84e1825ac135208af06c68051c1aa6048d01568171410760e8c8011c279412da07bb04d481614115e0d8d04d38230407520e0f05ab8373c07d2096904f382924078203bf047880a3c005209e900498099c1506048501308278c178204b502af8304419460019843f8001e10f6047c8000c00b40fa20731001181e8c057a0019038f81c840002003f03de8001c00ba0677004b800bc054e02a9015980ad4155e0ca500868098c14be0261033181efc01d20bc1012c819b41ece084d003c80ab4028e0149009581ce4188e0b6b0704808440fa600d2803cc1e8c057a02a705578198c0ce2012500e0400be005a0023000c80004007e0007002e8025c0cee07bd015e81e8c0fa20ce905ee819c401f6066d024f800bc04e20aaf00868198c01d600f48017c0af417ba067103368127c052a027d013d80a5c19d2067703de81c940e46071f03d181f4404c60a5f0130837140fea0bb705da826940c2601d7007582abc0ea2001d00898045c02b2021b055f80a94005e012b003c801ac109a03af004d810ec033a08d30337401e60ece073103e8801e40cca0bbf045c80c740a1a01a100ce80a2406e1002f83b381f44028e014d046d81024033a002f0337403ee052a027d013d82f740ce20297040f81c940e46081d040d81c7c0e420b3d058383ab40e3207bd008f81d4c1f020f2f00a681fec013a027100868029e015200ad01904027604c60a5f0130824f4091e0bc1033183134061a04d301f883bd2012f0725039180af40f46009d033040176000e0023001f81ef40002081d040d800640e3e0721059e80af40f460731040f800b40fa2005d015380abc054602a9015980ad4155e0ca500868098c14be026103df803a4178200a700ea81ae41ed60df9045f803ec02320245037d82134055a0bd700a38052402520dfb03fb81b6c03ae027b004b409160552011f03a98053416d6008500ce81b2c0e06031d0553403ee15da0ddd038c81c940e4607d10384809fc000a012500df8053403ca0dfb0762803ec0db500a7801180af4000207d1001f81ef4005a005d015a809841782000703d180a9c021a00e90075832940f7e0a5f013182abc056602a9014e80abc0032071f039880964014e0245008c8184c0a560529015b822fc06820129009581ce404720b6b03b3802140f3202e105ce8311c020d0341845f8051c029a0409007c80c8e109a02ac807cc03e410a6085104e081bca01f3083303988019c0da202df066f4019e01f200fd003381b0205c30767004281b04063a0790815bc2abc10660731040f81abc010e0ee3016f80c7c0726050f042f8219c10e202c301568277c0681024585e080af40f4602a70086803a4155e02b303e880b8403820f630092804a402560f67011c8311c048a01cf870480adc042101c1845f80af40f4602a70086803a401d60ca503df82abc056602a9039081c7c0e6207d100a38053408120323030980a04038206f504268274417ae030d02d38160c1c12021103e981e741a0d01c183fb822fc056602af039281c840e3e000500e0806fc0faa00d305b581d6c06b20bd70186814b40a7a055b02c1808440332079d00e782e8c02810323815980abc141e0f67037a80c5e04fe0ff88170c0af40f4602a70086803a4194a07bf055780acc055202af041981c840e3e073103e881acc0d5e027f030280014024a01c100df83d9c11b6014d03ea8102401a60b6b03ad810ec083e0087016f80c7c183a085f016140b6610a20067818e8019a014f02bd03e881ef404c20bc1040f8377c0d2200a7008c8184c0a560529034d82134055a0147039e804ac062e043b014fc21d413a10259815e81e8c054e010d0074832940f7e02b3015481c7c0fa2011f03a983e0402f2014d05b5818640fee020583b3802140f32019d00ecc2e6c04b100a783e881ef4057a02630419820741036071f039082cf40e4607a30053809fc0c0a0005009280814029a01c100df82b3c081207d5046d807640d2a029f034e8214c005d029f8127804c40405) (ReplayFast.packedGroup 2 0xbdd014b80a54138a00a501388099c1bd20a9f0054800dc021900a584f280aec044e0295013e809ec17ba09c5014b833a412da07bd03d182f1c0fa20263052f80984178200a504e18127c01f609a7001b808e4109a0f1d012080ab4022707c900a380fe4025900fb84e28270c093e07f504b681e8c178e07d1078d82a7c0b0a021700a78155c0f92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa9f04d3837a4003602bb04b581f44115e0937046080ea41822085d01ac83a341386086502e280154138a048d0245812e2006f096d04f281ef40f4602bb011382f1c19d2) (ReplayFast.packedGroup 0 0xfb81ac83a3410ce0865042d821e410f6036d018280c94073d00a585e0825b4044e))))
def a17 : List (Nat × Nat) := [(0,0x1fa0f804382100fc07c03c81840b004901c00d4030008), (3,0x3d81bc0d806b8348126056), (12,0x1ec0de06c035c126056), (17,0x7f83f41e80f006a82a013208604202000f807903b81a00a004001c00d4058008), (23,0x7f83f41f00f004302100f8079030816009204001c00d4030008), (27,0x5e01fa0f807802a013208604201f80f8079030816009204101c00d4010004), (29,0x218108013), (31,0xa20450218108023), (46,0x4001fe0c105b82b4132040), (51,0x3fc1980b0054823810e06f026010407e037), (60,0x12807f83f415009904302100f206802000e006a008), (70,0x5e41fe0fd078021810808003c81a00a004001c00d4030008), (75,0x76037019a0ca026012408a005), (77,0x3e01800a804001e40da058028013409204502080e006a030014808001c008), (78,0x7030b803fc1fa0f006a832415209804382000ee07203881a00cc0640280134060018), (82,0x1700b005202500fd07c030415008604201e40e206d030816009204101c00d4030008), (83,0x17104201d409a04901e80d4010005), (100,0x2c00ff07e83241820be04001f80ee06f0308160092041), (122,0x450218108023), (124,0x7f833018c0b0054826410e071037813008203f), (125,0x1f00ee076030017c0bc05a02c015e0ad0540290144099045021810803801700b004e018), (137,0x29014406a833419006803201600a80500260124010004), (231,0x5802b80e006e02000f807903081600a8050026010404001c), (236,0x7702380fc06f035019809c02e00f003c014006), (258,0x1dc07e03781a80cc04701f803c014006), (335,0x3f41a20cd05e02b414802c), (364,0x7f82f81600af054821c0de02e), (368,0xff06602c0152087037813007e00f), (395,0x15406a01e40b805802a811006a005), (401,0x3b01b80d5066832415a04c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d02368122c1c1100ad84d3822fc18220e8d043d821e4189207a304b581f44138a027f00538270c1ece084d04e882f5c061a05a702c183824042201e503ce8392a014f07d107ce826241dd900a584f280aec044e07d103de8098417820c4904b5822bc118a039b00de80294134e093701d48173a014b096b0624822bc073601bd046282f1c0b0a09e5015d8089c0fa207bd013082f0404c607a30073824f4014a010f04e18042413460f6701f680eac014e0037074682f2c1ab6007f803f8362a014f09c304b583124115e039b00de82314138a0ac5017e80c1405de0bc904f482a2c13c608d304cc81a041d1a05a305e54029612d6039b046282f1c0b0a08af04f280aec044e07d103de8098417820263062481e8c01ce093d00878270c021209a307b380294019200a7051b800dc0153087b07464029e1386096b01cd82314115e0c4904e281a041a960075846e8008604ca02fc800ec005c005a000104f282f1c005e07bd03d180aec044e07d1067482f74052e029504e28008401ea0271013c80464003a0aaf00868269c01d600a900568184c064204ed04e14007604e6026901388312413ca07bd04b5822bc0b0a08c501cd828dc003a09a7008b80ea409da03ed04e180424014e010e800ec1614115e09e503de8089c01ce0751000e8043c021203ed01d580ea40886006505e0801d201eb002100168000413ca02bb011380a5404fa027b05e3800bc17ba09c5014b833a4002e07bd03d181f4404c60a5f013081fd4178200f500ac8040c03ae011f03a983e04029a014300888043404360abf03b38067413c60d4f046a83544089101118075802a4015a061305ac80462020707d104f280aec005e07bd0113833a417ba09c5013082f0402b20263038e81e8c12d60751049e82abc068e09c3055f8127c109a0a090156810ec029208d300ce8278a01eb09e5015d8089c0fa207bd013082f0404c60bc704b580444127a009f808b8269a0043002d00008279405760227014a809f4178e002f05ee82714052e0ce9000b831240f7a07a304b581f4401ea0271013c80464004209a7045f8027c021a0ca50071803ac01d206130276813ac1386019b0081821e410fe046b02348123402420e828081c03f40fa2027303e4809e40f460e8d0420820ec107a083f007f8040c038201ed0704805bc16e2075d03af8279c06de050904f1407b6116208e104cc403f6079200fd04b44070604e6027903d181f4402920ddb03a08278c16e20c5f00d0c05bc1c11010380a38053402860135009d8278c13d208d5025a8113a01ff0e8d03148222c107e083d0449822141122003b070982b240efa0b3b02c1839840aba00ff008183acc13ce0373048b80dba03370d9500b9c28441b21009f84d3822fc0fa2027303e482f74138a0279008c8099c04de0271014a80a5c19d20c49001d81e8c1c26096b0457816140736011701d4828dc09d60b5702ae8375407da087b05e4822840a82054304b480424077a09a106c78275c0516010f061c8279c0c5209990759802a4013e0cbd006b82f140072033d0564828bc12260425059d805241cc2014103b1807f416f1002183e88089c04e607c904e2809e4023202710624800ec0f7a07a3015d8384c178e096b007382abc021e08af02c28231407360109051b80fb410f603ab01d480e84004209c30504801d40a9a01730746818a4133208d3046d8278c028e0ddb055c405ce1b5a0a1102bd401d61386087b02b0800dc19460e8d016d824bc0d150021808480e6c118a08af007381f4404e607c90134809e4007607bd03d181d64046a0c2b02c482dc4140a07a5001082f2c0676076703cc801d41d1a09e70449820fc1116099901b7810940a12014904f181d0403360ac9071782cec03da0e60807ac00b4000209e5015d8089c052a027d013d82f1c005e0bdd04e280a5c19d20017062481ef412d607d101318297c04c207f505e0803d4134e08bf008b805640f92017304e1808e4093e0d9f001b800fc1771015983d180564043a010d008c80ca202e709e5015d8089c0fa207bd013082f04052e026303fa8297c052a027d013d82f74138a0ce9001d81e8c1c2607c900e0804640c2600eb00868090402e60e8d043c821fc10f606470234824ec0242012880b9c1f44044e07c9001d81ef40f4602bb0709821041076083d0314824ec04a2016d00b9838241c5e0abf062f8068413c5025180a38053402860135009d8278c13d20d4f046a80916096a04508120c1ccc12660d6106d1824ec0eb601d583ae82afa038307c904d382f04138a003b07098086c021a00eb070b830441d1a0879043f821ec0c8e093b00948048402e60dd105b6812340257074100a4404a6028e014d02468050c027609db04f44045e117e0c49045781614073603a9051b8157c16ae0c1101f6821ec11420ca2807ac27940576022703e881ef404c20bc1013181fd414be09c503d1825ac127a09c3024f80444155e015903e4800dc141201170096803d41761011784e28270c02b20a09001b81f2400760e1300a380534091a02ad023781d6c10fe0abf074681d040e66093a8088c270c093e0c4903d180aec044e0bc704b581f44115e0585046280e6c0ac20557051b80f5c10f600a507468210410760999001b82a5c055a08d3046e8087407ea09e3063b83acc04a2029304f4402961b5a0bcb0508802160b520576801bc210410760a97015683dba002f002d000082794178e002f03de81e8c057602270709825ac0fa2096d0052833a417ba0297014a800dc138a027b013e81c8c0e4a001706ef8085c04ce0119013082f04010a09a7025483ce401f705850540402160fa207bd01338098c0fea072303928297c176a014f010b804440e3a07a3007381d441e36093d0087827b4054a0109004281d9c177e00c90055c0674029100a584b6827940f7a07a3015d8089c12d607d1015380a74055202b3015a837a4153e0c4f013180984003609a705e080294194a010d003f803ac015609e706cb822dc0a1a03cd045a820fc01f5) (ReplayFast.packedGroup 3 0xe7838982b5415b20b1305908038e0f06078504f9402b60d4a06610053c230c0d29002d8113800b412d60bc704f2802961352002f8555825a2005b00170113808ac005a06e7004c818f2005b0c4904bc8231c13c2031f02c38199c0db60d8307eb8007608c60f30800bc01140d4a0661034b82aac0d29000183e8800b400020bc704f28089c0576002f03d181ef4002e0c49000e80a9c053a02a9015880acc056a0263052f80984178200a5055780434194a09a70071803ac01d208bf06088385c1d1a0879043f821ec015a011900538270c109a0a090156810ec188e0149046980844033209e28053c0acc05520bc704b581f44014e00e700948051c131201788073c1f440242))
def a18 : List (Nat × Nat) := [(0,0xfd07c02100fc07c03c81840b004901c00d4030008), (11,0xa803f01e40d204902000d8050018), (14,0xff07e83301820a904c821c10804c02000d4050018), (16,0x3e01c00d406402e014009904a02200b0018), (22,0x7e82e010807e03c81a409204001b00d4050018), (23,0x7f83c41820990430210080036), (27,0xa403b01b80d5066822c0d00580280130092008), (58,0x7c03501a20cd06402e014009904a02200b0018), (63,0x25006f03400fc07003501780b4052008), (66,0x4001fe0f606f030417c0a903f01bc082029), (79,0xff07e83d01d80d506082a413208604201f0058018), (82,0x3fc1e20990430210080036), (83,0x10007f83041600a804c810006c028), (84,0xa204b822810c084), (85,0x2900c803781a00b0050027812401e008), (86,0x10006082c015007e02000d8050018), (113,0x5be2c9827813803b), (115,0x1938c205e72c982e816c0a204f027006c022), (125,0x7f83f41e80ec06e030415a07c), (126,0x1fe0bf043021008203f), (127,0x16007f83f41e80e406e02f01600a2049021810807c03c81840b0050026810808203f01d007000c004), (149,0x14806401a00b0050024803c010007), (172,0x5241fe0fd07c03d01e00ec06a830010007c03c81840b005002080e006a030), (185,0x3fc14609903c81dc07e036), (205,0x14007f830014609904001e40ee03f01c00d4060020), (208,0x2c00e003c81840b0050026811408200d), (234,0xa0814006002f0100030010007), (246,0x1c20c90580264116088), (288,0x5041fe0fd07602c014607203501980c805002100c00580200090028010004), (290,0x7f83b81ae0d0067832818c08e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1904ca8054609ce0aba800fc1a7c03d2011b01d481a44075a027f034c819e4102607d10349834dc0eba003900e680604029a02a900a98054402aa0b69014a80a640eda00cb006380aec050a028b0045802ec04ba001f05dd406060752069103ac80eac102e0815009d81d0c027e06a1025a829f408920857050c8328c086a0cc90216815e40a6e018101e08062c019d01cd801c81d740d3e08af041a8204c0fa2013500fe80534096a01cb015482da4037e0299000780b3c051e030500d8c0f4c0aed0195834881d640d3e01e9008d809fc0c92062b059e8161c0fa2069d009a81d7c029a01cb0154806c4037e0299071a8000c051a028f058481a84032a04f701de82fb2032b01530348819e40d260d37001c82b041a8e00dd83cf8397200b3069f013f818ac00020813040a8205c0c9208c902c3822bc1e1e0b3b059b8038404720dcf01f481a4c0782075d001c80164057607b1014a80a84055202ab015982a0c0116069d012f8236401ba069b02718211c13b20a3305e8403760fa2011b00f4828940c1a061b04ca81dbc041d005983158000410260815040b8192411920587045783c3c16760b3706e781a4c0eba03e901dc80efc0782069f013f80384103200dd002c81a6c11be04e3042382aec011302c7072f401660d3e027f02c382324103207d1008d807a400b204f5055d834e409c204e7027181a440eb2017b0511807340556018d0265807140532014d07598074c051e057f025a81a8200b3069f00f48046c0d26003903ae809fc102a0649040b818ac167a0ad1033c822bc106a08c90409820640fa2069d0163804d403fa014d00e5806340362021d00a982da4037e0e3500058003c059e0003058a80c0c162e0487038982b641ca2021b04228397c11be04e5011581dc40ee607ab00c08084c06b60195002c8022204570d470113c024400b2035a810dc1a4c03130691069b8351a01bb023902c3823241b0600dd034d40386047208af0000820d40b0e08c904098205c102a022b01148089c002e02d5021c83b1c0c92062b0787803840d3a0b3b016682cdc026a022300c4807f4043602110128c13741fc1023982c382324044b03a706f34088e045208c9001c800f40d2604f706708218c130902118166822bc106a0817040a80842043708c9076381a74115e05870290831f409e2069307f0800e403fa02118242829e4060602db050c407f60ebe06a100f2c0a34038301f700d9c00341b81019d8349800e402da008b035082d9c090a0199800780c0a031308c9076381a740c560813040a8205c0c920587045783c3c16760b3703af82aac150a03e9034980f040072014b026e83f8402da06a1053c8268402df08430779405b6051a000d063a4052e0b0e08c907dc81482017f07d1008d807a4017d00e181148089c1192022b076381a740c560813040a8205c0c920587045783c3c16760b3703af804d4167a0439016a808940446081903e881a7c04fe011b00f480374075603a9034881d6401c2014b04718338412aa0f11027b8139c0fde0693069b8361c02f6003903d081e7c1f56018900d98351c02530e350721403860d220759034f807a411920ec7034e81d7c0cf2058700e580634036201530767806fc132a0e3500fe8000c09ce0b09063e839740d260d37001c8351a01bb069f00f48046c11920ec7034e818ac10260815040b819240b0e08af078782cec166e075f009a820640fa20a8501f481a4c078203b9001c802fc09ca0845053f825541fca04f10279815d40ade0573047181a8414da0e8702af838940622052d049282da405ce0476805fc1a4c1d8e069d069b81a440eb2000500a58238c12aa0c6902738388a014b018900bd40016031a0153076780604032a008a8000c1f44000200dd006f8038401b600bf001680294004a06e90334826a40d2e06cd04f0820cc0e6202df06df825c4000a0009843882184117e050f04a180c14058606ab03718106400120751063240496024a0c628002c26a40e620dbf033480b7c1066069706c680cf4067e0db9048380df41dc6011f01618217c0a1e0305000281b8c07620ac4808fc106c13bd000584d481cc41b7e06e30002819a405be083306a08250c1e4e0305021381b7c1a9204d902768184c022f08ff029640096004a096b05e3825b412d208af0088c161418cd0025801681f440e62010d062482314021e0677031f819740d1e06f1057681c3c0a8e06db045780aec05be031f01938250c067a033f03848109c120e002506868380413be02730161837e404c5010f80868231418920d8d02c28043c08b20667071e80c7c1c6e033d019f80ea4120e0ee28087c1614021a08c506248207410360d8d04578118c11860be501f280efc075603a701d48328c0d5204c307d483eb4067e09070521404360d4a0661034a81614106608af071e80eec05be0327018280fac0d3e0009044c8272a014b0001006d80374021a096b005282f1a021b0001006e8037c01c200db001683634017e07d1040d820740e6200f50374819a41b7e06970366827840b020833046380b7c156a0977019e80cfc12e204d106dc80df41dc6097504c980424076203a501a980d3c192e010d028c8043c146e085f068580b0c092a0561029383a3c06f207ed026d8177c11da043300a483a240afe02a9069e4043e0cd20c97037182b14024a0005018283a4418c60d0b03a9831440dbd010d836681ba412e205810398836fc103a081b06c681f441a7206e10526813c409ee04f9075d832b41d6e06bd0493824b40af6076502b080f1c1e660895037283fbc092e0477036f839dc03960ec88084c323c0abe01038493814b201eb0d8d04648161c015a00e9033b8151c0db608af018f82f9412f60c87071880eac069900e986248161c11920d8d0074811640cce0e3d063380c7c1c6e0867019e80cfc07520fe70075c1344062900e982c382324103a081b06c682aac115e04630367819fc0c9e063105f2825ec14020b39075180efc07560b3b0073c1c5c17d20b1d058881c5401cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f83158000410260815040b8192411920587045783c3c16760b37007082aac04720835040c81a7c04fe005901d48007c0d3608df02718211c1cbe019506a68054a032b084702718237c07560587040b8205409ee03bd0538828641946049702bc8063611da043c80a9c1a74026a0767034d8138c11be0813040a81f440d260d37016382ff40072089f0452807f4030202a900a982da4052a0299006580aec03170ab1004540606026a08470271820d41032014d06ed8049c07fa012302448154c0a9e030302bd815e4104a052f075d8133c0991001f81d481a440756069f02c382324102e0815040c81f44023601e900ca8236409ea001f042c8397c108e018b00c680534026a074500c04062e0eb2) (ReplayFast.packedGroup 0 0xb3047502398210c1a41))))
def a19 : List (Nat × Nat) := [(0,0x7e83e010807e03e01e40c205802480d4030008), (2,0x29210007f83f41e20e8067033015c07002e014009e04d023011007c030017809801c00c), (4,0xc005c02dc1620a9053026412c08804382100d0058028012408003500c002000c005), (15,0xff07e83e01e20d406082a013207e03e01e40c2058024810007003701a80a0030008), (18,0xfd07c03c01820b804201f80f206102c012408003601a80a0030008), (44,0xf606c035c1aa0d305d026412e092046822810a056), (68,0xd006703041600ae0510278132092046022810c00e), (82,0x9783300d805c028013408800c), (95,0x2000ff07e83c41d00cc05802b81580a803801840b0055026812408c03e014009801c008), (110,0x5a705402880c205a01d00a0044021), (112,0x3fc1fa0f8078830415009903f01f00f2069030816009204001c00d4030008), (115,0x64e2c982e816c0a204f027006c022), (116,0xff07e83c41820b8054821c10804001b00d4050018), (117,0xf107482d01580a90528288108024), (122,0x7e83c41820b804382100fc04001b00d4050018), (129,0x3e01ea0e406a02d0166074), (132,0x4001fa0fa07c03b01c80bc05a02cc0f8074), (134,0x7e83041700a804382100fc04001b00d4050018), (135,0x1fe0fd07c03c01820b804382100fc068030816009204001b00d4050018), (136,0x3fc1fa0c105b82a4140040), (139,0x3e01ea0e70720350168074), (143,0x3e01e00e9072031c0d0049), (146,0x6402100d005802a814009202400a0030010005), (148,0x14e06702a00e406a03301900c2050027813408c03a014007803800e), (165,0x7f83f41e20ec07403541820bc05001f00e0040), (168,0x8003fc1fa0f106782c00e006d), (182,0x5b02180f205702300f80700370130038010007), (183,0x3f41aa0bc0500274132085), (192,0x14808003fc1fa0f106f035c19a0be05e828013209604281f80d005802a814009e04c0248060010007), (196,0x25c0ae05602a007603701780a004c00e), (197,0x25c10007f83c41d80d005802b80e003e01800bc04c00e), (198,0x76037c1b80db068033411804c), (202,0x3fc1fa0f1066830417a0af04402140fc04c), (204,0xd8050026412808801b806002e007), (206,0xd505b02b81500a004c825011008603c81b808c03e01c00dc06002800c0038010007), (216,0x10007f83d81dc0de06082f417207e), (217,0x6b02180f207602f015c0920370130038010007), (224,0xd604301e40ec06102b813c0920370130038010007), (242,0x6b02180f206102b813c0920370130038010007), (254,0x6b02a010c079030813c0920370140098010007), (264,0x1fe0fd06b83541940c105e826410a018), (269,0x12e05702b015003b01b80a004c00e), (273,0x3fc1fa0f106082a00f206902480dc04e007), (274,0x4001fa0c105a82c0132040), (275,0x25c0ec05e02c015c0ad04600f807603001780b004c00e), (277,0x25c0ec05e02c015c0ad04600f807603701800bc04c00e), (284,0x1fa0f106082d4132040), (296,0xfd07883b419c0cc065822809e04d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d030782aec1d8e04e102718132c0dee0eb3076d812d41f290059846c800c40e56072d039381ca40b0e08c900008205c102a081903e88016409ca0845069c8397c003602bb03dd81d9c053a0185010b8024c052a0fb5014b8298404fa0281014581b140aae055f061b832e404560a0f05ea8328c04be0a0b010781e340946076f03cf805f414ad0059840a81c9c102e0729059e800c40e56072d0457820d40b0e08c90397820640fa20d35010e80614042e0093002c8028c15ea06b3036282b84002a075903ae83aa413da0d7b06a382c0c0f3e0ad9070281c4c1d4e0b11056f833dc1c0e0af7042180b24060e0afb050782f5409460235055d8138409ce031900bd804840581023583ac80aec046a0a0b00bec1f6c02f900a3810e8053c012600d9014e8071c1a6a04f5001881cac0e5a07d1013f8046c03d2102d014c8064c037e014d015d80a140516075d061b832e40e860abb012e8035c09c204e705dd8028c16fd005980a7800c40b0e08c90409820640fa2013503af8016403060ddb05b2805b40e0a044702228183c001e0489023c80a961576015382978054a051303bf01e0822bc0b0e08c900008205c102a0819009b80a8c0512016f04d08328c092a0c8f02ae8138409ca02810293834d4043a0ebb076d80a740126014f014c80a34051e057f025781bfc0d8e0ddb061b8238c09960c688151c0714006208af041a8232410260817040a82064194206c10379825140eba013500a782d9402da0ddb000781bdc11c60489072f80a86104203028144c00c411920817040a820640fa2028904228397c11c6001b00a78060c144a06fc800dc23240035028980e28161c119207d1069a80874030a009300a78060c0d8606fd0358830dc205a011b00f482894183204f9081d809e611c6027382738147a0307014f0018822bc106a08c904098205c102a0819009a81d7c1bb60e6705b2805b411c6011b00078397c0e0a0821081140126119208af02c380fa4077203bf06e78204c102e0815040c81f440092016f04d08328c092a0c8f04fb8157409c204e70272839f405020527069a83aec043a029d00c180a64096202718147815fa043b0a9f02924060e053a006f014c80a34051e057f025781a240c7606b5036382cdc0eb20a050026839aa009308c904578161c07d20dcf0555808e40e5e07d100e9809fc009208d900e58046c018a002900c9821141a7202bb03dd80a54053a0141854f83054192100c5813f8031400b201e9008d809fc0fa20d3508168313c057601c7014e80614029e0abb00df80a640f920a2500a68139c09c60779014680a2c0286018300bd805040e9a0759033d828ba03970813040b820541cfa0847070c8276200b3027f03e88046c00b2002900c9834e40576060f06d84064e03d2102d035380aec153e0759055d8061402ab04e70271805ea00b3027f002c803161a7202bb03dd828a200b301e9008d81f441a6a102d062780aec030a014f055d8053409ce04e300c98060a009301d3013f82324115e058701f48373c10260817040a81cbc0fa2013700e2839f4023600490376818dc0d0e06570361828bc1896029d00a780a64144a014d014680a2c028601408024c204c102a08170464822bc1b9e058701f4804dc038a0e7d00e98046c077203bf040c81f44018a00590024803c603d2011b013f81f441a6a0c4f014e8024c029e029900a680a341f960ffb0344818ec0eb2076506a3835e4166d00c5840982054102e08c904578373c0b0e03e9009b807141cfa01d300f48046c04fe03b90555808e40e5e081903e881e9c005206bf031781934171a00330272821141cbe08e504718051c039602a9010e8053c02aa01bf014c82a7c0006028f006280d6c19220313060a802ec0ee600f1010981f0403fe0dd701a4808be0a7e057e8019c00a40c9a062f035f800cc0f4e011b013f840b40d4e103b054f808bc046e029d049d809a6050a0298802cc046c119208af06e78161c07d20137040b82054103207d1002c80126108a0e5f04718051c029e001b854f8012400360c9080e9c204c102e0815031c83be4166d01c584648205c102a0819046f8211c1cbd01378409820540ece0bfc802cc07a40236027f0464822bc0b0e03e906e782aac0fa20d3508168313c057601c7014e8053c038a029900a68289403a6028f009b8238c09120059028f8139c09c6103b081e4016611c60575023f8116c007b0ebb001cc133c1e21001f807082aac115e058704648000410260817040a820640c92062b078782cec166e001f002c80eac075206910137809840d3a04f5013381a84040e03bd0134800e4007a0cda8134c216409ea026903ae8336c06de032f048c833f409760d228134c00340276028d027a82d8c1b820a15025e80aec0af2054d055d4081e0d42000d009d80a340fa20693069b81d7400720dc105b182dd4040e0a148133c0b34115e083502428099c07a602fc8130c0ea40d22026f0166820d410260817040a8206404d202608137c1d6c0eb2069b046f8138c04d703f7049f409a6059a08af041a8161c11920813040b813dc077a02670350807f4051a000d001c800f4197e09850246833440605026781d580b34115e0835040b82054090a0303016d8098e14320ca3053d409860ebe013501d480eac0c92062b059e819e4115e07d10349834dc007201fd024280c0c05ce02db05b382dd41432021b012cc1e840f3e0e5b0584401660c560813040a8205c0c9208c902c3822bc1e1e0b3b059b82aac10320dcf01f481a4c078203bf01dc81d740072016f04d08328c092a0c8f04fb8157409c204dd034d8149c1d1e0059075d809640962016d02bf814cc0d410259827a82364077203bf04578161c102e0815040c804d40276013f0350812d4090a0449042d83bcc13420ca306908073614a20c8f00a9c14cc1db500598349800e40eba02cd0457820d411920813040b82054103207d1034e80b1c026a01fd00b681214060602e705b4831d4029a0ddb014780ffc023608e306e8801641cbd) (ReplayFast.packedGroup 3 0x19c0bf4038a02ef0019803c40dfd0049800f803841556023904578161c11920001040b820541b9e03e901df80124051204f5002c805bc13420ca3024a812c4191e055d02bf813940502028f05108087200b30289001880ee4077e03c102c38232400020817040a80164014604e50422834e4003602bb014e80a5414c20281037a8155c0abe04a306514028e11b2003101e08161c11920813040b820541032021d00a78028c024606b3037a8005409c608470107c38b414660bd103054048e043a0093014e834d409ea0031039581cb404fe102d014c80aec050a028b055d8138409ce04e3079081b04002a075d061b832e404ba0bbb009182dfa014704f5009a81d7c1bb6))
def a20 : List (Nat × Nat) := [(13,0x12807e83c41820ad05402300d003801a80a404c008), (15,0x7f83f41f00f106082a013207e03e01e40c2058024810007003701a80a0030008), (25,0x3e01e20d406703041740b805b02b81580a8051028013c09904b825012408e045022010c08503c81a00c205802b015409a04901c00dc06a02900c002000c004), (28,0x1fe0fd07903c41ca0d006482c0144070), (30,0x1fe0fd07903c41de0d006482c0144070), (36,0x7f83f41f00f106082f015009903f01f00f206102c012408003801b80d4030008), (98,0x2000ff07e83e01e20d406782d81600ae05401e40d006102c015409a04901c00dc06a029013002000c004), (120,0x7c03581a80ce05d02b81580a8051027812408a04301e40d006102c015409e04d02480e006e0350148098010006), (155,0xce05f82b811e085), (160,0x4a01fa0f106082c015a0a804602140d003801a80c0052008), (169,0x3fc1fa0f707883b41ae0a2), (170,0x14c07e83c41da05c028013408800c), (190,0x14c06601b00be05c02d814009a00c), (193,0x2520f106a030416c09904702140f206802c014009e04d02480f80700370148060010007), (201,0x8003fc1fa0f8078833c16c0b005702b015007903401840b0055028013408803801a80b8052008), (226,0x1e20cd060826411c085), (229,0x3fc1fa0f807883501a00c105f82f016808503e01d0098006), (230,0x2000ff07e83e81ee0f1077036c1ae0d505e02880fc07c), (233,0x6a02140a8006), (259,0x7c035815c0ac05402180f206803081240700370140030010007), (263,0x8003fc1fa0f807883b01a00cf066830417e0bc05802a014409204602280f8079030816009804901c00d4052024), (270,0x4a015c0ac05401e40d003801b80d4052008), (279,0x8003fc1fa0f607703ac1bc07e), (282,0x1600a6038019807903881840b805b02c014009a02d), (300,0xafa0db054028813806101d00a0044021), (304,0x1fe0fd07883541820bd05b02a013208503f01e40d006102c013c0920370140060010007), (305,0x10007f83f41dc0d706082f817a09e04e024811407e), (307,0x8003fc1fa0ee06b83541820bd04c82140fc018), (308,0x17807c01e40e80730340160070037), (309,0x7e83b01aa0d0066823010a04c), (311,0x7e83c41aa0a804280b405000d), (312,0x10007f83e81dc0de03f01e40ee037), (313,0x8003f41e20ee06802c00e006d), (316,0x8003f41e20ee06482c00e006d), (336,0x6c0280132096046822010a018), (337,0xf1067030416c0ae054026411c08503c81a00b004c02480f80700370148060010007), (338,0x2000ff07e83dc1e20d706782c0144070)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x587046481f44018606fd035881ecc002a0a9f03ac801bc029e0fc90032809e4144900c3827b80ea4075a0587046481f44026a00c300378053c1bb6014d04718046c0d6607b3000a830ac04e601228061c1d7c026a03bd001880ea4102607d1054f82fec0d660773013f8046c03d20e67015982da40f1e085500068003c061204b7017c4002e006203a101d480eac075a08af041a8161c11920813010e805ac034e000b0166803c40de60e4501554002e043a00c1004980a741a6a0031000581bcc0d8606fd03588391409c6075d013f840b4002a0299005d80aec0186018a8005c053c035a029d069a800c40e5a072703948204c0e5e081903e8804d40ebe0ddb05b2805340016000d0007804bc019601a300ff8022c0d6606af00c081ad2011700c10049806b4053a001506bd8022a019708e3027c8031c12a6051f02658138c0a9a0edb037b814bc0af900c7815d8093c14c206c48045c068c03ea008b014c809fc04fa06c500968351c1741008b80658031c011600bb00ddc09fc0d8901a781e0804dc0545016b810e8024c1a6a081503938205c0e520b3d001881cac0e5a08350409820640fa200330166803c40d860af1035881d7415c20d8506bd8351c1d52079f070282c0c1d4e0ad9056f81c4c15e60b11067b8381c04ba0afb057c8047603e6028d00d9403c6029e013503af8376c16ca048d00cc400ce029e00c10049801bc053a0d3503e8800cc0d8606fd0358809fc144a001506158048c053200bb04718139c0186051f001ac13e4186d003380a7803040126006f00d6834d40062072b039681c9c0e5207d1009a81d7c16ca014d071a8002c0236011d035981b14002a012306bd8351c0eda0a1b00b58295c04ae01a68001c0004106a0813040b820540066000300ca839f20007003301de813dc075203ad02c380004000600350031c1ac40f660015054f81d6400c6006f0039c139c00c9003580008161c006604f701de8000c04ce02cd01d480eb4115e0835040b820540e5e07d1001a80a7400de014f00f081f2401e201df013d80a0400e604e702a6815540afa05790147807fc0246067b0325818b41f9606b5053980a9c03760a188091c1ecc1545007380f08053c053a000102c3813dc04ce02cd01de80ea4115e083500918018c04be06b48031c0a74077a0123042a801bc09ee03a901d6823241026081903d9800540eb20c2b0035831f4057a0063003980aa406e901df811b83ff40531003580008161c09ee0267016680ef4075208af041a8232410260817040a81cbc103207d1054f835cc05f2067b03568192c0c5a0fcb0146807dc14e60011014c8356404fe027b014080aec057a054d02aa815f40af201bb050c82154130a0035048c80cba037707930475811ac0376048d05488077a057b03bd027b823241026081900918215418fa02b1861482612055309150197400460fa202a90158805241516048d000880c0a000703a901d681cbc0fa201d3013f8046c046e00030358408de0f660015054f81d64053a006f00608053c00ca0139014c832ec143600bb03e4808dc0517028b06a24000e03a601e9013f80ea4075603ad04098205c102a0819033d8192c0c5a0b37059d806dc0566078f07318000c056f075704b340ace07560817040a828641946057d02bc80a3c03fe04a50044c0a64056602128019c000410260817040a800cc011202b5873e80abe11be02ab82718050e108e026a8044c0004006607d101d480874029e07c90060801bc053a0d3501d080eac075a0813040b820541032008900a1818dc0d0e0657036182bc40d620b370570800540eb20aa3059d83aa400d604e706128013402460ea705818223c15be0ad9057981c4c18f1014381d480874053a014f007880004059a006f069a80eb4102a07d100a18137409ce04e302aa815441fc20211055183f2c1cce014901ff8123408cd0143800080b340752021d00f08053c053a08af041a8048c04ba0143001481b1c04bf028d01534050e106a08af016680974111e07d101d480874029e07c900f0801bc053a0d3502c3823240e5e025f013d809f405120d59015d8050c054e051f0142813cc09f2013305c140a9e04ba07d1009882a2c029202dd014bc1234060501438471805240262013300a140a2604fa027b014680a2c050b063b035a81b1c0eda019e812fc0ea4043a014f00608024c00de029d069a80eb40b0e08c903e8828a4053202bb014280a340516014700a182ac204bb048500dfc0b6c06050147869a81ad40d8e001503b2802ec0186008a80a1c1f240752081503978237c11c60eb100a48051c04220ffb07e5804740d12063b032c81db41275012381d58161c102e0815040c828641946049507f7815840afa0281014780a6201e300010166822bc106a0587040b82054103207d1013f8046c144a029900a68238c07e6048d00a180a3c0606042b02658133c1d66057d02bd8144411460bce8044c1f241a6a08af041a8204c102e03d301df82974146e02ef024680bb40292014703bd832d400220fcb037f81a240c76001503b6804cc14360d708019c0ea4043a029d02c38232410260817040a8206403a6027f081680a640576028f0019839f411be04e30423807140a3e0767009b813cc058e08a502bd8153c1d66005981fd810ea006703a9010e80a7403a6027f014c80a2c051e028d081680aec0fa2014f03e480614038e03a10457820d40b0e08c904098205c102a072f040c8046c03d20a2500df8053411c6014303bc80b3c00660089028f8261c09e60427026783acc060600a302bd8228c00b20a190014812bc0d8d00a3831b81a1c1461008981d48161c119207d102738138c0a9a103b00bd815ec1f96075b03b4812dc0111005981d480874029e07d105128238c053a027f014c80a3c057603a104578161c1192051f04c3813cc084e04cf075980c0c0af608a3050c812bc01e1003380e9807a4043a01c7013f8046c037e02cf014e80a64051a08af041a8204c102e081503978206407a603bf009b800cc0609) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x58704648204c102e081503978002c04ce016b00c0c0aac1cf9016b83e880ea4043a014f03e4801bc01b2029d069a813d4075a058704648077c05120d59015d82aec09ce054d0091815e40d4e0029835a800a400c5000b84098205c102a01d30005840b41cfa02bb0096c138c157500c5840b820541b010063845780f4c07820959051b4002e0e5e07d100e9803140236002900c94000e075203ad045780004106a058704098000c0062000b027b8018c032a0ca1037981abc17f6013503af80054029e0b6506ed80034001e06f70133812240dea03030061c09fc00cb02cf04f54018e09ee003101d480eb4115e0001041a8161c1026006501668099c00c6075f00788079405f10065827b80ea4075a) (ReplayFast.packedGroup 1 0x67c0f04084e00cf000780bfa03270817040a8348c2032057e80b5c00541856015100914002e018a04f5046c80ea4106a))))
def a21 : List (Nat × Nat) := [(1,0x7f83f41f00f1067030417a0b605a02a013207e03e01e40d006102c012407003701a80a4030008), (5,0x1fe0fd07c03c419e0c105e82d81680ae054026410a07e03c81a00c205802480e006e0350148060010006), (8,0x2f20d606a828013209404401d80d006102c015c09e04902300dc030008), (20,0x26c0ff06b03541820bf05e82d815809904401d807003701780b0052018), (25,0x25210007f83f41f00f106a03381680b005702b010c07903401840b004d02480f007003701a80a4010007), (26,0x25c0ff07883bc15c03e01800bc052007), (44,0x7603941b80d0066823010a04c), (49,0x4d81fe0d506082fc17a0b604c82200ec05701c00dc04c018), (50,0x1680a804c825410a07403400f007003501800a4048008), (57,0x2580fd07883b415803c01800b404800c), (68,0xf807001e40ec07403401840bc05c02c0140070020), (69,0x12907c035019c0c405a02b80f206e03401840b0050027813008c04502100f007003701a80c005a029013007802e0120070028010004), (81,0x19c0c6033015809c047021004800c004), (97,0x2d015009904a82140f206802a80f007003501800a4048008), (98,0x3fc1fa0df067830417a085), (99,0x17807c035015c07903881bc0d006102c013c06a029), (101,0xbc04001fe0fd07c03c41a80c905f02f41600ae05101f80f206f03401840b0056027813006a029), (103,0x26c0ff07483241820bf05c02d814009904401d809203801b8098030007), (120,0x94835414009904a022010c06802c013c0920370130060010007), (142,0x6b02180f206102d815c0920370130038010007), (145,0x9602b00d804d01e00d405a029), (150,0x8003fc1fa0f10678334160070), (161,0x3f41d80d5068033410a04c), (163,0x13409703581680ae05601dc0e806e02b013c07803801b80d4052026), (181,0x25810007f83f41e20cf05802b009a03c01a80c005a029), (192,0x1fa0f106a834012408a0430214098006), (201,0x2000ff07e83d81dc0de060827010a07e), (221,0x1a80ae03c81d406a02e), (223,0x6c035c14009f04c8250110018), (239,0x17807c03581680ac05401e40e806802c014009a04901e00e006e035014802000c004), (302,0x6b835414009f04c8250110018), (322,0x2580d605702b00e4066032015809a04201a80c000c004), (324,0x2580d605702b00f207703a813408403701a80c000c004), (325,0x1e40ee0720350190084037019802800c004), (331,0x6a832414009904b0250110018), (340,0x3a416c0a8053828810c026), (341,0x3f41e20d5068033410a04c), (343,0x1fa0f106a833410a04c), (344,0x1fe0ee074830416c0b005782a014408e04300dc05c029), (345,0x2000ff07e83e01dc0c105f02f413c08503f01e40e806803081700b005002780e006e020), (346,0xfd078835412408a0430214098006), (347,0x6a02700e805c02c015409a04401e008003a014)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x813040a8205c0c82066b040c8197c1d560b3f059b819bc0ebe066102c38046c0ce20483005e81dd4115a08a906518323c09ca06630060c1ecc1b0900bd82c382324102e081504bd8373c07d20be3009b80e7410ee038301c28210c1ade09a08015c1984153e0663000ac21140035000b806f8036c01590003811c822bc0002083502c38232410260817040a820640006063f032e81a3c0de20aed03528377404520719075682cec166e000b036d80e4417c60c87061380eb40d7206cb000a82a7c0eba002b0035c0304016a0305017280b8c16ca004d809d81c3200170003031f8000410260815040b81974103206f1034782bb41bba0719075682cec166e06a50114808e4115e083500188002c075a03a9035c80054153e00c1005a802f40e0608d9002681bec09c60847007640136102608350457808a40c7e0815040b81974103206f1034782bb41bba0719075682cec166e0031005e81c0c11b20093003780ea40d72001503d980eb4167a0587046481f440eb205890091801ac09ce0a77028f81b2c09fa075d0026830dc1af60105076281e4c1432085700e28039404ba011d03864039603ce018500e381f440e12011b03ee83302017b014f009a81d7c1bb60b6500068003c2046070c805ac0b3c059a00b5004ac09fc0e11000b8001818fc00020813040a8205c0cba0819037881a3c15da0ddd038c83ab416760b370352808a4047208af02c38232407d20be306f78002c11b20095037d8138c038a0859042b81b2c07a20c4b03d682344053a00930647830dc0e1204fd053080aec0a3d0095811c8000c119208af02c380fa417c6000b046c837bc0c7e0001040982054102e065d040c81bc40d1e0aed06ee81c641d5a0b3b059b81a9400620229041a81f44012a04fb042c8397c108a082304108210c0d720c45054f8053c017a00f1024a8314c027e014d00a48046c0836048d02008148c01c30c8b076d402f6029e08d9031f8204c102a0817032e820640de2068f0576837740e320ead059d82cdc045207d103848060c02360a2504a88314a012b000b046c837bc0c7e0001040982054102e065d040c81bc40d1e0aed06ee81c641d5a0b3b059b81a940062022904578161c119206cb062581eb401260c37027e8025409ca0845028f8397c05760857051480f4405020c32804ac1b2c0c7e0001040982054102e065d040c81bc40d1e0aed06ee81c641d5a0b3b059b81a940f5a022906258024c186e04fd00c280a74038e075d046c800c4167a0835039781f440d72001506bd836140eb20d4703cf83b140f2601e7004a80b3401e200bd02708137409ce04e3018c83abc02f6012101608216c089a0e53009f805b40e1900bd828f8323c057608d1050a80f4404ba070c804ac079c0d7207590352808a40fa2070908168046c05760cc1028f8138c0fb9000b831f8000410260815040b81974103206f1034782bb41bba0719075682cec166e06a50018808a40b0e08c903e88002c012a06fb046f8138c038a0369028f80aec0f760a29013f80a040e1200bb824f8155a012b07d100058204c0c7e0815040b81974103206f1034782bb41bba0719075682cec166e06a5001881c0c0ebe0def009a805b40e1a0229059e822bc106a08c9004a81ae409ca084501ad8006c192203630412803c40305009583af804d4006208350409820640fa207b3000a82a7c1af60d8500d680304029e0b6503cf838d41bb6000f076281224012a00e5018180b3c0179000b8381837bc0c7e0813040a8205c0cba0819037881a3c15da0ddd038c83ab416760b370352800c4045208af041a81b2c026e0c4b01518060c059a00f08001c08e40b0e08c900008204c102e0815055580384000600ad000580eb4075206a903d982a7c00de00bb046c805ac0da20a410271803b61a9a01c4805dc0ea40d520a9f00a7801bc074203ab01d6820d40da600bb027b803b4032a06d08076c0ea40d52001503d980eb40b0e08c903e8830ac024604e7028f8238c144a0149036a804c404ce06d6805dc1b4c0d520a9f000a81ecc115e058704648204c102e0815040c81aec0eca00ed03688290411be04e300e280b1c113e00bb013581b52017704e3046f81b4c0d760765035482a7c029e00c1014e800540f6606310327819fc0d9e0835039781f4404fe102d014c802ec13d602bb068182044059e051f0181813e4084e0f3306ed805240dae0b9500998068e0a6e02908076c19fc0c62064f059e81f440d5206d303b2835ec16120b0f056982b5c00de01ad036783a8c0eb209ed00358013416420b1f056c83aa40e260ae1058882b9416160cf9057d82cec1a520e348005c2aac115e058704648204c102e0815040c8373c07d206bb01df81eb4001608d900d181aa401da001503688290409c6020e80d1c22bc0b0e08c9040b8205409ca0d39015d80504053a0295053080a040daa055f00b78328a0283084504648050201db06bb03d680ee4077e081503188205c0c9e0b3d036783a8c0cfe08af02c382324103207d1035482a7c0eb201850037805ac01da00e5059082b640e260b11000f81b5402de09a1067b8381c02ab076104f64007e0fa2102d008d807a405760155055d4002e0d7607ad01dc80efc0782058704648205c102a081903e881b4c026e076500e281b44003e06a902728211419220e5f060a8238c029e0a25000581b5400930ca306474007e038a06d1035d81eb40cfe0819036783a8c0e2e0b1d038a82b541626081503188205c0c9e0b3d040981f44153e075906bd8024c029e09ed03cf8002c13e60cf7059d82c44166e0713001582b640122004d05904002e038a06d1045782324102e0815040c81f441086016f072f8387c0da90003807082aac047208af02c38232400020817040a8007c009203ab0001813d4018a0193000580ef410b20579029e8153419460e2d06bb8033e12220f528005c161c075604f500628064c051e03a90457820d41192021d014e803640016003106ac80aec15760ec702708153412220579026b80f4c019d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b506c440036000208c902c38002c0006066101148189410260815040b819040cd60819032f83aac167e0b370018800ac029e0217014e819dc0fa2066f009a81d7c1bb60b6500a68238c001a012f0339802f40cda04e304238306c1f260c5105078127c093609a1033880fa404fe0775045480a6404260ca30147838fa017b012f041b8238c0c4a) (ReplayFast.packedGroup 1 0x3f0845069c80d7c0b6e0ce28007c19840cca07ad0018808a40fa2066300b581d64016200a1000f80a6401ae0671014680a3c0e86000f033980524017b))))
def a22 : List (Nat × Nat) := [(1,0xfd07c03c41820a804c81f80f8079030816009204001c00d4030008), (5,0x2000c105802a00fc07902000e406a018), (6,0x1fa0f807883381820bc05401f80f8079030816009204001b80d4030008), (7,0x2f014c0a404d825810007f83f41f00f106782d816a0b005702b015009803c81840b004d02480f807003701a8060010007), (10,0x12807e83c41820ad05402140d003801a80a404c008), (15,0x7f83f41e20ec06782f016a0b0056829010a02b), (21,0x12807e83c41820a804c02140d003801a8098030008), (36,0x4001fe0fd076035417809e04e024811407c), (38,0x1fc0d603f012408e007), (53,0x2520fe05c02dc1680a004c822010c08503f01e409203c01c00d404c02400c0038010007), (74,0x1fc0d403f01e40ea035), (90,0x9a03f816809904a82140fc07901e00e006a024), (93,0x8003f41e80ec06a833417807c), (94,0x7f83d81ae0d5067832412c056), (96,0x2a00a004d01c00d405a029013008001c008), (103,0x3e01ee0f2074835816c079), (112,0x3f41e20ed07303701b00d50620288128054), (160,0x12807e83c41820ad05402140d003801a80c0052008), (170,0x94814006002f010007c018008), (209,0x17607f835c0fc07703901980ac036)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x7e0062000f80158053c0126006f006c80614053a05870464825ec1b9e03e905f1819940782039d03d681d7401220381000781394003d
def a23 : List (Nat × Nat) := [(7,0x1fe0fd07c03c419e0c105e02a014009804281e40d006102c013409204001c00dc06a0290130060010007), (15,0xff07e83e01e20cf06082f01500a004c02140f2068030816009a04902000e006e0350148060010007)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2083 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2083 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2083 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2083 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2083 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2083 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2083 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 ∧ outRef (448+i.val)/2<2083 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 ∧ outRef (512+i.val)/2<2083 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 ∧ outRef (576+i.val)/2<2083 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 1, outRef (640+i.val)%2≠0 ∧ outRef (640+i.val)/2<2083 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<641) : outRef i%2≠0 ∧ outRef i/2<2083 ∧ newAt (outRef i/2)=i := by
  by_cases he0_5 : i<320
  · by_cases he0_2 : i<128
    · by_cases he0_1 : i<64
      · have h := routePg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
    · by_cases he2_3 : i<192
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
      · by_cases he3_4 : i<256
        · have h := routePg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := routePg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
  · by_cases he5_8 : i<512
    · by_cases he5_6 : i<384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · by_cases he6_7 : i<448
        · have h := routePg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · have h := routePg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
    · by_cases he8_9 : i<576
      · have h := routePg8 ⟨i-512,by omega⟩
        rw [show 512+(i-512)=i by omega] at h
        exact h
      · by_cases he9_10 : i<640
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · have h := routePg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<641 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<641 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<641 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<641 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<641 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<641 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<641 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<641 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<641 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<641 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<641 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<641 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<641 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<641 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<641 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<641 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<641 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<641 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<641 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<641 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<641 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<641 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<641 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<641 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<641 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<641 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<641 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<641 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<641 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<641 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<641 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<641 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 35, newAt (2048+i.val)<641 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2083) : newAt i<641 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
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
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
