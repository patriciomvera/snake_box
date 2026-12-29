import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x254894f25392340ccc3340cd43480cf83361af46bc0dec7bf0de86b80dd92330b382e70b583100c3830b0c347b619c430a0a647b81ed07b31ec41f607e01fd19a46b6182816e05b416c05a4168059c6b405946b105906b019d066e19b066b1180160057415c113c44c0564047102c3f9 else (if page < 2 then 0x2dc81842dc0b450160b432d08b412cfcb3e499125b494924548dc5c11718a5b16048c016488bd232c59327b059422f8a3523209e7291483a25f456b20e097925e075625d89654911236109869e10c842810b045d11686c0256045948d49770f2c3cc19543db0f3c3d319fc95619e0953 else 0x2d4040f2d3c39c0e78cee4a0d27c49c125e48e83540d543560da035e0e103832dfc382308d27b49bd2392cb02eb0bb02fa0bcc31d0c58b4d0c54b4c0c60c1c0c4cb472d18c273094c1e306cc1849b92654971253491923808c0234090c23a2d10b752ce8b3904341870618b740614b73)) else (if page < 5 then (if page < 4 then 0x214885421748532ff477e2fdcbf52fd92934a4128a4a1527f49cd261495d24b48f4cde17945ec179cdaf1804d9349e4db21608cc3166cd611670cbb32f8d5e156056f15c4c7631e8d274a2527e49c926948f043810e443a11bcd622e18b8511acb8333c8b8249f523b2cbc3e40f88410 else 0x3d4836c016cafc37fca2c4a7529a4a552924a3128149d526c498d259493523f35e4a1e2830a172844a263928e4b4a609c427e8d6c27d09f735989f8359c9a826709a226952994a512914a2d2864a01274496124c48f891124689174888c91220087523808e933408dd2390cca1fe47ef) else (if page < 6 then 0x252c95f44b512b445901d22b08a8227902823c102740a880f206881343487a91ead0f643d50f41c487131c78718433c79f43710c943206a71b610db1b5d0da43646623d8468e3d7cf5e3d7458a15744be13044c213304c84178441110d05f11c8471417047041610573d544183d50f53 else 0x42c4b0b2c3514442c91222c3d0b3448d1432948a5329b8a704258a724261112445113b29d509a445509529c513c425d111451d13a28f8a4a422d105293108d441d1354518a21288107b41e507d43ad07a41f90ec44f49db27609d441909fc27fd0634189065419c9b026bc9b340d894a))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x45c91cd3400cff47311ca4724ce046ecc9f3280cad3298cd5335ccd440cd0324608cdb33691b2461119c46051ad3160c593190c5f322919d30d4c3446691993ee4c0c302cc0a300cc093020c02461517f45f117b2d6cb5a3da0b593d9cf663d94f643d8d0aa2b40ac82b18ac12c24b0c else 0x43b90f14654e1942b8e0b3830e0e3828e0d383ce10369cdbb4274dbd427d1b736fd1b947791b542851ba477d1e6364108f42411aa42491ac475d1ab47591e535f508141fd083420108442091914780d593548d4e3530d6f41b106841ad1d83478d113464d123450d1834c8d3145d91cb) else (if page < 10 then 0x4838ed945291e748312173b1cece3b3ced044fced145011e13b491414788ec144dd1d94768eb54480ea13a78e9d3ac0eb24710eb13acd1c53ad11c64818e6139a8e6c39b911844691bd44711bf39b4e7244751c0480920944251ae397d10c46c11fc46bd20838e8e3443bd0ed43c1194 else 0x462cb6e4598b382b4d15a295114d29051422891139277913344a494c44348b244010f31ec10e41cc50d81ab10c7199c4e2415844541103ed4a992ab458d16445951f74850f253c84f203c7cf1e457115f47c0efe3be8ef83bdcef6453d153454915547ad15747b520f454515447a9156)) else (if page < 13 then (if page < 12 then 0x2978a5d27c899422ec8ba216c85a2134847210c7801dd07731dc87701db87691d187361b346c71b186c41a044631184457115521e3cacf273bfd21b3b6121a4864ec94860ec5484cea64840e634814e3c47d51ee36ad1e83648d80476cd5d4750d244720ce946c4cb94698c724660c14 else 0x12844a0127449c1260497124c489121447f11dc3b70ed83b30ec03af0eb03aa0ea03a70e983a20ae42b80ad82b50ad02b30ab82ad0ab02ab0aa42a537f8cc62ff8bf12fb8bea2fa0be72f90be32f78bda2f5cafb2be8aef2bb8aed2b94ae42b8cae22b84adf2b78add2b6cad82b54a64) else (if page < 14 then 0x30ecc382c98b242c80b1d2c70a972a4ca882a18a842a0ca7927249c727149c327089c126f89bd221c88521f487b21e087421b486c21a08031ffc7f71fd87f41fc47eb1fa87e41f886fd1be86f01bbc6ee1bb46e51b906e11b746db191864418fc63d18f063a18e463718d8633129c4a6 else 0x18d463218c45fc159859116643720c20d8f28e05a015d459615c856c158c3b10e843a0251060917e03120c2437f0e3c37d053c14c0c8830f0c1c30605bc15e056c14e052c14903b0181058815205152e74b992db4b592d04b2ce7834f0d3a3420d06340cc95324cc8f3230c493110c3d)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x44950b542c0fc04061015403d03540b5025402502c408d0213d34f4b3d24f413d00f623d5cf563d30f4a3d20f5c3d40f463cc8cfc1f587d930c4c301b48b8c1b44b8b38b06852d54ebe3960e1e1914c2833dcc2b33d8d882f94b1b1f2495924a87501d3883520d073d22e48b81d0c82d else (if page < 17 then 0x48291a3438918a438118848011ff43591fd47e91f948111fe47ed19f473d1ce47911c346411a946a118c46d11b346351a743e50fb451512443a50e84411103439510f44390e644050b441d9075422506f424d071426d02440890614181020423904e4220fd245250a04265091421cfa1 else 0x465833d3bc8605154819c3a50fda0758d4b3118d9e27bc827245861f0d045db3eb43c63f8cac04b1c34017505e80d80e052858919228086b2b24ad10d686f51c7c91b2748a800d850f23f6ce9a3a70d503c644c61c541741364caa3290832007d078083ccae204113047491d148550fc)) else (if page < 20 then (if page < 19 then 0x107c90710ece91231069b3a34cb4465cf223f605c23e94c9d23b416b2048eec1b7c75b3ce405d24404ad003427b33246fb3a808c63c8ce8b2804fef1a5c9e217bc4cb2868c6507d442d0064a1408ec20609181bf3fb83d2278cd9a1378af61da0d760ba02e60d24abe073c1ca0838feb else 0x163456215844dc28c8a3120a4d85361ccb831c0f264b912e24b812df4b712da4b652d84b5d2d44b4d2d14b3d2c54b0d2bd4ae12b73b5d0a7068419706809bb1314e981bd81a3162cee800a072f275866616b4aaa1310d7828b48a519302153a186252a7c22c2420c6d0c107fd1ff043e) else (if page < 21 then 0x2064fec20c43c8086ce60188c6221884620187861c186461818540f10a4028e0a2c28a001802e00b402c1e98121069819d06781a506881a704c013204b0128049813104b812a04cc12b3370b6b28fc9251eb8ec30e442960e7c0f93ae4e143888e1b26e09dd22c08b1183457c18bc62d else 0x38442191354e3b3a8c31f3e987273a8817d3ea0fa405d43950ef0a51205c6512adc57b3d681712404f580ce0f35313cc4e211844e3cec2203cd02163d387e00d08f4f1294851124096c1c0c0f83db4c5b05e02e918d0806347cd0a42188a428b8ac215704212af44d41c584d32628fb5))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x2ff0b4835348ad3a0c6a83a90f5111101c827d4ca33250695263c1d90aa033b18c04581778bf906cc8fa2400fd324cc4c02058ef4062017f2bacd172d5cab82ad0e8c3a38c6f04ecf1707d0051088412205c01932aec18c05f88df2abc24525bc7191c68613063849a3294c5e1e8c204 else 0x1088696406c21d058ccb60718016084c0003c5091d0cdc4423a3ca8f260caab3a2894224d4751249c943250092c24c89311170f1d3511072311441d22888083c546e03d1c811177cd580cbc43338c055b3e74fcb226096239e889c1b8cf0d36988ce1810ca23154eee2d70717262cb64) else (if page < 25 then 0x2ab858c2bc111f22bd01a05ec4e10608040261c2523ea4ab622a8ff32bc854c4874a6a0804aa905409394ba029c063417742a4f59344cab51be0a7a2d94a7f0f7491c11f84ab04d8037277c19a19f4e9f2a44a903454fe809043661374e5c0808203353c19907081393a5820908401c1 else 0x42f0d2539d90b833010bb31f062718a0b162c54b1429dcb173044c123041037339cce642e8b6a2da0b692cdcf3c3d1013e05d81153cfc27609d50d708a4d5a089c5483f085763ce820c15fc6e2182cc523054cac1554194006cc390a7854e36e0cc12b490a82b30359071ce2f0c6c15f)) else (if page < 28 then (if page < 27 then 0x3c6878323dc22e17c41c53c44c680e646102bd098825a89e423d892b176487c3b549c80004c8d00d49701d501d016ec5a306605b81fc85d007c41f003b41f23a041ef08a88b70cb41c0346cc6623e031c3438e1a38601bc23d45b9261901c003028220fd0bd17541b40af4e971528fcc else 0x51752fb4bf130355954954f0946d541144454313044bfd3a253293764dc54e84e4d49454555624dd53a353454d24e514d34df52ed519d3b14ded4e64eb13b453a550d542944e521544254b939854c9560517022624081a91c8c86f06acc743b942f51fb02142a54ee625905f623e4f1b) else (if page < 29 then 0x4da146c4e3d42c53b93054c194184bf548755a54b04ea135a553154d546540b4f1d540548d4ec53d54cb4da94104d9d3624d853634d7d54e4d814c14efd38e539d44652d13f050253c8533d43c4ff943d53554db53613db4db93b74db52f154913b54dbd3da4ee547c51e93b24e9d3b3 else 0x55ad3884dfd3834fed3894d7944f54e93a554bd53e51ad358553d30751c9365)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2380b7036c05b094006902d024f037006f057c06503500e2013418b028c0a0025c18407bc1e3009c18a00241bb07d402d04c41f8001803a00000c106840b504bc191027c1770310028003405608e813a00b8010091c026022809a00781ec0328098026c06a026401c005c01a025000b else (if page < 2 then 0x41c0ae087c01800cc25002e81dd03540d90494250094013d00bc1c405e015d0240201044c23b029009e0638015000424a094020d06081c204d00b309401cd01241b0094020203c824d075409c06d80ec069002408cc0d805bc21808a004006f01ca07b80d700fc25005440e506d40e4 else 0x2a405702c8220047c22106ac159049010306180cc0094250050423504f811d07e8077094003e08a80cf06a425004a801d03141ac0084019041414c031c03106dc19f094011e09401be024c22d09401d2088c1d7068c08507cc2500940250053c14d01c00840464250079c1e20940034)) else (if page < 5 then (if page < 4 then 0x4f0250038017e0940250094012c06e010402001ba001c250094010a0274165094016001fc2500424102017c197094022204b4250094012900ec236094020c046c07e09401af043c0b005900c9054c09104d421206680eb024819b01cc01306200f4037c244023c0de06741b3081c250 else 0x9401ed048425007682260308250053825003c0250094017f08fc1bf092c22b008015401a025009401f6076c1f2091400e059825004801c302a823d04302500940250094010002bc14a018415e04602500900078040425008c41e800c81cf08781e909401d0056023c051805403e81eb) else (if page < 6 then 0x81025003a805305f003d07d0016048805a011008700a81d40254250094021a07c4234073024e0904250019c25009401f9083825008c8250094025008bc06309402500940250094011c09400a60180250004811105e404100d80cd08f80ce03a4250050c12306c422700200ad0940155 else 0x91808906b41c6089423908dc0f1000825009400f509402500940250081825000e0083074c17d020424c056813b039c11603f009609400c60940117039817407940bc0890250094014209400e8038c25007c02500940106034000301740f604481fc017021b013c25009400c0066416e))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x8c1ce03fc250094025007fc25000300d6052c2500940110084419e094018c05401b207900a70600250077016801482500940250071c249094003c08501a0094025006a8229020825009401c102fc17b094006405ac25005a8250094018f018825009402500520250080c19c094008b else 0x94025009402500940140013005e0940181057025008c01e60940250085425009400be05c002209401520744250012c250094025000ac250094014909400ac0940205094025007dc2500940250069c25004981fb09400d208b01d80940250094025009401df094025003f81e004c007c) else (if page < 10 then 0x9402500940250094025006340ef094025009402500940250094025008582500940250094025009402500940250094021309400bd09402500940196094019309402500940250094025009400ab09402500940250094025004ac1d90940250094025001d0250094025009402500940250 else 0x940250094025009402500940250094025006f407b09402500940250094023809400a509400b902ec04701c404a01642500940250094019502c41940218250094025009402500940250094025006d0250094025009402500940250060c22e032c1d606b812805c40a809402500940250)) else (if page < 13 then (if page < 12 then 0x94025009402500940250094025009402500940250094025009402500940250094006e09402500940250094025009402500940219094025009402500940250094006d082c2500940029094010b05c825009402500940250094025009400b809402500940187068825009402500714250 else 0x9402500940250094025009402500940250094025009402500940250094001109402500940250094025009402500940250094001b00e4250094025009401a509402500940250003c2500940250094017606e425009402500940250094025009402500940250094025009402500940250) else (if page < 14 then 0x9402500940250094025009402500940250094025009402500940250094025009402500588250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094003709402500940250094025009402500940250022025009400ee0940250 else 0x9401a809402500940250094025009402500940250094006c087412e059c250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009400d3094016109402500940250094025009402500940250094025009402500940250)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500014250094025009402500940250094015609400da0940250094025009402500940250094025009400660940250049c250 else (if page < 17 then 0x6400b609402500940250094025009402500940250038407a069825009402500374250094025009402500940250094025009402500940250094025009402500940250094025009401de09402500940250083c250094025009402500108250094008d0940250094025004fc1fe0940250 else 0x72025001180510940250094025009402500940250094025009402500344250094025009402500940250094000a094025005a4250012025000c0250094025009402500940250094025009402500940250058c25009402500940250094025009402500940210094025009402500454250)) else (if page < 20 then (if page < 19 then 0x9402500940250094021c09402500940250055c25009402500940250094025009402500940250094025009402500940250094025009402500940250072410e09402500940004094025009402500940250094014409401cb0940250094025009402500940250005010d094011a0940250 else 0x940250094025004d815b05e825009402500940250094025009402500940250094025005b4250094025009402500940250094025009402500940250094025003e4250094025009402500940250094025009400fb0940076007c250094025009402500940250094025009402500940250) else (if page < 21 then 0x94025005cc2500940250094025009402500940250094025009402500940250094025009402500940250094025009402500820250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025001e4250094025009402500940250 else 0x4c825009402500940250094002c09402500940250094014509401e1094025007f4250094025009402500940250094025009402500940250094025009402500940250094025009400fd094025009402500940250094025009402500800250066025001d4250064825009402500940250))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x940250094025009402500940250094025009402500940250094025005d425009401380940250094025009402500940250094025009402500940250094014700d425009402500940250094025009402500940250045025001602500940250094025009400c8094010809402500940250 else 0x940133094025009402500940250092025009402500940050094025009402500940250013825003cc2500940250094025007a8250094016c094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025001ac25009402500940250) else (if page < 25 then 0x94025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009400f7094025009402500940250094025009402500940250094025009402500940250094025009402500940250 else 0x9402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250)) else (if page < 28 then (if page < 27 then 0x9402500940250094025009402500940250094025009402500940250094025009402500940250094021709402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025008242500940250 else 0x9402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250094025009402420940250094025009402500940250) else (if page < 29 then 0x940250094025009402500940250094025009400c309402500940250094025009402500940250094025009402500940250094025009402500940250082825009401890940250094025009402500940250094025009402500940250094025009402500940250094025009402500940250 else 0xa2028413707000f801c81390940250094018509400ed010c243094007d0940250094025002302500940250094025009400450154250)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x2cc076035019f301b80d4067d80dc06a0339784a65c06e01f00c005e02a013003a5c0ae01f00c005e02a013003a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5c0ae03700f805e02a013003abc0de02f013ef01f80bc04fbc05e02b007ef01f80bc057f80bc05600fde02f015809ef015809c01f2d094cb015803c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240065681b405a00dda03d0168037680b404a00dda02d0158037680f405a02bda02d0158096d015809401b2a05501a807402c01580880155606b01680af580ec05a02bab01780b4057d80bc05a02b9401a007003001480980480089402a00d003801480980480089402a00d003801800a4048008a9014809c04b520a7014809e4c0a603300d805c028013808a9c06e027003e701b809c00f4e02f013801f7017809c00f4e029013801f380a404e007a701b80a404fb80a404e007ce02f014809ef014809c00fb80bc052027a501a80b404b4a0350148097280d4052025d405a029012cb815c06e0179702b805c00f2e03700b801eb80dc02e0079702b807c02f2e03700f805f700f805c00f1404a015003801800a80480092a05501a8056a80d403a015,0xe820e530e250df80de20d7e0d1a0cb60c520bee0b8a0b5b0b2d0aff0ad10aa40a760a490a3309cf096b090708d808aa087c084e082007f207c507610732070406d506a8064405e0057c054d051e04ba048b045d042e040103d203a403750348031a02ed02c0029102620234020701d801a9017a014c011d00ee00c1005d002e0000) else (if page < 2 then (0x31c09e049023cf024811c00f5c09e049023e48314092045a203100c80540260114084004c502a812408b940aa049022e28134092045ca04d0248116a8134092045a084de82135a084be8212da084a68008002080f80780380180082800c0040010407803801800830417e04101fcf817c07e02000fc07402e00f5f80fc06e02ffc06e02f00ffe03b01b80befc08203f017c101f80bc03f7e04101f80de080fc06e01f8203f01b80befc08203f01dc101f80ec05f0407e03b01be082f408203dbd01e80d405b7a04101e80d6080f406a01d8203d01a80b6080f4076035b903c80e406be4072035014f902080e406be407203701acdc25b37094cd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b7701f80dc02fdc06e03300bf701b80cc04fdc07e037019fe037019805e6a129f207501c80d66807401e00e006a0320120052680b401e00e006a0320120052680b403a00f00700350190092680b403a00f00700350190052680b403a00f006a0320120052680b403a00f00700350120052d40ea035012da81d406a033ea0350198097a80f406a033,0xdf60dc70d990d6b0d3c0cd80ca90c7b0c4c0c1e0bf00bda0bc40bae0b980b820b1e0aba0a8b0a2709f809cb099e096f0941091208e408b608870859082b07fc07cd079e07700742071406e506b70689065b0645062f05cb05670503049f043b040d03df03b1038303560340031202ae024a01e60182011e00ba008b005c002e0000) else (0xd502a814c08b540a604500add02a814c08b5206901c80b405402981080255206901c80b40560298108025a605b02a814e9e14da785269e141a784d69e129a701b80bc050027812808c00ea703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ecf027811c01fbc09e047007e7817c09e047be04f023803f7817c09e04ba685269a141a684a6980cc03601700a004d0250112980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d02200336817409a00dda04d0228037340ba04d022dd026811401bb40ba04d022dd026812c01bb40ba04d025cd025811401bb409a04b022dd026812c08b9e0cb027812f2c0d604f025e581ac09a04bcb02d8134097ac09e04d025d242834909bd2426b49097d2425b49094d200d0058028012408c044004520190058028012408c04400452019006802c014009204600452019006802c01400920440046481a4092045c9034812408f9204902381174812408e045a303180cc056027011c084006c7024811c00f9c092047003e3815c092047ae049023801f3815c092047,0xdd40da50d770d490ce50c810c520c3c0c260c100bfa0be40b800b1c0ab80a5409f009c1099309640936090808f208dc08c6086207fe079a073606d206a406760647061905eb05bd058f05610533050504d604a704780449041b040503ef03d903c303ad0397033302cf026b020701d801a9017a014c00e800b9008b005c002e0000))) else (if page < 5 then (if page < 4 then (0x36819409a02de206d02680b7881b40ca02dda06b02680b7a40f2069024f90348124053e40e2069024f90348194093e40d2067024d842af610aad8429f610a6d84293610a0d8426b61097d8425b61094d801c008003081780b80580285801c006102f01700b00500105801c008003081780b00500105801c008003081700b00500107082040c205f81030817c0430206102f8176be147e106f81840bf5e06f01f80be05a02b013803dbe06102f813f0817c09e01fdf030817c0af840be05700fe102f815c09f840be05b027e102f816c0af5c06e01f00ba05a02a0130039840ba04d00ee102e815403b840ba055026e102e816c09b840ba05b02ad5c29f570a4d5c2835709bd5c2535606b01780b0057029011802d5606b01d80b0057029011802d5606b01d80bc05802b811802dae07702b805f5c0ee05f02beb817c0ae047ee05f02b811fb815c0a6017ee057029811fb817c0ae053be057029811eaa149aa84a6a80d403a01700b00550290112a80d403a01700b00550290052a80d403a01700b00550220052e815408a015,0xc620c340c060bd80baa0b7b0b4d0b1f0af10ac30aad0a970a810a6b0a550a3f0a290a1309fd09e70983091f08bb0857082807f907ca07b40785072106f206c4069506670639060b05dd0579054b051d04ef04c10493047d04670451043b042503c1035d02f902ca029b026c023e021001e201b401860170015a00f60092002e0000) else (0x274132095042e702b813c08f045021801d880a404a02301100850024081e40c20418103c81c40c37a07d01f80f807b03901a8075790b8de42c3790abde42ab790a7de4293790a0de426f7909ade425f79096de42537807c02000f207603a01a00b17807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f207403401600710207903480e6040f2075034c081e40ee069bb857eec0f603f01dc0e406602b00dbdc0f207701bfb81e40ee057f207702b80dfc81dc0ce037f2077033815fc81dc0e6037f2077039815fd40f207501af903a815406be40ea06501af903a81cc06b710b0dc42af710aadc429f710a6dc4293710a0dc425f71096dc42537004001c40dc06c03401400617007802000e206e03401400617007802000e206c03401400616f08adb81dc07e03801bc0d40660275b81dc07e03801bc0d40660175b81dc07e03781a80cc04e0177781bc09e02fef03881bc05fde071037813f881bc09e02fe206f03380bf881bc0ce04fb603b00f807003681a80c802cb603b00f806d035019009802c,0xcc60c970c410beb0bbc0b8d0b290b130afd0ae70ad10abb0aa50a8f0a790a630a4d0a370a2109bd095908f50891082d07fe07cf07a0078a072606f706c8069a066c063e061005e205b3058505570529051304fd04e704d104bb04a5048f04790463044d03e903850321030b02a7024301df01b001810152012400f600c800640000)) else (if page < 6 then (0x7902e81680b30510248065760b705980cfcc1760b7059dd82dc16a0b3ff07782fc15fdc0be05802bc1540a60477702f81600af055029805ddc0be05802bc15408e0177702f81600af053023805dde0af053823efc15e0a7017df82bc14e08fef05782ac11fd80b005682a814808c0167602f01600ad0550230059d80bc05802b414808c0165e82c415a0a5ea05702b01560a204500aba81740ae055828811402aeb05d82b4157d60af05682aeec15e0ad055dc02c01520a60520220051d00b005482981480880147402e01600a90530220051d00b805802a41480880147482e41520a5b9054829c053d20b9054829ee41520a7052d882a414e0a5e605b02b814e0a2043009adc1520a7013f382dc1520a7af054829c04fce0af054829edc15e0a9053f202d01580a80528288049ca0ad0528216a414a085012f282a414a085b5054829410b5a0a905282177817c0a004f825811c01edc05e028013a0940460072e014009904b0250110018d8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d906b826412f6c09e04c025c12408600b6b02d813c097049021802dae0b704f825f5c13209700bdb826412e017d705b826412f3e09904b805f5c13e09904bdb827c132097d504e825410b32095042805754132095042da826412a085,0xf8f0f390f0a0edb0eac0e7d0e270dd10d7b0d250cf60cc70c980c690c130bbd0b670b380ae20a8c0a5d0a2e09ff09a9095308fd08a708780849081a07eb07bc07660737070806d906aa067b062505f605c705980569053a04e4048e043803e2038c033602e002b1025b020501d601a701780149011a00eb00bc008d005e002f0000) else (0x6082f41720a1c105f82c4083820bf05c8106020c105f82e70417e0b9050e082fc1720b1c105f82f4083820bf05e82870417e0bd058e082fc17a0b9c005f82e816c0ae04f00fbf817e0ba05b02b813c03eff05f827c07ffe0bf05780fffc17e0af04fff82fc16e03fff05f82dc13ffe0bf05b82bffc17e0bb057ff82fc1760b7ff06082fc07ffe0c105f827ffc1820bf057e082fc15e09fc105f82dc07ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d82df0017a0ba05a02b013803cfd05e827407bfa0bd0568277f417a0b5056fe830417a03dfd06082f413bfa0c105e82b7f41820bd05afe830417a0bbf806002e416c0b405400e3e01800b905b02d0130038c105c82a4133720b50548267041720b504ce082e416a0a9b905b82a4133820b905b8267041720b7054ff83dc17e0b7f605f02e016e0b205300dbd817c0b805b82c812c036f605f02e016e0a604b00dbdc16e0a704bdf82dc12e037bf05b829c06f7e0b7053825edc1660a704bdf82dc166097f705c82dc12f7a0b505280d6e416a0a501ade82d4166035f205d02d81680b3051024bc816c0b40598288124032,0xd470d180ce90cba0c8a0c5b0c2c0bfd0bce0b9f0b700b1a0ac40a950a660a370a0809d909aa097b094c091d08ee08bf089008610832080307d407a50776072006f106c2069306640635060605d705a8055204fc04cd049e046f0440041103e203b30384032e02d802820253022401f501c6019701680139010a00db00ac00560000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x3641aa0d3062f9836c1ae0d3f306a834c0a7b60d5069814fcc1b60d5069f9835c1aa0d3db06b83541a7e00e006883381980c80287f83bc1be0cfde068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04edf067823c09fde0cf063813f3c19608f027f7833c19608fdf067832c11fbe0cf065831fbc1a20cf027ef834419e04fef06f834419fde0d1067831fbc1a20cf065e8833c1960c7fd076837419bb80d0066832818808c02676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099da0d10668137ac1b60cf065ed833419604bcf066832c097d60cf066832f6c19e0cd065f403601a00c90630310111d20d90648127a41a20c9024ec8344192049d10648314093d20c90638127641920c7024e4831c18a049e706b833c18fce0d7064831f9c19e0c9063eb833c1920c7e5062821408baa0c50428117941aa0c5042e6831410a045e5066831410baa0cd0628217941920c5042ea832418a085cd064831410b0006082f81780b80580282000c105f02f01700b00204001820be05e02e014004080030417c0bc05802800810006082f01700b00500103041720b1020e082f4172041,0xe0e0ddf0db00d810d520d230cf40cc50c6f0c400bea0b940b3e0ae80ab90a8a0a5b0a2c09fd09ce099f09700941091208e308b40885082f07d90783072d06fe06cf06a006710642061305bd058e055f0530050104d204a304740445041603e703b80389035a032b02fc02cd029e026f0240021101ba0163010c00b5005e002f0000) else (0x3a41ce0c9054f883a41ce0a9f1074839c193e80ec07403941880a40324001c20de06e03601a00a0e106c83440c3c20dd0688187841ba0d9030f0837c142061e106f83440c3c20df06c8187841be0dd030f0037c1b40d606702780bdfe0df067817ffc1be0cf04fff837c1ae05fff06f835c13ffe0df06b833ffc1be0db02fff837c1b60cfff06f836c1afbe0db06b833ffc1c20df04fff83841be0cfff070837c1affe0e106f836f801ba0da06a033013805cfd06e833413bfa0dd06a8277f41ba0d5066fe83841ba09dfd070837419bfa0e106e8357f41ba0db066fe83741b60d5fd07083741b7f00e006c83581a80c802c708364192099d906a8324133c20d906a8267641ae0c904cf083641ae099d906b8354133b20d706a8327fc1ee0df06bfb03781b00d706903180adec0de06c035c1a409602b7b03781b00d706302580adec0de06b834818c09602b6b834c12e057f706b834c12fae0d3063825f7c1ae0d304bfe83d41ba0d5f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054f406e03541a40c404a0153d01b80d806a8310128054f506a83140abba0d50628157d41b20d5062fa83641aa0d3,0xe0a0ddb0dac0d7d0d270cd00ca10c720c430c140be50bb60b870b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce08780849081a07eb07bc078d075e072f070006d1067b064c061d05ee05bf059005610532050304ad0457040103ab037c034d031e02ef02c0026a021401be0168011200bc008d005e002f0000)) else (if page < 10 then (0x3f41f60f5076ff83f41f607bff07e83ec177fe0fd07d836ffc1fa0fb075ff83f41f60f3f807b83c81cc0d605b01dbdc1ae0b703bff83dc16e077ff07b835c0effe0f706b82dffc1ee0e703bff83dc1ce0b7ff07b839c1affe0f707981dffc1ee0f305bff83dc1e60d7f807a83c81c80d405a01d3f41ea0d505afe83d41ca0d5fd07a83cc1abf40f607a03cc1a40b20394001e20ee07603a01a00b08003c41dc0ec07402c00e10007883b81d80d005801c2000f107703a01a00b00387883b41a2071f107683a40e3e20ed0748347c41de0d1038f883bc1d2071f107783a41a3e20ef07681c7c41de0ed068f883bc1da0e9f007783a81cc0ce05701bbbc19e0af037ff83bc15e06fff077833c0dffe0ef06782bffc1de0e7057ff83bc1ce0cfff07783ac15ffe0ef075833fc41de0cf037ff83c41de06fff07883bc15ffe0f1077833ffc1e20ef073ff83c41de0ebfd076833415bfa0ed0728337f41e20ed036fe83c41da0adfd07883b419bfa0f10768397f41da0eb066fe83c41da0ebf807803a41cc0e406401a3e01d20e60720320150068f10748324153d20e506482a7c41d20e5054f883a41ca0c9,0xd4a0d1b0cec0cbd0c8e0c5f0c300bda0bab0b7c0b4d0b1e0aef0ac00a910a620a330a0409ae097f0950092108cb0874081d07c6076f0740071106e206b306840655062605f705c805720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c601970168011200bc008d005e002f0000) else (0x1c906471c08dc5062714089c10206fc17dbf01f6f4179bd01e6e4171b901c6dc16db701b6d4169b30596cc065af0576bc05dad0566ac155ab0156a4151a901469c14da7013694149a50126640319704b65c02d9504a6540290007f83f81fa0fc07d83e81f00f707b03d01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e507183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290107e83841830107e83c41830107f83f41830107f83f41c30107f83f41e30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f60df05fff83ec1de0bfff07d83bc1bf0007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3f41da0dd05efe83d41da0bd8083f41ba0bd8083f41da0bd8083f41da0dd8083f41ea0bd8083f41ea0dd8083f41ea0edfd07d837417bfa0fb07682f7f41f60ed06efe83ec1ea0bd,0xdcd0db70da10d8b0d750d5f0d490d330d1d0d070cf10cdb0cc50caf0c990c830c6d0c570c410c2b0c150bff0be90bd30bbd0ba70b910b7b0b650b4f0b390b230b0d0915071d06ed06bd068d065d062d05d6057f052804d1047a044b041c03ed0396033f02e80291023a020b01dc01ac017c014c011c00ec00bc008d005e002f0000))) else (if page < 13 then (if page < 12 then (0x1e20c905f81c409203fe106482fc0c204901ff8832416e07102480dfc41920b5038812406b960b5057812c06a02fe105982bc0c2033017f8838415a07103080b7c41be0ad038817c05be20c905681c409202df106382b40e2047016e4830415a04902080b7c41920a90388124053e20c105481c4082029ef06082a40de041014f0830415206102080a73c1820a90278104053920c10548124082029d305e82a40a603d014e482bc15204901780a74c1560a902980ac053e20c905381c4092027ef060829c0de041013e7830414e04f020809f241820a7024810404f920c10528124082025e1060825c0c204100be4830412e049020805f0415209702080a402f820a704b810404e017804201008203fe07efe81f3f60fafd81ebf20f8fb83dbee076fa83d3ea074f883c3e2070f783bbde06ef483a3d2068f08383be0deef817bba0dcee8173b2058eb835bae056ea8353aa054e9834ba6052e7833b9e04ee683339a04ce5832b9604a,0xb490b000ab70a6e0a2509dc0993094a090108b8086f082607dd0794074b070206b90670062705de0595054c050304ba0471042803df0396034d030402ed02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x6b02600ac018d404c01500319c09802700633013004c00c4c010c031800980200062d813003600c57026005c018ac04c00b003150098014006260046018fe03f004fc00e0013d602b004f3809c013cc026004f00080013b601b004eb805c013ac016004ea00500139800c004ff80fc00bf0038002f580ac00bd402a002f3809c00bcc026002f0008000bb601b002eb805c00bac016002ea005000b9800c002fdc1e20e103b81c40c3e20e106781c40c204ff707883240ee071024f883841920710308127c41be0c9038817c093e20d506481c40aa049f106983240e2053024f0834c1920610298127c419e0c9038813c093c20cf064818409e049f106683240e204d024f8832c19207102581274c1960c9029812c093e20e106081c40c2041ef07083040de061020f8833c18207102781078419e0c1030813c083e20cd06081c409a041f706483040ee049020f883241820710248107bc1920c10378124083c20c90608184092041df06483040be049020ea832418205502481074c1920c102981240839e0c9060813c092041cb0648304096049020f7831c18206f0238107c418a0c10388114083e20e105f81c40c203f,0xd870d580d290cfa0ccb0ca90c7a0c4b0c1c0bed0bbe0b9c0b7a0b580b360b140af20ad00aae0a8c0a6a0a480a260a0409e209c0099e097c095a0938091608f408d208b0088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 14 then (0xd406601500999c0cc0270133f80fc043f0038010f580ac043ce027010f30098043fe06001f8081e00c00380103581800560206a03000a8040ce0600138081980c0026010300086040fe05b01f806de00b603800db5816c05601b6a02d80a8036ce05b013806d980b602600dad8086036c005b010006dfc0ae03f00bbc015c0700176b02b80ac02ed4057015005d9c0ae02700bb3015c04c01757010c05d800ae02000bad815c0360177f02b00fc02cf005601c0059ac0ac02b00b3501580540166702b009c02ccc0560130059580430166002b008002cb605600d80595c0ac01700b3f815007e0147802a00e0028d60540158051a80a802a00a33815004e0146602a0098028a802180a3001500400145b02a006c028ae05400b8051580a801600a3f80fc023f0038008f580ac023ce027008f30098023c0020008ed806c023ae017008eb0058023a8014008ff813007e00c7802600e0018,0xabc0a8d0a5e0a3c0a1a09f809d609b409850956092708f808c9089a08780849081a07eb07bc078d075e073c070d06de06af06800651062205f305d105a205730544051504e604b7048804590437040803d903aa037b034c031d02ee02bf0290026e023f021001e101b20190016e014c012a010800e600c400a20080005e002f0000) else (0x560239c0472808f081040438404201dc202100fdf01f807ef807c01f7403a00ddb02ddd80ee7c03f3a01dec03f6c03bd8077e01da6013b804ea013b1018d080871010e200d8401b8803e3c01f3c05e00f9e00f003de00f003c68036680b401b3403a00db403a00d8e027003c700b801e700b801e3803c00f3803c00f7007801e1400b0c00f1801e6007b003f16381f02377e4e31de24308dfa2f3da62c9ff03c00fc070fe06b01f80ade00d6038015bf81a807e02a7803500e0054d606a01580a9fc0ce03f013bc019c0700276b03380ac04ed4067015009dfc0cc03f0133c01980700266b03300ac04c,0x74f073c0729071606f506d406b3069206710650063b0626061105fc05e905d505c205b0059c058a05780563054e053b05280515050204ed04cc04ab048b047604550434041403f303d203b2039103710352033d03290316030402f302db02c302ab0293027b02630234020501d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x6882c744143620a1b1044e88236c411b4208dd1047d8823e8411f1e08dcf057823f3c13e08faf04f823f3411a085ad04682167411a085c9044821664112085c505282171412a085a504a82171411a085a504682165411a085a3042c982162c10b0e085ee073029eb02580af781ac057bc0d604bda06b025f7033809fb819c08fbc0ce027de067023f7037819f2811404bb40ca045f3039f581af940cbcc0476c0a604bbe05b029dd02d812ee816c0a77c0ba05bc2051024cb021fe03b015fe03b019f102080c7880c405304062029e2031016c101880b7101680a7880c405f0406202fc405e029c405e02d,0x7570742072d0718070306ee06d906c406af069a06850670064e062c060a05e805c605a405820560053e051c04fa04d804b60494047f046a04550440041f03fe03dd03bc039b037a03590338031702f602d502b4029f028a027502610240021f01fe01dd01bc019b0187016701470126010500e400c300a200820061004000200000) else (if page < 17 then (0x3ec1de0ebed075832fdc1ce0a7f7073831fa41ce0a7e9073831fdc1d20e7ef074839fd41ca0a5f50768397d41d20e5ed0748397cc1cfe60e5eb072ed834c197be0db069ee836c1a7be0dd06df883841a3e20d1064f8834419bc20d1066e88334193e20d1067f0834419fa20cf064e8833c19b760b3055df82ec1577e0bd05df88304163e20b1054e082c4153e20b1056e082c415b620ad054f882c415f820b1057d882bc153620af056f08304143c20a104ce08284133820a104ed08274133820a104fd0827c133be0bf04fef827c11f7e09f047ef827c12f7e09f04bcf825c11fba0bd04eee827412b7a0a104eed02e813c09c049022b6c177b609fbb04fed82767c13ba00b00500238118088,0x86608440822080007de07bc079a077807560734071206f006ce06b906a4068f066d064b0629060705e505c305a1057f055d053b051904f704d504b30491046f044d042b040903e703c503a30381035f033d031b02f902d702b502930271024f022d020b01e901c701a501830161013f011d00fb00b2009d00880073005e00490000) else (0x7d03781b80db069032a520ae03700f806002f013003a000fd07d03c41b60cd05e01f2df164c13c09c0308086df164c13c09c00f007252050018008001c00c0044001fa0f1077034019a0b00386d030417e0b704e0248115680a803a01a007803801a80c005202400a0023fc1b00d7069031812c056fd07c03c41b80d406803341820bc05a02300f80740264001fa0fa07a036c17807c02ede01f008003c81a00b005702080dff419a0bc05802b414802cb083c010007103601a00a0030a981c80d406603201080457105701b807c030017809801d6007002000c205802b814009e020d006682b41520a00470223801a808003a01840b805802a814008802000a7f83681820bf04e0248115fe0c105e02e01600a00204c024cd0415c06e01f00c005e0260077c038010007903b01a00c205e02c0140070020b8838010006102e01600a0020b083380dc05e028013c08c00efd07883b01d00d005802040f2061b883e010007903b01a00b0038b083c010007103701a00a0030ff07703041600af053023805d620a902000bbf41e20c105e02e0140040fd07083041780b805801029c0d606a03380dc06102a014009e0460077882e01520a604401a4051e20e705c02a414c0880145e41e008003881b80d00500187f82e016e0b2053025806dd80dc068031018008c0260102e20ce03701780a004f023003be817c0bc05d82c8155fe0da05f82dc1380920457f83c41d80e806802c00e1fa0f107703a01a00b00387b03781b00d7067832412c0568003fc1f40f606d835c17c07ed805b82801320940440063c41920a905302901100289402a00d003801800bc052007d805b82a414009904b0063fc1dc0d7068033c19208e0277f83b81ae0d0067831811c04eb803c0100071034014009a030016f203501980c804201100480140060027403041600a905302901332803400e006e03501800bc05a0290047f83b81ba0db068033c11c04efd05802b41540a404600b3cc1a60b3f7079834fd41e60d3f707a83cfac1960ab,0x171716ce166a160615ba156e151714b3145d13c6137012bf125b11ea1194113010d9107510040fae0f170ec10e6b0e530def0d580cf40c900c200bbc0b580af50ac60a700a1a098f093908e3087f082907c60762071906c3066d061705b4055004fa04a4044003ea0387032402b3023701e10163010000aa00880066004400220000))) else (if page < 20 then (if page < 19 then (0xe006b02000ec06102f01600ae050023008002d7007802000e206802e814009a0450185e41ac07602f01600ae04600b7f83c41d00e105802bc0e1cc0b6057029c14408601b80be5c0ae038813c07c02f0137f83f41e20ee07402c015a070ee06f033c1940c60277f83f41b60d706a832a000ff07d03d81dc0d706781fb681820bf057827012408abc820008203e01e00e0060020d006082bc13e08c0447f83b819e0c606082e8142092047022809dd80ea05e02e81600ae056829014408c04500bfa01600a9052022005e027003f602ec1600ad05202300590007e83e81d80dc05a81f3a01800b805802540800360145e01f008003c81a00b005501a80a7341920a404a022010b9a0c405202501100850025c01e008003881ac0d00500186c03541700a004c822010a018b404201d008803c01c009002800c004e406a03301900b404201d008803c01c009002b801be0d606702740c204fc105881c0051fe0f107703a01c20b00386002fc16c0ae04e80dc05f0007f83cc1dc0db06b81fbfc1fa0f107703401600ad03850018008002080f8078038da06082e81420920457802b8100071034014009e03e01800bc04d7807c01e40e2068030815c070037b003fc1be0cf04001840b00500106a82e014009904b02200317807f83dc1ae08003c81a00b0038fd076036c1a00cf0668230099600a4038019008003b81a00c205802b81400920200045e416c07601f00e006e02600b6301980ac04e023810804401200500180092907c02000f207603401600717106401a00b00500248110011f00a804001e40e806802c00e00600290130022900c803401840aa0500268124011980c803601a00b805802801340920440060023f41b40c105e827812408a9482d00e803c01c00d4048014bc03e010007903401840ae03801bfe83740c205dd706482dc1520a004c8062e00f004001c40dc068028010680079030810407c03c014d801c008003081780b80589602b00d806b01a80c005e02d0064b015806c01a80c005a02a0064b815c06e03580dc06002f016803a000c105d82e01600a00205382900ce06401780ba058028013c09a0490230038011c00ce06401840bc05c02c014009e04d024811806002000700225007902480e006e03501800bc05a0290047e83741b40d505d027812408a,0x1a5419bd193f18db1885182217cb1768171f16d61672161c15b8156f14e5144e13eb1395133e12db126a122111cb1167110410880ff20f9c0f6d0f170ec10e6a0e070db00d670cdd0c6c0bfb0ba50b340ad10a1f09bb093108cd086907d2076106ca06740610059f0570051a04b6045f04080397033302c2026b01b900ee00630000) else (0xb785a704f007ade164c13801cb4c57d04e0072c915f4130018c9c62505d00eb26188c17403ac205e705600b3761b0c1b405ad8e0da02d69f067013b4f19d419804ced60fe03f6ee363ec634fec234de9e33be9a339e4c312e4a311e48310e3a309e222fde202fce102f4df82e8c9822ec5c21afbc3b7ce0623880b567583e80f5fe0f106082f01700af0505240a00300100038018008ac0360140078030016809004000e006002282050018008001c00c0047f83d81700b7053025807e036bf05c02dc14e0a004c82501100188003fc1e20ec06782c00e1e20b805b82bc15208803480a29e050018008001c00c0046f02f815e0a004f825803dfe0fd07a03c41760ad03e514084022009002800c004f106482e01520a60147b02f81700b705782a412c0368003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03501a60cc0658328024a0030010004101c00d405a020ff078830416e0990205c02dc14009f04c8250110018b883e010007903b01d00d0058c9c5e904f80ebfc1dc0b705802bc15208e0174a015007102480e00520249402a00d003801a80b4052008ff07e83c41d00b005782b40e17b03901a80cc064021008bfc1fa0da06082e01600a004e0248114040b805201e00c804001c40d005f02c014009e0490180022e00f004001c40d005f028013c08e030ec06e03341940c402653819c06e028013c09a046022803801b0007e83c41d00bc05802b41480700164001e20ec07402f01600ad05201c00595606b01d80c205802b813c092016,0x12881256122411f211c0118e115c112a10f810d310ae107c1057103f1027100f0ff70fdf0fc70faf0f970f7f0f670f4f0f370f1f0f070eef0ed80ec10eaa0e850e2f0dd80d4e0cf70c940c240bcd0b6a0b130abd0a670a1009c70964076c070806bf065c05f805c60563050c04a8044503ee036402b2023401eb016d00ef00710000)) else (if page < 21 then (0xfd07602d41600ad0548230059fa0e106e82e813c0920457c03c010007903a01c40d00580280134070030016f0035010007403081700b0055028013409202000a4a015006802080dc05e0290047e83b40db6f03901a80cc064021008ada07203501980c804201157c0e406a0330190084022ae81c80d406603201080454b03901a80cc064021008a8a07203501980c80420114ac0e406a03301900840229381c80d406603201080451503901a80cc064021008a380b404e01d00b803c01c009003c014006af816807401e00e00480155302d00e803c01c009002a8a05a01d00780380120054fc0b403a00f007002400a8e027010805c02200f004801e00a0030012ee04201100480140060025bc084022009002800c004b6810804401200500180094105d01e807c03c01d80c80550c05002300c004c02000b0038018008003dc40a0030010003801800896814006002000700300112f02800c004000e0060022c2050018008001c00c0045340a00300100038018008bc8140060020007003001157043011804c016007002000f71043011804c016007002000f49043011804c016007002000f2f043011804c016007002000f29043011804c016007002000f61043011804c016007002000f4f043011804c016007002000f37043011804c016007002000f79043011804c016007002000f41043011804c016007002000f0d08120d206801480a10207be0c602376c38d05e00f38c1b182c0061b10ce415402a9d44c107a01d2ca15a413009200c004abe02481140120055922b482480255a0114086005001ba183c80e5c0c1d40e607201a80cc064e8471707503980d4066e2c6ed072019327188c1740b601d00db1d189416c036c245e905700bb0817ec15c02ebd05bd0540288050022ba05a5051027804401ebd05bf051008af316f4144022,0x150414a1144b13a71303129f127d122611cf1178112110ca1073101c0fc50f6e0ee40e8d0e360ddf0d880cfe0ca70c500bf90b950b0b0ab40a5d0a0609af09580901089d083907d50771070d06a9064505e1057d051904cd049b046a0439040803d6038a034b031902da02b5025c021001de01920160012e00fc00b0006400320000) else (0x1c0c1cc0e403901a80cc0649402a00d003701a80bc052008a90448063e01e00eb07483200d10007883b81d80e80385801c008003c81840ae04f006f0833c16009f0460223dc1ce0b8054823c051fe0f1074033c1820709b02d80ec05701f00e006e02f003e783241600af0500230111a00cf058028013e08c0444b815c06e01f00c005e029003e4c2b482e814409e04e024804401e0095501a807703a01700b005702a805c0290007f03f41e80ec05f82f016c0ae04f01f007dfa0ec06082b414808c0164b015807102680f006002d0124001820b805b82bc140040c9859305d028813c09c011007bf41b80b5050027410b4e06701b80bc050027809c00ff00f004001e40e807103601a00ae05001c00c3541920b1052026410b2e05701b80d603001780b404c00ed5064829013208c0440217b01b80d0066832410a04cec06e034019a0c40428132980cc03881700a004d02200b69c0ce037014009e04600f805f541920ad05482501100859402b414a08503400e00600290046202b4152094046022010b7905401a007003501680a4011a00c905802b414008e042d6023c09c02e0165e415c06e01f00c005e0260076803341920b0050023810be00d805c028012c0880380062e00f004001c40d005002680b7581820b902b00d80317807c01e40ec06802c0154070035d906483141700b0054822010a028b24092045021802400a0036702fc14e08f045021b701b60d0067833418808c0264a015006801c00dc060029003d3019805c028011008600c9402a00d003801800a4047d80bc05802b415208c04280b3f41e80db06c035c1aa0c402a7e83d01b00d5062027410a054b7859304f0273b81820b705802bc15208e01764c2fd82e8075fa0c105f02e01600a00207e83541780a004e825011801c9b02d80ec07501c00dc06a026012805a000c105e02dc1600a00206c035c1820b704c8220031820b705802bc1520a404400a35c1920c105b8264110018bc03e010007903401600aa04101af403841a00c90630310132088,0x173d16e41680165e161515cb1567151e14d5148c141b13c5136f130b128b120d1175111f10bb10640ffe0fb50f510eba0e710e000daa0d540cfe0c9a0c360be00b6f0b190ab50a5f0a2309bf0969090608a2085907e80778071f06d60673060f05b8056104fe049b0438040603a30371031b02b8023a01e3018d012a00d400630000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x1fa0f107703401600790348127b01b80d0066823010a04c022fb03781ae0d506302580ade20cf05f02bc14c02efd07883b81920a90387782fc16c0a7051021804dc0c1e0070d10620290128085d605b025c12408f00b5840a004d01800b404000e0046b02d814e09e04b82480ae037de06d833c19a0c6047013a000ff07b03b81bc0db06783180fc04ece05701b80bc050027811807c030017809aa80d402e01600aa05202200d75819007603401840b0057027812402c0089602b0078030012002e5c0ae03580f806002f013003a680b403a00f0070024011eb02d815c097017005ec00e004001840b00570278082e01600a905202200f2069024d0409e04901800bc04000c0047c03000f2068030815c08203e01b80c2800c003c818408203e01c00c3fc1fa0fb04f027012408acc02600c75c1aa0a004c825812808800c7e83c41820b0056829011802c8003f41f40ec06a82f00f9e20d1066013008e007f806402000f206802c015c0a004902080dc00f7807c03581980b604001e40d00580260107cc1b80d806a8310128054d505682a41320880428117fc1e20c105c02bc140040fd07883041700ad0500103f41e20e807082c015a070ff07883b01d00c105802bc0e164c19804cb8821809e04901b80a402c008003c001fe0fd07b03b81da0be05e81fb8019008003401840b0057028013c0920200046201c80d4066032015009804502100880092805b82bc14e06801c00c0052008b604301d808c03e01c00dc04c016007002000f980a9053813004e007ad014806402280d005802b81540a00490050022000c105f02d41600a00205201ac0cc06401a00b0050026012400fcc0b6057029c144086017801e000ff07883a01a00b0037813c05f0007f830416e0a90500102f20c803401600a00490230022f00f804001e40e605802b80e006bd00c105c02a41480880147883241700a90520220051938b7e0ba05100e80454806401a00b0057028012400f9e0c704c012408e018ee06d834019e0c6047013bb01b60d0066831011804c9704b015c0ac03701b007c03c01800bc05a02a9402a00d003501800a404c008,0x186117fe179b174516fc16b3165d163815fc15b3154f14ec14961418138e132a12a0125611f2119b115210ee108b10270faa0f460ef00ece0e6b0e080db10d680cd10c460bf00b9a0b440aee0a980a350a10099f092e0897080d079c070506bc062205cb054d04ea0479042203be034d02f702a1025501f101a8015200fc00640000) else (0x4d816c03b01c00dc06a02f013005ab810007103701b00d005002780f806002f0136f035c17c0a004f826411d2805401e40d003701780a40112803400e005e029012001fb81bc0dd06d833c18c04ea0814009a030016808001c008f207703901a80c804201b808802400a0030013c015008003881b80d005001c00d406002d0148022f00f804001e40ec06102480e00530007f83e81ec0db06b82bc0fd7007f83bc19e08003881a00a00309702b807603701800bc05a0260076c82d813c09904b824810c0168003c41d00cf05802bc0e1f00f006002040c2040bc03fc1f00f706b83000e806802c010006b800bf05d02d815c09e0207f83f41e20cf05802b40e15c0ac05400c73815c0ac02700c6b8158031014db02b8158036018fe83c01800a8018f883bc1800a803f00c7c41de0a803f0104063aa0c50248114063e00c002080c6f00f804001e40e805801f80e006e017ff07e83d81dc0de05f01fbd81bc0d806b835418c0ba04e026412408a02b6b834419e0be04f8267c01a20cf0380133801ac08003c81840bc05802b814008c037010005bac1960b0057829811c02efd06d02c015e0ad052027813809204602280590007f83e81ec0de05781fbc01d00b0054829011007001b00a3f41b80ad050027413208c042fe82ec1600af056829011802cb003c01c008003801600ae04f0107b03cc1bc0d706a832418c056e006702000dc06102c015c0a004f023008001d7905b01d807c03801b80c802df00f007483981aa0ad05482641100850346e02f014009d04c823010a01cda06802e8160099049023811808a0446d02e8142099049022bfc1600af055029811c02ea0030010004101d80e006e035fd07883a01a00cd05802040e1fe0f105b82c015e0a604700bb0016e0af05202640800288003fc1ec0ee05f02ac13c09c04902280fd0007f83d81dc0e006b033817c09e03f017b981800b6057029c10c040017dbc2be8278138061010ed835c19e0cd063023809dd80d006683101820ba050824811404c8003f41e80ec06e02ec0f9d00d8068032418c088022f402dc1600a905202200517807c03d41000790340160082035a703380dc06b02f013c09a046,0x18e3187217db1785172116ca16741610157a14d6146514011390131f12bc1265121c1191113b10e510b6107a104b100f0fd30f8a0f410f050ed60e580e020d6b0d220ce60c420bec0b550afe0a8e0a2b09c8095708f4085d07f9076f070c068f064605f0058c052904c6047003e5035a02f702ab025501d80181012b00d500640000)) else (if page < 25 then (0x3f41e20c105a82a4140040de06782f814009f04b007ac008003081780b80580280106000ff07883b01d00cf05878833c17c0b705782a405dbc0be05b828013e0990474a015006802080dc052007e106b82dc15209900c520190058028013c092044003da027812408e04201d008803c01c0090028009f00e004001e40d006102e01600aa05002080d6d40470230110008cf06682c015e0a00460223041780b805b82bc140040ee05f02c015e0a604f80bbfc1fa0df06d035c1820bd049022ac00e003c81840b805802801072515f41740a201d008803c01cf683f7f81820bf05b01f807f2805401e409204101480900110006082f016a0b004c8102000fe07883a016007e038003c00f6007002000c205c02c00c7b51c0eb404a015008a03881a009204702280e006002900552019006802c013c092007f805402000f2076030812407003701800a400ffe0fd06082f01700b70580283f41aa0ad050027410bfa0d806a834818809402a7f83f41820bc05802bc140040f007402e01600a604401c00518a0c0042812408a040f0070033810007103701a00c205e02c014009e046a4032018006802c014009e04d0248102a80d406001e40c2058026812408003500a5c01fa0ed06682000e206802800c35c1800b7057828013208502000a0031700a5050026412c08804280635810c07903b01780ae049013005801c008003e0010000c004bc03e01e00c003c81a00c205702000e006f9c06e02f014009e046018008001c00c0046002a414a04001a8097f41e20ec0740384160070ec07403001600af04081e40e0040ee07403001600ad04081e40e0040f406e035c1aa0c404a0152000fd06d030417c0b8058028013c0920455201fa0f107702a40e006802c014009204600453819c06e02f015c09e0490076c035416a0a905002640310007e83d01b80bc03e01b65006801c00d405a0290130022500a801c00d405a0290130023d81bc0d706a833c19209602b6601b00b8050026811006002000700300115005002680e006a03001680a404c02000700233810c06e02f014009e04601300580100078003f41e20e806682c00e128038819407003501480980112803400dc06a03001780b40520089481840a0030016807401c008,0x19a6195018fa1896183f17e91793173c16f3168f15f91562152414ce1478142213b2134e12e812d21289122511ce115d110610ee10470ff00f590ef60ead0e570df40d910d480ca40c260b9b0b2a0aad0a4a09b3098408f9086f082607d0076006f0069a060f0577051304bd04660402039e033b02b1021a0190013900d500640000) else (0xff07903c41de0e40516d03581a80d3049015c0ab0007e83c41d80e406e03401780b005101f00e1fe0f7075039016e0a2ea06d033819608a02d813ffc1fa0fb0730390145d40da066032c11405b026eee2c98288084022b2a0a2021008b3b19340859d0c96042ce46490216763258300084040c9e042ea06d033019608a02575036819c0cb045012ba819c0cc0658228095e40da06b03501a6092f206d03581a60920297903681a80d3049014bc81d40e6072028b981ac0ce063821808dcc0ce064031c10c046e606b032018e0860237203501980c806281135c1aa0b8050026412c088042f4035c1aa0d006783241440920450216900f607a03781b80d706a832012808503401600ac05402801240100079402a00d003801780a400f980920450218098006d706a83041700b704c822010bc80cc06402d010805e02d015808803c01c009002b901980c805a02100e805e02d015808803c01c009002bd81dc0e8073831814d4807f0334148094046022010a07e03c81600a002900464d06b015a9007902c014009204602200a401164c1580a204e00b004401e00e6803041600a204c824811c08c0455a705402880b403a014008803daa0cd0520250110085a4032015006802c014008c02800464c2d382a014403a014007ac982a014409c01d80a24c0b705781bc06c02e014009c045b60d5068033c19a0850267b03b01b60d7068033418c096046015809804bee06b834019e0ca047013ac982a014409e04e00e805001cb081400600200058023c81c80d406902481080440120050018009e20d10270132940cf06681a809c04c02581080155007203501980c805a01d00a003c01c8003fc1f40f606d82f80fc05f8003fc1f40f605f01f80c205f027c001fe0fd06082dc16a040ff07e830416e0b50580282000ff06082f016e0b005481029c0ce030816c0a004f026811801d49028013406002d01000380117007802000e206e03601a3701a00cd065031009800da703380dc05e028013c02e007,0x16e01697164115a91560150a14c1146b142c13fa13d513b0138b134c133412eb12a21259121011c7117e114210f910b01067101e0fbb0f3e0e580e010db80d550cb20c020bb90b070ae20a710a0b099b093508ec087b082207d60765070f0678062205bc057204e904ba044903cc036802f702a0024a01e60175011100ba00640000))) else (if page < 28 then (if page < 27 then (0x2000ff07d03b81be0d705f01fbfc1e20ec07403241600a902480a69210007e83e01d80d506001f00f206803081600a004d02080e006a030f806401e40d006102c015409a04902080d40116007f837c1ae08003081600a0020c0040014009a04101c00d406002d01000380110007f83f41e20ee07683981c80de06b82880fdfa0ec068033418809d0267022b48288124042011004bb80fc07203801bc0d4066032010805c022b003f41ba0cd03c81840b0050020c001fa0fa07c03b019a0bc03e01e40d006102c0140082035ff07e83e81f00f107603901aa0c005802880f807903401840b00500260104070035bc04001fe0fa07c03b817c08003f01e40d005801c00de000fd07d03e01d80d506001f00f206803081600a004d02080e006a0308003c41d80d006002c015007e02080c6c00fd06e835410006102c014009a020ff07883bc1a80540177c03dc1e40e606b02d80f3ee0d605b01e40ee036ff07c03801ac0ce06002d815807e03c81a00c2058026812408e04202080e006a00c0040018009fe0df067017c0ac04ee0066030015807903901b00cc06403081700b0050027813408404101c00d40180060025e01fe0fd07d03e01e20e406a83341600a203e01e40d006102c00e006b6009484001fa0f807603000f807903401840b00500260104070035014e703200dc06803081600ae04f02480380114006002d815c0ac0400104070035018008300100079024810407003701780a4048020f806002a010007902c014009204101c00d406002901000380180089484001fa0f8076037018008003e01e40d005802080e006a0300107e83c41da04c0167c038010007903401840b0057028013c0700370105241f00c005402000f206802c01040700350148080011800a804001a008203801a80b40520200045201f00c806001e40c205f02d01600ae04d024810808203801a80a404401c0090028010006b083e01800a804001e40d005802080e006a0290100023fc1fa0f207883a01a00b005101c3fc1fa0f107403841800b005402000fc070026812408203801a80a0040008ff07e83c41d00e106002d816007903081600ae04f026812408203801780230015804001880bffc1fa0f107403801600ae04001c00c205802b812405c02c010003bfc1fa0f1070033815208003801840b005702781340920300100034011fa0f306e03601ae0d504a0152b4833012404ca484001fa0f8076038018008003e01e40d006102c014008203801a80c2e00f107782000e206802e813401b5a41a809202a7e83b01d00e506a831015a0a90327e83b01d00e506a8310148064e006002000e206803081600a004f026810407003501680300114908003f41f00ec070030010007c03c81a00c2058028013408203801a80c29210007e83e01d80dc06002000f8079034016008203801a80c0041f00e004001e40d006102c01540a004d02080d7fc1ae0be050027c13208ec205d026810807402200f007002400a0030013780fc05f02d015809c03a00f007002400ac005e82e81680ac04e00d405bfa0f207883b41cc0a2ff07c03801be0cf04001e40ec06803081600a00380107002000c205802b814009e0300178080018008a484001fe0fd07883a019c0cc03801780b8050027813408c0440070033fc1fa0f1074033c160070ddc57d051016808403a0110078039ae0d506482bc15a0a9051026412408a,0x268a262625b624d0243923c823312299224321ea216020ef20301f241e721d8c1d0e1c901c471bf11ba81a751a2c1913182d174716bd163215a814d013f713bb1317126511db10b410020f920ea00dae0d720c9a0bb50b520b200a3a09c90997092708c407f90706062d0596054004aa042003bd037402c3022c014600f0007d0000) else (0x5e01f00d605b02a01000790340160082028bc03e01ac0b604001e40e406a03401980c805802101040140060026b01c80d4066032015808400a0030012b00e406a03301900580060027903981c80cf066832c1457007802000e2068028013c05fe00ac04001c40d806802800f005a0240064b015807102680f006a02d014fa03c81b80da06b035418809404901500a5d807c03901b40d4066032013008402c01170307f83f41f607203501980c96d05600b000c004b682b00580220030013c015008003881a00a004d01c00d405a0290044001fe0c105b82c0132040f004001c40d005002780c005e0200060023c010007103701a00a00300100038018008f005401e40d2049fd07883b01800ae05602a010007e03c81a409a04902080e006a0300100023fc1e20be05802bc15408e0177f83f41e20ec06a83041780b805802a41440a003e01c3fc1fa0fb07883a41520a280027812408203c01c00dc06002f01000300117905401a008203701780a4011fa0f106683241820b00548124083fe0f107603401920c105802a4092041f107003581a20c804001a00c20580260124040008b003800f206102c01540a004d020d602a00d806802080e006a02d01480300116107f83e019c0c805602a010007e03c81a00b0050024810407003501480800100060025a7054028813a028d405602a00d806802a013408203801a8023fc1e20e806602c015007903801b00c205802a813c09a04902080c005000c0044001fa0f105802a00f20690260126500ce05602a00d004e01c00d4052008f806081e40d006102c015409a04902080d40110007e83c419a0b003c81a40930007f83f41e20ef07603a01b80d5062029014407c0324001fe0f1076033c16008103c8186680b403c81cc07803801b80d40492c05601ac09a03501800bc05b64c1580a204e01840580218003fc1fa0f107783b01aa0c105e828813c09c04902280f9f00e005402000f207403401840b805801c00a40480088003fc1fa0fa07883bc1d80d506082f414409e04902280f9fa0d505e02b414009d04cd9308003fc1fa0c105802a01400920450100051f00b605702b015008003c81a00b005501c00d4052008f804001e40e807103701b00d005802800e00614908003fc1fa0f1074033819808103801840bc050027813408c0440180038018008b260ff06082fc1500a204e0248114028d606702b80920470174a419808103601840a004d02200c001c00c0047503381980cb045013c09b0007f83f41e20ef07483901b80d505101f2f20cc03601700a004d02200335819c0ac024811c0592807403041600a905202640d003801a80b40520088003fc1fa0ef07603541820bc05802800f80408003fc1fa0f107783b01c80dc06a82880f97807c02000f207302c00e006e035cc05701b00d6050027813408803001780b404c0218003f41f40f8076033418007c03c81a00c205802801040700350184001fe0fa077035c17c07e,0x219b211020371fba1f571f011e9d1e131daf1d251c9b1c351bf81bae1b171ac01a3619ac1970187e181b176a1714167d161915a9152c14881417138d1273123411aa10ab103a0fbc0f250ec10e0f0d9e0d2d0cc90c700bb10b000a4109eb095108a0080906fc067c0633059b054504ba0456040d036802d0024501d4013000570000)) else (if page < 29 then (0x9484001fe0fd07c03c41a80ce05a02c015c0ac04301e40d006102c013409203c01c00dc06a029004001e580ac036013407803501680a6f20d606a828013209404401d80d006102c015c09e04902300dc0300088003fc1fa0f8077030417c0bd04f02140fc07903a01a00c205c02c014009e03801b8083f41d80d5068033410a04c96035815c0ac03c81dc0ea04d02100dc06a0300030012580d605702b00e4066032015809a04201a80c000c004d706a828013e09904a02200319c0c6033015809c047021004800c004b005301c00cc03c81c40c205c02d81600a004d016ff83f41ee0f1076835c1450007f83e81dc0de03f01e40ee0379402b81580a803c81a007003701a80a4011a808502a001bc419a0c104c823810b9c0bf057023c10bfe0fd07903c41de0d006482c01440708003fc1fa0ee06b83541820bd04c82140fc018fd078835415008501680a001b0007f83f41dc0d706082f817a09e04e024811407e8003fc1fa0fa07b83c41dc0db06b83541780a203f01f3fc1fa0f1066830417a0af04402140fc04cfd07883b419c0cc065822809e04dfd078830416a0990207f83f41e20c105401e40d204901b809c00ffe0fd06b83541940c105e826410a018d605402180f2061027812406e028013002000fac08603c81840ae04f02480dc04c00e004001f5810c07903b01840ae04f02480dc04c00e004001f5810c07903b01780ae04901b809801c008003ea82d815c0a8050026412808804301e40dc04601f00e006e030014006001c008003fe83541780a004e826410b6c08603c815c08c03e01c00dc04c00e004001ffc1fa0f107603a01aa0c105e02800f80700205242000ff07e83c41d00ce06602b80e005c028013c09a04602200f806002f0130038019fa0f804201f80f8079030816009203500c0023e01e00e9072031c0d0049c9c59305d02d814409e04e00d80456f8b2609e04e00ee000c105802a00fc04001b00a0031f00e006a03201700a004c825011005800c5801c007903081600a004d022810401b6007f83f41920c105f02000fc07703781840b0049020d802000ff077039c1ae0be04001f80c20580280082c00fd07702f813007e03c81dc0c2058028010406e018b003fc1fa0f6077035c17c08003f01840b00500105801fa0dd05d027812408a03c81840b80580280106f00fe07c035816c08003f01e40d0058020d801fa0dd06a81e40c20580280106f00f806b02d81000790340160082013b8814006002000580229006802c01400920430045040a0030010002c0116007001e40c2058028013408404101f80e804401c009002800c004ff07e83e01e80f007603701800bc04001f3e01aa07903401840b005502681240820350045e40a0030010002c0113405a01d0070035012004e900ec06e033411806802c01540a004c02481180117807c035816c0ac04001e40d005802080b3041620ac01700b2f012807c035816c0ac05402000f206802c01040700350044a016c0ac05401a007003601a80a40112806b02b015006802b00e006a008,0x22a8215a20f620101ef61ea01dee1d3c1cd91c5c1bb71b611af01a651a3619ed19b11934189c1839179416e2165815e8159f151514981401136a12c6122f112310cd10360f9f0e850dee0d980d250ce60c750beb0b6d0abb0a16096408bf081a078f071e06a0065605ff05b504dc045203bb0371031a027501ea01ae00ef00710000) else (0xff07e83e01e20cf06082f01500a004c02140f2068030816009a04902000e006e0350148060010007fd07c03c419c0c105e02a00fc07c03c81840b004902000dc06a01800454014009a03801a80b405202601000380112807e83c41820a804c02140d003801a80980300088003041600a803f01e408003901a8063f41f00f106082a013207e03e01e40c2058024810007003500c0022520fe05c02dc1680a004c822010c08503f01e409203c01c00d404c02400c00380100079a03f816809904a82140fc07901e00e006a0248003f41e80ec06a833417807c9403f41e20c105682a010a06801c00d40600290044001fe0fd076035417809e04e024811407c8003fc1fa0f6077037818209c04281fa5810007f83f41e20cf05802b009a03c01a80c005a029fd07883541a0092045021810a04c0037f83f41be0cf06082f410b2907c035019c0c405a02b80f206e03401840b0050027813008c04502100f007003701a80c005a029013007802e0120070028010004bc04001fe0fd07c03c41a80c905f02f41600ae05101f80f206f03401840b0056027813006a02994835414009904a022010c06802c013c0920370130060010007,0xd9c0c5c0b770aed0a4809ca08f207d8074006dc063705ac052e047c03ff03a9020000cc0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1874 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (5484+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5484 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5484 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5484 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5484 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5484 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5484 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5484 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5484 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5484 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5484 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5484 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5484 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5484 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5484 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5484 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5484 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5484 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5484 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<5484 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<5484 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<5484 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<5484 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<5484 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<5484 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<5484 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<5484 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<5484 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<5484 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<5484 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 18, refAt (1856+i.val)<5484 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1874) : refAt i<5484 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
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
    · by_cases he22_26 : i<1664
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
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<5484, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1874) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5484, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1874
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf1050d82864065a0829057d8210418b2036901a8831f417ca0bd3004f8213c0fd20cb2804fc1c4c046e065303e381f240f96066903e681bec0d2e09e9062781c8c19e20a1b050c80cb415f608410386803f40e8e0eb10553826a405a60c4b0158809a40246008f012b8027c013a0a3a8758c1c4c0ca607c703e481f2c0cd207cd037d81a5c13d20c4f0391833c414360a190196820a415f60e63057281c14189600ed00d88062c04d20183012b80a14048602a5014e80a6c0e2d0bd3857d82d54117207d505e940da60ca607c703e481f2c0cd207cd037d81a5c13d20c4f0391833c414360a19057d81b4c06d20b1b040b830c216d708290196822fc06720841029c82424166e0a91057d81f1c0f9607c903e6826841672035504c782dac1d5f065d032281b0c1c6a0a1b050c83ab6163607d5015280a7405360eab814b83a8e002206de858dc1f1c0f9a02d30166821dc16350e35834581b5c19ca0e3485b5c0ce4001607c903e580d54169a03570196820a415f60539042081f1c0f9a079b063e82dac109e04a10743832cc0a620af10123836cc1d320be507538312c022e0ea3039d81ce4021200a304b880994077202570754c08dc0dfd0ea78123809a4024a0257012a808dc04ee06cd026782bb41a1a04df038743a8e0942079b062582c2c022e0923039d804240e1e02c104b88250c059e03c10750c120c19ad0e9983e381f2c0f92079b039883994046e0257013480454124600f506628124c16090db383e381f3413520b7702eb80b0216d70841041480cb406aa0c7d01ab82bec0f9607c903e6839841cc60ae50185832cc17ca0b6b064c836cc18950be583e381f2c126a095105ebc003c17c90b6b857d81d6c023e012100aa809a40e56072d039381ca40eda079b06d981b2c0e0e06b905eb81d1400560daf05f3801bc046e00ed00d881d04137e0b6b03da8095c028e077703ba808f41cd301ff04a6436ce01fa074705b5431f615f607d103e780b4c17a702a5014e80a6c15150b6b857d81f1c0f96085905b5810dc053e0b8b800780a5a16d70269057d8115c16d6002b001881b34059e02370260839a404ad0b6b857d81f1c0f9a0a3b014980a940faa02d3016682d6610ee02c083adc1e6c18960923058581c1c0e120935014d82542061707c703e581f24198a030b00c5809a40e620e65011b803b40362025700c18090c050a075b0506c0a94053a029b035e41d6e04d20e65011b8095c0482023d03e381f240f960cc500d8803b402aa072f03cd81d04141a078100a382a840c860689032d807e403fe08928398c1f1c0f9607c903e6824d412a2029b0004c0a5c0eb60009000981cc215cb032d042081f2c0f9207cd042b82c3c0fa20cb28185c1e6c1c3207c703e581f240f9a09230185839940c9606910331827b4126a0951050c8278405360a1b067680a5c00120ad88506c055404d207c703e481f2c198a074103cd83994046e00ed00d88095c1542024301208047c02aa026900c581f1c0f9207cb066281d040e5e079b0732808dc01da01b1012b8051c0306023d00ff80a141ce60905815280a6c0539030b83e381f2c0f9207cd03cd8045c124600fb0732824d412a2029b014b81a4c0c9e0665065c800240615000b81aa80cb410520afb029c821040f8e07cb03e481f340f3601f700f9836dc16aa08b9068281f440faa0aa7015280a741966029b042c8215c052e075b05ac82a2c0dae068b032282f4c0db206db036f833940e92001100de803ec00160721050c828341436071f04e88280c11ee08f900da82412151707c703e580a5c0eb607c903e682dac0012000f0398c1a4c0c9e0cb90185c2b94143101a3829c821041c7207cb03e481e6c1d360e990341819b403ea01a3033980d340e6204a1054580e1c152203390743814ac1d1a0b4d018581da418f90a8b834181284069a0539042081f2c0f9207cd03aa81fb4104e0823074982d3403b6052f02958138409ce09370686836ca0e630841029c83a6c1d32068300d1819cc069a063d071c81f1c0f9207cb032a819dc0f9a066b06778287c1432066d00fa81e6c0cf600fd03a382a2c067603370199819bc132a025d00b580174023a0c4b008d8215c01f20731033c8124c0fc60acb05c582c140a0e0445055a8247c0cfa081d011b814b409de02568545c21040a720e9b074c818f41c7207c703e481f2c0caa067703e6819ac19de0a1f050c81d1c01fa068300d1819cc069a066d00fa81e6c1516075503f681ff4105a0827041182d341d26025d00ed804741896011b0750819e409260acb028f82464047201d7012b8071409de052c8750c03b40cfa0b45024a819bc0f120e9d83a0823d21d27063d03e381f240f960655033b81f340cd60cef050f828640cda0841066383a741d0b06710741c00a4173101a38420814e41d360e99031e838e40f8e07c903e5819540cee07cd0335833bc143e0a190336807d40d060023074e801740346033b019c80cdc0cde078906f8812841d0e0e8b0746819e4048e049306d9831221be30337033781e24066a0339019d8047400ba016b012e818f40f8e07c903e5819540cee07cd0335833bc143e0a190011807d40d060539042081cbc0f36067b007e81d1c18960a37008d8215c0fba00070006803e40e620679024981f8c1caa0acb05828111411ae0e83074241cc61be20e7d024b804d4099e04a500b24068e1c720841029c83a6c1d32066d00fa818f40f8e07c903e5819540cee07cd0335833bc143e0a19001183a7404ba068307508068c0cf2049304da809dc0f22092504ac808e41d26067c80d1c21040a720e9b074c81a0c1d4204a10427838e40cda01f5031e81f1c0f9207cb032a819dc0f9a066b06778287c14320023074e8068c023a079b075181d540fda0827041182d340e620e9f03378125417b6051f013b81e44047209248398c1a0c0e620745039a81d1c0ce20117044c80d4c0cfe052b012183a9608ca019c8751c19b403ea063d03e381f240f960655033b81f340cd60cef050f83a8c1431) (ReplayFast.packedGroup 3 0xb706fb034b827a4189e072306788286c143206d303a281b040f020a1d03cd81d04199a0121008f8016a199b065303e381f240f96066903e681bec0d2e09e9062781c8c19e20a1b050c81e6c16160923038b81c4c051e0ccc875ac2bec0fa207cf04dbc26dc05a50eb3832981f1c0f9207cb033481f340df6069704f48313c0e460cf1050d828640da60745036081e04069e0a1d0196821040f36070d0730803f41cc60ae5008b81c140242011f03a08016e137e077703ba8340c007e005b003a80ac41d6302bf016940c5615f60b55045c80c4e0faa09b6804fc0cb410520afb04208027c062603150618c30c405a5009f832981f1c0f9207cb033481f340df6069704f48313c0e46))
def a0 : List (Nat × Nat) := [(4,0x6b02e816c0a204f027012e092045021806e006), (5,0xff07e83c41820bf05d02d815c0ac054827013208503c81a40c205802480a0030008), (45,0xfe06402e016e0b005702b01520a2050026412408a044021810a07e03401840b4058026812407c03c0140048014008), (79,0x3f81f00f106082fc1740b4054827013208503f01e40c205802480f007003701a80a0030008), (209,0x3f41f00f106082a00fc07c03c81840b004902000d4030008), (389,0x1f00ce06603201740b805b02b81580a004f027013208804281e40d006102c012407003701a8060010006), (393,0x17e0b805b829c14a0a004c822010a018), (394,0x1e20bf05c02dc1600a9050026410a0790348124050018), (436,0x3f817e0ba05c02d81600ae054828013208503f00f8050018), (920,0xd505d02e016c0a004f027013208804280dc030006), (941,0xa403381900b8050026411008503401840b004d0248060010007), (1154,0x35c1700a004c8250110018), (1243,0x5f82e016e0b0054829014009904a0220050018), (1286,0xb805602801320940440158058018), (1349,0xd605d02d814e09e04e025c10a037), (1394,0xf10648304152099047022010a028), (1421,0x2e016c0b005702a414808804280bc050007), (1452,0x3a416c0ae053828810c026), (1461,0x3fc1fa0f8078830415209904281f80f206102c012408003801a80a0030008), (1477,0x6b02d813c097049021806e007), (1513,0xf105d02e016c0b0054828013c09c04c82140f206902480dc050018), (1515,0xd905b0278132097049021806e007), (1522,0x3541700b6050027813208804280dc030007), (1560,0x2e01600a905302801320960440214050018), (1598,0x1740b805b02c01520a004f027013208d04280dc050018), (1638,0xa403f81900b805b828013208804281f80d006102c0134092008), (1753,0x7e83c41dc0e606482e016c0ae0548214092028), (1784,0x9483f41f00f1067030417a09804281f80f206102c012407003701a80a4030008), (1818,0x164c1740b60510278138036), (1844,0xe406d03501980b404d02100e805a02200f007002400a), (1857,0x1fe0f105b82c015e08e01700a404e007), (1858,0x3fc1e20b7058026011c02e014809c030007), (1865,0x4a01fe0fd078830416e0a804c023810a06801c00d4030008), (1868,0x7e83e01e20db06803201740b805b028013c09c04c823011008503c81d80d006102c012407003701a8060010006), (1870,0x94814009a030016808001c008), (1872,0x3c81e20ea07483981520a2), (1873,0x1ac0b604b80d802e007), (1874,0x2ac0ff06f835819e07602c015c08c016), (1875,0xa484001fe0fd07c03dc1e20ee07303501a00b605802b814407903401840b003e01c00dc06a007), (1876,0x1a80cc03c81d4098035), (1877,0x6b02d813c097049021806c007), (1878,0xb805b02c015c0a90500278132092044021810a03601780a0030007), (1879,0x2e81700b605802b81520a20500278138099049022811008604280d8050018), (1880,0x5c02dc1600a90520220050027), (1881,0xfe07883381820bf05b82b81580a904c822010a07e03401840b405802480f0050008), (1882,0x2fc1700b705802a41400990468214050018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaff8500827841527071d067682a4a158f0e3904d0819c40f02063d03e381f240f960655033b81f340cd60cef050f828640ce6002b03a280cdc143a09f9067881c8c0d060539042081e6c03ee01f300f7807c41b6e0d05033c819ec0e820ac7042b8044c16ee0d3704548127c0f5a0865024b82bfc1b5e0d85052442b1e1c7207c7031e81f240f960655033b81f340cd60cef050f828640ce6067100fb821040d0601f30682819ec15e2053906db819e403e2002b04d082bec158e045f059b819f4168e0505028382f5609a20d8905e3c0abc07360d1e85a3c1f1c0f9a052b02968127c09be02c1067f82ce6055e02d0859bc03f40e820781001581d140162079b011b803b4036206d7008c809a41a0e09bf051d8073c178d0ac7833c81d040cf60671001581d1406660339032a818f4143a09f9033b833940d06066b029c81e6c123e0b4d054782b1c18de0b098076819f215e3002b03a2839240cfd0ac7822b825bc0a56049d06ca422fe1c7201a3002d81a0c0a720b170339802c41342063d03e381f240f960655033b81f340cd60cef050f82864143a09f9067282bec1082079b01a380d5c06aa0353033881d14005608bf019c80db4123e0b4d058d81f44055e0a0f05638213c09420e870400814c415e20db30584809a4151e0ea706a882c360e8206788584c1a0c18960117058582c240cfe097104a180f0607820cd68563c18f40f8e07c903e5819540cee07cd0335833bc143e0a190338800ac0e8a0a1d04fc833940f36067b07308200410aa0857033c8312c0e820a8e8507c18f40f8e07c903e5819540cee07cd0335833bc143e0a19033981a0c06a60671001581d1406ae0afb029c8210403ee01f3045c8341405820b75033d821ec01fa0e8d071f8115c0cfd08bf871c8068c00b6068301a9819c413420781031e81f1c0f9207cb032a819dc0f9a066b06778287c14320539058b819cc0056074501aa80d5c068e00b1063f8287413f20ce5042081e6c03fe08d705a6823ec0cf20741045f82a3c158e04a1022c814c4048e0b0d05bb809dc04aa0261050782902161b08fb033c81a0c0f360b0b0491819fc1cae067c856dc343416890ac7833881e040c7a07c703e481f2c0caa067703e6819ac19de0a1f050c819cc00560afb03cd819ec1cc20c4b042b8121c131e0b19013b807f417f90a8f83c080484137e0a0f85f382c3411f108bf833c818f40f8e07c903e5819540cee07cd0335833bc143e0a19029c82c5c0ce603530338800ac0e8a035704d082bec108201f700f9834140cf60e61007e8263c1c7e06d7033f822fc0cf909a18420819bc0c4f07e103134263e0f8e07cd042b82ddc10020b750490c1f4405a108bf8420834141c7a0e5304b741b5e0e82078103cd803b403620e3b008c407fe06a6035501ab80d1c0ce60afb029c82104100a07df004f819f40dae01ff03378189e05560b4680ffc027c0cfa023703ef80d4c06ae00b1029c821040f3601ff042781284121200ed00d881d04117e0b77013b807f40c4e0d910129424260cf204490475422fe046e076703cd803b40362074104918062c04d2018301298000c04ee02a704da81124092e092080ffc19c40f02063d03e381f240f960655033b81f340cd60cef050f8286400560745050e827e419e20723057d81e6c0cf60e61007e8200410aa0857033c8312c01da01b103a0809a402aa01210563838ec1242025705ae811f4090601ff011e8090415fd06d7831e81f1c0f9207cb032a819dc0f9a066b06778287c143206730338800ac0e8a00b1050e827e40e36079b00fb807cc1b6e0d05033c819ec1cc200fd04008216410ae00ed00d880464024a017100f2828ec1912000704f7827fc13ca0a0104f081c7419da09d504fa801ec0152024d06288074c0e9e0e3a804fc1f7c0ece028705474016e15f60539042081f2c0f920829019682a44117e0b37048480cec0672009f005a802c400b600af8196820a415f6084103e381f2c0f9207cd04d082ce406aa0eae804fc20a4065a08bf019d82cdc10820a91072882bec0a7207c703e581f240f9a009f00fa802bc0ca60669034b81bec13d206c10627800540e460cf1050d828640d160adb03698007c0e8a0e9705fb41a2e0ca607c703e481f2c0cd207cd037d81a5c13d20c4f0391833c414360a19000a81b8c00460c13004b83a54061702a5040b82f5a015f009f00fa820a4065a08bf019c821040a720909059b82a441ca207c703e581f240f9a079b04d082ce406ae035504c782f54015e06d70345819740c8a06b1071a81b0c19ca0a1d000a8286c1432001f03a282fdc00f20075001f8283c13aa071d050082e3c11ea074303a081b6410aa04930731824c404f900af83e480ce40f96035505a682f5406ae01f5019d80cb410520afb029c821040616002305f2839fc09420e8702988091c1d7a0e9902508008c0f360c4b008b802bc0e7201090051825c4015a03b9060981ada1d7b026900928047404ae00a9075dc020c007900af801181e6c022e0923039c81aec014600af074542f5e0f8e07cb015282f5c05390e7f857d820a4065a035505f28008c0a72084103e381f2c0f9207cd07308398c1cfe08570243817a4196608a703e883ae616ea0890873fc008c03ea0e7f035b81bf418260eb3808e8312a1cff002300fa81f1c0eb60e7f00c58304c0d7206bb007e81d1c046e00ed00d8828ec0306000f0433c0a140549030b83e480ce40f96035505a6807d4065a0829057d814e40616084f025083a1c0a620247043383a660bd20b768433c1cc41cca0237012b809a40f8e07cb03e481e6c1d32092303f1833120617035500fa80cb410520afb042081f1c0f9607c903e6839841cc6030b042b8121c0bd20cb3069b81f4410ce0b6b8448800d40581009f841480cb4117e0339019d821040a720909059b82a441ca20afb03e581f2416d6009f002dc1b8c11e20adb01a781db4062a0eb3075a83adc00b60b0f0189826a21d6f084f03828124c1261005b832981f1c0f9207cb033481f3400b5) (ReplayFast.packedGroup 3 0x2b1e0a72084105638341a1c770539042081f3409420e870295814141b230dd5063c4341e0c7a07c703e481f2c0caa067703e6819ac19de0a1f050c819cc0ce2002b03a2802c40d060afb03cd819ec01fa0af10683819e410aa049303f18200404fa081d073b819f4046e0d8501348312c1c160487028382d1a1b0b0855012b8094c048e027705cd835461baa052c8683c18f40f8e07c903e5819540cee07cd0335833bc143e0a19033d803f40ce60671001581d14143a09f9034182bec0f360d0706258046c10ae0487007c803b40cfa042901db80e94058202d103e880abc10020cf5013e82074168d0d0783a081e0419ca0171009082a3c137e0c8905f3820240eee09ef04fe82ff613ca))
def a1 : List (Nat × Nat) := [(45,0x7e83e01e20c1054826410a07e03c81840b004902000d4030008), (79,0x1fa0d505e028013a085), (87,0xff078830417e0ba054827013208502000d8050018), (255,0x1fe0fd07c03c41820bf05e02d81680a9050027413008503e01e40c205802480d4030008), (389,0x2fc1700b6050026412808804280dc030007), (480,0x3c81cc0e406d833c1960a2), (787,0x7e83c41820b005682a410a02c), (837,0x3f817e0b805b02d014009904402140fc07903400f007003501680a4030008), (875,0x4001fe0fd07883a019c0cc06402b80e006102c015409e04d024811807c02f016809801c008), (1075,0x5c02801320960440214030015), (1119,0xfd07c03c41820bf05001f80f8079030816009204001a80a0030008), (1156,0x3f41f00f106a03401820bc05a027413008c03e01d0098018), (1168,0x7402c01520a6046822010a028), (1223,0x3f41e20e806482fc16c0b0054828011c08804281c0050026), (1232,0x7e83c41820a904c0214058018), (1287,0x3f41e20db06082fc1700b6054827013008503f01e40d204901c00a0030008), (1351,0xc9c5930a482e815c0a204f02700c205001b80bc05a0260110038018008), (1353,0x6762f382e808403a), (1379,0x1fa0f807883381820be05e82e816c0ae054828013809804281f80f8079030816009203501680a0030008), (1389,0x2000fd07d03c81e20e606a82f014407c), (1400,0x6b026010c079030813c0920370178060010007), (1407,0x1a78b7a0ba0510108074022), (1412,0x1a8098026812408a018), (1414,0xcc04c00b403000d), (1435,0x10007f83f41f00f107403381980c805702180f207003081600aa04f026812406e03501780b4010007), (1436,0x7403941600a9053022010a028), (1443,0x10007f83e81e20e806f035c17c0b605802b815208804281f8050026), (1461,0x7403981820b605802b81520a4051026410c029), (1507,0x7e83b01d00e506a82a410a064), (1514,0x4001fe0fd07883b01d00dc06a82c01520a204281f00e0064), (1515,0x2e016c0a004f026412808804280dc030007), (1534,0x1b18b7a0ba0510108074022), (1704,0x4001fe0fd07b03c41d20de05f02a414407e), (1730,0xbc04001fe0fd07c03c41bc0cd05f02c01520a203f01e40e80680308160070037), (1736,0x2000ff07e83ec1e20ec06782c01520a2), (1821,0x1fe0fd078833c1820be05e82a410a07e), (1881,0x4a419006802c013c092007), (1883,0x7f03f41e20db06782300fc04c), (1884,0x7783a01820bf05b02c01520a4051026410c026), (1885,0x25007503400e006a03301800a404c008), (1886,0x5241f00b603c81d80d005801f00e006e03501800a404c008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79b032b818fc0d56069b013b81e1c07160a1b050c80b240646034d06f180e240fde0339047d83a1c18ea0b4d0295814b4118e0be9027780254133908c78295814b417d204ef0463423ee0e8a06ab03c381e6c0d4a00fd01048086c0456022700b08312c037a0a85035440b260d36063f071c81f1c0f9207cb032b81f3407160a1b050c81d14007a06ab03c3809dc0a6e082906ee81e6c0d3a00b10164800ac0d4206a5048580e1c0fde083904cd813e409f608fb034c807fc101908fb83b48118c11f5099b83af80fbc08ca045d029781aa4048e0e448485c18fc0f8e07c903e58195c0f9a038b050d8286404ee0537041481e6c06720e8703af82d340ed207e7047dc0aa417f6028d03548040c0ec70a2f048d41d7e0a56052d05f48091c118d06a1801581d140f0e00fd01048068c04360273051e81a160142025481c5c1a8419ca0685038d8370c1952038b04fe8327c13360a0681c5c1c6c1b860ca9034281d8c0ebe0cb081b7c02c40f0e074901048086c04e60223012a8361c04a60241011a8242c112502c9834e802c40d36003d035581e1c04ee063f032b820a41c7207db06ee81f1c0f9607c903e681e6c06aa02c9041c80dd406de069900ff8366c14360a1905eb80a04071502c981aa80d5c0d3a003d0355809dc0d36063f032b814dc10520e3903ed837740f8e07cb03e481e6c1b460a1b050c800ac034606a5047d80cdc06da091f034c82f5c0eda07cf03eb80b240d46093b8424823fe087a0aa4847dc1e6c1bba06ab034d809dc06ae063f03e381f240f960657029b820a41b460a1b050c81d140d3a002b00d181a9411be0355005881e1c18aa038b034c822fc169a08d7022c83a34048e02550132809a404e60aed0051808640d520739053a832b40a3603a105fa4237e0f0e020d046f82fa2117f07e1035281a74005600b1031f8195c0f360767072082ecc0d4e0919022181124046e06a30129803b404da02650134809c402360b6300e9824440206073903ba811940f4601c705ff8297a071706ab034d809dc06ae002b00d181a9406aa00b103c3814dc105207cb03e4807fc169a08d703b681164059206a303f182124194a043d01dc824c40d4e051d047f81264046e02f38442813720593069b001581d14016206ab03c3809dc0e82089501398088c1496025506c38094c17ce0b5d03bb81dd404820235064a407fe0d56076703ef809fc1c8202a7035381124046e0a7b03514068e0f0e093a801ec38e41082053900d18016c0d0609a1017981e24002a00b500fa807fc0eaa07ed03fe823ec0ce204a301a98266411860673015d80b24007a08bf01c5423ee03ea00b5000a81e240c7a07c703e481f2c0caa067703e6819ac19de0a1f050c81e6c0e8a0bf7012e8047411ea0741033c8124c1cee067d04ac809dc119209b50243823e61896067a80ffc0bcc1c7201a3002d81a0c0a720c7f058b823e406a601fe847cc07d400b609a103c4802d4002a063d03e381f240f960655033b81f340cd60cef050f828640d060539058b819cc0046003d042080e1c117f0e3b06f8407fe0ce209a103c4807d4016a0015031e81f1c0f9207cb032a819dc0f9a066b06778287c143206730011800f400f2074505f38047400ba0ce5029c82104068e035701aa827dc00de071f025282744117e0a03033d8213c03fe033b019b8247c1d160679024981f8c126101ff81aa826840f92065503e5818f4143a09f9029c81e6c03fe08d705a6823e411f60b0d047a40bce1c7201a3002d826840f9a0677033581f240caa07cb031e8287413f20cf1039181f1c19de0a1f050c81a0c0a720841017981fb4105a0827041182d3403ae034d0645838ec123e067b007e81d1c06ee067f0507819c409460a948507c19ec037a07fd03aa81a0c0f36078104328228c18320d4d0614807a4090e0741057a8232412730493033c4228e094a0b190104814bc090604cf01bfc123419f1037782758228a03af0e3903e48209c0f960683041182d34105a07fd03aa818f40f8e0655033b81f340cd60cef050f828640a72084103cd819cc0162037700eb8128c16fe052b02978091c084e067f00068040c0382097f00ce809dc03520c1a80ebc38e40ce600b101bb81f24104e07cb03418208c169a082d03fe81d54134207cd033b819ac0caa063d050e827e419e2072303e3833bc143e0a19057d814e41082079b033881d1410ca0939033d8075c15e2037f048f8341c163604570157825d60a5a0965826f833fa1273002b03a281a0c0942052b02978119408ba02470722819fa03af067103c0818f41c7207c703e481f2c0caa067703e6819ac19de0a1f050c819cc00560745005881a0c15f6079b033d803f415e201d706258121c16320b4700e28302418520b6500b081d040142026b033c8095404ee0c0680ebc02c40d06026900f2826fc0e82067902498146c0a3e0919011c8075c038a0d848432c1e040ffa075500fb807cc03de01f106db82dfc1a6e08a9033c81274093e0865024a81d04142a0a4906d740dde0ce607c9041381f2c0d06082305a681fb40eaa09a1031e81f1c0caa067703e6819ac19de0a1f050c8287413f20ce5029c81e6c06ee037101a380d5c06a608d70338823ec141e0745001581e040cf2074105478291c00de04a5045f819ec12ca04590084814c4022e087906d9422fe12ea0b77062540bce1c7201a3002d818f40f8e07c903e5819540cee07cd0335833bc143e0a190341814e410820b170339802c4117e0387019c838ec0cf60ac70251830bc135e0d65015d800ac05e602ef03f28341c172a067f012382d8413020b770137824e21acb0747007e828bc14760c4b042b8121c16ee04d3013b814141ac909af831e81f1c0f9207cb032a819dc0f9a066b06778287c1432068300068003c000e067f06838117c135d0d07819c81f2c0f920e588617c1a0c09460747029c8210403ee01f305bf82ccc0fe205050295814bc038a02470213819fc15e2000d046180aec185d0ac7871c81a0c1c760333019c82b1c1341) (ReplayFast.packedGroup 3 0x523c1cbc15fa001d012e8087c124a0d87012a8254c043202350120837e414ea01fd073b83312140f099b013b837740f8e07cb03e481cbc0f9a079b01a380d5c06aa0e610503819740c8a0a19050d838d4133b033904ce4281e0f2200b506ee82bf4003a025d008e8087c0346092506c3809541c320953032581a440cc609fd811a82fc2133b00b5041481f6c0f8e07cb03e481e6c0ece07df013f83904054e0e65048c8110c0892023706d082564198a0da9041c809a400320801049180ebc16e1099b83e381f2c0f9207cd03288199c0d2a06f905b98242e1ade0a188164c14dc10520e3903ed800f41bba07c703e581f240f9a))
def a2 : List (Nat × Nat) := [(30,0x1fa0f807883040fc07c03c81840b004902000d4030008), (209,0x1e00ae04001c40d005002780f805e026), (235,0x1fa0f8078830416c0a905082600fc07c03c81840b004901a80a0030008), (255,0x3f41f00f005e02a014009d04c821410007903401600a003801a80c005a028), (356,0x1fe0fd07c030415c0a804c81f80f8079030816009204001a80a0030008), (377,0x3e01ea0e406a034c168074), (439,0x7c03c015c08003c81c40d0058028013c08403701a80bc05a022009002800c004), (443,0x8003fc1f40db06b82f816e07e), (447,0x7f83f41ee0f1076839016e0a2), (453,0x2c982a0144028), (834,0x2f00f804001e40d005801f80e006e017), (848,0xf807802b810c08003c81c40d0058028013c09203801b80bc010007), (943,0x10007f83e81f00de06782f810007e03c81c40d005802800e006e030), (945,0x3e010c08003c81a00c205702300e006e02600b0038010007), (1074,0x1c0c2000ff07e83c41600a205082600f2069028012406a02f016806001c008), (1105,0x4001fe0fd07d03c41a00be05b82c01520a203f01bc09e02f), (1119,0x7f83f41f00bc05b02b41500a004e826410a08003f01e40d006102c013809203501780a0010007), (1123,0x10007f83e81f00de06782f816e08003f01e40e206802c0140070030), (1135,0x7f83bc19e0ae04001c40d005001f00bc04c00e), (1148,0x148067032013006802c0124030007), (1149,0x7803381820b7054026411008003401840b004901780a0030007), (1151,0x7e836c1a00cf066831011804c), (1157,0xe040a2049022810c0420110048014006), (1180,0x1fa0f10768260098018), (1181,0x3f41b60cf066831011804c), (1202,0x3fc1ee0f107783901ae0a2), (1210,0x4001fe0fa07883bc1c80de06b82f814407e), (1229,0x7802140e0006), (1230,0x7e83e01820b605702a013a099047021410007903401840b004901a80a4010006), (1239,0x2000fd077030417c0bd057828013008503f00dc030017), (1278,0x7903b81d40e406a02100dc06a022009002800c004), (1283,0xff07e83e01e00ce06082fc16c0ae054026410a079030816009203501780a4010006), (1287,0x1c0c2000fd07d03c41c00ce05f02dc1600a9051028413007e03c81840b0057024811806a02f016806001c008), (1315,0xfd07c03c01aa0d005602a012408a043021410007903881a00b005001c00dc06a03001780a4010006), (1559,0x3f41e20c105f02f415e0a904c02180fc079034818409e04901b8060010007), (1667,0x4001fe0fd077035c1820be05e827810a07e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2a80a4c2bf4148e025d0547404ae059200b50414838e40fb6003d06ee81f1c0f36099d039681cac025606d10361809dc0f2200230624824941546023d0120808dc046a021f03668086c12a602830740829cc0d960be90108404ae06ea0e3903e4826740e5207cb0393828740e56072d0164802d40a6e082903ed800f41bba07c703e681e6c0f06089d000f81d1404ba0079004b8204404ee0b73037081c8c13ce09e504f0833b40256033b019c80cd4066e0333035f8005418020be704fd81e8413ea0e8704ea81c74140203cd011b81c44050603ed03b481f9c029103ed83e581f24169a09ff02958035c02a103cd812b8023c048e009b05e2805460966006e8095c00f40592099d01ba8204404ee06e103c183774016a089d003c80174015a0151012e81d14003e0575071c81f240e5207cb0393828740a6e055f041481f6c0b4a057703e381f340f3605c102dc815240b32038701c481ffc0fde07f5041c80ca40d7e0565060082f9c0f4203ed012b808dc04720591038880a0c1c82054307408162402560b4d03b48118c02930e71015481c54051a0103051b404ae0b6605b5035f800540a96055b02b882dcc0e4606e1000f8153c0e8a0783039581cb40ad2056b02e2815540b5e079b02df8316c0b7a051f028e829d4079a0919021f8161c0e06059b02d1839f41d3e0741004081dd4039e01470486805240ac200a500548340c0b3e00f10020804ac0f4a000d000781ce400ca057b02ac8160c0b1a059502a3815f40b52053c81f6c2dcc0e46007903a28007c0f0607c9039481f2c0e4e0a1d039581cb40f8e07cd01238090c0e2a045d05e2814b417f6087f0259813e4169a0ae7013f80a9c01ae00a102248340c146e07030679803f4021203ec83d0c2dcc0e46011d00b5806240f92072903e581c9c143a072b039681f6c0f8e07cd03cd81c2c01fa0c4b051b80034001e0007038a8340c085e01bb01518059c050a028303d281e840e22085b811b8061210230783001e83774016a089d010f80974003e05370414838e40f360925012a8256404720425010c8086c14ea020d0104810e40eda06db036e83a1c1cba0d5905e241db60672053703e581f24123602470297814a4169a0e87022f81c220873025d04ac802d40a6e0387028c820e412320439035881b741bca0445036c410e604ba025500ed8246c048e052902348244408ca0d548212c097404aa0537041481f6c0f8e07cb03e481b840e22091b012380a0c0e2a0e81073881c2c08ba052d027c82d34123e0e4081bac26740e56072d0164802d40a6e0829071c81f6c007a0ddd03e381e6c06aa0425036881b0c04ee0791001183124124a0aa3011e80904046e0235011c8087c0d9a0953010c80a0c17ca0a6f053a83a0406da037506c58110a084b035501ab802d40a6e0829071c81f6c1bba079b03c182274003e074500c48097400f2011d0037810e404ee06e103b6812cc084a0e87019c80db41d1a0be5012382ab40e21042581aa814dc105207cb03e48109411ae0b4d022c83a34048e0257011b808e40e220805821d81472084b07c903cd81d9c100a07df013f83904054e0711048c81124046e0703012b803b41246024701218046c16c60715007e80424085e045d04b8810940a620623027b8338a0edb06e1008e820a40fb607c7073081c2c01fa0c4b065b828dc1c7e000f038a810bc156602a301ba81f3c050608010388821440a4f00ed0381410e606ae078306ee802d4113a0079000f81d1400de0b5d010f8076c04ba0355039581cb40a6e0829071c81f2c0f92079b04928095412b20233011a808e40f660a6f053982bd40346020d010c829d408860339048f82d340eda0521048c810e40876085b00e9824440dba0775048d8071a0887025d04ac8076c06aa00b5029b820a40fb607cb03e481f340a3e0519027b813e40a4e0b4d048c8110c0892081103ef8390403a60911037f81c1c0dba077506f28246c17ae06bb03878071c06ea02e1067980acc12e20bef81d3833d215eb07db03e381b840e220283074081c2c042b04b3010a42676059200b5029b820a4007a0ddd071c81f1c0f9607c903e681e6c1336027704ce8197415ea0643032d81b0c14120a1901c38286c06720337019983a1c0e420e6703f382fec04ba091b036742bd613360791005a814dc10520ddd056380e1c067203370743836841cca0af50358826541bca021f036c82f06109209d6857ac266c0f2200b506ee81f1c0f9607c9039782bf4003a075f05238097400ba011d049282d3410920bc1012a838641cea0cc48563c266c0f2200b503ff820e41b420e65052381ac4132a0de5010f8275c0db1065d84cd81e44016a0537041481f1c0f9607c903e680d1c06aa065d050582bd4132a003903218196c141206af000c828640fc202e1050d829d4158e0720832ec02d4105207db03e381f2c0f9207cd019c80cdc06da0da1073281cc40c8b065d0322838d415510af581aa80d1c13360791005a814dc105207c703e581f240f9a0a0b04ca82fe40072065d032281ac400320a1903f0820e405c20a1b053a838d4158f02190720809cc151f095907324282e1336079103e581f2404ba021f04ac808641cca0a750503c39041d1d099d84cd809dc016a0537041481f6c1bba07c703e581f240f9a079b05038190c0cb606c3050c8286c133a0a0901c380ce4066e033306d08399c0e420e65012e80a0c12360e710367428260d86099b03c8802d40f8e07cb03e481ffc10720da103578399c1cca0de5010f8331413af0c35073b426760f96065b03e381f240c860a19050d81f34068e03550730826740e4306890363833940e4209d705058280c152e0a01038e828240e3e0e3304fb4281e13360791013b802d40a6e082906ee81e6c140e0ac701c380cdc1b420e65054781e4404ee00b5029b82bf404ba021f048d8086c041a0209072e81c22158f099b03c8802d40ffe083906d083994148e0a8f836d81ac404120bee853dc087c04350a4784cd81e44016a07c703e581f24148d) (ReplayFast.packedGroup 2 0xe65027780834126a052f01bac0a241699002183ab802d41bba07c703e581f240e5e07cd04ca800e416020a9f035a819640c8206b9000c8008414320a5501ba80fb61b5a0a1a81e6c0ce4069a0537041481f2c0f920e87063a82d34118d037584cd809dc0eae00b503ed81e6c0412021b01398256404aa02530732813bc046609510568809240862))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27701e6800840d5e099506f280974043e0cc504ac830d402930e770732400861336027703ab81ffc016a07db06ee81f2c0f92079b00a48008404ba021f04ac809540436) (ReplayFast.packedGroup 0 0x860f8e07cb03e481e6c1336))))
def a3 : List (Nat × Nat) := [(16,0x10007f83f41f00f0068030417c0bd05c02dc1620ae05602a014009c04c823810a07e03c81a00c205802480e006a0300148060010006), (149,0x1fe0fd07c030416c0ae05402640fc07c03c81840b004902000d4030008), (164,0x7e83b01a00cd0428150098006), (168,0x25c0ff077833c15c03e01800bc04c00e), (266,0x16e07f833c0fc07003781a80cc04e), (442,0xff07e83ec16e09c04c825c12408a), (486,0x3fc1fa0f8067830417a0b704c823810a08003f01e40e206802c0140070030), (502,0x569056028813809203080b0042012), (530,0x9483fc1fa0f8078030417c0b604c821410007e03c81c00d006102c01500920380130060010007), (540,0x9483fc1fa0f807a03c01dc0ec06082f81780b6054028010007e03e01e40e206803081600a004e02000d4052008), (545,0x5782520ff07e83e01e80f007703b01820bf05e02d815009904282000fc07c03c81c40d006102c014009c0350148060010007), (659,0x1e00cc0380154092045), (802,0x1740b60510278138092045021806c006), (814,0x1fe0fd07c03c01820bf05b02b815009904282000f807903401600a00350148060010006), (912,0x164c1740ae051027813802e), (950,0x2f00ff07e83e01dc0c105f02f410a08003f01e40ee0680308138070037), (976,0x129078033814009904281e40e0068030816009203a01b80d404c01c00c0038010007), (1026,0x8003f41f40f406d835417807c), (1032,0x1fe0fd07c030417c0b6054026410007e03e01e40c2058024810006a02f0148060010007), (1069,0x15406a01e40b805802a814806a014), (1259,0xb803f41aa0d006682141000710340140098030), (1283,0x10007f83f41d80d505e028013c099049022810a07c), (1284,0x3f41f00f006082d81620ae054021410007903401600a003501700a4010006), (1285,0x9484001fe0fd07c03c01780a004f026410a08003e01e40d005802800d4052006), (1341,0x9483c010007103701a00a0030), (1379,0x3f41f00f006082d81620ae054021410007903401600a003501780a4010006), (1504,0xb803f41aa0cf06682141000710340140098030), (1527,0x7f83f41f60e406b833c18e0a2)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a9040882bec0f8e07cb03e481f340c8a0c7d039883994046e025301348386419ca06430343819640c820a19050d82a5c140209f3038f827dc0ec3076103b2832d20c870e65011b8094c04e60219053a8254c04360269070c8098c0f8e07cb03e481cbc112a01fb0662810f41c16052103da8230c123a08cd01048190c0d120931832d8224a123b08490498423360c96069103318224a118707ad06d8813740562086b0166421fe0672053701218091c1d1a0e87022b81c220c8b07c703e581f240f9a06448408c2bec0dc206d104cd81afc01620be503c082f5c0e22028503ea808dc16360c0303d0c0054123905a9857d807cc16aa06e104cd81f5417ad012b801e838e40f8e07cb03e481f340f360ddd009581a040cd60677031e819540d06066d013b81e4419de0a1d029b802d4143e09f9050c833c40e46012d033880d4c0f42033703378265404ba021f012a8094c0b52021b04a9808cc046a04ef025a81eae0f660deb029741e861066066d005a814dc0d020791013b831040eaa07f304168209c10460b4d03d08097404e60995001c808640cde001903d2c29d405c107a1805a81a040f22027704ac8094c0cfa023905a28147414ea091903c1c23340431012d83e6819dc0cd607c9031e81f2c0caa0a1d04fc833c40e4607c706778287c1432066d005a81a0c0a6e068103c882274003e025d010f8249412b20255010c8086c12a60233011a808e40cfa0a7503d9808340412067b06f58147c0a4203390743810ec11ae052a8095c00f41bba0e39039781e6c0fb6012b029d802d4025a0697037d81c6404ee0791017180cec066a0337036080054132a0de5012e8025c023a021f03828256404aa0253074a8086c12a607e3065d830d40e260233011a81ecc14d207d9073b803dc10a201148171c14ec10660829017181b8c0efb0323063240b8e0ca607c703e481f2c0cd207cd037d81a5c13d20c4f0391833c414360a19038c81e4404ee00b503ed837740f360023062482a8c124a0243010f808dc04720717010c81c4c08560a75014183a041c820e71038680e241bca06c103f080b8405c607d9016a82a6c1019012d871c800f40256053b005a820cc105207db06ee81f1c0f36053701a9831041bc60b1f019b804b404ee06e104cd81afc0046001504ca804740efa0711014183a040e1604b103f483a1c0b660e5d02958091c0e2a04f50585813cc1096087901f341df6012e025d04cd80cec10520237012b80224011e02470000801ec0b66070b03a381e820b670353029b812c41d0e05288096c04ac10660829062080cdc0a6e0de301a9838e4007a053b005a837740a8e07910096820440b52025d04ca82a8c0d6105a9839581cb40f220337005a837740f360959012a8094c0466023502d481ac40dba099506f280474043e06d9010d8254c186a0e77025a81ecc14e608510625808420b530ddd012a81cac0e5a079101a9814dc0e5e079b055180904048e016b008e8087c0432021b04a9812d414d2076d0294803f40e8e0c4b00e283a1c196e00f900b3804d401ed012d871c80d4c066e054703c8814dc016a082903ed837740e5e079b02aa839940506012d012e809a404e60995001c82c04153e0559070c8086c12a60659035881904002e07b70529812d411260211072e808f41c0200fb073d404b606a6033702a381e4406760537005a837740f8e07cb03e481cbc0f3602550129808cc046a012d002e80474043e0e19010c8086c12a60a75025a81ecc1cba0df9000a8379416be0cc506fd839dc10a20243042481656022e058d807d81b6a025b0283019b814dc016a07db03e381f2c0f92072f04ca800e416020a9f035a819640d620641000c81eec123608930657838040f560cc5072e839340962012d066f41566132a0afd0358415560f220337019c80d4c0a6e00b50419837740f8e07cb03e481cbc0f9a079b011b82564124a025d0134809cc0efa0995001c838640432021b04a9819640d62064106f38005c14ea04b5003581edc004a0a1905298080411860a1b0108806c40fca0dad073c4151e016a0ddd03708266c0d7e002303c482654124a02370212414ee1066082903ed837740f8e07cb03e481f340f3606ad032b818fc0d56038b029b8310404ee0a1b074d838c4066e0a19034c81e340a7606a702a3809a404e60219010d8225414ea04b50351839741cee085102a5c2c2c0d510547814180ce40d5a0537041481f6c0f9607c9012a8246c048e06a907388247c169a0bea829dc1aac066e069903c6818fc0f8e07c903e58195c0f9a038b050d8286410660ddd011b8094c04d20273010c8225414ea06a303f1814ec18ce06a4829dc03f418960e0b0428810f405b30967048f404ae10520e3903ed800f41bba07c703e581f240f9a079b00958194c0cd20697037d827a40e3206ad03698313c04ee0791005a81c8c19e20a1b050c82274003e025d008e8087c124a0959010c8086c12a60233011a808e40e260a75010680824040e0a6f014181c3407120de5036081f8410720337017080b8c0fb202d901918228408660ccc816cc20a4066e071306d2820e40e1a01db012e81b4c0e8a079b03718246c0e2e042b073880a740546000f051b8042405920387029d8307c18860a9b048c811141abe04170406824440eea0971016c833cc038d0389838280de610920e768164c0de418b2036d0570404ae1052003d06ee838e40f3605370164802d40256032301a68323c1bc6038903ff81d5c0fde083900108151c0da206af013b826541bca025d010f81b2412b20c35073b81b320a8f033b0191802d4105207db06ee81f1c0f36089d000f81d1404ba0097008e8087c0a960277035f8151c002a0237004480a14054a02910147828dc0a9f0103038a4152e0672034d0191802d40a6e082903ed81f2c0f920959012a813bc0a8e021b01e6808340412052f038382d340512093482a3c0c8c105207db03888330c12a20715021982c2a00430339041c81fbc0eae07ff01a680c8c016a05370414837740041) (ReplayFast.packedGroup 3 0x152f0b5d00468086410fe0207003e829d401460a71039c8080401da0cb68547c02d404ee0537012e8087c12b20255048d8086c0d9a0247038780834148f04570746427d6016a033704f981f240f96091f019a80ce4067608290397819140e620e65011b8256404ba025f01318099404d20273070c808640436095304fa81abc003a0207010680824180a087f06fc827de00fa00a884fac02d4002a0c1300fd82d7c0f6f0e0d05ad836c40f6e08928321c16a4102209f30461819140162064284f9c1e340f0e06ae8461c2bec0f8e07cb046183ab40d85099d800880a5a11870afb03e381f3417ae07d5016980b3410ee0765801880b020c87))
def a4 : List (Nat × Nat) := [(16,0x1fe0fd07c03c01820bd05b82c415c0a804c82140fc07903081600920350148060010006), (149,0x1fa0f806082a00fc07c03c81840b004902000d4030008), (150,0x1fa0f8078030415009804282000fc07c03c81a00b005001a80bc030008), (356,0x7f03f41e80ec06082fc1720b605702780fc07c), (364,0x1fa0da068030417a0af0490230114088), (369,0x3f81fa0f807803041780af054026410a07e03c81840b004902000d4030008), (444,0x3f41d80d5067833410a04c), (452,0x7f03f41d80d506782140fc04c), (669,0x1fa0f8078030415e0a804c82140fc079030816009204001a80a0030008), (675,0x1fe0fd07c03c01820be05b02b015009904282000fc07903801840b004901a80a4030008), (677,0x2900d606402a00d00580280124050007), (679,0x1e00d6038012408e007), (682,0x3fc1fa0f8078030417a0b605782a010a08003f01f00f207103081600aa04901a80a4010006), (684,0x2500b605602a00d003801a80bc052008), (710,0x19c0b602b812408e036), (714,0x52019c0c805b01a00b0057028012406c008), (724,0xf005c02d81600a9050027813208503c81a4092018), (729,0xff07e83d819e0c105e82bc10a07e), (801,0x2000fd07d03e01e00db05d02e016c0b405802b81580a9050027813809904282000f807902c014009203c01a80a0030008), (802,0x2e816c09e04e021406c006), (944,0x164c1580a204e00ec058022), (946,0x7302d815c0a7051021806e007), (958,0x3041780b70578280132040), (961,0x78038010007103601a00c205c02c0140060020), (976,0x12905a01d007803801a80b4052014), (978,0x7e82f01600ad05202300da02c), (981,0x70308003fc1fa0f607702f80fc07703901bc0d4064), (987,0x13405a01e40e806f035019008403c01c00dc06a027012002800c004), (1032,0x3c01700b605a02c015c0ac054828013c09904281e40e006801e00d4030008), (1087,0x7f83f41dc0db06082f410a07e03c81dc09c037), (1121,0x5c02d81600ae054828013c09904280a0030007), (1126,0xce03901a80cc064027010800c004), (1166,0x3f41d80db067833411804c), (1176,0x2b80e406a033019008402e011002800c004), (1230,0x6b02d813c09704902180ae007), (1273,0x5702b00e2031), (1274,0x7f83f41f00f006082f41740b805b02b813c099044021410007e03c81c40d0058028012407c0350148060010006), (1275,0x13605b01d80e603e01c00dc06a026), (1315,0x4001fe0fd07b03b81b60d7060827010a07e), (1351,0x2520ff07e83e01e00db06a030415c09c04281f80f207103401840b005001b80d4060029), (1355,0x2e014809b04d025c0ff07e83c01dc0db06082f416c0b4057021410007e03e01e40e807103781a00c805802a814009c04902100f807803801b80d406002f01600a404c02200a0038010007)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79b033881e1c0d42067b03af80fbc08ca052f01238233a06af07c9041181f2c0d06082705a681ff40fda063d03e3819540cee07cd0335833bc143e0a19050e827e40a6e068101b880d1c069a035701a98235c0e42067303a2800ac0346067b022c8237c111a03e9029882c1c0a36051d043e821e406a3086d012fc220c19ad000381a4818f41c7207c703e481f2c0caa067703e6819ac19de0a1f050c81a0c0a6e003d0340809dc03e6012b03cd82c5c0ce600b101a880d5c06aa0353012f819c40f22002303a281a840cf60003046f80cdc123e066f043f824a4120503518341814dc162e06730058818f40f8e07c903e5819540cee07cd0335833bc143e0a190340809dc03e6083d03cd80e1c0672035101b6809cc044e025501298246c048e0237011a808e40cfe05b3033e819ec01fa0c4b008d803e408520a9b048f8117c176e0e8d027a813dc0a0a04af066b80abc090a0d1e81b6c0d440d020337033781e340ce600b1031e81f1c0f9207cb032a819dc0f9a066b06778287c14320683029b809dc03e6083d057d81e6c0432021b044a829d4096a067904d781f8c06da038503f28259c05de0851042480aec0cf600fd03a38115614760c4a81c2c19e40fc60339031e81f1c0f9207cb032a819dc0f9a066b06778287c14320683029b8247c169a0d07048e814ac0a5e067f033d80714048e010304bd8246a06db0681019b819bc0f1a021b0339802c40f9a0677033581f240c7a07cb032a8287413f20cf1039181a0c0a6e006b010480d2c0cf6034f074381d7a06a30681019b819bc0f1a03390339802c40f9a0677033581f240c7a07cb032a8287413f20cf1039181f1c19de0a1f050c81a0c0a6e027700f981e6c0ce207450350800ac0cf60e8703af82d340ed207e701548003c0696034f01398088c147a025501298041c0eda0235010682b3c1bd5034f83c6808640436095300fd8081c1bd5034b80588361c0677007d011e80c9e04ca00a4812fc1a0c0a6e0b170339802c40c7a07c703e481f2c0caa067703e6819ac19de0a1f050c81a0403e6083d057d80d5c06aa0353033881e1c0e8a06a10015819ec11be0003019d80cdc06da091f043f819bc1636025503e880ac404be0273056e808640cf2004d853a824720007068301a9819c40c7a07c703e481f2c0caa067703e6819ac19de0a1f050c81d140a6e0b170339800ac06ae0681046f81e1c06aa00b1050e827e419e207230392820f411aa032700018235c169a045907468091c04aa02610132809cc16ba006f0576802a404320207033f801f414ea094302728147c168a0a170509808e400970863026e4000e0c7a07c703e481f2c0caa067703e6819ac19de0a1f050c819c40e8a068103c381f7c013e067d011b8094c04c202630139801d404320a75000182a740cdd00038340808640ece089500268012c0cf2008902248000c054d03498095820f415f6003d071c81f2c0f92079b041480cb415220643038c807cc04ee0345019d80ce4066a0337036081e3405d200b5055681a2c112a0349047881c140da607e304fa40ba6066e06c1019c8194c0f8e07c903e5819a40f9a06fb034b827a4189e072306788286c14320719013b807cc065a0829041e82bec0f3602e901a483ad40696034f047881b4c13ea027301118089c155a0095012d81154022e0b5b008d8045c01f20653033481bec0d2e09e9062781c8c19e20a1b050c81b4c0e8a0ad100768145c09e10345832981f1c0f9207cb033481f340df6069704f48313c0e460cf1050d828640e32027700f9820a4107a032d054882bec0f360385045e80d14016a079105568086404360a7501a882bf4069206d3000f81d14102e08f1055981f840fc60b5f8360822540e090817832981f1c0f9207cb033481f340df6069704f48313c0e460cf1050d8286404fe0e41045080a940e26029b0148825640e2e0103051740d4604ee01f3041481e6c1036081701a880a7c126a02a5036981c4c0f9e020904ac820040e1a026901d88212412460704857ec194c0f8e07c903e5819a40f9a06fb034b827a4189e072306788286c143206e30011802d417ca0bd7038981f3c0faa0959012e8304c12d702e1036040d160ca607c703e481f2c0cd207cd037d81a5c13d20c4f0391833c414360a19038c809dc03e6032d0414820f415f6079b017480d241d6a034501a580d3c0da6096b040682acc04e60223011382ab4012a025b022a8045c15fa0b5b838982c7e08660950857ec046c022e00f90329819a40df6069704f48313c0e460cf1050d828640da607450568803b40a1e04f1838282144196603cb01dc809f208ab06d303a281e1c01fa073b0081804240e1a006f038b81154041a028f027882bd612e20ae184308107a15a3011b007681c14087a0e0a8559c1c640f0e021904fa829d4153a06c08556c194c0f8e07c903e5819a40f9a06fb034b827a4189e072306788286c1432027301138094c046e071304a8810ac08660a8f858581c5a13eb071903c38086404360895053a808240e0a091d0386425ae15f6027f072082284054a029b0188810dc100f03b5016740ba60ca607c703e481f2c0cd207cd037d81a5c13d20c4f0391833c414360a190196820a4107a0afb03cd81b8c18b200b101b480d4417ca0bd7038981f3c0faa027f011b80b4c059a096b012980ba404d2080101d98312c12460b0b008b81c340e0a0717008482e3206d3065303e381f240f96066903e681bec0d2e09e9062781c8c19e20a1b050c8230c100e03688321c20a40256083d019682a4415f6003d071c81f2c0f92079b029b82c5c11aa034701ab80d5406a6033b019c80cd4066e091f05a6816a41022027704f98190c016a09f5054781b0c0d62001f060980974043e09590129808640dba0239053a82a5e087605208547c1cac0e5a00b5019b827cc04ee0e3903e481f2c123e0335019c80cec105207c703cd82f9417ae0023014282a3c180a0c13035781aec0e8a06a1011b825640d72026101318099404d2027305f482a5c15cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b903c6819bc0556088b016a80b84127a0a750642812d40a5e052b01238116c119d02b9810c8086c14ea04b5028f814bc0a5602ef04418109c048e02b9027940e1e0d020277027881e1c070e021a8278c1a0c04e60231012a8246c03aa0247033f8119608c2052c81c3c09dc0d0604b50104814bc0a56067b01238342a06e30681013b807cc0d06) (ReplayFast.packedGroup 1 0xb560f1a0895010c8086c14ea04b501c28341c001a067e815cc1a0c0a6e0755041681f24104607cb041382d340d02027701ab819cc070e04f103f981fb4107a))))
def a5 : List (Nat × Nat) := [(1,0x1fa0f806082800fc07c03c81840b004902000d4030008), (37,0x3e01ea0f20758350168074), (38,0x3f41b60cf06682300da04c), (303,0x1ee0f507503981c80a2), (348,0x7e83e01e00c105e02d815e0a9050826010a07e03e01e40d006102c0140070018), (362,0x5c02000ff07e83e01e00c105f02f415e09e04c021410007e03c81c40d006102c014009203801b80b4030007), (372,0x3f81fa0f8078030417e0bd054826410a07e03c81840b004901a80a0030008), (403,0xbc82d80ec03801b80c804c016), (413,0x17905b01e40e603801b80d404c016), (418,0x1fc0fd07c03c01820bc054826410a07e03c81840b004902000d4030008), (420,0x1fa0f806082640fc07c03c81840b004902000d4030008), (421,0x1f00b604001e40e605801b80d404c016), (423,0x7030b803fc1fa0fb07802000e4071034014005e02d), (424,0x1ee0f507683a81cc0a2), (427,0xfd078030417e0a104c021410007e03e01a00a0018), (436,0x1fc0bf05c02d81600ae054828013208503f00f8050018), (438,0xb803f41f00f006082f817a0b6054828013008503f01e40c205802480d4030008), (440,0x8003e81f00f007002f815c09804301f80f206102c01240700370100060010007), (554,0x6402180d0058027812408c02600b0038010007), (562,0x8003fc1f40f606b82f80fc05f), (632,0x2e210007d03e01c00be04c02000fc07903401840b005001c00dc040018), (1027,0xd906482e01600a90530220092028), (1205,0x7f03b01780b005202300fc02c), (1274,0xb803f81fa0f006d823010007e034014005e02d), (1351,0x2900fe06b03200fc06802c0140092007), (1355,0x8003f41f40f4076036c1aa07c), (1366,0x2e20fe07c02e0140099044021410007e03c81a00b005002480e006a018), (1392,0x7b03781b60d7065831812c056), (1402,0x1ec0ee06f036c1ae0cf06302580ac04e), (1423,0x6a83241700a004c822010a018), (1455,0x5c01fc0f006602b010007e03881a00a0030)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f30377807d40d3e083f0378807dc1a0a06e90299836dc0dce0e390397830b40f8e05b9036a80694011e0c2302518264c092e0b7f05bb81acc0fe207f703a08026405d602bb001580bba013306750397830b40dce0155037580a0c0fb606f103e581f24104d008f82dc838e4000602d500d281b54049e024d0128807cc0dde01f5034f820fc0de201f7068281ba40a660db70373819d40fb6072f061681f1c0f9607c90362800ac05d6008f061082dfc16ee0af706c081acc0fee0b37024b813e409f6050503a081bac070a0283073882032011f072f061681b540d8a002b00f981bbc03ea069f041f81bc403ee0d05037481d1c01fa053303ed81f1c0f9207cd03cd8127c094a0b91045c80b4406560c27015780aac19ea06b303c082d1c08c2045f05b28302402c2027d004c805b4102e00c1004740bae0e8e0e470376406960daa024f02d8809340b6a02510397830b403e606ef00fa81a7c107e06f100fb834140dd20747007e8162c0a660db70373816b403e201ef034681b940cea07c703e481e6c06ae0c2301b280d6c06c602f704bc8264c05d6049102468125c16fe0b7702d18156c0d66055d06ca81fdc0e82058300aa81bac06060505028b81454080206ed00de800341c7e019d00d2806ac014e0ad500b3801f4080707bf06b6410060506042b03928220a0607069f033a81f6c0e5e0c2d036a81b9c02aa06eb05f280cac0aca028302a1816440afe05ab02b9815a40ad600fd02be81d1c0b0e05c502a98169c0de2057703e381f2c0f9207cd02df817040a920c5b02cc815c4070a0387040682d340b2e06ed021d816f4037a000d071f816740a3a059f02a280a5c057604d701518154405a20303020181004184e056302bd8163c13490357836a81cbc185a06ef034f820fc1a0a06e903a3803f40dce0533033a81f6c0f8e07cd03628398401b2002b071f82c94131e06ed000780d5c110707db014182d2205ab0e3903978000c185a01f30377807d40d3e083f0378807dc1a0a06e9007e814cc0cea07db03e381f340f36012b016a80c94170a08b903ea80abc057e02bd0152833d40522028f018b81bb40a5e01bd02528302205ab0e390001804ac03e606ef00fa81a7c107e06f100fb834140dd2053306db81b9c0cea07db0397830b40f9607c9036a80b540946097904c982dfc16ee0af7032181acc0fee049703a0805540dd602830413c39c41b02050501c282d3205ab072f0616807cc0dde01f5034f820fc0de201f7068281ba40e8e07db03e381f2405aa0883043e8209c04f908838397830b40daa06c50015807cc0dde01f5034f820fc0de2053306db81b9c03ee0d0505bb8251c15ee06430282835fc168d087d836281b5403e606ef00fa81a7c107e01f7068281ba40a660db7037381f6c0e5e0c2d03e381f34093e0b91016881f440faa07d9015780aac10020cff03598216410ae0643059b8218e0dd6082d82158103607ea04d7020640b560daa01f30377807d40d3e083f0378814cc1b6e06e700fb834140fb6072f061680b54104e081705bb8251c1a2a06428413c1cbc185a06d50362800ac03e606ef00fa81a7c107e06f100fb834140dd20747029981f1c0f9a07f1040e834dc09ea0b47029681bb4048e0e46816ac07cc0dde01f5034f820fc0de2053306db81b9c03ee02d503a081b540e5e0c2d068281ba40e8e07db03e381f2c0f92027d040b82dfc16ee0947057b81fdc0c86049701c28208e169a0d80840bc07dc03e601f5034f81bbc0a6602d5036281b54107e0d050374836dc0dce072f061681f1c0f9a049f05c880b440fa202af0400833d410ae04bd059b82d140dd5012b80f981bbc03ea069f041f819d402560325018a404ae03e606ef00fa81a7c107e06f100fb834140dd2053306db81b9c0cea07db0397830b40daa012b01ad80d8c05ee097904c982dfc16ee0af7035981fdc0922048d024b81d040c860387013f80e1410260505028a805540dd6042b015181c96081e041b036bc105c0a61015583cd803b4036201548321c1ba40e8e00fd03cd81bb4037a0243000682604035601ed00d48241c03b10385813f80e1205d701f30377807d40d3e083f0378814cc1b6e06e700fb8264c0d660741017b82bdc092e048d024882dfc0fee0b7701b180d6c06ca06d5005881cbc185a0d05037481d1c01fa07db03e381e6c05d6002b03c080b441c7e0c2703ea81f640dda038701c28204c01820515002b8047c18de00ed0213c307c0dd5038783e581f240f9a080d05a68250c08ae0cd7027282eda070b06e70397830b40f360767072080a9c0dd60919007680556028e01550637404ae0daa00b10397830b403e606ef00fa81a7c107e01f7068281ba40e8e00fd0299836dc0dce067503ed81f1c0f9a06c507308036400560e3f04c781bb40256036b01a480d5e0dd606d7035980aac12e60b75016840d260fb602830738404ae03e606ef00fa81a7c107e067503ed807dc1a0a0e610397830b40daa06c500158263c01b2053303b58210c05aa0781009540b560dde083f035980aac1309012b83e381b540162072f0616807cc0dde01f5034f820fc03ee0d05037481d1c01fa06c50015838fc0dda053306db81b9c03e201ef033a81f6c0d1a065f032381b940f3606d703a081bac0506042b01518003c06960a4d051c828cc0eee077505ae800f61912094c8001c38e40f8e07cb03e481f340f36003d0095820f4069206810335819dc0c7a06550341807cc04ee0cef029b8287c1432000303aa81fb40fe607fd04168209c10460b4d01ab80ae419160337048f819bc06ee078d033f80b540ce20a95025a812c404360371833d808c416ad02d5808181a040f1a079b03a280b540462022705258074c16ae0b0b008d81d041232067b007c82a940cf102d5834081e34112a0219010d819e414ea0209048e819ea0573079b071c81a0403e6027701ab81f24104607cb03418209c169a082d03aa818f40f8e0655033b81f340cd60cef050f828640a6e0673005880dc409e202b9019b80b540cdd) (ReplayFast.packedGroup 2 0x67503e3809a4147602530007808dc02d901a58397830b4005607450058819d40f8e069f066380974146e091b04ac8003c0dda016d844181baa011f0e390001819d40fb6072f061681bc40f8e01f700fa807cc0d3e06ef041f834140dd200fd03a380b54049a008f019282e14117207d5015f80a940522028f051f826040dd9008f816a809340006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1a5017b80c0e0dda0243017540bde0cea024d008b8046c10ae00f9024380b560a6607cd060381b9c01da0d370128c1bac049f02830416409360e5e0c2d001581d140162) (ReplayFast.packedGroup 0 0x17bc1e6c01fa))))
def a6 : List (Nat × Nat) := [(1,0xfd07c03040fc07c03c81840b004902000d4030008), (30,0x53819c07203501980c8061028013c09a04602100e804401e00e004801c00a), (71,0x1fa0f805001f80f807903481840b004902000d4030008), (76,0x10007e83b81da0d706603201800be050023010a07e03601840b004f024810003000c), (149,0xfd07c030017e0a004282000fc07903481840b004902000d4030008), (170,0x33019006c03081600aa04f0268124018007), (182,0xd706002801320960428150080018), (210,0xf806002a014008504001e40d006102c011808003701a80bc030008), (294,0x14907c035c1800a004282000f206802c011808003701a80bc030008), (295,0x7e83cc1ae0d5062026410a054), (296,0xfd079835c1880c004c82140a8040), (348,0xfd07c03c01820b6054828413007e03e01e40c205802480d4030008), (362,0x3fc1fa0f1074035c1a00c406002c0132085038012408a040), (373,0xd606002180f2076030813c09204001b8098010007), (379,0xff07e83e01e20c0058028010c08504001e40e0068030816009e04902000dc06a02f0130060010007), (385,0x6b030010c079030813c09204001b8098010007), (420,0x35c1aa0a004f826410a018), (440,0x2e20e0067026010006102c015c040018), (450,0xfd06603201800bc050027413208c04281b00c2058027812408000c), (451,0x10007f83f41dc0ea072035c1740af04f027010a07e), (512,0x2000ff07d03d01dc0dc06b835414009904281f80a8018), (513,0x3b80fc07203801bc0cc064025810805c022), (518,0x7e83cc1b00d706a8310128054), (531,0x7a03701ae0c406002500a8040), (801,0x3801ac0ce0640300100079030816009a04902000dc010007), (875,0x10007f83e81ec0ee06b834c12e07e), (1041,0x4001fe0fd077035c17c09e04e024811407e), (1046,0x7e83cc1ae0d50620264128054), (1073,0xfd079835c1880c004c82500a8040), (1086,0x7f83f41f00ef06002d815c0a004c823810a08003c81a40c2058024810006a008), (1089,0x35c1aa0a004c825810a018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x855037381fdc0de204a305bb81cbc185a0747007e820d40a66067503ed81f1c13260af702ec81acc0922048d024b81bac0e8202830215839c411060099000780d6c14760387015d8008c070a051502d340cf60e5e0c2d03a3803f409460835013b81b5401620533033a81f1c0f36069f02ae8008c067a04cf04a08125c092606b3037381d0418220789051b8365c001e00ed00b640cf60e5e0c2d036a81a7c00460747007e802c40cea07db03e381fdc10aa0857026381b9c1896018b008e828ec1822003b000781acc003208830170830dc067a0285019880a92112b072f061681d1c01fa04a3041a81b5401620533033a81f1c0f36002b016a82ddc1896018b051d8003c110606eb040f81716099e0941024b8124c0d6605c503734207e0dd604a305bb819d40fb6072f061681fdc10aa06e7061b803b4050a02a502ec8120c0596062f8667809ea0bb306e70251820d40a660993057b81acc092e05c583a08055200db0e3900018023c034a0277036a802c40de205330397830b40f3606c5003681ba4109e04a1022e81304099e07ef041f80f9c021202d48260c11740942084f029981f3409220e6b0298814a40dae0cf5040d80b96074e03e68036c000c0d8a06d500588023c1c72072f061681e6c01fa02d5041f81e6c1c720003004781b54016206c50397830b401fa02d5001581d14034a02770378814cc0cea07db03e381f240f9a006d05bb8312c04d20a3b00078220c0dd6023705ef80b940906047d067a836040a620945040f8115c08ba044f013e82f74108604c1026782004092e049303a1805540dcd04c1837582154098e06e7028d806c4089502e58362814cc180e0d0504b981b9c166e06b2816ac1cbc185a06d5001581d140cea07db03e381a7c198e011d051b8045c001e042f00e8c0a8c053e01cd814080cc200db0e3903978000c185a00fd036a81b14005607450047806940de20533033a81f6c0f8e07cd03cd81274093e04a1025280b040b8a006d025d81304090e048306258353419a60cf5066b805c4147604df00b08003c03a201cd02308220c083e052d01fe822141cc209450290820040fc6044a8036c12840e5e0c2d007e81b140e8a02770299819d40f360c070373801b411520495035981e040e820187008d8073e1b3a01cf04df4061e187a02d48036c09dc0a660c070373812940942049f0397830b401fa06c5001581d140162067503ed81f1c0f3607f7042b812f418960d4d06698062c04d201710090828ec02c2000f00e681184110606eb011b82cdc01da0187012b82f7c0d6600a1020f80aac05ca006d02ec80b420b8b06f1025281cbc185a06c5001581d140162067503e381a7c179e0cc7012e801e4146e0ae700078028411060257017bc08dc0dd501a5836a802c40cea07db0397830b40de207c703cd8171405ee01a503768040c0486000d048d809a404de0117008d82604033a019f042b803e40dd206330317812840b5a06c503f482bac07ce0ab503e780eac0dce00ed062181baa0b5b07450015828ba034b06f1036a8171401620533033a81f6c0e5e0c2d03e581f240f3605ad03748213c0942045d00d281fa41002089901f381f7c021201170134824cc111b0531029480d8c169901a58378816b40dd2045d02508213c0daa05c5017b802c40a66072f0616819d40f3606c503c380694104e024d008b8121c0b0d08278015811740942084f029981f340e72010901f381f9c0dae024704998137c09ca026506868028c18f200d9024181d8e19ea0d80836bc1f2c0f920531036b814a2034b06c5037481b540162072f061681bc40f9607c9034f8069418920109012380f9c0a62052903f381b5e128a0b4c82d6c1bc40daa05c5017b802c40a66072f0616819d40f9607c903e681e6c01fa074703b18128c0ad206d702438120c08fa0c4b067a809a41b020253049980d6c06c60237011c814c40dd605ad020041b5e0de204a30299819d40b0e056b036b4161e0fb607cd008b8046c10ae00f9021782e1c09a603a502c341b5e0162067503ed81cbc185a06f103e381f2c0f9202690129824cc046e0239037580a0c08560e7104418003c147602bb016881f6415320c4305a681b5a0ad300b10397830b40cea07c7034f81e44004609250551808dc0ad20a36840bc003c110507638397830b40e8e00fd036a819d40fb607c703e481f340f3606c5001580694049a0117008d8215c0bd2062b02178121c170e03a501608227c0fa207d5040080a8c0e4b0815013e417160162072f061681ffc0eae07ef041f820d40d3e0c4903628090c034a06ed02dac03f4021206e901abc1284112d02f7836a802c40e5e0c2d037881e6c06ae04a3017b81bb40206024300068246c04d2026f008b82604033a0857037480704114e07e901d680f9a05ef06f10251814cc0f9a02f702c5c1ba4109e07e904da81174092203e701d3835ca05ef06f10251802c40a66067503ed81cbc185a07c703e581f240f9a079b007e81d1c05ee058b05bb8312c04d2056b0129824cc046e0239037580a0c08560e7104418003c147602bb02d38120c08fa0cf506c0814c40802035b02d6c115c120105a78251814cc114e0af7016881fc40922048d03ec80bbc1532059181ad80e1a0b17072f061681d1c01fa04a30058814cc0cea07cd034f815740ad60117008d8215c01f2047b02678161e1a1a025102498160e01da06e682b5c1cbc185a0023033a81f1c04d20a3b04ac815a6001e016c82aec1a7c0946053306038264c114e06e703598215c132a011d061c40d5e0daa00b10378814cc0e5e0c2d03e381b140e8a002b017b81ba4136a0bdb068280d5c0a2f06ed0081800340ec50357824981234092206f10374812840a6607cd022e80d5c08fa0d7281abc1b140d660781037381ba40e5e0c2d036a800ac0e8a00b103468197c0c8e06e5037881f240f36069f00d28399c18160c4904928041c0e72010900568017418020775011e8091c046a097105ff836bc16ce0cf304a640bde0e5e0c2d001581f1c05ed) (ReplayFast.packedGroup 3 0x5f012300b8809a40316089503a3803f4106a06d50058814cc0cea07db032f81f1c0f9607c903e681e6c0fe207f704278026408fa04830263833d41b02035b01b180a6c0506042b04418305c12a20b45000780b1c05960a3b05cf809ec005e0405016b82edc08ae046104068059c02c20767040980d040f7e021302908085c04720005012b80276013a008c816bc1b540e5e0c2d033a8220c001e06f103e6833d41b02035b01b28049404d200b101238137c17be00a7066b808e4010202d702008111c0685040582028101c0a41029b8241821540dce04a305bb819d40fb606eb040f830dc01da029b01428333c053a02bb816582dc20133))
def a7 : List (Nat × Nat) := [(23,0x14907f83f41f00f1077035c1a20c005b02bc1520a004281f80f807903801a00c2058027812408003500c002000e004), (54,0xfd07c03c41ae0b605702800fc07c03c81840b004902000d4030008), (78,0x2680b403b81d007803801b80d404e014), (195,0x1fe0fd07883a01ae0d006002c0132085038012408a040), (210,0x1fa0f8078830016c0a004282000fc07903401840b004902000d4030008), (230,0xf806002e416c0a804c825410a038), (231,0xa484001fe0fd07883a019c0cc04081c00c2050027813408c0440180038018008), (232,0x7c03601800b605402801320960440214070018), (349,0x3a41a20c405c82a4128085), (362,0xf806b830016c0a805002140d0058028012408c04001c00bc030008), (370,0x77039c1bc0d7068033c11c04e), (379,0x1a80c003c81d4080035), (414,0x1fe0fd07c03c41ae0c005b02bc1500a004282040f2068030816009e04902000d4030008), (427,0x7f83c41ae0d0067831811c04e), (514,0x8003f41f40ec06a83140f8055), (608,0x1fe0fd07883b41ae0cf06002d815c08503f013806e02f), (651,0x7c035818008604001e40d006102481000700370130038010007), (686,0x1fe0fd07883a01800b005782a00e006802c014009e04902000e006a008), (692,0x1f00d706002a014008504001e40e206802c011808003701a806001c008), (693,0x2920f806b830014008504001e40d0058023010006e035014806001c008), (705,0x1980c002a812408a040), (707,0x29010007e83c41dc0e806b830016009904281a00b00500248118080008), (709,0x2000ff07e83c41dc0d706002c015e0a203f01c009c040), (712,0x10007f83f41dc0ea072035c17e0af04f027010a07e), (726,0xbc821808c0370178058010007), (730,0x1fe0f106b834018008e024811c080007), (738,0x10007f83f41e20ee06803201800b003801840b00550278124080007), (748,0x7f83f41e20e806603201800af03801840b00550278124080007), (791,0x3901a80cc064029012808c0440214088004), (875,0x2000ff07e83d81dc0de06002d815c09e04281f806e02f), (914,0x33815c097047822810c00e), (945,0x2000ff07e83b81cc0e406b82f814407e), (1035,0xd706a828013208501b806002e007), (1043,0x3fc1fa0f106b833c1800b605802b815208504001f80f206802c013809204701c00dc05e007), (1094,0x4001fe0fd07b03b81bc0af04e024811407e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb928311c14cc046e0959012d80b3c09de0dd502974047e1c7200030047800bc03360189015680e1404ee072f061681d1c0dda079b008f808241a990385833a80c940dda01bd03788128c06ba0835029981f6c0e5e0c2d03e682ddc1896018b00d48101c126a0951014880a24086209810277814bc17260dd505f140ab6033606ed00de81cbc185a07470081819d40de2079b034f80e14055a027703c88188c022e011b042b80cf40c560c3d03758256401da026b03738059c092607e3031280f220c47069f005a81bc40946035d041a814cc0f9607c901348047412b20bed04ca82c9c0dd604ef035982e640a5e0c4502aec1f94169902ad834f802d40de204a301ae820d40336053303e681e6c0aba02ad042b811ec090204cf067a812340b8b0cf9029740ab60f36069f005a820d40aba06ed01c28128c0cea07db0397830b41896018b008e8101c132a0283035981f84128207f105cc821dc091202b301cd809ea03130e3903978000c185a008f00178066c0dda01030378814cc0cea07db03e681e6c0d8a02ad0374812840312027703c38095c107e0325008f817ec0bd2048704d482c3c18f2095b015e80abc091a02a5067a833e40993031102974047e0cea072f061681bb402060787012b80c94107e084f03a281bc40a6607db03e381f34022e0269008f80fec126a0291051d8007c005a02cf0169813241baa0c27015582d140d6600c1056e8162e1cee06e681fdc19d4064a083f0378812840a6607db03e681bac046e0959012d813bc07ca04f506ea831e4059e02bd068640f960fb607cb03e4814c40a5e045102318116406b204370406809fc114102578397830b40cea069f014d802d4046e0cc7037580474067a011680c4c1bc40942072f06168066c0dda01030299819d40fb607cb03e481f340f360189041f80c9416ee0d0504da8045c08fa04830246806a41a1a0cf5067c81eb40a62052f02288118c0382045901ac8203404fe08a10152810dc0522030d026b8068407f604d480c4c1cbc185a07450081819d40f8e079b034f802d4003e0cc7051b8062404ba011d008b8046c04ae033d024980f82055b0e3903978000c185a06c503a28023c005e019b037681bc40a66067503ed81f1c0f3601bd01c2820fc055a027703c38082407ca058b042b8121c0c5604d3060c8125c0b4f022b010e4162e037a072f06168040c0f360c4b06a6805c403ca02270427818e402d201d9010e804c412320139024b81b9c0b0707e301e340f960cea0325041f806f40206079b02508130c097e0d4d06be817ec1352095b015f80a9405220c088156c00bc00060675071c81bc4011e019b037681b14070a0325041f806f40e5e0c2d03a28040c0a6607db03e381f240f9a040105bb8312c031601a90203824d412a202910144810c41476019d000f800b409de08b7016980b3c055a07d1015780aac19ea06b30298814bc06b20583040080f9404f9058384278131c12960d0f05a24101e0a66072f061681bac0b8a067503ed8216410aa0437037382284050a0c368200c20fc037a072f06168040c0a66067503cd81284094a016106a6805c4090e033d008d8301c07c30583037540e16037a072f061681d1402060533033a81f1c0f36069f005a8007c198e0a3700c48097402d6011d008b8046c05d6033d03758256401da027703738124c04ad033d83ed80a0c086608a0812bc1cbc185a010303cd8045c10ae067503ed8133c15ee07f501da82284050a0283061b81bac0dce0e0b011b8246415c602568175c1284094a0c8080cdc1bc40a66067503ed81cbc185a07cb03e481f340f3604eb01478220c0dd6019b041a80d74186604a305e2814bc016a045d022f81ba4169a07df013f82284054a042f01928312c04d2011d04ac82654198e0277035981574092a0941019f81fc405c20b990159821dc19e9019b833a80a3c110606eb0378813ac0a6607db0397830b40f9607c903cd81b14033606e904278128408ba0531029480d7c169a027f045080a94085e00b7019281a7c198e011d008a8248c187a06e7016bc124c1ae1019b8362819d4051e08830375808dc0de2053303ed81cbc185a07c703e481f340f3600fd00cd809dc0f0e0209014d820fc064a091701528312c0f9e07d7014281f5403160269011380934186e0959010e81b9c12b602d3024b821540986047d024180f2410020cf501f080b1e154e0d80814dc1a7c016a0217800f824920337072f061681b140e8a067501478220c0de204eb029981f6c0f8e07c903e68066c107e0325048b80a94189607cf01428062c186e06e7042a8124c180e080104da811f40906027d07308207404270cf502964066e0e5e0c2d007e81d140cea028f044181bac046e04eb029981f6c0f8e07c903cd81a7c016a0cc7000f8062404ba016b008e828dc04ae0117008d8066c10ae042f061e803b4114206e703e780a1409260acb058280f2412320185010982bdc075a042104768117408c2062300b34084e093a04a102528338402c2062302308108a005f00030378814cc011e0e39033a81f6c0e5e0c2d03e381e6c0daa01a5013b800bc0dda0103012180034007606c5041a8128c00da06e9042781fa417c609b505ed82004092e0743004182ddc08fa01170668806a407ce00a580e080672010706b3036a802c40d3e002304ca81e24002a025d00568017400ae02570040c02040149006d837680034048602eb05b08008c16ee069e801dc1b540dda000d01218040c0162079b03a2800ac0b5a0a3b0175828dc14620257008b81ba4014a04a1004182ddc0076069e8017c38e40006008f00d2809dc0de2053303e6801b4106a04a300178162a01330cf505db400be000606f100368128c106a0e3900478069404ee05330397830b40cea07cd019e82ddc005e04cf04a08229c0922048d024b8124c0d66047d066b81b9c0e820cf500aa836040dd6025101ad80d8c09ae07d301c381004102603848017c38e40e5e000306168023c034a02770378801b40946033d05bb800bc1895) (ReplayFast.packedGroup 2 0x33d01c2c03b40dd502ad800a8265417ee0998808fc06241c7200030047800bc03360675015680c94056e0385008f8188e0bd209a8808fc38e40006008f00178066c031202ad01c2809dc056e0675019281bb4037a06f1025180d74106a053303ed81cbc185a07cd0625809a40352011f04cc82de40fca06230375824d412a2029102188260409de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8f071c8000c0cea07db0397830b40de2079b00178066c0dda010300c4820d40946011f03748213c0fd2080103f081f8c0fa206b3037382e5c016a02ad008e8045c0236) (ReplayFast.packedGroup 0 0x23f0d9504b782ac40d6607e1062282ee2005f))))
def a8 : List (Nat × Nat) := [(23,0x1fa0f807882800fc07c03c81840b004902000d4030008), (29,0x3fc1fa0f807883581800b604301e40e0068030816009204001a80bc010007), (54,0xfd07883b81ac0c004301e40e0068030816009e04902000dc010007), (64,0x26c0b603b01d407a03801b80d404c016), (65,0x7c030016c0ac05401e40ec06c034016008003500b0030010007), (76,0x2000ff07e83d81cc0e406f02bc14407e), (82,0x15606f83580ec06102c015c08c016), (143,0x17007f83f41e00ea06b835419c0cc06002c015e0a4050027812408a04282000e2068028013c09a040), (205,0x1fa0f8078835c1800b705002140fc07903401840b004902000d4030008), (265,0x2000ff07e83d81cc0e406f02f814407e), (267,0xf805402000f2074034016007003001780a4010007), (299,0x3e01800b7054028010a08003c81a00b0050024811808003501800bc030008), (333,0x1f00c005402000f2074034016008003501800bc010007), (355,0x4001fe0fa077035c19c0a7047822810c07e), (363,0x3f41e20d0066831013a04c), (373,0x14e07f83c41de05e028013c02e007), (414,0x3541920b7050026410a018), (450,0x1a80c0026812408a040), (496,0x1a80cc060012408a040), (498,0x10007f83e81f00f607703581a80cf06402dc14009904281f80b0018), (509,0x17807e83e01e20d606a033c1900c005b82a414008504001f80f206802c010006a018), (512,0x7f83f41e20ef06002dc1520a004281c00d006102c015c09e049020006001c008), (515,0x5501fe0fd07c03c41dc0d606a03201800b7058028010a07903801840b004f024810006a018), (612,0x10007f83e81ec0ee05b829c12e07e), (686,0x7f83f41f60af04e024811e08a), (705,0x3b01b80d0066832810a04c), (709,0x7e83b01aa0d00600214098040), (723,0xa782000e206e03601a00a0030), (738,0x2000ff07d03b81d40e405f02dc14407e), (785,0x3c41920b805482980e2049)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x235047081acc0032028305e281f841142046b013d8076407fe079f00bc4043e0e5e0c2d03a3803f40dde067503cd808241bea022b01188089c02c20169008b8046c0c52084b009880cf4187a01d9037582464036206e70060c1f8c079500ab8397830b401fa06ef033a81f6c0de207cb03e4813ac051e08830375802ac0d8a035d0619802d40f220959012e809a404e60117008d808640436042f048b830f401da0a75025a82284132a06e705e281f3c0faa027f035982144160a045f041782ee20157072f0616803f40dde067503c3837d404ae0227048b8045a00830003001781bbc17c2008f071c81cbc185a07c703cd81b54016200db0374801040dda0c2b00818003404ba02690139816b4022e06c5042581fa400ea0831055d82ad4014701890359401d60d3e0bd105514010600060e390047800bc01b606e903788010410960075025881fa411310075806d81ba40742067502178212c0de2045d036a802c40dde0be103ed81f2c0f9207cd03cd81b1401560075014182b0c12a20ccb03598121408fe02cb0566832bc0fd606e7044c82ac409520273066b8246c12660bac803ac2f840dde00db037481b140156078701d0819d4085e084b0378811740daa00b103ed81cbc185a07c703e681e6c0dd602370129809b404ba02650134809cc17d2089904b881fbc0fd607e7003a816b40236000f0006803b4170e042103738121408fe04df06fb401d60dde079b036281e1c04320a75010d81bac046e072f061681b54005600b1037881f240f9a07390087801d40d6602ab04af8222c17ba088105e280b6c048e006580328028a00eb06ef036281e1c04320a75037581b540cea07db0397830b4111e0ab1046181b9c071e0acb01db824640596018301428255a008300030378838e4011e002f006d81ba408ba06d5005881bbc17c2067503ed81cbc185a07cb03e481e6c008204b103f4801d410620229037580a0c08560e7104418030404d20227048d8094c1266023905e280ab406b60caf037382ac40d6607e10622820041786080d01e7825ba018306eb021580a0c0dd207e90378812c408ba06ef03ed81cbc185a07cb03e48045c161601150084830f4167603e7062181acc10920b71020d81b9c184e0bc503a0807f41be6035b00608390417850229837481e6c046e025301348045c12460109037380496109203e6803ac036c0dd206d5005881bbc17c2072f061681a340dca079b034f82f44154600ab001183124124a021f011e80904046a021b04a98011e14e602108020c000c0de20e390047800bc01b606e9022e81b54016206ef05f0819d40fb6072f061681a340c8e06e503cd81b140e8a07870015802ac05aa02830215839c411060c17000780d2c0082041d0134804940242022701268246c04a6093305ff8086412a60107011a808e4178a06d7053a8299c17ba0843006c821140a6a0e13003a808a4008d041d85f081b540e5e0c2d0362800ac001e034b021580a0c0dde078703a281bc40dd2045d005881f6c0d1a06e503cd8045c161601150083830f4167606b3020e8310c08360bc5036b82f7401b2053503b5808a4183e023901298098404e60b5d010c82ac40f5e0b288114c1bbc0cbe0647048c811140dce0ab103a0808a404620a4b0736824440eee07750688410760f360115061e808dc124602530373809cc0fc608490180c111401370c3501e240106085602830397830b40daa06c5001581e1c0e8a06f1022e802c40fb607c703e581f240f9a079b025982fa411be027301118089c147a00d9048d8094c04aa093300398045402120237011c8026c187a0b3b054c8102404a206b305e182d340602004103af8144c115902d58397830b40daa06c5001581bbc0f0e06e9022e802c417c207c9032381f2c0cbe0a1d033a81f6c0d1a06e503e681e6c0dd602370129809b404ba02650134809c404e60117008a8248c17d2021904a98041c0e720109061e803cc0dce0971053a82ffc069607e3042480f1407760d71053880f9c12320441010081fbc0fce091100e98223c0eee077505c78230c129a0a0103d181c74030a09d501428276c12aa0ce7015780b2c058a09e104f28279c0e460a150056c1394197900ab8397830b40daa002b03c381bc408ba00b1033a81f6c0f36069f016a8227405360c49039c802b4043e0237012382fa40dd60bc502158254401b203310042c0214015500db836a802c40e5e0c2d006d81bb41856000d01218106604de0980806dc1e6c0f8e072f061682f840daa00b101d381bc4023e0747007e81bbc0cea07db03e581f240f9a0569006d809a4044e0253011b808e40dd60283068080ab40d66095700c44036e0cea06f1036a8047c085e06ef05f081cbc185a00fd03a3815a40f3607c7005880e9c0fb607cb03e481f3402360c3d006d81bac04a2028306808220c188606b300078106c083a0417020c81e3405ce0bc501ad82f0c15320e41028681404176d02e7841881d1c01fa07c703e6812d4095604af010d8335c147a0b2f015781214040b003101684036e0e5e0c2d007e81e6c02360c3d03e382f840daa00b101d3820c40dde068d032f8191c0dca06f103e581f24046e00ed00798094c0dce02650138809cc0fc60851055a81f941bea02e7031c8382c1ae20b05048c81104101a091106288074c0ed6035b0230806ec0386021b04a981ddc14b20bc501028253401b60247003e81e26015207370053418e6186a049b0312c1e340d65056b83f181f2c0f920d71058282d34101a035b06c040b9e106206ef025a80b9c0436078d035980aac111503a7837781a840d89011f8397830b40e8e00fd005881bbc17c2067503ed81f1c0f9607c903cd8312c04d20227048d8094c04aa06ed011b808e4048e024d02b4815ac0dd606c5046080a0c08560e71044182544001e0a3b001880ab4195e02d103738047c1562045d035981f84188a0ba705d880e9c178502ad837581bbc0fb202ab060f81acc088a0189855881b9a023f06ef03e581f2415f202cb06578047c0dcd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75303bb81dd41232079f010c8086c12a6094d053a8238414c60a65003f8384c02f20005065381774060a00370048404c6044e01a9008e8079404d206f105f081e6c015606ed00de8043c0d8a035d0397830b401fa06ef033a81f6c0d1a065f037281a7c17a20b01005a8256417da021b04a981cdc0f760253058982654007206eb0277812d40342) (ReplayFast.packedGroup 1 0x581298095416260237011a808e409de023f037580c64063a028304a880a44086201a1051d82cac03b2))))
def a9 : List (Nat × Nat) := [(2,0x5e02e01600ab05242680ff07e83e01e00d6064030017c0b805b82bc1520a6050026411008604282000f807903881a00c205e02c015c0a004f024811808404001c00d806a02e011006002400e005002000e004), (32,0x1fa0f805b02800fc07c03c81840b004902000d4030008), (35,0x3b80fc07203781a80cc064027010805c022), (50,0x26c0b603b01bc07003701780ac04c016), (58,0x2500fd078030015006802000e006e007), (66,0x26c0b605a81d407c03801b80d404c016), (77,0x17007e83701a00cd06202301000710340140098030), (81,0x2e00f0066030015808003881a00a0040), (85,0x7e83e01e00d706002dc14008504001f80f206802c014009e04902000d4030008), (86,0x3fc1dc0e8073835c18c0a6), (96,0x3701a00cd065031010a04c), (109,0x1fa0f8078030016c0a004281f80f2068030816009e04902000d4030008), (135,0xfd078030016e0a004282000d006102f016009e04902000bc030008), (143,0x3fc1fa0f807803201800a004281e40d006102c013c09204001b80d4030008), (146,0x3b81bc0cf066831811c04e), (152,0xa483f41f00f006002dc1500a004281f80f2068030816009e04902000d4030008), (258,0xe805802a414808801b80a004e007), (276,0x3e01dc0de064030011c08003c81a00c205802a813809204001c00d4010007), (342,0x5c01fa0f4078035c1800a9052825010a08003401500a0040), (371,0x7f83c81e00ef06482bc15208804282000e2068028013c0920370180058010007), (384,0x17007e83541a00cd06202301000710340140098030), (467,0xf8078030015c08604001e40d0058028013c09204001c00dc010007), (524,0x17906b01d80c205802b813c092016), (693,0x2000ff07e83b81d80d706803341880af04f02140fc04c), (786,0xc005601c4080031), (796,0x2e00fd076833418008003881a00a0040), (964,0x9b02d80ec03e01c00dc064007)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdaf048681bb4007e018704a6800be036a01468002c38e40e5e00030616819d40de2079b02df8023c005e0be1037780104000a06e9003f81bb40206003301ae812c40fd20069019e81bac03d601d90117c1a7c035a022d812e8256203d7067503ed81e1c04ae083102ed82bac0fa20b968034c0d740dda072f061681e6c1616011d0034806b403b3083104cc406b60d3e0bd1005a82654164e06b30035c20bc05dd00698397830b40f3606ed05858089c06ba0103037782f840cea07db03e381f2c0f9a074503c38095c04360325015b820c400d602f5051d80a44001a0935044d80a9411660319021b80a040bea0847027080bfa0067072f0616801fc0dda01030374816240dde0be1033a81f6c0d1a065f032381b940de207c703e581f240f36055f036281e1c04ae0069019e8212c0dd602370019808b404e6023101108089c12b20253012d8046c016204ef011f808ec187a00ed007981b9c0fc601eb011780a1404fe01fb056580f2c14ea049b01dc81acc05860bc500e08114408c6093700ec820340e9e077703ba806b40ed60305865f82432045f022f01188212c064a0745008181e6c114202a5021a80eac076a0291051e800b4059e07ef01f38070403b202fb80bd8068203d707e30277808c4045a084b019e81f2c0f9207cd025480fbc095a01eb0142809fc03f60acb01e58126407be03b9067a8335c19fa02c30296831d40a1202db84068093605f604d480f5c12b407de04a903f18212c067a032503a28040c0fb607c703e581f34114202a504ab80eac076a0291014480abc147a0cf5066b800b4059e07ef05b4833f403260767022480a9c1ae20511028a814b4061a04d480c9c1f2c0f9202c304068018605f6031c8019c19d4067a06eb011b8212c0f36072f061681bb402060be1037781e1c04ae05af037882fa40432021b053a800cc0236018b01348256404a6025b0058813bc00c206e7056581f8c071e0d71058280f241232024d00c2c0a1403050061833a80cf4064a06ef03ed81e6c15620c37035980a140fc20837045082aac157d003382d5819d4067a06eb011b816c40b26084b03cd81cbc185a06ed008181e1c04ae032502b681d140afa059702e1816940fb606f102bb81f1c0f9607c902e0816e40a920c5b02cc830f401da057b02c281b9c159607e306b882c14079209190220833f4077a059b02d18163c0b02003304ac8094c04b605530058813bc0ace05b7012680a04050a07d502b2815040a9a02c302ba82f140382046301ee8167c03b20b4d04068236c03d605bd02978156c030a051300c9815c40a8a0a350016801840aa2031d02ab814f405ab02fd02b040b0e0f9607c9045540936077607e3042580c940fb607cb03e481cbc0f9a08a10152809ec075603b5014480abc101a035905e280f74156a02c3065e80c74049702fb066b400ce0e5e0c2d008181f240c8e07cb032f828740d1a06e503e681e6c04e2003300e9806e4038209ef04f28278419ce09db04ea81c7414020b8f011ec0d7c041307e7063a401a60cea079b0397830b400fe06ed008182f840dde06c503c38095c064a0745037481f6c0f8e0b0b01138086414ea0069049a80a441476002d000f8081c0d660ab101bc81b9a040f02ab041b80b4a00d306ef03cd81b140f0e0be10397830b400fe06ed05858089c04320a7500f2809a40316067500818095c064a055f037481bc40dd6023704ac816c404a6025b02a9802c409de023b02b3801a40f9e07d70142830dc0dce084901e2807ee1232044100c7c24440313018f00c2401a60b6e0593037781e6c0f0e0be10397830b40dda0b0b01138086c040e0219053a81bc40dd20be902d58254c0afe056d03a28040c0afa059702c48170c0b5e05a5033a81f6c0d1a06470372815dc0f8e07cb03e4817040b720549062d816640a8608a10152810dc05220289029a811c408d6047502a2828ec0a52053102ce81684005a0069003080c3409ea04f9027e82d340aa2057302ab8158c19ba05bb03b381f7c176602a7056b80d040b1e055b0359815940ade0ab100fd816140dce08b10535830f40fb20c9702bc815340b02053e803fc1ba40dde0be10397830b40cea06f101478220c0dd6023700bc81b1400fe0787048b80a6a02f3045d0275805d606ba0123825882f1200ff067501478220c0dd60237037881ba408ba04eb037782f840fb6072f061681f2c0f92079b036281d140f0e029b0192831c4054a07cf03eb80a1404fe007f01298096c016201230116808c4044e0c37008b82c2c0dce0107039d80424083e016905e28043c11550169842481f2c0f9a04a9046f812b406c2031b04448335c09320b0501e283364123207c500ba8074c1222024903ba804c6049601c68091c1bc40dd2045d027581bbc0f360be9010c82f1414ea035901af82034021e011700c5830dc023f091d03734043e02060109057a402ae10c20970803fc1bbc0de207cb03e481e6c04da0273061b82fa4043206e705e2829d410920b0504554009e06be080c8002c01040006002f037782f84011e0e39033a81f6c0e5e0c2d03cd803f4015606ed00de8043c0d8a0005019e81bac004e0325015b820c40066095905cb80b3c0faa03b50450400ce0f3602690138809cc023600ed037381f8c0c720e0b048c81104122100278001838e40cea0041000280cf40dd6023703cd8023c005e0be1005581bb40e5e0c2d007e81bbc0d1a06e5034f82f44026200b504ac8046c15a60925012e809bc04e607af0076829d40e6e002704ca8254c13020201011d829c2000b0003071c8023c005e0be1002081e6c015606ed00de8043c0d8a072f061681d1c01fa06ef033a81f6c0d1a06e5037881f1c1896011f01348089c02620325015b80014016a009505cb8096c0faa02ab011f808ec054a06b3014881e341476021904a9800cc006f01fb05324001617c206ed00de8043c0d8a02b7033a80c940e5e0c2d06258089c0352012300f2809a4023e035d03a3803f40dde07db03468197c0c8e06e503e381e6c0009) (ReplayFast.packedGroup 2 0x6e8047c127c093a0ea1069b401a6198e069e8020c079404d206d5005881bc403a6025306bb824cc1232023902968147410860bdc8019c1cbc185a068d032f8191c0dca07cd03cd807dc03e601ef00f881bbc1a0a053306db82dfc1a6e08a9037481b9c094604a503d68125c092a00fd03a381b140d66078103a0830a414920a4300de806ec0386))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x49303c08321c0dcd000f8397830b40daa000d03768003c0d8a002b03a381bc40a6607c703e68127c094a02eb066980714011e04df02968107c17ba00d90442826b41a62) (ReplayFast.packedGroup 0 0x1f01eb02508003a03d7053304a08133c0d66))))
def a10 : List (Nat × Nat) := [(2,0xfd07c02800fc07c03c81840b004902000d4030008), (7,0x14e0a484b81fe0fd07d03c41a00c806002d81600ae054827810a07e03e01c00c2050027811808002f010005c01c008), (19,0x7f836817e0ba05b827012408a), (23,0x14c06601b00c2050026811003a00c), (25,0x3fc1fa0d006002c013208503c81a40c204902000d4040008), (27,0x12703901c40da06a033010805a022), (32,0x29210007e83e81f00e006b830016c0ae04f02000fc07c03c81a00c2058028010006a020), (48,0x7b03cc17c0bb05c02dc14c036), (52,0x94030015006802000e005e007), (53,0x3b817c0af056829811c02e), (63,0x3f41f00f006b830016e0a004281f80f2068030816009c04902000d4030008), (71,0x1fe0fd07903c41de0d005802a4144070), (85,0x3b81bc0db069833c18c04e), (135,0x3d81dc0de06d835c19e096027012408e007), (143,0x7e83b01b60cf0600230098040), (145,0x7f83f41ec0de06782f815e07e), (152,0xbb83780fc05f02d015809c01e), (180,0x5801fe0fd07b03bc1c00de06a034c19e0cd06202e016e0ae04b023010a08003f01dc0e206803301840b005602a814009c04c01b00bc04c00e), (186,0x7f83f41ec0de06782dc15e07e), (188,0x3fc1fa0d706782dc15e07e), (194,0x2a80d404c825410a07402e01600aa044), (196,0x2a80d403b81d00be05c02c015c0aa014), (199,0x1600aa03801a808003b81d00c205c02c015c0aa014), (201,0x3fc1ec0f306d02e016e0a604f027010a036), (214,0x9403f41e00ee06002f816e0af05402380f206802000d405c008), (236,0x3fc1dc0b705782a411c02e), (245,0x5241fe0fd07883b81a00c005801c00a0040017808001c008), (253,0x2c015407e83741a80cd04001dc0e806102c015c0aa014), (259,0x2e015a0a9053022010a028), (260,0x37819e0be05b828013e099), (278,0x12907c02000f206802c015406a029), (279,0x3f41f00f0077030017c0b705782a011c08003c81a00b005502000d405c008), (286,0x3fc1bc0cf05b828013e099), (293,0x3a81cc0e405d82dc1660a2), (294,0x7d03d81e80f306902ec16e072), (353,0x1fe0da05f82dc138085), (362,0xd982ec16e0b3), (365,0x7d03d81e80f306d034816e09e04e0248114072), (381,0x2ac0d602f01740b005702a811808a016), (386,0x4b015807203601980c805a02100e806a03001780b404401e00e004801800a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7506258046c03a60c3d048c8035c0dce0135831c822c201af06ef03e581f240f9a00ed055881bac1a0206b2806ac02c40dde0be10397830b40cbe0647037881e6c026a06e90258812cc07de06c503a281e1c0056021b05258237c04e60231006b80354185601d300ea81e740ede0d10809ac02c40dde0be10397830b40d1a06e5037881f1c0f3600fd03a380e9c041604b10255812bc187601bd00e281bb403520bb701c98046c187a0135053a8143c0a120c8501398094c046e06eb013bc0a0c183d0135805881bbc17c2068d03728114403a6027100f4808c404aa025306c38059404360c850120808d40f1a0135013b411460dde09190458804f402660c85020ec08ac02c903938058809a402e201e501138095404a60d8700b28074c04360c850120808d40f1a0a75009c809de0f7a0dec80d4c1cbc185a00fd037781e6c187601bd037681d1c0f9a0933026f809a404d6027101398335c022e011b00b28074c190a0393048c804cc00770a7504584003e1c7200030378819d4000a075503fd81ff4006607c9041281f2c10420b4d041581fb40e5e0c2d03e381f340f360533000781ba40942003b01af81bb4086a04ef02708139c063e0d0d02958134c038201a9026781b1413320277034f802d4119d01a9837881ba40942079b00d48107404ee093702438076c074104358298814bc08b202c2820ec1d140a660941026782ddc0d660493034f81b9c016a03ff800f83a7a0353074503768040c0de206e90250814cc0f360b0b00f2807ac04ee093701f3814c4010704e70668400ee0de206e90250814cc006607c903e582d340e5e0c2d036a802c4007601a9044c81bb4001a024301ff809dc128204cf05bb81acc092e0493004181d040dcd03ff836a81ba40de2089903768090c0e5e0c2d00068040c0f36091b0467809a404de027100e08046c033e01d301f382edc187a017b048c80eac074604f3037580f3e05060b3c80d4c1b54016206f10374812840a6607c903e582d340e5e0c2d03e381e6c079e027704a08133c114e06b3024881234092e0493037381d0405fe06ed00818003404860b0b0041806a408fa019d066880ff6038203e6817fc1f240f960b4d017f40f3e0dd206f103cd80f3c0dda0b0b01eec09a4123503cf822e80f9c176e0041808482c541265003b836a802c40de206e90250814cc0e5e0c2d03e381b140e8a002b001d809dc00820899028b400ee0d8a06d5037881ba4094205330397830b40f8e003b02608133a008306d50362800ac0e8a00b1028b81ba40de2079b002081174077b01170036c042407cd000f800181bc40a660e39033a800140eaa07fb03fe800cc0f92082503e582084169a082b03f981f340f36000f003680d7409460d810297814ac0dda04ef02708139c03820d0d02678134c04ee0b2b04678121c016a069e8036c1cbc185a07470378814cc0cea003303cd81b1400da03bd013b80f3c128204cf05bb81acc17b20493034f81b9c016a001f060540f3e04ee06c50397830b40e8e00fd033a81f6c0de207c703cd8127c094204a500c581bb419aa01bd00b0805ac02e203a1008d8121c187a0b9b01db81b9c0866038480c5c1bc4094a04a1036281cbc185a0747007e814cc0f3604eb00c581a7c179e03a1000f805ac00f20161003780714060503bd836281cbc185a0747007e81bc40a660675001981e6c06b2035f0376806f416ae01e900ed80e84090e0b77058c818ac02c103a1834f802d400d1035f8275836040a620457016140d660e5e0c2d03a3803f40de2079b02508129406b20bab037640d660de20533033a800cc0fb6072f061681e6c085e028f01ac8121c064a018b0150817ec0bd2095a81acc1a7c016a035880c5c19d4051e042f029981f6c0f36048701928061c180e02a1008d81b9c050a028300c5830da06b306f10275812940d8a069f05e7801a4003e01db003c835dc0637006f0181c0d840a59006d8397830b40e8e00fd0378814cc0f8e07cd03cd8312c02e2006d013b807ac093e04a102528334c1a9a016103768071409d6028f02968107c058603fd042e833fc1a1a0d37006cc21ac0a41006d8397830b4189601e500b881d1c01fa06f1029981f1c0f9a079b05958074c03aa06ed00e2813ac051e052d029880b0c093e04a102528334c02ca041f05bd80ff40dd60d0d00d88328c0dcd000f8397830b401fa06f1029981d540ff607fd001981f24104a07cb041082d34105607c703cd81b540162000f006c8128c00da082b03aa81cbc185a03030376806f4001a0bbc8181c1bc40946053303e4820940f96082105a681ff40ff6072f061681f341b02035b05d08115c0a620933073580974099e04d302438095e0d3e01cf83c882a8a01b306d5005881cbc185a07470378814cc0066079b0362800ac04ae0277006c82504099e0b77035982f640926069f060581b9a01b3027703e381cbc185a06c5001580c0c0e8e00fd0378814cc0f3604a1006c8121c173608c900c381b9c092a011b035981e040e8201ce806cc1bc4094a04a1036281cbc185a0747007e814cc0f9a079b034f82f3c00d2016b003c8047402c20ae7008d8071401b201870186c14b409020964812bc1f1c0e5e0c2d036a81b14005603030058803f40de20533001981e6c0082030d02c38121c00d2025d00ed8095a061b07cd03e381cbc185a06d50362800ac0de2049f01608129401620747007e814cc006607db03cd8010402360c3d01868061c0f0e031b02f48227c055e02ab067f81acc04a2023701298367c04c20a4101a0c013c00e5031b8362800ac0e8e00fd034f801a4189200a1803c828dc01420ae68186c1bc40f9a0487024081a7c179e0cff0492808dc04a1000f836a802c40e5e0c2d007e81bc40a6607c903e582d340f8e079b0625809a403ca000f02518095c00db02770267801b40922048d017fc16441b010257812a80754048e012180e2814c2001f0121008e805c40daa00b10397830b40e8e06f1029981f1c0d8a002b051d800340dda0041013b8003c00d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc2d03cd8226408ba022901f381bac0212011701348079404a60933011c806a2000f00b1000381bb402060c2b01adc00340b590007801581bbc0f0e07450374802c417c2068d037281bc40f360899022e80f9c02120117013480794044e0a3b06158095404a60d8700e98075412a600070120808d40f3a02ad85378071a01af00b105f081bc40eaa07fb03fe800cc1056079b006b835040dd900d783cd81f1c0e5e0c2d037881d540ff607fd0019802c417c203a7041581fcc0fb600d70129824cc046e0239037580a0c035201db00f2808c400ea0c4b015682b320353042b0141820ac0eaa07cb03e48074c1aee091905e28103c06b603f305d04035e0e5e0c2d007e81bbc0f36025d0134809c404e6) (ReplayFast.packedGroup 0 0x6a60ff607fd001981fb40e5e))))
def a11 : List (Nat × Nat) := [(3,0x1f00f007703801a00c004702180fc07903401840b004e024810006e0350178080010007), (7,0xfd07c03c40fc07c03c81840b004902000d4030008), (29,0xfd06e03401880c004601b4098040), (32,0x1fe0f706b832018e08003c81a00b005002480e0010007), (54,0xee06f034019e08e027012408e007), (65,0x7f83dc1ac0c806382dc10c046), (80,0x2520ae04301dc0dc04601b80c005e0290130038010007), (106,0x3f41f40f807803bc1c00d0060026411808503f01f00f2068030816009204001b80d4040008), (107,0x1fa0f807803b81800a104c82140fc079030816009e04902000dc06a008), (108,0x8003f41f40ec07483941b807c), (144,0x10007f83e81ec0ee03f01840be04f), (154,0x2e00fd06e034019a0c406002301000710340140098040), (197,0x7e83e81e20ef06b83401920c005b82c015c08503f01e40e0068030816009e04902000d4030008), (212,0x3fc1fa0f8077035c19e0c0057828413208504001f80f206102c013809204001c00d4040008), (231,0x9402a00e206801c00dc052007), (299,0x12806002a00e206802000e006e007), (315,0x7a03701ae0d5062026410a054), (342,0xde03f01c80d4066032017c0b4056027010804401e), (383,0x8003fc1fa0ee07503901ae0af04f027010a07e), (385,0x8003fc1f40f606f02dc0fc03f), (390,0x8003fc1f40f107783a41bc0d706482f814407e), (397,0x25c10007f83e81ec0de05b82b80fc06e01800bc04c00e), (416,0x25c0ae03701b406002f016809801c00d), (428,0x7e83e81e20ef07003401920c005b82c015c08504001f80f206102c013c09204001a8080030008), (429,0xbc82180ae04601b80bc010007), (431,0x10007f83e81dc0d705b827010a07e), (457,0x5241fa0f8078038019c08003e01e40e206e03401840b0050027811808403701a808804000e), (464,0x12806002a00f206802000d405e007), (478,0x2900ee06f034019e0c804701a00b00500270124010007), (487,0x7983701b00d5062026410a054), (494,0x14907c02000f2068030815c070037), (510,0xee068033c18c08e030817c0ae04e), (511,0x54014009a03801a80bc05a0290100038010007), (526,0xb883380dc050027812808c00e), (538,0x2000ff07d03d81dc0cf05b827010a07e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x323062380cdc016201d306de81a6c179a06a9034c8077e0e820d0880e9c0c8c10520c47024f81f6c0a6e07cb03e481f3416aa07d5015782284054a0cf5021b80a241b4d00b1819c80d340a6e07cb03e480354169a0377048f4014e0946049f00fa838e40fb607c703e68014c016201390196822e40582002d00bec00c40d850139834d81a7400560e4a805bc20a4065a08c28058c014c0e8e04bd02528128c109e0857042c807d40ffe07f703f88000c1c7207cb03e481e6c016200d505a6802da01ab082901aa83452016f04a50251807c403ee0829071c81f6c0a6e0003013c802cc0f9a079b005b813b409be0cff006a8246418be027100f28096418de023901cf8147c08f20381006bc1f54120900d5829b836dc03e601f500fb820a40f8e051b029080e04066e04d9046181a641b7a069b034e82cdc0d4d00b783a3803f403ea0829029b81e6c016a01e900f28058418de01c5029680dec06e608c305a2836f401da06a6805ac14dc04f20779062f835dc1232052d01b98146a0163082903ed81d9c0672027f0153824141232032d062f81a6c0d3a0bcd00ef802560196008b8015801ba00a704bd02518127c093a084f042b821640ffe053706db807c403de01f503fb81fc410520e3903ed8000c04f2077903e381f2c0f92072f03e681e6c198a0d9500038003c000a032d05aa822e40faa02ab015780b04054a029d067f8171c086e07ad014b836241c3e0355040c8077403da004f067a814b4048a09808027c1bdc0d9e07850739400160cae00048007c20a41c7207cb03e48003c0a4a052305fd82d32001f0e3903e381f240f960cc5029b8000c04f200b303cd8003c18be027100278014c04b204ed02968115c18c20055828d82d1408950053829b808dc04720e6507268147a009f082903ed809e40ef2079b01bd80dcc120a0b45028f80a141cca0239053c4003e0a6e091900d88146c1c9a0e648003c20a40fb6079b03b380ce404fe0e41015383994123202370076823640eb200050196838ba000b07c703e581f240f9a038b031f82aa200070e3903e581f240f9a00030378819d40fb6000503aa81fb40fe607fb03fe820941042082b05a6800cc001e00d7009c81ba401aa000701ae8013c016a00b7005881a7c172e02b7015780b3c05ea0e37058380fac1742088104238014619f2031c8027c1bc40dd20179037680d7417c2003303cd8013c133201ad034f8097403b60bed049b813bc1789004f837781cbc185a074503c380e9a000f0e390001819d4000a075503f981ff4104a0821041581bc40ff6003300078035c0fda07c903e582d34027200d5037481bbc17c207db063482714138e072f061681a340dca07c703e681e6c0d8a074503c38001c04a206ed008180e9c016a00b7004a8074c1616011b061e80a8408b2093705d080b0c04e201e10118829140ed6025b010c8254c09de023f011d829d4028607af021a81b9c11620a710534826441cee03c901dd8144c0a160201007b809d407b6005500288013c00a60cfd04e180b74144208ad05118234c05fa02f905128273401160a2704e5805f413920a2b051440a860d3e06e9033a81bc407ce03ab01d68256c059e02a1018880f8e062e0bc480e9c1bbc17c206f1013480794044e09bf012d8074c126e021902778051407730bc5053a81b9c0753091d016140e9e0e5e0c2d008181bbc17c2068d037281e6c04d60b0b008d830f4074e027101188291404a60219011b829d40286058b037540e9e0dd206ef05f081e6c03a60937048c80f9c075603a5012982b4c14820a7500a2822c2074b0237011c81bac058b02830204409ae04d201e50113826fc04aa025305898074c03aa021904a9808fc046e0235048c81e740ede014500dbc29b4036d0251837781e1c0e5e0c2d03a281ba40de2079b044c813ac08ba0ca105e280f9c0586010901dc8045c0dce01e50113826fc035301d300b4c0514043100d5837481bbc17c207c903e581bc4169a0647032f828740e5e0c2d034681b940f9a079b006a812c40d8a074503c382fa40462022705258074c03aa091903ce81dbc13f6016903768040c037e011b04ff830f4027e0a01037381c74079603b900cfc2754033309ef04ed8279413c20ce680b4c1cbc185a06e90378812c40d8a079b03c382fa4043e03a1019282464044e027301f7813ac051e019f004a8096c0332016902178229202d306f1027581ba40f3604b1036281e1c17d20227011881cbc185a074501f78045c022a0107039d80424187a013f020f82dec0dce016903754067e0e5e0c2d012a8094c03320237011c81bac05060c0f0664404e617c206f1001981e6c0272019f03628266406ba069f00d6802d404ba01db012a8075409de01c505e24067e0e5e0c2d007e81bbc0de2079b03c3837d41bc20231011382d5c03a601d506258046c0dda091900e2810bc187a013f027580a3c084606e705e280f2c10c202c2809cc1cbc185a00fd037782f840de2079b006a8082c033e035d0258812ac095e0c3b00de81bb409d6028f009c802d4016e09a7034f404e60e5e0c2d007e81bbc0f360be1061d806f40dda01c503a381f1c0352042f021080ea404a202530135809c404e6016500e98321412320a75009c822c204a306ef03ed81f34046e023903758094405060acd066b8307c056602af022281acc0d3e0de50373406a60dda00fd06258334c04d20b7b017b8094a033f06ef010581cbc185a00fd03cd81b140f0e0df506f0808c4044e0b5700e9807541896011b037682464038a042f061e804fc09d6028f021081b9c116203e301d28123c097100d780018003c17c20e390378819d4000a075503fd81ff4006607c9041281f2c10420b4d041581fcc0fda07db0397830b40f8e07cd03cd81b54016200d5006b81ba4000e06c500d481bb402060c2b00068090c04ba02690137809c4052e019f003a82c2c023601d3049b805ec187a091901f380fa40dd603ab01d180a0c159a0b3d015080abc058a022985dd8335a035306e9037881d540351) (ReplayFast.packedGroup 3 0x5c25cc10ae085906db807d40fee082903ed809e40ef207c703e581f240f9a0cc500028001c065a0b5503ea80a9405420b4d000580b76069a05c48150c14dc06aa081901c6809d60a0a052a8005c07d4000a032d03ed822e4105207c703e581f24169a029702e38002c13820333012dc2a2c0c89000b80fa80cb40fb608b9029b81f1c0f9a02c1043d814bc068e000a8128c07dc03e607ff029b81344092e0973042c836dc03ea07f70414809e40ef207cd03cd839ac04760dbd000281a640e8e078b03a0836fc148a06a7062f835dc1c3e0283072e806d4054e0e8c811dc20a40fb6032d00f0c035c16a90053842b8216403ea07ff03f8820a40a6e0003013c81de41c72079b0251812f400a6))
def a12 : List (Nat × Nat) := [(1,0x7e83e00fc07c03c81840b004902000d4030008), (2,0x540214050006), (3,0x7e83e01c00c8060827413208c04282000f206102c01340920350140080030006), (5,0x8003fc1fa0f807883b81da0ea07403901ac0d106082c013208503f01e40e0069030816009204101a8060010006), (7,0x3fc1fa0f807783b01c00d7066032818209c04c82380fc07c03c81840b004901a8060010006), (39,0x12c06b02b815807203301900ac04d02080d400c004), (40,0x1fe0ea07202f81700b70590298144036), (41,0x3fc1fa0f807883bc1a20c104c81f80f807903481840b004f02480d4030008), (42,0x4001fa0fa07603801b40cc05e02700f805c), (69,0x12e05701b807c03701800bc01c007), (74,0x12e05701b808203701800bc01c007), (88,0x1fe0fd06b830417a0b704c823810a07e), (90,0xb003fc1fa0fa07b03b01c00d706081f80f807903081600a0041), (91,0x30416c0b005702a413c09904280a0030007), (106,0x1fe0d7060827c13208e), (107,0x6b82e014a0a004c822010a018), (156,0x6b02d815c0a804301e40c204f02480a0010007), (180,0x2e00f004001c40d005d028013406000d), (190,0x16c0ae05380b804e007), (204,0xc460da0600168084040), (207,0xbf60da0600168084040), (212,0x2e0160078038010007103401840b005002680c004000d), (219,0xdc03e01c80d406603201740b4054026010804401c), (233,0xff07e83e01e20ef07603801ac0c806082dc1600a904c82140f80790348160092018), (239,0xe004001840b0057028013c09a03001780b4040008), (240,0x6b82e01600a9050026411008503c81a4092018), (276,0x1e40e6072032c1600af053028811c02e), (285,0x1ae0c105802a413208503c81a4092018), (296,0x3fc1fa0f1077035c1a20c104c82140fc07903481840b004f0248104030008), (301,0xd605d02d814e09e04e025c10a006), (309,0x2920fd07c03c01c008003e01e40e206803081600ae05002100e006a030011008001c008), (314,0x10007f83f41dc0ed06f02f817a07e), (336,0x3fc1fa0ee07683041700b0050027c12e07e), (354,0x7a03701b00d5062026410a054), (366,0x2000ff07d03b81d40e406082dc14407e), (466,0x1b80d8062030013208503c81d4080035), (468,0x3fc1fa0ec067833417e0b704e023010a04c), (476,0x3fc1fa0f6077037819e0c005b827011808503f01b4098040), (497,0xff07e83b81bc0be05b829c12e07e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x197018e8002c0fee0829029b81f2c0f92079b01bd80e041b0204fb05a681d9c04fe02a70224829f40896039e80cbc0a4c00160829071c81f6c0006044f048280a0c032e0853042680ebe0e0e0db9037e4065e1c72000300058003c05260197022781f6c10520905014181f240fe200d503e5809fc169a03af03ea81ffc0a6e0279005981e6c08e60373019b802c4123e04570296824cc04ba0269013980ecc0f1e05df02f28045c0436073b060981afa076707ff04148230c096203b28239c1f240f960b4d0414814dc04f20c4701c68037406a608d7046181e3c0bca047105c182a0c11d2071104628317a08e30261013982b9c08d7021b036840ebe0fe200d50414814dc04f200b303e581f24075e078f023580dcc066e00b1048f8115c0a5a04ed04998312404ba0e028235c1ffc188e04208227c065c0526000f03f880354001607ff0414814dc000602790059838e40f9607c903cd80cb40646037b01c0810841c820b4d05a2829d4089e078f01e18109408c302190139808c417060e1f028e4109604f206e106398008c0849044f835281aac0d3a03d503c981d7a084307ff013c81e6c075e078f01e181c1c0e2206dd01c982fa20787027901e140ebe0d4a06a70424836e40d45019781498003c0fe200d5000581fdc10520e3903ed8000c04f200b303cd8266c0f260197030f811cc085a085302278086c073e027304a8824cc0841019784cd81e4c0fe200d5041481f6c04f20779039781e6c075e0905014180e7c1cca0851042482a0c0dea06630134809c404e6011700ea8086c0f6a060500cb839ba075f099b03c9820a40a6e0279005981f1c0f9607c903cd80cb40702000505058315c132a0019022c83314073e03af014182dc2075f03af01f8803c4124e0be8822cc1ffc10920451847281ae20527000f03f880354001607f70414838e40fb605370001809e40166079b014980c74087a044b0308811cc085a044f062582a2404d20a83049981b741d1a0421013f82f5a0897031d041481f6c0a6e0279005981f2c0f92044b048280a0404fe0b4d06c080dcc11ae0943022b83a3412660271062f8246411d2051b011c821b409b9044b8414814dc04f207cb03e480cb40646037b01c083604169a0767013f80a9c12320c5f01388076c150606dd063981a9a087b027903bc81e6c1336039f073281e4c10a208530541809a404e20273008b8108e131601d48149c003c0fe200d5000581fdc10520e3903ed8000c04f200b303cd80eac01fa029303088187c08e6042d02278045c04d202270541824cc08420951048a81c4208430829029b81f2c0f92037b01c0814b4169a041b83b382e9205270e3900018002c001e03ab03f8803540ffe082903ed81f2c0f920293048281f540506027f05a68106c01620c46820dc03f407b2027903cd80fbc0766078f02ef81794022e040f81348089c1506021b038840ece0ffe082903ed814dc0f9607c9046182c4406a604af01d980e34091603f1048f821a410d603f3821e8148207df07ff013c802cc0f36013703c780eb407d3023706dc82a0c124a03e9012e8008c066e0e028149c38e40006000b000780eac0ffe027903cd80cb406460381009b80a4c050603c981d680f0e1b7203e88149c000c0016000f071c80eac065a0323009b81e3c0702032903f8803540ffe07f7041481f6c0a6e027903e381f2c0f92079b01e180f24169a03e901d68220c168a0293053a80fac0e0606d905978086207d707cd024d832bc09320019015a40fa60f1e00b3011b82a0c124a025d00118315c132a06d9000c80f6e11ca06b081e4c09e40ece0e41015380eb412320c6a81e1c000c0016000f071c80eac065a0323009b80e0406f603d903f88035410520537013c81f2c0f92079b06dc80eb41106042b072082d34168a03c301f880ebc188603bb820d8105c0a5903ad83c781c440dba020b010d80e4e043e0c72809bc1d1c01fa072b039680f6404f2077903cd81aac0d3a0793010580e4c04360c4b008d808ac1496085100b2804dc0d4503ab813c81e6c1336079301058086c04e60231011382e0c15060e6501418387c183e03a781ce80e440229000f83f88035400160829071c81f6c0a6e000303e581f24109e000f064c836e40e0e0283018e82414097a038105034003e10ae0855042c81fc401aa000b03fb820a40a6e0003013c802cc0ef20e3903cd8003c063a039f0625809a403ca0a8304998317c1aee06ff048c806d41d1a033905d240e7e0f8e07cb03e4833141b720e64818ec20a40fb6053703e581f2405060e5d04828390406f608228007c215c10b207f1006a8002c0a6e0003013c802cc1c7207cb03e481e6c097a000f0625809a403ca0b8304998317c016a09190188c13e4123e05188007c12f4093a084f042a82164001607f104148000c1c7207c703e581f24198a0db906ca83994001e0e4d07204002e0ffe0829071c81f6c0a6e0003013c81de40f8e079b00fb807d403e6000b06ee8266c065a0b550167808ec0faa02ab038a80a94053a06bf00818004408ea002d002981c2c05420c47018b80ce405fb0e87074640a860e2a099b0414814dc0dc202f901218200c06aa04630746814ac10f60251827a813ca00a7071503a3806f416ae097f051a8090c057e06e08016c1e2c0ef2005303858212409620703036881d040e8a002d05264014e0ef203d903a3806f416ae01e9051a8175402c1000b80f9807d403ee07ff0414838e40fb60537000181f34109e0053035280cb416aa023b03ea80abc054a01d302688002c091a02a1018880be203a707ff0427807d40d4a023b019681f6c11720857042c81f1c0f9a049f0251812f40d9601d304bb81b6a00a701f300fb81ffc105205370001838e40f9a0053026881244091a0251000580bf40646031181a68311c19f20b2c817ec07dc03e605370268820a40fb607c7017a80cb416aa07d5015280a8405f307db015281f1c0f960bd7075540bd603ea069d07278392a001701f700f981ffc0a6e04d10246812440015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa83012e8265c132a0019022c40ece109e04a3036d81c240d960dd1047340a9e065a000503c780e040652032303fb81f6c0a6e0279005981de40f8e07cb03e481cbc0f360197014180a4c1336020b010d809cc0462021f01138386c17060e1d070f8265c14320519000c8286c07d6027b056682cc401e201148149c1e3c0ef2079b042c8215c094604a5059581b3c0dbe0a7703a480074019608fc80cbc10f410aa039e8007c002c0fee07f10414838e40fb605370001809e4016607cb03e481e6c01aa000f01498065c063a02a70482809fc169a0d8101b98235c08ae05310499809a404e603b302258184410a6084d03ad81bf20767027903cd8266c073e0793061a835a2054f0e39000181fc401aa) (ReplayFast.packedGroup 1 0x45981ce8045208af021b05f48113e096a020d810681b2a0893027905a28147414ea08e3070f410f6000a0279005980e7c1cca))))
def a13 : List (Nat × Nat) := [(5,0x7f83f41f00d106082640fc07c03c81a40c205802480d4030008), (7,0x7f83f41f00d7068830413207e03e01e40c205802480d4030008), (22,0x7f83c01de0e0068830414e08604001c00c205802b814008c0410168058010007), (41,0x1e00e006b02a414e08604001e40e006102c014009e0460100058010007), (155,0x7e83e01e00ef070034416c0a803e01e40d006102c013c09204101a80a0010007), (203,0x3e01a80d106082140f2068030816009e04902080d4010006), (233,0x7f83f41f00f1077834418209904281f00f206902c0138092018), (262,0x1de0ce05701c40de04e), (296,0xff07e83ec1f00f7073035816c076), (329,0x7f83c41de0d606882d815008003401840b004f0248104052008), (336,0x1fe0fd07c03c01dc0d606783041700b6053826412808503f01e40e0018), (339,0xff07e83e01de0d6068830417209904281f00f2068030816009e04902080d4010006), (378,0x3fc1fa0f106b030416c0a804301e40d20610278124010007), (380,0x1ac0b805b028013c09904a0214030007), (382,0x4001fe0fd07b03b819e0c105e827010a07e), (392,0x8003fc1fa0fb07a03b01b80c104f024811407c), (398,0x7f83f41dc0d706a830413c09904281f8082018), (457,0x5c415006802080dc052007), (463,0x1f00d4066030410a07903401840b004902080d4010006), (467,0x14806a831410a06802c0140092008), (469,0xfd07c03c01de0d704c82140f2068030816009e04902080d4010006), (470,0xf0077835016c0a804001a00a80500278104052007), (471,0x1f00d4067033018207903401840b004e024810406a008), (473,0x7f83e01e20ef06b034416c0a804001e40d00580270104052008), (477,0x8003fc1f40d706982f812e07e), (481,0x1fa0f806082f016c0b005401e40d006102c015409204101a80a4010007), (484,0x3f41f00f007783501820bc05b02c015008003c81a00c2058028013c09204101a80a4010007), (493,0x7e83341780b6058029006c02c), (500,0x7e83e01820b605802a010007903401840b0055024810407003501800a4010007), (501,0x3f41da0d506682d0150094044021406a029), (503,0xfd07c03c01de0e006a03441820b605401f00f2068030816009e04902080d4010007), (505,0x8003f41f40f4076036c19a07c), (519,0x14907c03c01a808003c81b80d0058028010406a030), (525,0x3701780a004e8264118085), (528,0xff07e83e01e00ef06a03441820bc05b02a00f2068030816009c04902080d4010007), (529,0x2e0160078038010007103401840b0050027811c060020), (530,0x7f83f41f00f006082f816c0a804c82140fc07903801a00c205802a01240820380148060010007), (542,0x3f41f00d406883041780a804281e40e2068030816009c04902080d4010006), (548,0x8003f41f40f4078035417807c03c81c40d006102c0140082030), (549,0x1fe0fd07c03b81c00d7060827813208c04281f80f807903401840b005002080d4030007), (551,0x1fe0ef06701c40de04e), (552,0x7e833819a0bc058029009c02c), (555,0x2e00ff07803bc100071034014009c030), (556,0x2900d5064031410a06802c0140092008), (560,0x4001fa0fa07c03c01aa0bc04001f00f207103601a00c2058028010406a030), (565,0x17007802b810006e034014006002e), (568,0x5e41e00ae04001b80d005001f00c0052007), (569,0x1fe0fd07c03c01de0e006a03041780b805802a413c09c04c82140f807903401840b005002080d4030007)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d807d814dc0f360b2b008b811b404d20e8d029ec091404a902ef871c8000c0016000f009b80314065a032301c080a3408ce028301bd80ca40fee07db029b809e40166077903cd81c54155e06a9029a81c041bca06bd029e80bbc0c3603d707468091c04aa08cf01348056c022d053d83c981f6c04f2079b056682b0404ba01db010f80fc604aa0e2b010d40bbe0ffe07f1029b809e40f3603f1023683a340a560247027a809541ab6025d0134821ec14ee01170177836620a6b0445065780fac00320519062b8145e04ba0b828146c1ffc04f2077903cd8065c07de072d0395803f40e8e079301468059e0a2e0b2b030d8059a0a2f0793013c802cc0ef2079b03088214404d60b57008d809c404620a45059f8144e0286021880b3c06f40e8e00fd013c81de40f360c4b0595809a402e201e504df8214c167e013b80b3804ec18f5028d838780f0c0d5100c583ff81fc4105207db029b809e40166077903e581f240f360859042b8213c1b960db90146803140e1207070141824d408ce051301a68145605120b4d0297814ac09de01c180e08233a0a2707070384814dc04f2077903e381f2c0f3606db01218239c002608cf0134809c4052e01c1008b804541c3e080901aa814ac031a039d01c6813d40a020dee8062c36e4105207db029b809e40166077903e581f240f360b2b0387824d408ce00c501a680a24169a052f0295813bc0a1b01c50467403161b72027903cd81de41656070f023381f6c105209350141814dc016606df006280be40eb60819013483a3409e70247012a4031604f2079b03bc82cac0dbe0db903878119c0fb600b3006280f64048e02550467809a404e20117008a8317c02b2013f059d829040f1606bc8233c20a406720e4081ecc1f6c10520935029b83a34038a081903988202c08cd00c5813c81e6c0ef20b2b03328193c0d2606f7005981cbc0d52078f00a08075418be01bb00e1806d4129e00b900628038401c603d5874883802051b0279005980cb40646028d038481a940db6078f047380aa604ba0e9106dd40a360702032d06dc820a404f2077903e681e6c165606f7055781a4c0c9e0665065c81c3c0d5209dd072081c7c13a20a0301468312c054f011d063940a3606f603230196820a404f200b303bc81f1c0f9607c9039781e6c14320a1b00a08075418be01bb00e28070c036a0bc5047b80aa4129e024701468031400f6029385d4809520283078f005981cbc03b60e9106e2404de001e000b03ff81fc410520e3903ed814dc00060279005981de40f9607c903cd80a9c026e0141014980d34188e033901ec824d412a2033d0144811d4169a03d503c980f3408ae07090139808c4044e092f012a41316032a011681eac266c0e16071501ea82c2c0a5a0269025ec13bc04a903d983f8809e40166079b010581e4c079a0457038380f4e04e60a828149c20a40fb60279005981de40e5e079b0149825440762047501d981e4c08ae027301188089c1c360255070e8075418be0e19008b804540f720195038481a4c109204b101e982cfc0d9e013f052581d14125503b384cd81c54168206e081cac09a411cd0293813c802cc0f36020b03c9813cc08ad020b838881c2c1b720bbe80a0c04dc0ffe082903ed809e40166077903e68216410ae084f06e58128c098a04bd0384836e40d96070703c2824d4084203b3036d8375c11ce00cb0061825a2026f07ff041481f6c04f2077903cd80a4c026e014106238030c066e0395010582544067a050c8105c1d1c01fa03d9013c81e6c0a1e079301058086c04e6022b0541822ea0a2301bd03874143e04f2071106dc82a0c0e0605098134821441895039580a080f64105207db013c802cc0ef2072f03cd8065c1336028304a880cf40f26020b023a80fc404360b2b065780e5404e6022101138386c0dee0693033281af405620a8301298045413560add011a803da0283082903ed809e40ef2079b00a08142412a203b10286c11d418960b2b011381c540f26050b81058086a0a130279005981e6c07de079301058086c09e702730541812e604aa0499838781066048606dc81f7c09e40dc20711038a8090c001a041905414050607b2082903ed809e401660779039781e6c032e099b04a881e4c0416021b01d8811d404e6023101138386c07e20b2b05418094c1c3a0c5f070c80454072a0693011a826ac028200f6809bc0a4c07b207ff041481f6c04f200b303bc81e6c026e0c47019b80fbc093204ab04a880cf408ea0c4b0595804741c0104ab83c7802cc0936020b010d809cc043e0a830254c26540d75049b805981c440d7e0abd054140fbe0f360005035581aa401fa074703c98082c043601bd0457404de07b2082903ed809e40166077903cd804dc093203ef0141825440762047501f88312c16560caf008e810f40e2903ef83a380f6404f2079b01f780eb40c22061f0429836e41a9a0700824cc1e3c07b2082903ed809e40166079b00cb8266c05060951010580ec408ea021b01f88087c195e043d800c8265a026f0137000240a4e0ffe082903ed809e40166077903e681e6c10b2085706e58128c098a04bd0595836e40d9e070f03c281d24126a0421036f8032c05260dd7006180cdc01c20bf3035e40a4e0f36085703bc82164165602930354410861052053703e581f240f9a0c47014480ce41b5502a780078002c0ffe07f7071c81f6c00060279005981e6c065a032301bd80e04054e043d01d9810840932078f01e18109408ae021f01138265c16020019039d82b34022d0499835281aac0d52084b03c98115c091f0227058540ece109e03b30352410f61c72000300058003c054e038101bd80c8c065a07ff013c802cc0f8e079b01ec803f40e8e043d009b81e3c0786042501058086c0456021f00b0831cc037a06de809bc1d1c07b206ab009b81aa40416061106a6410f604f204a30149804e2054f0381019180cb40fee07db013c802cc0e5e079b000281e3c054e03b304cd810f405060457010f8089c132e0019013d82b3408b1) (ReplayFast.packedGroup 3 0x77903cd8065c0a1e02ef03c980f34037a046d030880ec4119e029f027780f5e05120b9280b3c0a341c72000300058003c026e00c5041481f6c0a6e0279005981de40f36016704a88119c0762047501d9811b40f2606df02a08091c1d1a03d701ec415060f3602550467809a404e6098c81ecc119c0fb60829049a80a0c0a6e03d907468206405f1053f8354814260032003881f7c0974023a021f012a8094c1b0e0c4b04a9827f202cf027903bc81e6c032e03ef039681cac01fa074703c98059c05df02790387836e415060509038040a361c72000300058003c026e00c503fb81f6c04f200b303bc81e6c065a032301c080a3408ce02ef00de811b40c220acd05ab8233c0b9e01db01218315c0d39))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7cb03e480a3402ce034d062380ce4032e093504a880cf405120475023682d340e2a052f03c9813bc0a81019783ff820a4188e033901a6803140fe207db029b809e40166) (ReplayFast.packedGroup 0 0xb3c02cc0ef2))))
def a14 : List (Nat × Nat) := [(98,0x7f83f41f00f107703581a20c104c82140fc07903401840b004902080d4030008), (155,0x7f83f41f00ef068830413207e03e01e40c205802480d4030008), (157,0x2c014e06702000c205e02c014009e04d023010401c00d), (160,0x5841fe0fd07c03c419c0c806082a010a08003f01e40d005802801240820350148080010006), (179,0x4001fe0fd07c03c01dc0d606883041600a004c822010a08003f01f00f2068030816009e04902080d4030008), (224,0xf8070037c10007903b01a00c205802b8140070020), (261,0x3e01e00d406883040f207003401840b004e024810406a008), (329,0x7c02d810007903b01a00b003e01c00dc064016), (339,0x52415006802080dc052007), (340,0x2f20fd07883381820a804281a009c03801a80c0052008), (458,0x14907c02000f206802c015c082037), (473,0x1f00f006b032016c08504001e40e006802c0140092041), (489,0x17107c02000f206802c0154082035), (490,0x2500fd07883581820a804281a00ac03801a80c0052008), (491,0x10007f83d81dc0e006b033817c0b704c825c0fc05e), (503,0x12907c03c019008003c81c40d0058028013c09204201c00dc06a0300110048014004), (504,0x2f01700b003fc1fa0f807803241820be04001f80f207103401840b00500248104070030), (524,0x1a80b603c81dc0ae054), (528,0x1fe0fd07883bc1d80d506082e016e0b004c825c10a07c), (542,0x9402a014a07102480e006a029), (563,0x1fa0d50608274132085), (583,0xb883200d005802b8140092007), (588,0x1ac0d405b01e40ee054), (589,0x1f00f006a02b015008003c81c00d005802080d4052008), (596,0x2500d405602a00d005401c00d4052008), (597,0x7c03c01de0d405602a010007903401600a004f02080d4052008), (604,0x5e01f00d606a02d810007903401600a8038), (606,0x2f00ff07c03dc16e08003c81a00b0038), (610,0x2900c803b81a00be05802b8140092008), (633,0x17807c03dc1000790340160070037), (644,0x12805402940d003801a80c0052008), (645,0x17007803bc100071034014009e030), (646,0xf8070037c10007903b01a00c2058028013c070020), (648,0x1ac0d4030817c0a804f), (649,0x2e00f004001c40d0050026811406000d), (650,0x4001fe0fd07c03b81c00be05b8270132097049022810007e03c81a00c205802b8140070020), (651,0x12907c03d41000790340160082035), (666,0x10007e83e01aa0cd05e02d0150094044021410007c03c81a00b004902080d4052008), (670,0x17807c03dc10007903401600ae038), (671,0x2500d605402940d005601c00d4060008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb00598003c0202020b041481f6c0a6e07cb03e480f2404020905013f812ac0fde037d006a8208a0957078f029b809e40166077903cd8005c07d206dd0624831cc09da01db024dc35dc1d1903e983c7809e4016603e8800bc0fe404f200b307328005c0aaa033706d040fe604f2049b04cd80fe40e21020183c7809e40166077903cd80e0c06f6038102078005c078606dd0624831cc09da01db07124005e0f1e0279005981cbc0f36039f0732836e41506025d01398315c132a021904a9830d4003200170100823941bd1040f81c080e0c133603c3038840f2604f2079b035380bf40d560db9054181e4c0d460271013980eb60fc6038f01d5c30d40a1d020b841481f6c04f207cb03e481f340f3603ab01e4824140f9e07d50105820f4196602ed03c78177c0bca040f062540bb6107a07c703e682c4405a60871017680b041636017c8105c09e40f36020b025580eb4107203f9819b80f0a0793027903cd80cb40706038101e48082e0d4e02fd035582a0c0c260793045a404061c72000300598002c001e082903ed809e40f8e07cb03e481f3410820101048281f3c0faa0cb301fc8130c09aa05e702f08082c0a2b035307304135610820537058880b4c1baa047d06c080d4c154e05d301604130e1c720003013c8002c0166000f008081f6c1052090503ea81f2c0f92084103e681f3c196603f903eb814dc0f3604c3026a818840c2a061d028a8312c0896026901aa8117c0a8309330294414560c2a027903bc81e6c073e01410249818640a1f0d6b01e2413560a6e04c303c78210404f200b301058133c12820353024b8124c02fe0dc1037f4130e10820279035380bf41b720615023ac23cc0d4503f983a5821040fb6053703e381f240f9a049f02518128400fa027d07308117c07ee0b6b058840fde09860dd5004780ec609be052c8080c210404f200b3019680ca406f60381003e8082c0c2a0793030e80bf402020c4b01e180c5e023a030f855181b7205fb0005035380b3e18960265813482a0a0417053706c08210404f2077903e681e6c114e04cf04348124c19ea039f023d838a4032f01e50625401f6094604a505e6801f402fe06dd073281b3401960c73003cc01e415cd017f805982a0c1b42025d07484040604f2077903cd80e7c1cca014103f1835ac046e0db90475401f6000a06a7034e81a6c0e8e0a830065800ac156d000f841481f6c0a6e027903bc81f2c0f9207cd00fb807d403e60949003e80a0c08ce0101019180d34188e0cc3019e82284126a03330007810c405120291040682d3402fe01970385830fc1d0e01a1818b814b2032f09490577834dc0d4a07ad026b8138407ee04d50187822e202ff043b00f9807d403ee07c703e681e6c01f601bd05ab8079403da011900d080e7402fe03f902058135c1a6e0ddd04cd8014c187d010180fa807cc1292082903ed81f2c0f9207cd00548003c0202013706ee8266c0dc2032d05aa80034126a07d100b3c2dbc1965013780fa807cc129201f703ed81f1c0f9a0b7f05778127c094606a5036d81b2c065a0977045c40406001e01f500f98252404f20779009b8040416fd0137807d807d403e6094900fb820a40fb607c703cd83774133606e101968003412a202cf02188014a020301f500f982524105207db03e381f2c0f9207cd024f8128c01e6032d05aa822e4126a07d10160832cc0b8e0b6e8079c07d40f8e02f500024003e03ea000f0354402a6050601f500f98252403ee082903ed81f1c04760e7106ee800140d3a031d05778128c094a0bcd035281a6c01fa074700658390a00fb01f500f98252403ee082903ed814dc0f8e07cb03e481f3400fa032d05aa808ec055e02cf03e881f54196602a5014e81d2c102a00a9014b80d34188e0317015b80af404fa0cf50062c3a1c0a5900a982e581734086d007d80fa807cc129201f7029b81de40f360ddd06de800140d4e0db705bf82bbc115201b1007681a940e8e0bcd024b81254181a001383a081a62001f01f500f98252403ee082903ed81f1c0f9607c903e680cb416aa023b03e881f540e2a0cb3015282dfc15de04a303a581c9200170829071c81f6c0a6e0003013c802cc0ef207cb03e481e6c00160137007980a0c08ce020b000780c8c069a08a1049a811d40a29000f8105803cc02ce000b03fb820a41c7207db0001809e4001e084b01d882b340db6095102e78239c065a025d062b81a92001f020b071c803cc08ce028300b38000c0016000f009b803140a6e0279005981f1c0f9607c903cd80ecc002608490426802a404aa007d012280bf20153079b013480ebc014f0b0b0662401f60f260537013c802cc0f9607c905c1809540892024500cb4004e0f26082903ed802cc0e5e06f5032581a440cc606db01218239c04ca026901398045c022a0b0b04a98086c0432010103d78294c11260211003e8032c015200a7000e8004c000a032d01524082e1c7200f302338059c0006000b0007804dc018a07ff03f8820a404f200b303cd81c540e1207930424821341096070101d78082c0dbe0aaf01e68311a075f0793013c81e6c04d2027101398045412fa0c5e8105c09e401660255010580dcc0ed9020b83c9814dc04f200b303e581f241706025502248091c032f0b4d023183a3201e70167071c8000c0016000f009b803140ffe07f1041481f6c04f200b303bc81f2c0f9207cd03cd8082c0f26019701d7803cc06460c4701e68030c06720333037a8192c0d22066304f681c1c13c20db90541833b40dfa02670134809c410a600e10590810dc03aa0773050d80a7c05120ad881d7c212c10a203ae8079c09e408da0269010581cbc0f3600f3058582124073d046d854180f6611ce06dc8079c1e4c04f200b303bc81e6c0dea064b03488198c0e0e06db011b836e415060ad30133809a404e60a75008b8045416160953010d8040401e60a51052980844040202ef806580a36017600e080cbc1c240e1e084906dc81c0202cf0e3900018002c001e0137006281ffc105207db029b809e402cd) (ReplayFast.packedGroup 3 0x27901cf8399407920db9072a805fa0a93078f02518128402fe07068105c14dc0d4a020b025081f9c06e60d0682a2c21040a6e0279005980ca406f60381010581e3c079203e9036e81c1c1892045d0250810be09da052881e4c09e40f36039f073281f8c046e0db90541823ac0517027106b54082e04f2079b0353808dc1b720a830351809c40fc60d6b0475404061c72000300598002c001e082903ed809e40ef2079b00808082c0792032d048281f3c0fae027f02618150c1896061102178112c0516029e82a1c14dc04d201e504998126a09ab0e390001802cc0016000f03e381f340f36061102e88112c0fca02c08261c09e40f36039f04cd839940f260db90541809c404e603aa81e4c38e40006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x101071c8000c0166000b0007820a40fb60537013c81f2c0f9207cd02a282414050207cf013f832cc0416078f02a480f2407d206dd03838312408ba04ed074640f260f1e) (ReplayFast.packedGroup 0 0x54983cd80e7c1cca049306dc82a0c0a8b028b01e240a061082))))
def a15 : List (Nat × Nat) := [(5,0x3fc1fa0f8068830413207e03e01e40c205802480d4030008), (7,0xff07e83e01a00c104c82140fc07903481840b004902080e0030008), (9,0xac054013405000d), (11,0x1fe0fd07c03c01a80c105b02c015008503f01f00f2068030816009204101a80a4010006), (60,0x9482b80dc03e01800bc052007), (62,0x3fc1fa0f807883bc1a80c105b02a010a08003f01e40d0058027810406a008), (83,0xa4033019009204502180d005802b8140098049), (84,0x7f83f41ae0d506082d813208503f01e40d204902080e0030008), (98,0x4001fe0fd07d03d819e0c105f02f410a07e), (121,0x1fe0fd07883581820b605402140f2069030813c092008), (128,0x1fe0fd07c035c1a80c105b02640fc07c03c81840b004f02480d4030008), (155,0x7f83f41e20d006082d813208503c81a409c049), (179,0x6b03401820b605802881320970490230114016), (191,0x1fa0f8078830416c0ae054021410007903401600aa04101a80c0052008), (203,0x58419006802c013c092007), (208,0x10007f83e81bc0be05b829c12e07e), (256,0x3fc1fa0f807803b81ae0d406082e416c0a804281f80f807903401840b004902080d4052008), (261,0x7f83f41f00f106b83501a00c105a02a011e08503f01f00f2068030816009c04902080d4050008), (306,0x14907c02000f206802c0154082035), (320,0x3fc1fa0f8078835c1a80c105b02a013207e03e01e40c205802480d4030008), (325,0x17907e837419a07903081600a0041), (326,0x140040010407c03801a80c005a020), (359,0x7c032010007903401600aa04f024810406a007), (374,0x3bc1820b805b02a414808f0440214050007), (375,0x28008002080e006e03501800bc05a020), (382,0x1f00d406402a010a08003c81a00b004f024810406a028), (391,0x2500d405b02a00d005401c00c0052007), (395,0x2920d405b02a00d005401c00c0052007), (469,0x1700b003f41a00cd062023010007903881a00c20580280130082030), (470,0x1700b003f41a00cd064821410007903881a00c20580280130082030), (471,0x179078038019007903881a00c20580268124082008), (472,0x8003fc1f40f306f035c17c07e), (484,0x7f83f41f00f106a03401820b605a02a011008503f01f00f2068030816009204101a80a4010006), (492,0x5e01f00d405b02000f206802c015c0a8041), (500,0xfd07c030416c0b005401e40d006102c015409204101a80a4010007), (507,0x2000ff07e83c41de0e906f035c1a00be05802a414407e), (508,0x3f41f00f006a030416c0b005402140f207003401840b004902080d4052008), (519,0x3f41f00f006a03041720b605402140f207003401840b004902080d4052008), (535,0x8003fc1dc0de06b82f80fc077), (566,0x5e01f00d405b02000f206802c015c082035), (570,0x2000fd07883b81a00b005401c0098028), (589,0xb004001fe0fd07b03b81ae0c104e021410007e03081600a0020), (597,0x7f83f41f00f0077035c1a80c105b02c015009c04281f80f807903401840b004902080d4052008), (609,0x1fa0f807803501a00c4060823010a07903401840b004902080d4010006), (618,0x3fc1fa0f807703981ae0c906082d814e09904782300fc07c03c81840b004901a8060010007), (647,0x16007e83b01a00cd06202300f206102c0140098041), (650,0x1fe0ce06082fc11e085), (672,0x17808003fc1dc0de06b82f810007e03c81a00b0038), (673,0x14907f83f41dc0d7060827010a08003f01e40d006102c0140070020), (674,0x17907e83b01a00cd06202300f206102c0140098041), (676,0x3f41f00f106a03401880c1046021410007903401840b004902080d4010006)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27300b3805ec0bbe0262814fc1e4c0f1606be8131c09e415060db9041e81f6c0ef2079b013181d0c0fc607d1052082a1c053b074503644098e04f20a83013881e6c1b7202690139805ec0c220c5f048c81de403aa060f0131808dc06460829041e8311c067200c3064680d340fb60537005981f2c0f9207cd065980a7402060b57008d803e403020383004483a340a5602b1027382e14090a0cf4814ec1c540e020c350147c0e3c0789017b813c81e6c16160115038a81c0407320793014e4059e069a0537013c81de40f3604eb014782a1418e20d7705858045c022a0c5f02968042402f604f5027c83364083d001f841480c8c05a600b3000780df40fb60537013c81f2c0f9207cd03cd8156c02ce001f038780a140d76010305858046c01f2029e8169c20e4066e0c46814fc1c440f1e0279005983794132a06ff00ed8087c053b07e301d540a160e22078f005980474044e0c5704ca80864003206bb0140c29d4041707e1056f4007e0f1e0279005981de40f360237054180404124a025d013881844003e073304ca829040e86020b0137c20e41c0d020b8191820a4188e0cb3019b82ae416ae0e0080b3c1e3c069a03230059813ac051e0a8500808348c02ce011d063982c0400530029018c4059e0e22072706258045c022a0707062681174043e04570294404060f1e00b3011b82a0c01ef09250071c09a40047073b008b40056002e034d0191838e4000600b300058003c1052027903bc81e6c10820c47019b8008c002a0e3b0071803dc0e1e06bb0383806f40f1607470080818441b9e01d505b681bfa0203070703a381e2c1082053703bc81e6c16160d4d0595826fc094a062103a08133c092606fe807bc210404f2079b06dc82a0c04d2027101e481bf40e120dcf05854038e069a0323041482104188e0e3b00598003c0046033903ed814dc04f2077903e681e6c01620a850638824140fd607d703ea8038c0e0e0c4b00f28150c1aee027d01fb8179c162100e3813c81e6c1b720a830134809c418960c5f037e824640123049301e2400561c7200030005802cc001e0023000b80c8c10520841062380cdc069a07db029b809e40ef2079b000a804040122070f035d8265404ba01db008e809541616024503088075416ae060f03838025e094205288048c1e3c066e02790059808dc1b720a83049280974003e0995035b839540d5d0015871c8000c001600b300078008c0e5a072703948005c0646082904208311c066e00c3064681f6c04f20779039781e6c151200b1054282414085a074b03eb80a1402ce06a7035d81e3c132a001506008038c03b60097008e823d411de009104898317c03aa011503a0808d40f2a077303ce8296c01ed01678011809e40166079b011b82a0c04d20c4b008b8082c0e76078f04924008e04f2079b01cf839940fc60a83014081522002f0e390001802cc0016000f0414809e40f36002300b38005c107a037d0137836e41506029d0134809c404e6078f02ef8178c07660b0b008a8317c0432070101cc8246414ea0ac88137c09e40f8e079b038781b740e22046d00068090c020607930134809bc04e2027304c08046c022e05ad010c81c1c0c2206cd062f81fa4027a0ab5037f40a76065a082903ed809e40f360db90541809a404e2029f03f181f440f9e0701058880a74076a0b0a814fc0cb4107a082903ed81f2c0f9207cd065980f2c0fae07d5058880b4c10ee03e901da80a7c0b960b6e81f4c1e6c1616048b0380821a40a1d037d813c81e6c073e0e6503f182a0c098602818134803d4071e0114800bc09e40166055b03c78005c05020201813c802cc040203e8800bc09e401660e65000b808061072083306d04059e00460e390001802cc0016000f041481f6c0f9607c903e6821040402032d01be80fe40bbe05e3021b80a7c053a05c903e78059a07f307db013c81e6c081e070f036e811b4001a02430081809a404de0981008b80fe415c9040f83ed809e40f360db90541809a404e203c901fc82b941cc60b1c81fcc0cb41082082903ed81f1c0f9a03cb03ea82c4405a60b0f023e8045c1616073b038481fa4058103cb83ed80a94102a02f881e4c21040ef20c4b03088373c16ae070081bec210404f2079b01cf839940fc60dcf054181524066b026902a940806108202790059804040f1e020101f480a060e1e06dd0121831220403078f041481f6c04f20e6501e4805fc0652033504e04040604f2079b000281a9c0d520db905418040c0d46026901388046c092607e306b58045c01f203c48011c38e4000600b300058003c105207db029b809e40ef207cb03e481f340f360101014080804107a032d048281f3c0fae027f06598130c06fa05df02f18008c0a86044b01aa81f9c071a0d8103ad81bf40a0a03c3828380f120047078f03a5809e40f360383036e81c440e0e0023025881b34019608de81c1c09e40f360db90541809c404e60c5f022b824640e16070301ef80f2a06fb0e3903e581f24107a000b03e681f6c1052032d048281f3c1966027f03ea8000c0166000f029b809e40ef207c703cd82c4405a602ed043b813540a860117039d80b0406a6096704114080605020101071c8000c0166000b0007820a40fb60537013c81f2c0f92079b02ad81e3c0402090503e781f5c04fe04c301c181fbc1072083301be803540a8e0da105a681b740e0e045d03af40e0e0f1e027903cd80fe4095603e902af408060f1e027903cd80e0c0702020102078005c0786055f822b80e4c0db9055b813c81e6c0d4e06ab06dc82a0c0f2606a30134809c404e607e3061a8155e1ad6055581e282b2c0aa700f5008a40a061c72000300598002c001e082903ed814dc0f9607c903e681e6c108202810196824140f9e07d70659815240aa205e302f3809f4089608a701aa8137e1baa0d80813ec1d2c0f8e07c903e68128c0942008f0730809f409ea04df022fc117c0a59055183ed820a4065a090503ea821040a6e07cd05888375405da0d8102a6c0d5406a600b682a4c09e40a91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe390001802cc0016000f041481f6c0a6e027903bc81f2c0f92079b000b80c8c002a037d01698007c107a0c47019c80a7c02ce0711035d8098c0e1e00f9013480794044e0b83010c82ac414ea06ff03f1835ac078a052103eb8267c169900f98081820a4064602d3035d81c44053e072b0396809e40166072f03cd82c2c023600f900bd809c404620255012982c4c12a60ab1011f808d41651017b830880ce4069a0537013c81de40f9607c903cd8075416ae060f03838231c02f603cc8131c1c440672034d03ed814dc0f9607c903cd82a140162026303838312c044e050b02a14098e08ba08c700bdc1f9c16990167841480c8c05a6029f000f802cc001e037d03ed809e40f960db90541809a404e2) (ReplayFast.packedGroup 1 0x1f848280c74169a032d01bd80e04093e04a105a2800141cd60d0d0296820b41aee039100a04005e0f8e07cb03e483a22002b))))
def a16 : List (Nat × Nat) := [(10,0x3fc1fa0f806a030413207e03e01e40c205802480d4030008), (11,0x3f41e20d50680214098006), (15,0x2000ff07e83e01e20d706a83041440a004f0270132094049022811008504001f80f807903401840b005402801240820350100060010006), (17,0x14806401a00b0050024809c010007), (20,0xf605f02e016e09601b00a404e007), (72,0x7e83c41b80d0066831011804c), (75,0x8003fc1ec0f106f033c17c07e), (113,0x17906401a00b0050024809c010007), (123,0xbc83e01900a804001e40e806802c014009203801800a4010007), (128,0x3e01900a804001e40d005802a814009204101a80a4010007), (256,0x7e83e01820b605401e40d006102c015409204101a80a4010007), (261,0x3f41d80c1056829010a02c), (311,0x6082c405c02c), (318,0x10007f83f41e20ef06b83401600a904782140fc070), (320,0x3f41820ad05202140da02c), (322,0x14907e83c01a80c1054021410007903401500a004902080d4052008), (327,0x7603701a00cd064823010a04c), (334,0xcc057013001e007), (335,0x7802b0082031), (361,0x3fc1fa0c105c02dc15a0a0), (410,0x17906403140d005802a8140092008), (481,0xfd07d83b01a00cd06202f411804c), (485,0x1ac0b805b02801320940478214030007), (559,0x8003fc1f40f606b82f813e07e), (623,0x4001fe0fd07883b81d20d705f02a414407e), (678,0x3fc1820bf05b02c015209904280a0030007), (680,0x1fe0fd078835c1820b6054826411e08503f00a0030007), (681,0x14806403140d005802a8140092008), (682,0x2900ec06e034019a08c04281a00b00550280130092008), (683,0x2c014807e83b01a00cd04602140f206803081600aa0500260124082008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7303364007604f2079b06dc82a0c0cf20269013882154092607e302ab400561082000b031e838e40f8e07c903e5819540cee07cd0335833bc143e0a19029b8000c0ef2079b00fb807d403e60db7033682bbc0cf20afb04d0819ec0e82078b005d81d1c148a0a4904df800540cfa0e1f000e82e14055602af01588015c092e0d8902684007600160003031e838e40f8e07c903e5819540cee07cd0335833bc143e0a190420814dc1b6e067900fb807cc15de067b03cd81d1c0ef201f50336826840f1607410522826fc002a067d0059826ec04f200bb0070803740ce601d70065819c4185e04a304bc82ccc013e01d505ab807140cfe0e6b0746400560f3601b100768317c0c220c6e8005c14dc00060279005981de41c7207cb03e481e6c0fb6082900058003c002a028302338007400c6032301a68330c067a08a1049a80b4c08620289014f82d340652033301348079417060255070f807540a3a04ef019bc324c123d033381a6814dc04f200b303cd82c2c189607150384807e41d0e08c68194c0d340a6e027903e381f2c0f92079b04cd807e4123e043b012380454073a00c3013980ebc04320cc5053a839da048f0269011382e0c04320201853a81482018700b305c182a0c04aa040b02778217c0a590063800e838e4002a02830001802cc0016000f041481f6c04f2077903e581f240f9a079b01008018c0186083d01968254407960433065980ecc0e8607e103f181e4c048e026901138382415620b3e8123c045c161607350110c1af40e020159852582ac201870e3900018002c0166000f000a8007404020063041481f6c0186060d021980ca412a206ab01bd8109201870063023380a0c10520537013c802cc0f9607c903cd80ecc0f26015901c080cdc05f200c30134804741c09015983c9809e40f3601f905a680d1c0187011705858312c0212073b035481c24160207e7023180f9c043e04568031c119c105207db029b809e40166077903e381f2c0f9207cd03cd8266c0f2603290123820f4065a093504a8805040862038d006180cdc066600f903b4820541966074303f183314075e0e1d0704807f415620225011880884044e0e1b05258038403aa0c5f04868045c02b2079d00da8018c0f2e0a608194c1e4c0506082903ed814dc0f96079b01c8818340866017b04a88310c0876041501c08182c089204f5066d4091e13360793029b809e40f36032901c08091c068f026900f28089c17060e1f019cc30540431032983cd809e40546000504cd8119c105207db029b802cc0f8e07cb03e481f34126a095100a0810c4071a03370199803e4102a0cb303f1833141bca03af07044091e0f36011501ce8045c1c32000504cd81e4c050607db029b809e40166077903e381f2c0f92072f019480e04048e0535070f8331404e201db01188327401de0255012983874153e095303dc80c66046608928151c001410660ac705044091e000a099b023380a0c105207db029b809e4016607c703e581f240f36032901c0807e40a6a0b4d066283794048e03af014bc10c404c70453023b4091e0f2600b3039782e0c1c12051903f0829d404f60219011fc087c15810201800e838e4002a046701418000c0166000b0007820a40fb6053703e581f240f360e71048282d34065a037b01c0807e4133606ab01008109203f30b45053a809e40f26046080eec086400b3027305c1400761c720015023380a0c000600b300058003c105207db013c81de40f9607c903cd82104003a0323019e82284188e0935021880ccc0512080d021d8011408b6085f00ea809c403ca0b83054180454073a040a8022c1f2408ce07cb014482d34069a03230420814dc0f9a052b0296812740842001f8248833e2003b001f0420838e4002a02830001802cc0016000f041481f6c0a6e027903bc81f2c0f9207cd03cd80074008a032d049a8254405f203cb021980d5410320cb3073180e340e8607e103e8838ec00b2026900f2804741c120e1f03c58056c137e0b1100b3c1ccc1825005983ed81e6c1616075b03804011608ce027903cd801641c3e016700228183402f501678059809a4023a0dff03c7831cc1d220e02802cc09c402ce0dfe8022c14dc04f200b303bc81e6c16160c4b036f81aa40e12078f00b381284126e0c49001ac091c1d19001f871c8005408ce02830001802cc0016000f041481f6c0a6e027903bc81f2c0f9207cd03cd839c4120a031d05a680dec0702049f05a2839ac1a1a052d06bb809c403ca0a8301d3820b2003b0841071c8005408ce000300598002c001e082903ed814dc04f207cb03e481cbc0f9a079b000b8007c003a032d049a8254402820433021880e34066e0333071d803e4102a0819065981d0c0fa20035013480794023a0e09070f8056c1b1a0b10801ac14dc1082032d041480e34066e00c3013c802cc0ef2079b070c8045c022a0d8f007781e2c006a027100ee8327404aa025303dc808cc1bfa01f906d7801641b32004506ec400d60a6e08410196820a4071a03370061802cc1c3e0c5f009e8056c16220891073e800d400bb005d06094056e1baa048306c9814aa003b0db9013c802cc0f36000503c78059c1c3e017b000e809a4023a015a80bdc0a0c105207db03e381f2c07220433015181044167a05cb030580a5c10120cda800ec1e6c1c32027900028059c022e001d008a4059e0f1e00b301388076c02b70995074883822003b000503c78210408ce082903ed814dc04f200b303bc81cbc0f36001d049a82544086201d5062f804fc027a014101c680cdc06660dc7007c81a1c0c820e09032c81ac41b1e0769040a8097414820a7700ad8295a0283082903ed80d1c06aa00f9839881912003b039d03c7836e4050600b303cd80dec070200f9012e8265416020e9103588363c003a0e670012c009416f100f9870f809e401660b8302048146408620497024a8317c1c12013f06e34007e00060e3900598002c001e0015000b836e408ce0283041481f6c0a6e027903bc81f2c0f9207cd03cd839c4003d) (ReplayFast.packedGroup 3 0x28783e5819540cee07cd0335833bc143e0a19029b809e40166077903cd819b400c6078f06248097403b60617012182e0c1c3e01d5033f8307c0c1e042901438104c1d1a03f5072f40a260ce6063d03e381f240f960655033b81f340cd60cef050f828640512033281bdc18f40f8e07c903e5819540cee07cd0335833bc143e0a19013c802cc0ef20127013480794023a02550031826840f1600bb00708037401960e2701a3c128c0ce1033383398045c16160c4b039c804240e76067f033d81174094203e703f381fa40532067105bd8032c065304ed0496824ca0513063d03e381f240f960655033b81f340cd60cef050f8286410aa084f033c819ec0e8e0c4b008e8018c134201d783c58321a00c7))
def a17 : List (Nat × Nat) := [(5,0x1fe0fd07c030413207e03e01e40c205802480d4030008), (10,0x3fc1fa0f807883040fc07c03c81a40c205802480d4030008), (14,0x7e83e01e20c104c02140f206803081600aa04902080d4030008), (15,0x7f83f41ee0f107683a816e0a2), (18,0x78833c17c0af01b80b8052027), (26,0x8003fc1fa0ee06f030413808503f01e40ee037), (34,0x7f83f41e20de06a830416e09904b82140fc07c), (44,0x17107c03d41000790340160082035), (46,0x9681a007003501680a404c008), (49,0x9402a013006802080dc030007), (97,0x5e02000ff07d03e01b80db06a831017c0b704a02000fc0790340160082035), (124,0x6a82e81700b605002781380990440214030006), (160,0x3fc1aa0c105f82e016c09c04c8214030006), (172,0x7802000e2068028013406002d0100038018008), (173,0x10007f83f41e20e906f03701aa0be05482880fc07c), (179,0x12803400e006a02d014803c010007), (189,0x6e03581aa0c906082d813208502a0124082018), (235,0xa4814009a041016808001c008), (238,0xf807a83c010007903881b00d0058028010406a030), (252,0x8003f41f40f8078035417807c03c81c40d006102c0140082035), (256,0x4001fa0fa07a03700f806d), (272,0x1e00d606602b010007103401580a00300100038018008), (287,0x171056829410a06801c00c0052008), (291,0x14908003f41f40f8078037010007c03c81c40d0058028010406a030), (305,0x8003fc1c20dc06c034014009f), (323,0xff07e83e01e20e006a83401920c406082c0150098045021810a07e03c81c00d006102c015009204101b80d403000a), (324,0x14807f83f41e20d5064030416c09804282000f206802c014009204101c0080030008), (331,0x10007f83841b80d5068028013e099), (337,0x7e83e01e00c105b02c415008504001e40d005802800d4010006), (396,0x3c81d40d4066032010806a022009002800c004), (404,0xff07b835c16c08003c81a00b003e01c00dc04c016), (411,0x10007f83f41f40f606082f817a09e04902280fc05f), (412,0x17008003f41e80f006e02f010007c03881a00a0030), (419,0x1fe0f1077826005c018), (445,0x2920ff07e83e01e20c104c02140fc07903401840b005002080dc06a018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c703e481f2c0cd207cd037d81a5c13d20c4f0391833c414360a190341809e40166011705858045418960735039d81c5c0e1a00150427809c41482001d03a1818840c060c5f048c804fc012207048018c21040f1e078b03568189c0d81001d81308099c109e05390420829040e860cb303f481b4c0196006f00708129c017604cf024a81b02002b0683041481f6c04f20b83054181c4c0506039d04828307c065a0e1f03568076c0f1e0b008008c14e41082065303e381f240f96066903e681bec0d2e09e9062781c8c19e20a1b050c81a0c105207db00fb807d403e60db7062981ab40e0a032d011d82d541172071703ea80aac020602a50360800440f160741052680afc006206e28005c000c04f200b303cd8002c002a068100f981e4c003a034d010f804b404d201e5011380fc2025b000b071c8000c002a0681010f80eac0cfa0611000e80d340f2601f3031e81f1c0f9207cb032a819dc0f9a066b06778287c14320537013c81de40f36012d0138809cc03aa0c5f010c8086c0c1e0a750309814a409d6067f0081806f40236067b009e8212c1cee06788096c087c003a034d00018002c002a068103c9807cc1c7207cd033b819ac0f92063d03e581954143a09f9067881c8c0a6e0279005981e6c04aa0253030b808cc046a012d01188086c12a6061303d5404b60006021f030b838e400160015034080eac0cfa039103ee81844003a034d00f9818f40f8e07c903e5819540cee07cd0335833bc143e0a19029b809e40ef2079b070f807540c1e052d05e2808ac0cf604b10256819c419ea012d024280abc107a05df05c2408ae0f360279034081e4c03e60e2b010d808ac04820779007e81d1c0c12011b00b280eb4149606070641819e20483068103c9807cc04f2077903cd8212c10a2067b033c803f40e8e011b01d780eb2043f001d00018002c002a068103c9807cc1c7207cd033b819ac0f92063d03e581954143a09f9067881c8c0a6e0279005981e6c043e067d0120809a403ca0227012a8094c1c3e021b04a981ecc0466023506f58091a0483034d0340807cc0c7a07c703e481f2c0caa067703e6819ac19de0a1f050c814dc022e0b0b0625804240cfe067b0275805e408ba08c705bd819c409f204fb014a804b4127a091f041e8088e06420c46810fc07cc0c7a07c703e481f2c0caa067703e6819ac19de0a1f050c809e40f360a8301348045418960287033d400760006000b000a81a040f2601f3071c81f340cee066b03e4818f40f960655050e827e419e2072303e3833bc143e0a19029b809e40ef2079b033980a64003a061103ee80eac0cfa03b5010f8097404e202730031807541c3e0219010d820f4057205df0307829d40c26035501b6814a40a56009f028c82d3409b20cf5023f8139410f6067f0168806f40fa20ae9033d4087e076a0e3903cd8000c0a6e000b03e6819dc0cd607c9031e81f2c0caa0a1d04fc833c40e4600150340807cc0ce60299000e80eac0cfa039103c981f1c19de0a1f050c809e401660b83012a8094c1b0e08e70120808d40cfe0429054d82a6411ae021f00ed808c400c6021904a980ae414ea0deb01b68147a043f067d01c8810a4153607c903e582a6411ae061703ee81a040f2601f3031e81f1c0caa067703e6819ac19de0a1f050c814dc04f2077903cd8387c1c560d77060f8086c0a5a07cf010f8088c09f60b4d0031824f412ce083d0400819c40e96009481dac002c1c720003000a81a040f36053703e6819dc0cd607c9031e81f2c0caa0a1d04fc833c40e4601f3033980a64003a03ab033e818440f2607c706778287c14320279005981de40ffa084b042880d540cf60679007e81d1c023603af062f80eb4027e0a41012a40ebe04620513052240eb60c22079300f9809e40ef2079b062f838ac027e0dde81d5c1e4c03e6027903cd836e41506067901cfc09c404e6039b842880eb206f70d6b056540a660d020793013c802cc04d201e5011382e0c1506025501298361c04320953033e80904046a0a75070f8041e1bd60520800ec002c0ce60003000a81a040f2601f3071c81f340cee066b03e4818f40f960655050e827e419e2072303e3833bc143e0a19029b809e40166079b008b8045416160c4b039c81cd40212073b0083819fc0cf6034b022e8007415f6083d015c80a1c0cfa039d01bd80d540ebe039b0139808c41c3e029881cdc086412a607af06f540a66016607c703e582e0c12660c1f05bd81f3c05320373840a8200206ab053703e581f2406e6035500fc80e36013e0b4c81bdc19fc0cf6045d034081e4c03e60537013c81de40f8e07cb03cd82124109a067901d7824cc16f60299040183a3408ae023101a9c38b41495028783c9807cc04f2079b06dc82a0c01ea06790138809cc0fc6084901d5400760006000b000a81a040f2601f3031e838e40f8e07c903e5819540cee07cd0335833bc143e0a19013c802cc0f36012d03368018c0ce20c4900ed80d4c09620e26800ac002c0c7a0e3903e381f240f960655033b81f340cd60cef050f82864000600b303bc81e6c10820015014380d34003a0857030a81f7406f6038104d08373c1b9a048702ef81e2c017605eb033c8125c15de0b8503a0819ec0562074704de40dee0c2a0611042b821040a6e027903bc81e6c04ba01db012a807540c2e060f029682f1409ea0e5e800ec38e40006000b000a80a1c069a001d033e821040c7a07c703e481f2c0caa067703e6819ac19de0a1f050c814dc04f200b303bc81e6c06f6026900f2804741706025501298387c09de023501c080c8407060d77049b819fc0cf60b2b02378114c089a0c1c81c1c1f340a5a0bc500ad813d4093e0cff068680abc0736047881c0c19b40f1e0e9101bec26540cdd037b85858312c0cfe067b0199c13ac08ba0289825082f12050f001d033e8210404f200b303bc81e6c0ce6037b014481854050e09a106e78121c16ee078b005d819e415de04a303a0819ec1ba606708143c19f40722061503088215c1082063d03e381f24050d) (ReplayFast.packedGroup 2 0x7cd037d81a5c13d20c4f0391833c414360a190341820a40fb6027905c182a0c1c420713014180e4406920be5060f80cb41c3e06ad0115c076c18e5021f83718194c0f8e07c903e5819a40f9a06fb034b827a4189e072306788286c14320683041481f6c04d2011d0541838840e26012d81a482f94065a0c730356400760062079b03bc800440ca6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa190341820a40fb6027903718087c003a061101188097404e20c5f048c809841b7207130096805ea04c3085703828090609260aca8118c1b8c0ca607c703e481f2c0cd2) (ReplayFast.packedGroup 0 0x3b))))
def a18 : List (Nat × Nat) := [(5,0xff07e83e018207e03e01e40c205802480d4030008), (8,0x1fc0fd078830410a07e03c81a40a00490208080030008), (10,0x5e01fc0fd07c035c18208503f01e40d006102c014008a04101a8098030008), (14,0xad00fe07e83e01e20c105b022810c08503f01e40d006102c014009204101a8060014008), (24,0x7f03f41e20c104281f8082031), (131,0x38184001fe0fd07a03b01b807c03901a80cc064), (271,0x2920fe07c030416c08504001f80f206802c010406a018), (273,0x7f83f41820bc05b82c01520a0), (277,0x58415006802080dc052007), (280,0x17807f03f41f00c906082d810a07e03c81a00c2058028010406a018), (288,0x7e83c41b80d0066832410a04c), (304,0x7f03f41e20dc06482140fc04c), (324,0x7f83f41ec0f106f033c17c07e), (409,0x7f83f41e20d706782f816e07e), (425,0x2e216007001e40c2058028013408a041018008001c008), (426,0x1fe0fd07c03c01aa0c105f828010a07c03c81c40d006102c0140082035), (441,0x3401600a004f825c118088), (445,0x16007e83b01a00cd06482140f206102c0140098041), (446,0x2500ac05402600d003801a80a4030008), (448,0x12807e83c41820a804c02140d004101c00d4030008), (449,0x4001fe0fd07b03d01e20de06e035417c0a904281f80f8064), (454,0x1fe0fd07d83541780a004f0248114085), (461,0xb805801fa0cd064821410007903881a00c20580280130082030), (463,0x5e41fa0cd064821410007903881a00c20580280130082030), (471,0xb083c0100071034014009a045018008001c008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19d80de80672035f0283029981f341cd6042b01a48220c1886021b020b82eda021b01f100f7802cc0f360c9b06a9804a4035e01b500a58253c021a01c3048340536027a07db029981f2c0f920af7045480db4094607fd036681abc1a5e02830622810ec082a06cf0738826b41019014780f8807bc03e601f70299809e40166079b00d8803b4028e014d05508125c0f7a0203057b8128c0d1206c306c3829c207130757009e8341418a201d5048c806c406da0495035c81aec037a026b035e40db60a660af7010c83572069b075705e7825cc0d3102f18682800141cca0219024a809ac04b306b900d3c06f40d79013d859a825e40d5d0049871c81f6c03e601f500fb814cc00160003013c802cc0ef207cb03e481f340f36004900f18079c193a09a3006f82d3c017e00cd0190820fc01d60d05024a8350c1a9606b1035c8128c12f20365006581d1c18de0b7f0522803b40ffa07f10696809cc05e206bd072080d241cd60b948066c02cc0ef20279006f802f4017e00b905a78268c03e601f500fb814cc0f8e07cb03e481cbc0f9a079b000282864107e0db706828331401d60497024a8352c0d0e0659035881ae409460a1b06c3803340d6a0b7f064d8253c196a07fd0094806bc1c82014f00768399201d7083f006f802fc13460af702518352c055609828024c38e40fb601f100f9807d403ee053300058000c04f200b303bc81e6c027a004901398387c0642083f010c836dc1a0a026b024b8125401d60701036c81bf41a86009300068268c034e09808075c09e40166077903cd806ac0db606b90384802ec1346074106ba80034048600e5007581ccc04b20a8d002b406ae04f200b303bc81e6c01fa074706ba81ac40d7a000d0121806f413020c7b00d58241a06430533013c802cc0ef2069d019082bdc092a0493034c81a8c1aea074503a381a6c065b06a50191c20d417c5027380f9807d403ee0533005981f1c0f9a06a7036e820fc1b6e0d05037f81c1c0e8e0d75035d80aac12e6099301688127c0ec9004980f9807d403ee0533013c802cc0f360237012c80124051e083f06db83414012600ed00dfc31bc0232010303844024e0e020243036c401260f92072703e581ca4143a07db00f9807dc0a660279005981de40f9a079b06bb813b4037e083f06db83414064600490415809ca00930237039581cb40a660279005981de40f3601d5062f81e74036601b1036c81bf41a86074706378070c134609bb00c08039c009204a30252802540d9100498074802ec0a5205310067813e409f604fd04f78279413d60ceb062e801ec149e0049004940c8e1a0a0533057b83094094604a5062f806c40db206c9015c81bf2037f01f300fa807dc0a660279005981de40f36069d019082bdc092606a300df83722064304a30250812940d3606a5015cc1d2400560299806580a5611a20b4e8147c1aa40486069c8139c216403e601f500fb814cc016607c703e6806fc107e0b3504a3825e4093e027d06a5820040e8607d104dd80b440e6602c080dfc07cc03ea01f7005981a740d460d350076820ec106a0c6f06ed81a6c098206a4809ec07c403de01f300fa807dc0a66000b0001809e401660779071c81f1c0f9607c9039781f340f360005041f836dc1a0a0cc5009e839941c3e0219024b8125404d601bf05bf834dc094604a503d68352c01ca016f070b8013c04e606b9037a80a1e0d960daf0466409ce03e601f70682809e40ef20b5700de834cc01f60b81036381a240cb60c9a80dfc07c403de0279005981de40f3607f1042c8075418be079d00da8010c0d220709035c81bd40c9606630589806fc13460d7503a08326c01ca090f052b4010e04f200b303bc82d5c038606f7035e81b7c0d26064f03328268c0e820d8706fd8253c01ca00430486409ae09220283029981f341aee042b0735834ac1a6e0cff03fe814c4044f0349010dc1f2c0f920b4d0282839020433083f029981f3417a902118157811e2027b07c703e481f2c0a6601f50002820fc1b6e0cc503ed807c403de01f300fb809e401660779039781f340f36023700d8803b404b20c7b062f8046410b2082b059a8251c12f20c2500ca834dc1a96049703d68039402a60147002781d0c002b027d04004002e000602790059838e40f36000b034181f6c10520011038c807cc0f260015009e80c8c067a0aad0389808641b720a8300a2c29d40e0a027106b5804b2027b0611000881c640f2601f3032981f1c0f9207cb033481f340df6069704f48313c0e460cf1050d8286404f2077903cd8087c0462027101398317c04320919053a804b4027a0145008d8050e0e6a0a408096c1c1401c307e3042880a3a002b00030005838e40022071903c9807cc0ca607c703e481f2c0cd207cd037d81a5c13d20c4f0391833c414360a190341820a40fb60279005981de40f36001501348089c043e0a83012a8094c04360953019181c4c0466023503d9829cc19860951038b810c41656026b038681d140da600dd825b80842002b0011038c81e4c03e6065303e381f240f96066903e681bec0d2e09e9062781c8c19e20a1b050c809e40ef2079b008b82c2c022a0c4b039a81cec0e2e070d000a809c404e60a41010c81d0c14ea0143038282124003b03990287400460d060829013c81de40f360011000e80374067a071306dc82a0c0e0a028b0130403760d06001d0191800c40f3607790008827a4189e072303e48194c0f960669050e820a40fb606fb034b809e4016607cd00968049c04d201e5008e82a0c0e260cc304a881c5c08620b2b00ea8317c0e1a01b900df805ec01ba0d0300da81c1409260388806ec02e401c200dd0063831dc0da5017b835683a44132a06c08096c1a0c003a032303cd81de40022065303e381f240f96066903e681bec0d2e09e9062781c8c19e20a1b050c820a40fb60ccd008b82c2c022a0c4b0382832640e760717024981f8c07320545000a400760f36077900088194c0f8e07c903e5819a40f9a06fb034b827a4189e072306788286c0039) (ReplayFast.packedGroup 3 0xbd85a7802e4017a01e7041f803ac1a0a049506a181a1c0cb206b5035c8352c12f20c5f070a82464036202730135806aa03cf032100024043603e601f500fb814cc016607c703e581f240f9a066b033b818f40caa066d067782874107e0a1f04fc836dc1a0a0a190598819ec0e8e010d00dac1e2c1ae9010d80fa819b4107e0afb0337812540fc202ab053f80cbc16a9004980f8807cc03ea01f702998002c00060279005981de41c72072f03cd801240ea2075703a681e2c0f0a0db7068282d2c027a034d01c48078c03ce01e900f68051c029a0497024a81a1c0cb206b1035a81ae40c8206af035d8361c173a04a305bf81ff4021a0c6f007e803c4035e06bd0006c00340486))
def a19 : List (Nat × Nat) := [(5,0x7e83e018207e03e01e40c205802480d4030008), (6,0x2ac0d603c81840b0057027811806e007), (8,0x3f81fa0f8078830410a07e03c81840b004902080d4030008), (10,0x4001fe0fd07883bc1ae0d005802a414008c04402140fc070), (14,0x2c00fd076034019a08c04281e40c2058028013008a041), (33,0xbc05801f00e006b030016c0ac03c81b00cc064030817c0b40580278134082035018007000c004), (36,0x5e02900ff07e83e01e20c805b02640fc07c03c81a40c205802480d4030008), (73,0x1ac0cc05b01e40ee04c), (94,0x58029014008003fc1fa0f107403201800b604c822010a08003f01e40e006903081600a004902080f407003501800b005002000c0028010004), (102,0x1780a605001fe0fd07c03c41800b604c82140f2069030816009204101a80c0014006), (110,0x16e06782bc0fc06f035019809c02e), (112,0x1d80dc066832410a04c), (117,0x14008003fc1e20ec074030016c0a904282000e004101c00d4060020), (134,0x1fe0fd07c03c41800b604c0214100079034814009204101a8080030008), (150,0x3f81d80dc06482140fc04c), (158,0xff07e83c41d00e105801c005c02c), (161,0xbc814008e0300100030010007), (162,0x17907f03f419208503f01e40da06102c0140098041), (163,0x1780a603fc1fa0f8078833016c07c03c81a40c205802a813409204101a80b805800c), (166,0x1fe0fd07883b01d00b0054826410a08003e01c00c806102c015009202e016008003000e), (189,0x12807f03f41e20c105402140fc06801c00d4060008), (206,0x15606b01d80c205802b813c08c016), (211,0x1ac0ac030817c09e02c), (215,0x1fe0fd07883b41ae0d506202bc14009904281f80a8018), (218,0x3001000500268104070035016808001c008), (223,0x2900d606703200b00500248110010007), (243,0xff07e83c41d00c005b02a010a07903801840a004101a80c0050008), (264,0x7a03b01d00e506202a410a064), (268,0x7f83f41e20ec07403701aa0a904281f00e0064), (269,0xff07e83ec1da0d50500278132085), (275,0x1fe0fd07d83b41ae0d5050026410a018), (300,0x1ac0ce05601840be02c), (309,0x16007f83f41e20ed07403701ae0d5058026410a08003f01c00c205802a0140040018), (323,0x4b019c0ae05601c80cc064027013408403501800b400c004), (327,0x1ac0b605401e40ee028), (330,0x6002b80f206e030810407c03801800bc04c00e), (332,0x6002b80f206e030810407003701800bc04c00e), (348,0x6002b80f206e030813c08203801b80c005e007), (376,0xb003fc1fa0f1074037016009904282000fc07c03801900c205f02c01500a002c0140080030006), (401,0x2000f1074033c15e070), (406,0x8003c41d00af05401c009c028), (422,0x3fc1fa0f1074030015007e03800c4058028), (438,0xff07e83c41d80e806e02a410a07c03801900a802e), (452,0x2c00ff07e83c41d00a904c821410007e03e01c00c806102c014009a03101700b0040018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cd03cd80344007207fb03ff81fe40fea083b041a81a640cde06af069f834e4022a001d02488350c1af200f1035d8387c02520283000c83524056a06b101838136c06120ad7015280dd40a39001d83cd802cc04f20779034c834fc022a0d3900a5800740d6d014b83cd802cc04f20779034c834fc022a0d3906bc803c40d760e1f0094835140a11003983cd838e400060779013c8002c009200d10299802cc0f8e07cb03e48052c1a7e0d39008b804540072049503f082f6c02c60d4f058081cec198a0855000e4058e0f3600b3013c81de41a7e0115008b838641a720d7900788058c1896073b038382c0402df0e1f06a24058e0fc200b3013c81de41a7207c703e581f240f9a0e65070f83514153e0ac1067780b84017e00df070b8286402520655050f404a60e5e07db0141809ea0073079b00248000c0166027903bc8002c1c7200d100a5834fc022a0117069c804a40a66066f001c81244098e04bb06a1812241af200f10439821d40d760283070f805841b1e06bd049b803ec0a6203e703f681f9c0435016186bb8307c02a704ff0298400e60f3600b3013c81de401a2014b069f80454022e0d39029981f1c0f9607c904da81ae41b1e0c4b001c83314029f085503f1800720073079b0059809e40ef20d3f008a834e401a207cd06bc803c40d760283070f8358c183e0d45026c8140400720cfb000c82dc202970533013c802cc0ef2079b000281a64092a0bdb035280bf4189601e5070f834620253079b071c8000c0ef2027900058012401a20533005981f1c0f9607c903e683414180e0129069f834e4022e011500998125412e60b35062f824641a8a0b01001c82b040e7607b10662835e401e20db50732404ce0a660c070682801240006027903bc838e40f9a079b03378363c0d6e0d79007881aec05060e1f060f809ac09b20d89057b404a6180e0279005981e6c000a0699035281a8c092a0b35068d8312a01a300b304d1834f4024e026700028045c1506073503538396c1375004980058000c1c7201f700f98012410ae00d103ab81e2c0f0a08a905bf8044e092a0111825181aba01a30111008981f7410ae01f100f7807cc03ea01f70299809e40166077903e381cbc0f9a079b0039820fc16ee0db70682822a41a6e049f025181294092a07ad027a8017c1a8606af033781ae40e92002b05c281384064a07d9045c80afc052a036102968071411960d7700e283354150201d48065c1ae40e920641035a819640d0e0279005981de41bf2012900b2805bc02e609b1006f82d3c029e073f005c803441a25002b835781ae40e920d4b03588039c02de00cb00b2801bc0252002b06fc4017e092a04970248820fc1a0a0533013c802cc0ef207c703e581f240f9a079b005d8268c01ca00e700b78385c00be0cc5037e81bcc0cc2068f036481d1c02c20b5300dd8070c038a01bd039e81c041cd6052d0069833041605005f83bc802cc04f209a3070b8078c02a600e5041f81f1c0e5e07cd03a0835d40356014b048681dec0562079903e182e1405a202c103998017c12610073842b807d404f200b303bc81e6c000a007303fa820ec106a0699034d8268c0e8a01e306ba81a8c0926038f0287401ce03e601f500fb814cc01660d0506de822a40d4a049503a3835d40d31004980f9807d403ee000b0001838e40092007303ab81e2c0f0a034d057d82e140556066f035780c941365007380f8807bc03e601f500fb814cc04f200b303bc81cbc0f9a079b009982bec107e0db7068282e140faa02ab0157801cc03c601e904d182d3c0cde06b7035c80d84064a08b9015b80af40d5e0cf503a48291402e2048d0686833e40f5a052f029681294038a016100b1803f403cf012906fc405c6107e0d05035c819bc15f60c250454834b403cd00738099807d415f601f7041f82e14056202af015581f5403e60d0500f8814cc04f200b303bc81f1c0f9607c903e681e6c00e601ab0121819bc0d72012700b880c94169e08b900f680d84056e02bd024681abc19ea0cf903a4814b40a5e0d7700e2812941b1e01608039c07cc03ee083f0682814cc1b6e0afb00f8807bc03ea0279005981de40f360679066281bf40d6e06f3033081a3c0c92032503a3803f4134608b90073805bc13760b23015b81cf4145a06c9014880a940ffa082b069b82c6403aa0c5f03d6801cc158a079d0660409ce007e094c8121c04cc03ea0afb00fb820fc170a02b1015780aac0fb207d500f98341403e2027903bc81f340f3601ab033781ae4064a08b9015e807b41a1a0243035d8387c04d60b3d035e810c411b90243833781e6c036200ed062f8046404070c7106c7407b61a0a06b903378309411520b5700f3c1ff4141901ab841f814cc04f200b303bc81f34017609a303a0835d401ca0057024b82bdc184a0c5f048c806c406da0d8903a283992026701f300fa807dc0a660279005981de40f36000500998078c03d201e504d181a641076097304c9834141b7a04a5034d81a940e8a00fd06378261c1489013380f9807d403ee0533013c802cc0ef207cd03cd802f4024e09a3006f82d3c0d3200bf01b0820ec092a0973059a8260c1a0a049d024f80754056606a5067c833d4192100bd80fa8001403e601f70299809e40166077903cd802f40ffe07f5041d820d40d32069b04d181d1413760d75072d81a8c0d4e049306b580f1415ee00f50250831bc0d4900bd80f9807d403ee0533013c802cc0ef2079b0682836f41a6a06a5062f803f40e8e0c6f06ba804fc0266069904d880594094a09728024c07c403e601f500fb814cc00160003013c802cc0ef20e3903cd804340092012700f28268c035600b303bc809e41346053300f3820fc01d60d05024a8350c0d720d4b04bc8317c16ae091900d881af404d606ba8024c1e6c1c72000303bc809e40016010d00f8807cc03ea01f70299802cc0092026701388268c017a01ab83ab81e14069a0db701c482d2a017b00b303bc809e404ce09a3013881f6c03e601f500fb814cc0e5e079b0707802f401bd) (ReplayFast.packedGroup 2 0x2cd019780a0c04d6040902188355a02e300b3013c81de4134602670129808d415060b8300f1820fc0a6607cd00b8805cc0a420dd50603808640dfd0173870f835ac0dfd01718059809e40ef209a301338094c046a0a8300f1814cc0f9a0d75039a8399400730e1f06b1800761baa0218800cc01240a66000b0001809e401660779071c81f2c0f92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x73501588021c1cca0e1f00d58375408fa04c7025d8147419ae04e302978210c068607df00dec203c100101ab83cd839941c3e083f057d809e401660779039783414170a) (ReplayFast.packedGroup 0 0x1ab83e681d041aea00f1073e8015c0e96))))
def a20 : List (Nat × Nat) := [(12,0xff07e83e01e20c805401f80f807903801840b004901a80c0030008), (14,0xff07e83ec1e20ec06e03541520a204281f00e0064), (21,0x67030016c0ae05602000e406e03301900a004d023010407003501800b0040004), (28,0x16008003fc1fa0f807883b01aa0c0054828810a07c03c81c00d006403081600a004d02080e006a030), (36,0x1fe0fd07c03c40fc07c03c81a40c205802480d4030008), (47,0x7f83f41f40f107683a01cc0cc06002b815208804281f80f807903901c00dc06603201840b0049023011008203501800b4050008), (57,0x7f83f41e20c906002a010a07903481840b004902080d4060008), (94,0x5802900ff07e83c41900c005402140fc07903481840b004902080d4060008), (101,0x3381980c005601e40e406e03601980c8061028013408c04402080d406002f016002000c004), (104,0x3f41f00f1064030015008504001e40d0058028012408203501800b4040008), (136,0x1fe0f107782b005c02c), (137,0x3fc1fa0f107783b405c02c), (148,0x1aa0c40520264118085), (153,0x2c00ff07e83e01e20e806402c015807e03e01e40e006102c012408e04501a80b0030008), (165,0x4001fa0f807603201800ac054026411808503e01e40d006102c013409204101a80c0058008), (167,0x16007e83c41d80cd04281e40c2058028013008a041), (169,0x10007f83f41ec0f507703b41bc07e), (176,0x5802000ff07e83d81dc0ed06e035c1aa0c404a02000fc06102c01500a0020), (177,0x10007e83e01d80ce06403001600ad05402140f807903401840b004d024810406a03001600a4030008), (183,0xb004a42000fd07c03b01aa0c004001f00f206803081600a004101c00d4060020), (184,0xff07e83e01e20ec06002a410a07c03c81c00d006102c014008e04101a80c005a008), (185,0x2c00fd06e81e40c205802a0140098041), (213,0xb004b02000ff07e83e01e80f107683a81c80c005802b015208804282000fc07c03c81dc0ea07003601a00c205802a014009a049023811408404101e00e006a0300168080030008), (222,0x34017a0b004e8238118088), (243,0x158072033019009e04d02580b000c004), (257,0x1c20ce05b82b0152099024811c058018), (313,0xe406a03301900b404201780b405602200f007002400a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e301388268c01be0b4f05c182a0c04aa025306a181aec0cde00bf0119803c40506013f060f81474081606bd027a813e403220cda809fc12540d760283029981cbc0f9a050302238092401f606bd070480416048a0434807dc14cc1cd6096c8077c1e6c022a0493013c802cc0ef200ef06a18268c04ce0b830541807b201df079b008a8045c1c3204bf026581254091a04910299809e40ef207cd06bc803bc01e200d1035d819bc1c3e028300a58363c0d7a0937007d8041407ce07ed03f382ae4043605310295833e401a60b5103584042e0072083f000c801240a66000b0001809e401660779071c81f240f9a079b00858049c04d20d27068c8268c01be0b4f05c182a0c04aa063b0234810fc0c0200bf05e281aec093a04a303f080aac135a096303664042e0072083f0024814cc00160003013c802cc0ef20e3903e581f240f9a079b008b8042c03c6027104d18037c17060a83005f814640a3e04f9027d8375418f201ef022382034027e017183f082a72027f07cb03e4819bc1b1e0ba101a44042e0f360049008a8045c0072083f02998002c00060279005981de41c7207c703e581f240f9a010b00a78331416160c4b008482d0c0e0206fd06bb8128418f203e706ea81fa41b020531036480c7c104e06d88085c1e6c00920115008b838640072083f057d800640a66000b0001809e401660779071c81f1c0f9607c903e6835e4027e07e101558042c05c2095f005f8037c04ce0e1705c1805c40a420dd5063c807bc1676066b00dcc19540cf60cef062580656143e0a1880b8c1f2c0f92079b048c8387c18be01ef00b0c2bcc14f9010b813c802cc0ef209a300fe81d041aea05ed02f98089404ce073500ea8317c1a3a021d012a817c4032a077103ce81ed40216015d80e58071a027f079b00248045401e200ef0001835e4022e0e19001c820fc003205330005809e401660779071c81f2c0f9207cd0068819bc0d760283070f8358c09f204fb06ea82e8418f20d8f060f80d240a02038c8068c02cc134601fd03a0835d401ca0225013382434043a025303bf8129402ba07c1003381ed404660046801cc00640092000b0001809e401660779071c81f340f3600d1001c81254099604bf06a181a640cde0687032c81ad40c820d79069f834e40d760117008a8387c073a028300a58363c0d7a09370081803ec020a03e703a58351c0e7e013f063d806e41a75014b8299839ac02c1003983cd81de404f200d10299802cc0f9607c9001c8078c04e201e5069c8037c17060a83008b800140cda06990353802fc135a0b0b0625804240a3206a903528111c1266042b022e82f0a00730533013c802cc0ef2079b001c8052c1a7e0d27068c8058e088206a280a5c02cc0f9607c903cd8045c022a014f0351819241a520d4f0626400e60a660279005981de40f360d79001c834fc1af606a6801cc1e6c022e0039041d814cc0ef20279005981e6c1af20117008a800e402960e1f06a28358c09f604f903f08386401a207cb03e481f3402c6084f049b831e402e200bf019f8037c169a0e1703f3809740cd606550336833bc143e0c4c812ec1f2c0f9207db05d1405c609f604f903f081f2c0f9207cd028c80b8409b20ac1067a800140cda0873043a82c2c174206a9004f810ac1785016380b18057e000a0c4b03524052e0a660279005981de40f9607c903cd819341a4606a70732807bc189a0c4b00848213c09420937012e8351407ce0b83048c81f9c135a0e22801cc35e40f360779013c803440a6600b303e581f240d32066f035d8052c1ac607f303a181fdc0fd607df06a382d3406920d8f035e81284126e015f008280f9a0033004902998002c00060279005981de41c7207cd03cd80064107e0171001c812541a86066f06bc81aec0506029100f1809c403ca00df05a782e0c04aa0253008b80454017e0233007880a940a3a0c1f06ea834141b1d02a5824a81aec0506048d0248820fc0a66072f03e68140c088e024902508341408fa0cd704168138c086a0e088124c1ee4092a06bb032081ad40cb206870248814cc0d720d8f0625803ec1cd6082d052a833fc049200cf80678360205230039024a805c40006004906a1835e40d76066f024880064107e05330005809e401660779071c81f340f360e1f00998049c04d200df05c1802fc0a3a04f506ea833fc1a0a026b04a3809ee0d72024385ab81af20267079b00018125400920d4306bc81aec1c3e066f071c80a0c091a0491041f814cc04f2077903e68045c022a00f100998375408fa04bb066b8135c105a040b06c78221c03e309370298400e60032083f0024814cc00160003013c802cc0ef20e3903e381f2c0f9207cd03cd826d4007201f100f1809c403ca00df05c182a0c022e00bf00f782d140a320dd50222822a416860cc480f8c00e40092053300058000c04f200b303bc81e6c03e20269068c82a0c02e501f1801c805c40032083f00248002c00060279005981de41c72079b008a807c40fc202ab0170802fc01be026705c182a0c02e601ed042a82df203e3079b002480454022e003900b880064107e053300058000c01660e3903e6804cc0d6e01ab86ea8360a00730019041f814cc136a004900058000c04f200b3071c81f340f360d79001c809c403ca0b8301298045403de023500788358c09ea0dd5057b8084419fd00398001801241af20019041f814cc136a01710005809e401660779071c81f340f3601ab03f080aac05c200bf006f8049c022a00ef001c807be0e0e0c4b0732406ae0006004906bc805c40032083f02998002c01660e3903e681e6c0d760d6306bd83754022e0133008a405c60032004900058000c04f200b303bc838e40f3609a300938078c04ce0117008a82e0c150601710249807b4092a01aa80f6c1f1c0f9607c903cd805cc198a0679037f82c2c0506039d00f4c307c0e0101ab83cd838e40006000b0024805c4092e048d0248802cc04f2077904d18099c04a60255054182e0c024e0e1900f1803940176083f057d814cc0355) (ReplayFast.packedGroup 2 0xb303bc838e40f9607c903e681e6c00720afb008581244092a00190093809a403ca09a3006f82d3c17060a83012a8094c0d76066f005f808d41c3e0283028e813e409f60cf505d0813a404360367073880e0c0d7a0e09040c8239c064a02bd04dc400660032010b025f812540092053300058000c04f200b303bc838e40f96079b008b8045401de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xef070f803c40cd6065506778287c1432074703a2819ec007206708078c0e44086602c48077c39940e8e0745038381b340073083504da400660092053300058000c04f2) (ReplayFast.packedGroup 0 0x27f017305658042e0cf200f1037f400e60a6607c703e581f240f9a))))
def a21 : List (Nat × Nat) := [(12,0x3fc1fa0f807883200fc07c03c81840b004901a80c0030008), (28,0x5801fe0fd07a03c41d80c904281e40e006102c01500a0042020806001e00a), (103,0x10007f83e81dc0d703f010407e037), (104,0x1fe0f8078830015808003f01e40e206803201600a004d023810808203501800b4040008), (119,0x10007f83c41d80d404281c00a800f), (120,0x3d01b80d5064826410a054), (125,0x1fe0fd07d03c41dc0ed06b833c14407e), (130,0x8003fc1f40ee06782dc13808503f01e40ee057), (133,0x7a03701980c90428150098018), (153,0xb005201fe0fd07c03c41da0c805481f80f807903801840b004901a80b0030008), (159,0x5801fa0f4076034019208503c81840b00540280130082018), (165,0x5801fe0fd07883b81da0dc06b83541880a204a02000fc06102c01500a0020), (174,0xa383780fc05f02d015809c01e), (175,0x14806703201500850340160092028), (176,0x1fa0e106e833c1740b00490230114088), (177,0x1fa0e106e82a0098028), (184,0x3b01780b005682a410a02c), (202,0x59404c024811408600c0048014006), (213,0x10007f83f41f00f107603a419a0c005482880f807903401840b005002080e006a030), (220,0x52019c0c8051026012408a04301a00b0049021008803000a), (244,0xf406e03541980c404a01580a804c), (246,0x1600a403f41e80cc06402140f206803081600a804c0248114082018), (247,0x14806a033819008503401600a8049), (248,0x16008003fc1f40f6077033c10007e03081600a0020), (289,0x2c00e006b02b010006102c013c058020), (292,0xa403fc1fa0fa07883b419c0c8062028813209403f01dc0e406802c015009204702080fc058004), (302,0x6d03401740b004c8238118085), (317,0x2c00e006b03381580800308160058020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e102d4801ee00f6032b00464040e01ce003f0527801c400f6035d03704034e0e0607e304cd81de40f360c6f008c81c2c02120103049b821240e2a03c501f3813b40fb207e703f482f14170a06d1006980daa003707cb027c81f2409f60ba103cd81c0c1ad607e3005d808dc13360279005981de40e5e052502918045c0e160c6f007a80f140fe20853062f82ebc0302071505fd82d3415ae027f00448006c12a9011783f182124078e03df012e404560f36070306b5809e40ef2095d008a8049c01ea03c504248214c0e1601d505d780714022d012783cd831bc0232070b0081824dc022f07150276814c2022b0703005d808dc16e60723037c81a5404f200b303bc81e6c00de00f504c480f1407a2085303858075418be01bb00e1806cc03020d030076c02340112007b005fc006c1769006f83bc81e6c18de0119038581cd40206073b049b812cc096207150368813b400de00d30296401261aea00ed000ec1cd40231001980058000c04f200b303bc838e40f9a079b0299801240032079303c781e2c0f0a001d024a8350c0cde069903578128c16ee0d79035d80454024e026900f282e0c04aa0253070f808d407120dd5023e814741a1a00bf0271824fc06ca052e808ac000c0032078b000e812540cde0e3906a1801240f26078f034c81e140d5e04a305bb835e40d76028303ab814cc04f200b303e681e6c022e0115009982f2c04e2025500a6811f41a1a04e30416838241baa01c981ae814ba03730503021d8111c030702c3029740536092a06bb0251819bc0a6604cd068281ff4035e0d8e800ec000c0032078503c581e3c0f2607570024814cc00160279005981de41c7207cb03e481e6c136a00df001c8047404d201e505c18094c046a014d070f8146417120521027c800740d32066d06b081a94067e0ba1042c82d3416ae03490354400760f9a001c80a6c1d340eae053303e6819f40d7606a703668053409460dd504a08148410b209190628404760eae09b5070c8045c022a01ef05e58057c15f600ff014182cec0d5e0d8f02518133c15ee07fd05b88042e05960904807fc1f1c0f9607c903e6819ac0c7a01b88072c1f6c05060b3b060f8152c000900df83c981d5c10ae0d61002bc121c11510039813c82a0c04e2026903cd835e4022a014f05a5400660092053300058000c04f200b303bc838e40f360019001c8049c04d201e504d182e0c15060057024a819bc036206ba802bc02cc0ef2027900938037c017e026905418268c023a0d27068c810fc01f90039800c801240a66000b0001809e401660779071c800e4092a005700f1809c413460b4f05c182a0c04aa066f035d803c40a060087007282ddc0c6e05ff029740396016601e304d1834e40d310087824a81aec0506043301c8812440fba085703e381f34093e04a1025d833fc0d7203b70416803fc19a90057824a812440f360e1903ee8215c0a660279005981de40e5e07cd002b8350c0cde0001035d80e441c3e04330141806c4167a0b83027f8343419fe0267023d8052c169e03b7035e80e8c10f206b90297817f416ad00578249809e40166077904d18099c17060a83002b805cc021500578059809e40ef209a301338094c046a0233012a82a0c170602250072802ec092a049703ee81d041aea0e7d04868015c0efe001b00438064403620e6500c181d1c0e8a04bf010e81ecc038f07c10023406c61c3e00f080c8c19b4107e0487058782e14065d0183824a8125c1cca0dc103a3820fc090e00b9868281c1a00730019042b801240a66000b0001809e401660779071c81f2c0f9207cd001c8078c04e201db04d18037c17060a83005f8147c0a3204f5027c813ec01fa044705a6802e4107607e1017080acc030500fd835d820ec0fc202e1056080aac0d4d00b983e581f240cde0ba1019e80d241c11003983cd801241c320019042b814cc00160003013c802cc0ef20e3903e6800e401fa0635062f824640172037b035b820ec0fc20177009f81bfc09ae04d906b38060e19fe0cf5023d8134a02ef083b02fc814cc016602370541818c404ce00df005f8146c0a3202e1027a8046e10de04dc805cc14cc00160049000181de404f200b303cd8006401fa0635062f824641a8a01d503ce818cc0bf20e39070c800e40f8e07cb03e481cbc0f9a0001008d8358c09ea04f9027d827bc13ca09e10676805dc0cd6063d032a819bc19de0a1d041d81f84143e09f9050c81c6c03060267006f82d3c017200bf03b980b84158202ab06554060e107604f9027a80e4410ae0533005981f2c0f9207cd05c18094c0a320235019f82d340306048706908063619fe04d280c1c19b400c6089d0580819cc0ce205d701618128c18c5017783ee8215c0a6607cb03e481f3408660283007882e8412a208a1026c80cc419fe083f02438134a023705f90299802cc0cfa06bb041d81f8402360267006f802fc05c2051b028c80acc02d704f5011c81372023707e1041d8215c0a6600b303e581f2417060255028c826b40a420637005f80cfc09f20b4d006f80974044a074b040d826ec1a4a0bc4807ec38e40006000b0024800640f360e19001c8215c0a6600b303e381f2c0f9200fd01bd833140d6e083b04a0822a409460487036481a8c1a9e089c807ec38e40006000b0024800640f360e19001c8215c0a660279005981de40e5e07cd0000803f407220e1f06b18046c0f5204d902408347c0a3200f1045480b7c0cdd011b82998362419ea047b057b403f610ae05330059839940d7600ef041d82f6c128208a903838128c094a0487007e81b340d4e011b044e8351c02d609868000c1e6c1c320279005981de4046e0a8307088345c01da01b10133809b41c1e011b05b18060c18f600df05a781d740c5a018d03d180004039200b903b98297414be017700e381e9c18d90039842b809e40166077903cd802ec134600e501128099c1c2e0b8305418095404a60233011a804fc0e820d75001c818d40bde01fd056e83474043a090d03bd812940f66006783e08019c008d) (ReplayFast.packedGroup 3 0xe303bf00978203413e20a13013f82844055e0954801fc1d1c0176020f001f8031c02ca00770038825840bee006f8158802220037079b005981de404f209a300f1807cc1792099b002481c0c1ad607e3007381f34003607ff03f780f1401ea03970637804640e160109049b80f9c00de00c98256833d20037079b005981de404f209a300f1807cc1792099b002481c0c1ad607e300748039c0176023705b981c8c0f92065103e58199c143a0ddd057d81be40d2a068100fa807dc0f9a0115027b813e409f604fd05d08006c01a600f504c480f140fe20849042981c2c19c201d5062f82ebc0e8e0cf700e28070c02ae01b300c081c541a0604ed05e2803240206008d83688266406c6))
def a22 : List (Nat × Nat) := [(0,0x2c014807c032418007e03c81a00c205802a813409204101a80c0010004), (12,0xff07e83e01e207e03e01e40c205802480d4030008), (13,0x5202000ff07e83c01d80c806002140fc07c03c81dc0d206102c015409204101a80b4030008), (14,0x14806401600a0049022003c010007), (28,0x7e83e01e20ec06402140f206803081600aa04902080d4062008), (31,0xa704d025c0ef07403381960b0054822010a074028013c08c04101d80e006a03001780b4028007), (36,0x148064030010005802a814009a04902080e006a0300168080010007), (43,0x7f83c41d80d006482c0152070), (51,0x3b80fc07203781980c804e02100ac04400f), (55,0x2680b4054829410a07401e00e006a014), (56,0x74236183a81cc0cd06583101740a904f026412408a04402140cc06402d013c096004), (61,0x4d01720a904c81d007803b01c00dc06a014), (67,0x3fc1fa0f107783b4192099042815009202c), (70,0x4d01fe0f007702fc1600a9050026411c08503c81d00e006902480f007603801a80b8030014), (92,0xff07e83c41d00d405801c00a804e), (95,0x3c01d00b005482200e003601a80b4050025), (100,0x3fc1fa0fb077839019e0a2), (105,0xb005201fe0fd07803b81d80e806e03201800ba05802a411008504001f80ee07003081600980490220104050008), (111,0x10007f83c41d80c906001f8082031), (114,0xa403d01b80d5064031015a09904281a00b0054028012408a028), (118,0x9a03c01d00b405802a411007403800f007603801a80b4050014), (126,0x9403c41d80d405e02140d005401c00c0058008), (127,0x2900ce064026010a06802c0124084018), (133,0xe906b82a414a0a004c8250110018), (141,0x3e01ea0f206a02d014a074), (142,0x5202000ff07883b019008503801a00b0054028012406202e01600a0030008), (181,0x1fe0fd07d83e01ea0e406a02d00f2035), (187,0x3fc1fa0f807883b01b80c906002b411808003e01e40e206802c015409204101a80c0058020), (193,0x2000ff07d03d81dc0da05b827010a07e), (198,0x2000ff07903c41d80e807203401600a2), (200,0x3e01e20c906002d014809804400e0050018), (216,0x16007e83d01aa0c904c82140f206102c01500a0041), (220,0x4001fe0fd07b03b81da0dd06a82dc10a07e), (227,0x3b80fc07203781980c804e02100b8056022), (228,0x8003fc1f40f607702dc15e07e)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 0 0x7185fd800fe140a09cf04e98276419d209df04f1800fc0da204af025a801c402c9
def a23 : List (Nat × Nat) := [(31,0x7422d2853826812e07f83c01de0ea074033819a0cb06202e81600a90510278132092045022010a07403801980c805a028013c08c04202080ec07003501800b404401e00a003800e004), (56,0x7422d2853826812e07f83c01de0ea07403781ae0ce066832c1880be05d02c01520a2050026412408e045022010a07403801980c805a028013c08c04202080ec07003501800b404401e00a003800e004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<1887 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<1887 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<1887 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<1887 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<1887 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<1887 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<1887 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 ∧ outRef (448+i.val)/2<1887 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 ∧ outRef (512+i.val)/2<1887 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 16, outRef (576+i.val)%2≠0 ∧ outRef (576+i.val)/2<1887 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<592) : outRef i%2≠0 ∧ outRef i/2<1887 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he5_7 : i<448
    · by_cases he5_6 : i<384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
    · by_cases he7_8 : i<512
      · have h := routePg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
      · by_cases he8_9 : i<576
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<592 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<592 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<592 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<592 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<592 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<592 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<592 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<592 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<592 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<592 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<592 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<592 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<592 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<592 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<592 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<592 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<592 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<592 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<592 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<592 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<592 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<592 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<592 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<592 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<592 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<592 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<592 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<592 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<592 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 31, newAt (1856+i.val)<592 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1887) : newAt i<592 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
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
    · by_cases he22_26 : i<1664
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
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
