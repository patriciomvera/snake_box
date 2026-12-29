import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x253c94e49092340cd03350d2033e0df06bd1af07bf1ae037648cc2cd0b3864d0b3c2e70b5829a1f007b81ed47b21ec41f807f46691ad860a05b816d05b016a1aec16905a06b405941641ac00d419d0673034866e19b00d019ac460058015d057044f112c15a011c40b02fc0be0fe40bd else 0x496d24548dc5c1170c8fd17285c617f4a4417ec928160458016608cb164c9ec16508be28d48c8279c98020e883925f497c15ac83825e49781d58976259524448d869e10c842810b045d1b0845a1b00958116524348d43cb0f306550f6c3d31030401102467b0ffc67810149570e5c950) else (if page < 3 then 0x2df8387308c3812de4b7849ed254491d2390bac2ec0be82f331fc3160c60c1c2d1c29d0a7c2a03094c22306cc1a3064c18305d26e499525c494d24648e02302ca823408d424308e8b442ce8b392ddc1872dd01852dccb720610b712dc121f2d140580390b430388b422d040e12cfcb3e else 0x492ccde17b126d160ccbd1668cba330ccbb32f9221156855931e056e15ccc7d34a4c7b31d528949f9260492923c2d9843810fc43910e846611acb8311a8cf24a1127d49a123b2cbc3e40f803e2105440f33bcb4f488039c0e78cf433c4ceb33a928349f124848e8b610d543560da035e)) else (if page < 6 then (if page < 5 then 0x35b09f427dcd6627e0d6726a099c26889a7269528b4a1928049d1258493123e244891a245ce6824f8e594a5d28248c888021d48e0236c8dc23a4cd023748e433288e63334c421fe47ef21548522150c852174c82214cc842178c832ff477e2fdcbf52fd92934a4128a4a1527f49cd261 else 0x43646601a38f5f4330f5d162855d12f84c113304c8412c44311c84714170f833e09058415cf800f9c3e93d5504a1060f543d4d0473d4836c0c00116016ceab2c04b04380d29b4938a3b366d29d4a692954a4928c4a1d28149d5263493523f2878a0c285ca113928a27392ce4927109fa) else (if page < 7 then 0x2884a1f28a107b41e507a41f913d276c9d827449d441909fe26a49ac26ac9b5252894b44b489622b089722a089e23b88f244210072038823203c81a204c8661ea87ab43dd0f643d50f41c487131c5071e1c607a21e790cf1e810dc43290c91a9c6d61b64f8e1b610db3e346d74368f8c else (if page < 8 then 0x3361032467918246b4c6c3160c593190c5f46691993ee4c0c302cc053024c072e40b963e64f9745f117b2d68f682d64f673d98f643d8d0aa2b20ac62b0cac12c24b0c2948a6e29c109629c90984448a74445113b29d509a4454a7144f1111451ca3e292908b293108d441d1354419146 else 0x37010a136e909c46e8dbc42791df46d8dbe47991b847751e93640da2423cda342411aa369109246b11d746ad1d64794d7d35e908141fd0834649080421119342091d53564d49353906c41a106b3478d193450d1834b0d3534c0d3445d505334cd05245c8d0147291c93380ca03299034)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x45051e23b051d94768eb54480e9e3a74e9b3abceb24710eb3449d1c53ad11c64818e6a39b0e6e44611bf39ace7244751c04808e70482510944291ae397d10c46c11fc442d1af4820e3443bd0ed43c119443b90f14654de537b0de9379cde647051c2478cda736a0dbb4274dbd46dd1b9 else 0x443510043cc73143606ac431c667138905611150444a912b34ad516347d916547dd2143c94f213c80f1f3c78f1c456d15e47bd15c47c115d4530efe3be8ef83bdcef53bd8f003c0514f3c091523c0cf064544f0945511ea483921c3b6514a479d20c485cecf3b4113f3b451404784ed2) else (if page < 12 then 0x1e187811e007741db076a1d9075c1d687401cdc7351cd07321b4c6cd1b2468d1a1868411a4465118445b101121e3c9ceff486d21a4864ec93b14ea64840e634814e3c37e91ee36ad1e83648d80476d1d447211b14699198462d17a2db91662ce11624568a544534a41289113944cd129 else 0xea03a71ca0648135c3a23c3c2b939f82b837282b735142b634342b532782b431582b32a982ad202c2ab1c984d60a942bb36d4cd2321cc332ffcbee2fa8be82f7cbdc2f68bd82f5cb8e2d58b022be0af72b98ae42b78a5c2690994264898e26147d21f447c71eec79b1e687891e20787)) else (if page < 15 then (if page < 14 then 0x200c7ff1fe07f71fd87f41fc47eb1fa87e41f886fd1be86f11bc06ef1bb86ed1b906e11b746db3c486463a0864437b464018fc63e18f463a18dc636129c4a612904a1128049d1270498125c493122448511fc4db11dcf100edce800ed8dcb0ed4d460eccd100ec8caf0ec0c672a9c3aa else 0x548145037c0cc02d80a74b992d64b412cd4b2ce783714dc234f0d3a34e0d083418d05340cc95324cc90323cc8c3124c443104c3d30ecc382c98b242c84b202c7cb1d2a5ca932a34a882a18a842a0ca7927249c727189c5270c9c227049bd221c88521fc87d21ec87821d086d21b0868) else (if page < 16 then 0x18c863117f05661590591163c5990dc044d363ca38168057528d83b10e843a03390944182493617f85f809c0263096c3200c48309095838c0dfc373095c3050e3c37d0dc414f053014a0c8830f0c1c30602cc0b002b82b2097c0a5051016f056c14e052c14903540c0063c0ec0604162 else (if page < 17 then 0x3d00f753e44f863de4f623d5cf563d30f4a3d20f7f3ddcf5c3d40f463cc895d2578cfc3af47d630c87d930c4c301b48b8c1b44b8b38b0b553af8e5838b8e1e190cc2830b0cf730accf63620be62f94bdb2f84b1b2c64b181f107c9256492a1d4074e20d48341cf48b922e074320b4635 else 0x46311b446cd18d469d0fb44bd0fa44b914544910e943a1104440d0e5443d10e439910142d107641d508a41bd071426d02441850604080fd24281099424508c421cfa144950b542c0fc14061015403d03540b5025402502c408d0213df8f7c3de9014402cf4d3d2cf494004fff3fe8fbf))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x1950eaa2b24ad11bd49d22c1870012a09cd1340a80127839d0d844d243c8e9a3a700d635502e31318de3137c4d91368caa3290eda007c8101d7513044c91d244c51d148550fc43f50df438918a46250e04359179435517845dd1fa47e520b481120147f91f846851c3464118f46a51a8 else 0x3da4f6c06fcfee22d0dcd2b284de176824c35d82e60b1cabe083855225c819c0758d3d2224e7b325cdc726f0d4b31190ff27bc49f1c1c82732a03322a84a9c0470d09312c61f0f70edc3eb4deb0f18faf2a608041868eeb3f8cfe52b00f9e3b34acf19848cd365471d3bbc4c3228086b) else (if page < 21 then 0x2aa88a51930fd70854e8628746123f190412a7cc6d280843c1ff491510ec24d3a44a92231069b3ba834a2acce8d32d119716c10a53a4002b0868fd837dc6a92450fa3092432705ac8123760eec3184f331d6cdc3017491012b4eb7003427b1becea01938e8b28050a3132ca1a2460206 else 0x4cc07101b006a01a006701c806f0e442960e7c03301180f93ae0e143890e1b26dc57c18bc62d18b058d15885611370a313618d85361cd2132dcdf93c992e94b892e04b7d2dd4b712da4b612d44b4d2d14b3d2ca37a0df0378899d068473c3a6021f3ba05c83b9c652193c5aa16f05ad)) else (if page < 24 then (if page < 23 then 0xac02e918d00130d484b83e243903cdcd0a2054ac20be0dc113501831c5811d375498a3ed423717002f60be481910d48093fb0dce37304461b50e60188c622188461c186c619186061511d028f00b802d00a8025251c65b19741960c903230b0c2c406741a5069c13204b01270498131 else 0x17848c53a8884915a817d1be4fa805d46531550c3f00d0c791944ab73780a993d6817120b0fca2404c5012e8fac3cd4c4f211844e0020f3b0880f34318088437d4fdd2030f4f37b84a53150cab31a88511c08966120066a0b90a090f590043da8dd90d306500f64a9e2b344ac05e0f38) else (if page < 25 then 0x17783ea3784dea2fe4fd324cc76321a876112c8e7f2058fa23f84ef42bacd172d5c1242ae0ab40dace8c3a38c6f07f00510488137064caba1b0caa0237c24b2a2cdda2abca963c58065373caa82a6c96f18a4719030418e3294c5e08102190954dc92a904d53fc4c6b2a74ea3224cfa6 else (if page < 26 then 0x2cb8ddf0f9833700c84aa3fe092e1c80e8a24d4751250c94024b09312298cb202006f33c74f431c3cf153d1c81139d455b3f2c898258889c1b8cf0d369845f34800e812d0eee2d70717262cb64201cbfc35348ad3a0c0ce3a90f511110e1f325069d1654e23263c64b32a463011608fc else 0x2aa4f1324e40d74ba00f70634dc842a40da3d64d132ad4a5603e8a7a09943dd24704ab3b84e9517e413600dc19a19f4e9f24d0d403454fa7430c2320d9c3583fa4fe80d9826e1374dd720902482518acb235ca8a08081993a589e0058c0f62dd88202fe8dc637ccdf62034efb3750dd0)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x22482271520fc23d14f3a182c01b1c885ac3c38dc422843592b38607057caae447c180406817b22b8984375813a28144e01384182085cef035dc2404298def2ae42ba374cab208fcddc08608d80d38af22ac422b06f827d48740c23ec019138e008206c4e662fe010f29a87ad0274201 else 0xe4969023007a01ec1b802a41db42f41ad02101f332703f2036ce971528b343dd90b73ee90bc3494e7642e0cc042ec27431f062718a04ae2c58b152c50ff03f34c0f3044c12339cb3242e8f2c3fe4b672da8b693dbcb370598f4404f81760454093094009509cc1ba435c9e5356870b) else (if page < 30 then 0x4e61560515139c0790902024449512587e521bc0dc0248ee4030cc741fb00cb3b98964122007411f447617d84a92028f1b1e0c5f10714c6800d809002240941840a570364b3d1738ed539dc4bb016408d01f05bb06607f207c41f00168e8108e48720f40d1b31981ee4014f7216e488c else (if page < 31 then 0x559d565504d4954c693c24cd933d51b53c0543130452092ff4e99387530d4144e8941251a14c754d14ca4dd932c549d4e84ef931d4ec15624ed938c4d295264e2d37d4ec53a153994a44cc532e505531c4ca532a4ead30953a545651c53e1517934651d944e52154cd50593854e19457 else 0x4db13a554bd53e51ad54f4d9546c4bb94ef53b930655a539a4ea135a553154d4d7540b4d994ec532d36a50413604e0551c4fb13f050255574f713af4d2d4904d4d3494c814f14cc1344536d41153613df4c953224fc93db511d4b855193b750a55244f693b9521947c54a13b35175303))) else (if page < 34 then (if page < 33 then 0x5ac978c57715d55a756515ca57855dfd7315a0d78a5d315da59b9709565577c5a056225d295ff56a95a55dbd68258b56615a896e656d15705cdd5765bf158759196775b096115cc958b568d63d5a8567a5b3d5e65dd95a156616675e7d5f4583966459895c4575d6a45a195f84e0d3fb else 0x59ed6a75ae17285abd574597179d5d5172a59b57535b496d15d996e55eb5619568159f56f96255d657635e555c9581d62658217225bb557858dd79c5d116dc5e6162b59c976859f559356515bf56a56785db959d56d57a755d558656917715741772572d5905d6960b58716cb5c7d79e) else (if page < 35 then 0x65998c760e98ae61617fc5ff57f8600983e60d183f60c17fe61c989a624585362b17cf5f157c764217d0600586260f57d362f188462c982f5f857da5f6182e60c994d60258d460698dd636589861358bd60397785dcd6735b916605d256415e2d7a15e5d6aa5be97245e656bb57c15ea else (if page < 36 then 0x621d94b63f58f66431875651191262f995162d57bd620d8f962097c262498b960ad82c618593f61157dd61e18225f0d83663957e663458db618d8295f9d8ba5fd18ce622d8c35f6d910605d8ff606587d61799015f7d82165a99375fb57e0644594061ad87c620189c5f3983164a97d1 else 0x197a61bd8b7613d8e462d980d63ad81f61c1913601581c6045806601d86c61c584b60f188860218cf635986d61a991e64d181d600d8a9636980c640182861cd881650d90d63a97f35fd58e1))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x41c178016404903940b606b80f9008009704b0147040c114016c06f073418904f81cc04cc0d604480550150022031c00001a41e30470024017811b03601ab0700110055410a00500b9030401d02f003907bc1cb0020062036c0e000580d005a00bd0174027032c1c202b40ce03280cf else 0x40806a02c40e202e014e03ec1f10314174073c09304c80310558197029408405840f2020412202841f1059807005901f100940f303b011107c41f104d805a03ac10002741e902fc1ca00a0029026005c00481f006281ed04340a90198104057c1de06b01440194087027c0b003c0092) else (if page < 3 then 0x7c40f604e416f03e01f1000c1f107c40c807c40f707c41f1030c0f5037012d07c40780374002056012a051802f07c40e107681f1029808d07c41f105d81f103181f1037c1f107c40fc02b81d10030043055015b03b40af07c41e007c41f1071417a07c419307c415206781f106501f1 else 0x7c41f107c413f02701c801900da07c41f107c40e3073808a04040a407c41f100381f101601dc0078095071c149070413d05040b7064408b05c811f039c14800401e603a406307a815303541f100ac14b02d014000c818106b415c03c40cc00d81f101800e8047402102381f100ec086)) else (if page < 6 then (if page < 5 then 0x7c41f102ec1f101341f107c41f107c41f107c401c02801f107c41b3006c1f107c41f107c419c0534160032416d01d40730610137020c00107c41f101380a204841700120138056804207c414f005c1f107c400907b01f107c401807c41f107c41f107c41f107c41f107c41f107c41f1 else 0x7c41f107c41f107c41f105cc1f107c41f106e01f105441f1059c1f107c41f107c41a307c41f107c41f107c417707c41f107601f107c41f1066c1f107c406c07c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1066816a02441d502641f1) else (if page < 7 then 0x7c41f107c41f101f41f107c404a06f80c201fc12f07c41f103981f107c40be07c4067045c1e507c41f107c41f100e8162012c1f103fc1f101e41f107c404407c40a701141f102501f107c41f107c41f1061c072003c07e02d4125058c1f106f410500fc15907c416900a80fa01841f1 else (if page < 8 then 0x7c417e07c41f101181f101e80d204a01f107c401307c41f106a81f101a000a07c403c07c4124074818207c40d104781f107c41f1064009e063c1f107c41f100541b9055c0ac05b014507c404707c41a0061407c07c41f107c41f104d41f1042c14303a807b07c41f107c414c0378142 else 0x7c41f107c41f107c41f107c41f107c403707c41f107c41f107c415d06e803807881f107c41f107c41f104301f107c41bb01dc1f107c41f107c416b07c41f107c41f105e41f107c41f106c01f103101f107c41f107c417107b804f05ec09a00cc00d043c0ba07c41f106641f107c4192)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x7c405704c41c407c419d07ac1f103341f101300aa06841e1074c0d9014806b02c81f107c410906c410804a41f107c41f107c405007c4035044c17d07c41f107c40a3066017c07c407107c41f107c41f107c40ee00b81f107c41f107c41f107c41f107c406d07c412606c804107c41f1 else 0x3d01a502400d404f01dd06d817f02cc05604d008506dc1af06f01f104681f107c41f107c41f107c41f107c41f1001c1f107241f1023c02607c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f102241f107c41f107c41f107c41f107c41f107c41f107c41c3) else (if page < 12 then 0x101f1079c1bf04c01e807c408207c40d703001f107c41f107c404007c41f107c41f1002c1f107c402307c400506901a801b818c046418606381a207c408005280e406d01d7014c05107580ef00c019f07c418d00f803d01d818800b41d407c40a807901a707c419602ac011041818b else 0x7c41f1034c1f107c41f107c41f107c41f107c41f1054013a07c41f107c413b03f41f107c412003f81f107c41f107c41f107c41f107c41f107c412706981a907c41f1046012305d41f107c41f107c41f107c41f1060c1f107c41db00d01f1026c1f107c412e07c41f1057819501d010e)) else (if page < 15 then (if page < 14 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1017c1f107c41f1077c1f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c401f074016e07c402c else 0x7c41f107c41f107c41f107c412b059401a00641f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c418007c41c607c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1045411607c41f1) else (if page < 16 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else (if page < 17 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1) else (if page < 21 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f106d41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f102201f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1)) else (if page < 24 then (if page < 23 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else 0x7c400607c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1) else (if page < 25 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else (if page < 26 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1) else (if page < 30 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else (if page < 31 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1))) else (if page < 34 then (if page < 33 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1) else (if page < 35 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else (if page < 36 then 0x7c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1 else 0x1f107641f1025808c07c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f107c41f1))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x7301b80d4067d80dc06a0339784b65e1299702b807c03001780a804c00e9702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede03f017803ebc0de02f013ef01f80bc04fbc07e02f015ef01780ac04f780ac04e00f9684a65806c01e00c005a02a0120032580ac01e00c005a02a0120032580ac03600f006002d0150092580ac03600c005a02a0120032580ac03600f006002d0150032580ac03600f006002d0120032540aa03500e805c02b011002aac0d602f015d581ac05a02bab01d80b4057ac05e02d015f602f01680ae500a803400e00520260120022500a803400e00600290120022a4052027012d4829c0520279302980cc03601700a004e022a701b809c00f9c06e027003d380bc04e007ce02f013801e9c06e02f013ee02f013801e9c052027003d380dc052027dc052027003de029013801f701780a404f4a03501280169406a02d012e501a80b404ba80b404a005a501a80a404b9406a029012ea0290128017501680a404b2e05701b805e5c0ae017003cb80dc02e007ae03700b801e5c0ae01f00bd701b807c02f5c03e017003c5012805400e006002a0120024a815406a0159501a805400b5406a015002d501a807402ba807402a005,0xe6b0e3d0e100dfa0de40d800d1c0cb80c540c260bf70bc90b9b0b6d0b400b2a0ac60a6209fe099a093608d2086e083f081007e107b30786072206be068f066005fc05cd059f05700542051304e604b70488045b042e040103d203a303750348031902eb02be029102620233020401d601a70179014b00e700b80089005b002d0000) else (0x50426b41096d0425340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01c00c004140060020008203c01c00c00418208102080870410204101ec0810407e0218102080fc0633e05f01f808003f01d00b803d3e05f01f807e03a01b00b803d7e04101f807efc08203f017c101f80bc03f7e04101f80de080fc06e01f8203f01b80befc08203f01dc101f80ec05f0407e03b01bde81f407a035bd01e80d405bf407a035016de810407a035fa04101e80d6080f406a01d8203d01a80b6080f4076035b903c80e406be4072035014f902080e406be407203701acdc25b37094cd816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b7701f80dc02fdc07e037013f701b80cc02fdc06e033013f701f80dc067f80dc0660179a84b66a1299a01d007803801a80c80480149a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803c01c00d4048014b503a80d402b6a0350128057a80f406a015ea03d01a8097d01a809402bd406a033012fa0350198056d4166035019cc816407201d00d80660220095980dc06a033,0xe7b0e650e4f0e390dd50d710d0d0ca90c450c160be70bb80b890b250ac10a920a630a350a0609d809aa097b094d091f08f008c1089308640836080807da07ac077d074f072106f306dd06c7066305ff059b0537050904db04ad047f04510424040e03f80394033002cc0268020401d501a60178014a011d00ef00c20093002f0000)) else (if page < 3 then (0x6f02f813c08fbc09e04b007ef02f813c0973c096047007ef027812c08f7c09e04b023d342934d097d3425b4d094d3019805c028013409404400653019806c028013409404400653019806c02e014009a04a00653019806c02e014009a0440066681b40ba04dda04d0228036e813409600dda05d026812f68134096045a501a80b404e026012c08400aa503280d405a026012c08400aa503280d405a027012c08400acb035813c0979605b027812f2c0b604d025eb02d81340979604f026812f5813c09a04bb604f026812e92141a484de92135a484be9212da484a69006802c01400920460220022900c803401600a00490230112900c802c01400920460220022900c803401600920460220022900c803401600a00490230022900c803401600a00490220023240d2049022e4812408e045d204902381172418e049023e3812408e007c702b812408f5c092047003e702b812408f8e04f024811e7812408e007ce04f024811eb813c092047a284572418a049022d1018806402a013008a04200262812408a005c502a812408b54092045002e502a812408b8a04d02481166812408a005ca04d0248116a8134092045,0xd7b0d4d0d1f0cf10cc30c950c670c510c3b0c250c0f0bab0b470ae30a7f0a500a2209f409c60998093408d0086c083d080e07df07b1078207540726071006fa06e406ce06b806a2063e05da0576051204ae044a041b03ec03be038f03600331030302d502a60278024a021c020601d701730144011500e700b9008a005c002e0000) else (0x161096d801c008003081780b80580285801c008003081780b005001057c27f5e06f01f80c005f02d013803dbe05f02b813ef815c09e01fbe05b02b813f7c0c205f027e102f815c09f840be05b027d7422b5c06e01f00c005d02d01500395c06e01f00c005d02d0130039ba05d02a8136e815409a01dfa06102e8077e81840ba04dfa06102e8157e81740b604dba05b02a8136ae14fab8526ae135ab84b6ae129ab03580ec05e02c015c0a4046ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05802b814808c016ab03580ec05e02c015c08c016ee057023805fb815c0a6017ee057029811ef815c0a6017ee05f02b814eaa14daa8526aa137aa84a6a80d403a01700b00550290112a80d403a01700b00550290052a80d403a01600aa0520220052a80d403a01700b00550220053540ba05500ad5029811402baa05d02a814ee81540a6045a98456a40d203901680a8053021004aa40d203901680ac053021004b4c0e6057029e9816c0ae053e605702a814ed815c0aa053a785369e149a784b69e129a703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00e,0xe5d0e470de30d7f0d690d050cd60ca80c7a0c4b0c1d0bef0bd90b750b110ae20ab40a860a580a2a09fc09ce09b809a2098c0976096008fc0898083407d0076c073e071006e206b406860670065a0644062e05ca05660502049e046f0441041203e403ce036a030602d702a8027a024c02360220020a01f40190012c00c800640000))) else (if page < 6 then (if page < 5 then (0x1ee07903b815fc81dc0ae037f207703380dfc81dc0ce057f207703980dfc81dc0e6057f503c81d406be40ea05501af903a819406bf40f207501af903a81cc06b710a7dc429b710a4dc428371097dc425b71094dc01e007103701b00d00500185c01e008003881b80d00500185c01e008003881b00d00500187882040e206f8103881bc0630207103781b6de15db7852ede127b703b80fc07003781a80cc02eb703b80fc06f035019809c02eef037813c05fbc0ce04f017ef035813c05fde07103780bfbc0e206f027f1037813c05fc40de067017f1037819c09fc40de06b017f103781ac09f6c07601f00e006d03501900996c07601f00e006d03501900596c07601f00da06a0320130059f40da04d016ed032813405bc40da04d016fd03881b409bc40da065016f1036819409bb40d604d016fd03681ac09bc40da06b016f103681ac09bd20790348127c81a4092029f20710348127c81a40ca049f20690338126c2157b08556c214fb08536c2149b08506c2135,0xba10b720b440b160ae80aba0a8c0a5d0a2f0a0109d309a5098f09790963094d09370921090b08a7084307df07b007810752073c0726071006ac0648061905eb05bd058e055f0531050304d504a70479041503b1034d031f02f102c3029502670239020b01dd01af01810152012400f600c8009a0084006e00580042002c00160000) else (0x5b82bc1520a7e405a02b014a0a20420092a414a085012f282a414a085e505682a414b5a0a905282177817c0a004f825811c01edc05e028013a0940460072e014009904b0250110018d8050026412c0940440063601700a004c8258110018d805c028013209404400636417209904aeb02d813c097049021802dae09904b805edc13209700beb82dc132097d704c825c10f6e09904b821f5c13e09904bdb827c1320979f04c825c10f6809c04c025412408400a6a02d01380950490210029aa09d04a82175416a09904acc825410a015d504c825410b6a09904a82175413a09904ace826412a085ce057027811e08a043003b3015809c046822810800cc6053025811c088043801b10148094046022010a0048082040f20718103c81c40830207d03c8106040fa079030df42c37d096df010007d03d01d00d805c01e7e81f40da05dbc85c6f2161bc855ef2155bc853ef214dbc8526f2141bc84d6f212dbc84a6f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e2040f2075034c081e40ee0398103c81dc0d3e40ee075034dd81ec07e03b81c80cc05601b7b81e40ee037,0xddb0dac0d560d270cf80cc90c9a0c440bee0b980b420aec0a960a670a1109e209b309840955092608f708c80899084307ed07be078f07600731070206d306a4064e05f805a2054c051c04ed04be048f0479046303ff03d003ba03a4038e03780362034c03360320030a02f402de027a021601b2014e011f00f000c10093002f0000)) else (if page < 7 then (0x1f00c005c82d81680a801c7c02e416c0b40540260071820b904c80e7041720a904cdc82d4152099b905b82a4133820b905b8267fc1ee0bf05bfb02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b82dc14e097b905b829c06f6a0a504a80d6f416a09501adc82d412a035bd05c82d406be40b605a02cc1440920197902e81680b30510248065e60bb05b82cef81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02ebf057823c05f7e0af05580bff41da0bd056f602f01600ad0550290119780b005682a814808c0167602f01600ad0550290059d80b005682a814808c0167602f01600ad0550230059d80bc05802b414808c0165e82b415602dea05d02b01560a204500aba81740ae055828811402aeb05d82bc157d60bb05682afac15e0ad055dd82bc15a0abb805802a414c0a404400a3a01600a90530290110028e805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41720a9014f482a414a029e905c82a414bd20a905380a7a41720a9053f482a414e0a5b9054829c14bcc0b6057029c1440860135b829c10e027b7057829c04fce0a9053821edc1520a7013f382dc1520a7b7054829c10f5e0a9053809f9c15e0a9053d782a414e087,0xfdd0f870f310f020ed30ea40e750e460e170dc10d6b0d150cbf0c900c610c320c030bd40ba50b4f0af90aca0a740a1e09c80972091c08ed08be088f083907e3078d073706e1068b065c060605b005810552052304f4049e044803f2039c0346031702e802b9028a025b022c01fd01a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0xdf067832c09fbe0cf065823fbc1be0cf065ef833c1960c7fd076837419bd80dc06803341940c40266e034019a0ca0620230099d80d0066832818808c0267603701a00cd0650230099d80dc068033418808c02675833c19a0cbdb0678334197d00d8068032418c0c4044748364192049e90688324093d20c90628127a41920c7024e8832418e049cf063821c08fae0cf063811f5c19e0c7043eb832418e087e7067832418fae0cf064831f5418a085022f2835418a085cd062821408bca0cd06282175419a0c5042ea832418a085cd064831410b0006082f81780b80580282000c105f02f01700a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500103041720b1020e082f4172041c005f82e816c0ae04f00fbfc17e09f01fff82fc15e03fff05f82bc13ffe0bf05b80fffc17e0b704fff82fc16e0afff05f82ec07ffe0bf05d82bffc17e0bb05bff830417e03fff06082fc13ffe0c105f82bf0417e0b701fff830417e0b7c105f82dc15ffe0c105f82ef0017a0ba05a02b013803cfd05e827407bfa0bd0568277f41820bd01efe830417a09dfd06082f415bfa0c105e82d7f417a0bb056fe830417a0bb,0xdc00d910d620d330d040cd50c7f0c290bd30b7d0b270af80ac90a730a440a1509e609b709880959092a08fb08cc089d086e083f081007e107b207830754072506ce0677062005c905720543051404be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce01780149011a00eb00bc008d005e002f0000) else (0xff070837c0bffe0e106f827f841be0cf02ff0837c19e09fff070837c19fc20df06b817f841be0d704fff83841be0d7e106f835c19fc20df06d817ffc1c20df06df0837c1b60cfe106f836c1af0107e83841bbc00dd06d035019809c02e7e837419a05dfd06e833413bfa0dd06a8177f41ba0d504efe83741aa0cdfd07083740bbfa0e106e8277f41c20dd066fe83841ba0d5fd06e836c19bfa0dd06d8357f41c20dd06dfc03801b20d606a03200b1f00d906b035019009802c708364192099d906a8324133c20d906a8267841b20d5064ec835c192099e106c835c133c20d906b8327641ae0d504cf083641ae0d5f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0c604b015bdc1ae0d304beb834c18e097df06b834c12fe80dc06c03541a40c402a7a03701b00d506902500a9e80dc06a834818809402a7a03701b00d506202500a9aa0c504a8157d41b20d502aec835418a055dd06c83540abba0d906a8317d41aa0d304aee83541a6055dd06a834c12bb20d506983176c1ae0d3029f9835c1aa0d3db06b83541a7e00e006883381980c802877034019e0ca063023809ddc0de068033c18c08e02777837c19e08f,0xdbc0d8d0d5e0d2f0d000cd10ca20c730c440c150be60bb70b880b590b290ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f084907f307c4079507660737070806d906aa067b064c05f605a0054a051b04ec04bd0467041103bb03650336030702d802a9027a024b021c01ed01be018f0160013100db0085002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x3fc1ee0f305bff83dc1e60d7f807a83c81c80d405a01d3f41ea0e506afe83d41e60d5fa07b03d01e60d205901ca000f107703b01d00d00584001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41d20d1038f883b41d2071f107683a41a3e20ef07481c7c41de0e9058f883bc1d20d1f107783b40e3e20ef0768347c41de0ed074f7833c15e06fff07782bc0dffe0ef06781bffc1de0cf057ff83bc1d60cff107782bc0dffe0f107781bffc1e20ef057ff83c41de0cfff07883bc1cfe20ef07581bffc1e20ef075fe83b419a0adfd076839415bfa0ed0728337f41e20ed036fe83c41da0adfd07883b419bfa0f10768397f41da0eb056fe83b41d60cdfd07883b41d7f00e907303901900a80347883a41920a9e90728324153e20e907282a7c41d20e5064f4839c1920a9f1074839c153e20e90738327841bc0dc06c03401400608003841bc0dc06c02800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060e106e83641a3c20df06c8347841be0dd06cf0037c1b40d606702780bdfc0df06d035819c09e02f7f837c19e05fff06f833c13ffe0df06b817ffc1be0d7067ff837c1b60cf,0xdea0dbb0d8c0d360d070cd80c820c2b0bd40b7d0b260af70ac80a990a6a0a3b0a0c09dd09ae097f0950092108f208c3089408650836080707d807a9077a074b071c06ed06be068f06600631060205d305a40575051f04f004c1049204630434040503d60380032902d2027b022401f501c60197014100eb00bc008d005e002f0000) else (0x1af0576b4159ab0556a4051a705369c04da50526940499900c65c12d9700b6541290007f83f81fa0fc07d83e81ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d206603290107e83841830107e83c41c30107f83f41830107f83f41c30107f83f41e30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07eff077837c17ffe0f707782fffc1ee0ef06fff83ec1be0bfff07d83bc1bf0107f837c17f0007e83e81e80ec06e02f2000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0dd05e81f7f41da0bd03efe83b41ba0bdfd07a82f40fb0107e837417bfa0fb05e81f7f41f60dd03efe83ec1ba0bdfd07d83b40fbfa0fb07682f7f41f60ed06efe83ec1ea0ed8083fc1fa0fbff07e83ec0f7fe0fd07d82effc1fa0fb06dff83f41f60ebff07e83ec1e7fe0f705b81dffc1ee0d703bff83dc1ae0b7ff07b839c0effe0f707382dffc1ee0e706bff83dc1e6077,0x11fd11e711d111bb11a5118f11791163114d11371121110b10f50efd0d050b0d0add0aad0a7d0a4d0a1d09c6096f091808c1086a081407e507b607870758072906f906a2064b05f4059d054604f00499046a043b040c03dd03ad037e034f032002f102c2029302640234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0xf106782a40e204f014fe832415207d02480a7c41920a90388124053e20c105481c4082029f105f82a40e203f014ea82fc15205501f80a72c16e0a902580dc053aa0b5054815406a029d305a82a40a6035014f882b415207101680a7c41560a903880ac053960ab054812c056029c905582a409202b014d982ac15203301580a7f41e20a703e81c404fe20c905381c4092027fd060829c0fa041013fe83c414a07d0388097f41920a503e812404bfa0c105281f4082025f1064825c0e204900bfe830412e07d020805f24182097024810402f920b504b812406a017fd05482540fa02900ac02100ff81fbfa07cfd83ebf20f8fb83dbee076fa81d3e2070f783bbde06ef483a3d2068f08183be0deef817bba0dcee8173b2058eb835baa0d4e9834b9e0cee68333960cae483238e0c6e3811b8a0c4e28113820c0df82fb7e03ede82f37a03cdc80e36e0b6da82d3660b2,0xa7c0a3309ea09a10958090f08c6087d083407eb07a20759071006c7067e063505ec05a3055a051104c8047f043603ed03a4035b0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x2b805c013ac016004ea012602893011cc024c03130018009ff022c0fdfc07e005f8022c0e1e0070005f0022c0c1c0060005eb022c0adac056005ea022c0a9a8054005e7022c09d9c04e005e6022c0999804c005e0022c0816c036005d6022c0595802c005d4022c0513008b00c4c00600172600bfd078837c0fa07102ffe83c419e07d038813ff41e20cd03e81c409bfa0f106581f40e204bfd07883240fa071024f8837c19207102f8127c41aa0c90388154093e20d306481c40a6049fd06683240fa04d024e983341920530268127c41960c9038812c093aa0cb0648154096049d306583240a604b024fe83c418e07d038811ff41e20c503e81c408bfa0f106081f40e2041fd06a83040fa055020fe834c18207d0298107f41920c103e8124083e20c906081c4092041d306483040a6049020e9832417e05302480fff41e20b503e81c406be20c905a81c4092035cb06482d409604901afe830416a07d02080d7241820b5024810406ba60c9055814c09202bcb06482ac096049015e782d415604f01a80aff415a0ab03e80b4057fa0f105481f40e2029f707882a40ee071014fb835415207702a80a7c41aa0a90388154053be0d5054817c0aa029,0xde20dc00d9e0d7c0d670d450d230d010cdf0cbd0c9b0c790c570c350c130bf10bcf0bad0b8b0b690b470b250b030ae10abf0a9d0a7b0a590a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0x1fc0ac03f00b3c01580700167002b00c002cd60560158059a80ac02a00b33815804e0166602b009802cac02180b3001580400165b02b006c02cae05600b8059fc0a803f00a3c01500700147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028c005401000516c0a801b00a2b815002e0145602a0058028fe05181fbf80fc023f005181c3c00e0023e00518183800c0023d602b008f500a8023ce027008f00080023ae017008eb0058023fe04c01f8031e009803800638013006000c6b02600ac018d404c01500319c09802700633013004c00c4c010c031800980200062d813003600c57026005c018ac04c00b00315009801400628c130018980118063f812607efe03f004fc0126070f0038004f80126060e0030004f58126056d602b004f50126054d402a004f3812604ece027004f3012604cc00498102d806c013,0xa2d09fe09cf09a009710942091308e408c2089308640835080607d707a80779074a071b06ec06bd068e065f0630060e05ec05ca05a8058605640542052004fe04dc04ba04980469043a040b03dc03ad037e034f032d02fe02cf02a002710242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x9801ec00f0c00b180166005b002f02377e24308dfa2f3dd02deda62c9ff03c00fc070fe07001f80c1e00e00380183f81ac07e02b7803580e0056e006b01800adfc0d403f0153c01a807002a7003500c0054d606a01580a9fc0ce03f013bc019c0700277003380c004ed6067015809da80ce02a013bf819807e0267803300e004ce00660180099ac0cc02b01335019805402667033009c04cfe03f010fc00e0043e0030010f580ac043d402a010f3809c043fe06001f8081e00c00380103801800600206b03000ac040d406001500819c0c002701033018004c02060010c081fc0b603f00dbc016c07001b7002d80c0036d605b015806da80b602a00db3816c04e01b6602d8098036c005b010006dfc0ae03f00bbc015c0700177002b80c002ed6057015805da80ae02a00bb3815c04e0176602b809802eae02180bb0015c0400175b02b806c02e,0xa380a260a150a0109ee09dc09cb09b3099b0983096b0953092408f508c6089708680839080a07db07ac077d074e071f06f006c1069206630634060505d605a7057805560534051204f004ce04ac047d044e041f03f003c1039203630341031202e302b402850256022701f801c9019a016b013c010d00de00af0080005e002f0000)) else (if page < 16 then (0x9c0472808f081040438404201d8202100ee1010807e0808403f7c07e01ffc03e00ffc03e017db02ddd80ee7c03f3a01db603ba6013b804ea013d1028d880c684043440634404388086880271004c2009a200dc401b0803740134401f8803e1007f8027c01b1e00f9e02f007cf00f803e7803c00f7803c00ff007801e3401b3405a00d9a01d006da01d006cd0068016d0068017a00d002cb005c901480264802400b240120078e027003ce017003c7007801e7007801ee00f003c501280162805400b0e00785002c3003c6007,0x660064d063a061905f805d705b60595057405540534051f050a04f504e004cc04b804a60494047f046a04550441042d041a040603f303e003cc03b903a603950381036e035b034a03390324030302e202c102a10282026d024c022b020b01ea01ca01ab0197017601550134011300f300d200b2009300720051003c002700130000) else (if page < 17 then (0x4c822410b32089043e3829c10f4e097043cb823c10f8a0a5042e2825410b4a095042e2823410b4a08d042ca823410b260878b043d182164c10b1608587042f302980cfb81cc067dc0e6053f6077039eb02580afd81ac097bc0d602bde06b025ed035812fb819c04fdc0ce047de067013ef033811fb81bc0cfb40ca045f3039f581af9c0cfca065d6023b6053025df02d812ef816c0a7740b604bba05b029df02e816f88144093840a2049a204d024d102781265810e3810e2810fb01980aff01d80aff01d80cf88104063c406202982031014f101880b6080c405b880b4053c406202f82031017e202f014e202f016d6023,0x78b076907470725070306e106bf069d067b065906370615060005eb05d605c105ac0597057605550534051304f204d104b0048f046e044d042c040b03ea03c903a80393037e036903540340031f02fe02dd02bc029b027a02590238021701f601e201ce01ba019a017a015a0139011800f700d600b5009500740053003300130000) else (0x688334193e20d1067f0834419fa20cf064e8833c19b7e0bb055df82ec1677a0bb055de82ec1677e0bd05df88304163e20b1054e082c4153e20b1056e082c415b620ad054f882c415f820b1057d882bc153620af056f08304143c20a104ce08284133c20a104ed082741334209f04cef82fc13fbe09f047ef827c12f7e09f04bcf825c11fb40ba04f027012408adb04fdd827f6c13b7609d9f04ee802c014008e046022344163a20a1b1050e882274411b6208da1046e8823ec411f4208f8f046e782bc11f9e09f047d7827c11f9e08f043d7823c10f3e08f043e682b411b5a09d046e6823410b5a08d042ce823410b9608bab045c6822f24132089,0x7d707b507930771074f072d070b06e906c706a506830661063f061d05fb05d905b7059505730551052f050d04eb04c904a7048504630441041f03fd03db03b90370035b03460331031c030702be02a90294027f026a02550240022b0216020101ec01d701b501930171014f012d010b00e900c700a500830061004c003700220000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0xed05a02941440840168093841b80d80680280102079038fe83c41820bc05c0280081fa0e106082f01700b00207882e01520a604401a4051fe0b805b82c814c09601b780380102079020d402181080289804302100316c08604200db841920b804c8258110018ec06e03401880c00460130081fa0dc068028013005f02b813c0315206d83540e405a02a014c084012b883380dc05e028013c08c00ed806a830416a0a004c8220031f40be05e02ec1640aaff07883b01d00d005801c3f41e20ee07403401600709402a00d003801a80c0052005ff07b036c1b00d706a82580ad2c05601b007803501800b405200cd805b82801320940440063f41e20e106c03541a00a00306c035c16e0a90500264031b00b7054828013209600c6c035416e0b5050026412c018ff077035c1a00cf064823809dfe0ee06b834019e0c6047013a000ff07e83b81d80de06e02ec0fc07ce406a0330190084022009002800c004fd05802b41540a404600b2f00f804001f40f206802c00d4053e60d3059fb83cc167ee0f3069fa83cc167ea0f3069fb83d41e7d60cb055f683ac157ce0c7053fb839c14fee0e7063f7839c18fd20e7053fa839414bea0e5062f6839414bda0e5062f4839418bea0e9072f683a41cbe60ebf3073f5839fcc1cbce0e5df06d832fc41c20d1f10688327841a20c9f10688337841a20cd,0xf940f3e0edb0e850e2f0dd90d830d470d180ce90cba0c640c010b910b200abc0a590a1009ba09640900089d082c07d60773071d06c706640601059e052004a4044e03dd03bb0399037703550333031102ef02cd02ab0289026702450223020101df01bd019b0179015701350120010b00f600e100cc00aa00880066004400220000) else (0x34019c0b0057028013c08c045022010d9c0ae04f023c114086cc06401b00d005c02c014009a0490220030011fa0da06082f413c0920455c01e007103601a00a004f01800be000e106f03401920a004c8183fc1e20c105f02e0140040d706482dc1520a004c8062c00e004001f40c20580268082900c803401600ae05002781240116007002000c205e02e0162580ac03600d406002d0150032580ac03a81b006a03001680540190006082ec1700b005001025007902480e006e03501800bc05a0290045be2c9827813801e00e5e01f00f503c81d80d005801c00d652050018008001c00c0045a02a00e806801e00e006a0300148090028008d604302100ad5c08604200bbc010c08403867021810804ee004302100c1800a90538210080036ff06c035c1a40c604b015bf41f00f106e03501a00cd06082f016808c03e01d0099e00ed07503901980acbc03e010007903401600ae04101bd702600e206f0278063a01600af05482901100870147e83341780b00568290059fe0ee070834019e0c6047013a5c0ae05401b807c030014009801d0007f83f41c20df06082c014009c04902280810007f83f41b40c1058028013c09c04902280819e0c905302581100870036a0218108054cc04302100995303901a80cc064021008aa80d406001e40b8058022010006a014fd07c03d01e00ec07003701800bc04001f34019a0ad054828011c088fd07883841b00d50500183801a808003a01840b805802a814008802000a6683241600ad0500238111800860420102b010c0840164cc0e406a03301900840228003fc1fa0ec06e02ec16a07cff06d030417e09c049022bec1be0bf04e0248115fe0c105e02e01600a00206802c014008b0447f03dc1ac07903bfe83841820b805a82c0081fa0f107682d014a0a2042009338180071037810005ffa0e106c034018206002ef2832415a0a905302200510007f83f41d80df06e02fc17807ce1064826412c0940440063fc1dc0c105802bc14c08e0175882a408002e,0x16f6167916301599154314d2146e141813c2135e12ed1296123211c1116a10df109310220fcb0f340f050ed60ea70e780e490e000daa0cf90cb00c3f0bf60b930b3d0ada0a6909d1093908e308b40885082e07b0072606d0067a05e3058d055e052f04d80474041e03d5037f0343030702b1024e020501af015900e80092002f0000)) else (if page < 21 then (0x1fe0f106082dc132040ff07702dc1600af054823805d2805401c40920380148093fc1b40bf05d02bc1380920454a015006801c00d405a0290047f83f41e20e805802bc15a070b083e010007903b01d00b0038fa03f01ec0e406a03301900b404201d008b681740af04e024811e08adc06082b414009d04a7f83f41b40c105c02c014009c0490228081d80dc066832818804cb8830010004101f00f00715607f83841be0d603b01600ae04600b4001fa0f107402f01600ad05201c00594907802000e206c03401400617906b01d80bc05802b811802d7906401a00b0057028013c092008ff07883a01c20b005781c2000ff07e83c41d00c105e02bc0e0040e605b02b814e0a204300dc05f2e05701c409e03e017809a000fd07a03b01b80c105681f25c0ae03700f807603001780b401d0007e830417c0b00568280081fe0fd07883b81d00b005681c3b81bc0cf065031809dfe0fd06d835c1aa0caa0030010007d02080e005a0208003fc1820bc05c02c015e0a08003c41d80cf05802bc0e153021008802400a0030012500a803400e006e02f0148023681820bf057827012408a8003841bc0dc06c0183fc1e20ef07302d814e0a2043009a520f004001c40d806802800c3401600af050027c118088a403200d005802a8134092008a703380ee06e02b814009e0170077402c01520a404400bc04e007ec05d82c015a0a404600b2000ff07083701a009f0304001fa0fa076037016a07cfd07d83d41a00cd0620230099aa0c90520250118088042de01f008003c81a00b005501a80a78013209504281e40ea060cd06202901280880428012e00f004001c40d606802800c3601aa0b8050026411008500c7d03d81e80f306d8354164072b404201d008803c01c009002800c004e406a03301900b404201d008803c01c009002b041620700147f83c41dc0e807082c00e12c05601b007802d0150093fc1fa0f107703401600ad03850018008002080f8078038fd070830417c0b80568283541700a004c8258110018bc03fc1ee0d704001e40d005801c5e41e008003881b00d00500187c02a010007903a01a00b003801800a404c008,0x1875182c17c91772170f16ab164815e4155a150414bb143113e8139113131295123111cd115c1106108810250fce0f6a0ef90e950e320de90da00d3c0cd80c810c2a0bc60b700b260ab60a5209fc0998092708c4086e081707c0075d07070696064005ea0586052304c0044403ae037f032902d2026f021801c2016c00fb00970000) else (0x179043011804c016007002000f710420110048014006002000b490420110048014006002000b350420110048014006002000b2d0420110048014006002000b290420110048014006002000b790420110048014006002000b550420110048014006002000b650ad209804900600255f012408a009002ac915a4124012b2408a04302100140060025680450210014004ad008a043002800dda8e820f203970307503981c806a0330193a01c5c1cc066e2c6ed07201932618841740b601d00dae8169414409e011007af416fc144022bcc5bd051008ae8169c144022b785a704f007ade164c13801cb4c57d04e0072c915f4130018c9862305d00eb771b141b405add86c306d016b6383680b5b10d360d402a6c634e833809dbbc1c0060ed60fe03f76a3a1ec634fec234de9e33be9c33ae9a339e4c312e48310e222fde202fce102f4df82e8da42beff83f41c20db06802800c1fe0e106e033c1820608003fc1c20dc06782800c1a80b404e025410805501ad240a003001000380180089602b00d804d02080d406002d014c001fe0f1076033c1600709402a00ea06801e80e006a0300148023fc1fa0f407882ec15a07cbc830010004101e00e00600208003fc1fa0f407602ec15a07c9602b00fa04d01e00c005a0249602b00d804d02080d406002d0125001d80c005802b414808c040010407003501800b00414006002f410004101c00d4060020a0030010004101c00d405a020,0x109d10390fd50f710f0d0ea90e450de10d7d0d310cf20cc00c670c280be90bb70b5e0b2c0afa0aae0a620a3009fe09cc099a09680936090408d208a0086e0849081707e507c0079b0783076b0753073b0723070b06f306db06c306ab0693067b0663060d05c4056d051704c0044f03f8037a032402c0025c01f8018700d500640000))) else (if page < 24 then (if page < 23 then (0x53819c06e02801180174c06601700a00440218032500a803400e0060029011d30198084036017009c04401200500180094e06701b80a0046021803b5c1920b8050026411008700c6b832415e0a904c821eac15206b03480ec07202f01680b005702a010802c012d0058029414008e0440217f41e80d806a831013a08502a7e83b01820b0056829011802cfd06082f81700b00500102980fd06e835419806c028013408800ce004682140e206d0306c035c1820b704c82200314e06701b80bc050027811800f820b705802bc1520a404400a33c1920b705482581100870034001fe0e106e035c132060bc03e010007903401600aa04101af403841a00c90630310132088a403200b0057028013c09204400450018008002080f006e0300105302000fd07083601a00a003601800a004d0220032980fd07083740d80500268110019fa0ec05a82c015a0a904600b2ac0d603981600ae05502300dc02dfa0ec06d02c015a0a404f024811808a0167e83841ba0ba04f02481150007083701920a004c8182000e106e03401920a004c81825c10801800bd4829c108027fd07681b6de07203501980c80420115b40e406a0330190084022af81c80d406603201080454503901a80cc064021008a7e07203501980c80420114ac0e406a03301900840229381c80d406603201080451503901a80cc064021008aba0a0030010004201e00e0062ba05a01d00780380120055dc084022009002800c004b7810804401200500180094b021008802400a00300126604201100480140060025e41e407a03b01d00e60520195241c807403601a00ca0440125e41c807403601a00ca0440124f01780a003e018008003e01600700300114904f017807c02000f805801d4104f017807c02000f805801d4904e017007802000e80500197904e017007802000e80500192d02800c004000e0060022c2050018008001c00c0045e40a00300100038018008b8821808c02600b0038010007a4821808c02600b003801000796821808c02600b003801000794821808c02600b0038010007b0821808c02600b0038010007,0x180317b91762170b1681162a15c7157e14cc1476141313b0135a12dc1293123d11d91176111310bc104b0fe80f770f130e6e0dfd0d9a0d290c9f0c490bf20b8e0b5f0b300b0e0ab70a600a0909b2095b090408ad085607f2079b074406ed0696063f05db057705130489042503c1035d02f902a2024b01f40190012c00c800640000) else (0x16007002000fa07903081540a0020e605b02b814e0a204780dc05ffe0f1074033c182070a603f41c20dd03e01c40aa04d02480b68008002080f807003501800766c0b603b015c07c03801b80bc00fe20e707083041700a904401c00519e0c905802bc14008c0444b815c06e01f00c005e029003cb017a0a503e813406002d01264a310969cb260a204f0088039fa0ec070036c1a00c904281800995a011400a00300138a055026cb015807102680f006002d0124001820b805b82bc1400408003841b00d706782800c10006e83681820b805b82c01400850207e837016a0a004e82169c0ce03701780a004f013801ee00f003881ac0d005001800bc05bfa0da06082f416e09904b8248115f00f004001e40e807103601a00ae05001c00c3f41d80e106803341920850266c02dc1520a004c821c031c20d005802b413a08e0446a8324148099046022010bd80dc068033419208502653019807102e014009a044016d3819c06e028013c08c01f00bd581be0d603b01c40de06603201600ae0550278108044016009002800c004d506482b41520940440216500ad05282140d003801800a4011880ad0548250118088042fe83b01c20d0066831011804cf007702f81600a604701c005d0007e83841b60d806b8183841be0cf05d027012408aec05e02c015a08b0166803341920b0050023810bfa0e106c034019a0c10307803601700a004b02200e0018ec06803341880ba04f027012408c0450133b81c20d7067832411c04eec06e034019a0c40568132e00f004001c40d005002680b6e01600ad05482981100850145e01f008003c81d00d005701b80d7041720b70140062e01600a9053022006a02d0140096580ac03881b007803501680a40197807c02000f2074034015c0713405a01d007803801a80b4052014dc05e028013a09404668033817e0b0053828011808a044021bf41c20d506803241820a00304b816e0ae054829c0dc03e01800bc01d2c05e82b00e204d01a80c005a0249a02d00fa07901e00d405a02900a4001fa0df06d03041700b0050027012408a0207e83841820b705802b4081b00c105a82801320880428062500a803400e006e030014801f4018a0b00500238110085,0x193d18cc1869182017a2173e16cd165d160715a3153f14d91469142a140713a3134c12f51277122e11ca115910e910520fef0f990f430eed0e970e330dcf0cdc0c860c150bbf0b5c0af90aa20a4c0a0309ad095708f4086a081407be075a06f70686064a05da056905050494044b03ce036b02ed027c020b0173011d00ba00560000)) else (if page < 25 then (0x2c00e004001840b00570278083741a80b404a8248108014ff07883841b00cf0500183fc1fa0e106b8354140060b805802a414808803c81a4093fe0fd07d82781380920456601300638a0b40540294144035014ff83c41a20c105802bc15a0a502000bba41680a80528288108035014eb835414009904a022010e0188003c41d80b005782ac11e070fd07883041600ad0520230059c20cf05802bc13208c0447f835c1aa0d306082fc1380920454001fa0fa076035417807cbc03e01ac0cc05b02000f206802c0130083e60dc06c035418809402a6a82b4152099044021408b9008603401600a0049023009802c00e004001ffc1e20c105c02bc140040fd07883041700ad05001034019c0b0057028013c08c045022010c00efd07883a01c20b005681c3fc1e20ec07403041600af03859306601332015006802c014009204601c00c00520240046201c80d4066032015009804502100880096c08603b011807c03801b809802c00e004001e9208602300bc052016007002000f5a02900c804501a00b005702a814009200a0044001fe0c105e02bc140040a704200dc04f0007f83681820bc05802801380920450102000ff07883a01a00b0037813c05f2906401a00b0057028013c0920088003841b00d006082e01600a004902280c0040ff070836019e0c10500182000ff06082dc1520a00207f83f41ec0e106f03741820b0050024811407e0204001fe0fd07b03781ba0be05e81fb2010806802c01400920440120050018008002c001c20de064828013206080030416e0af05002640810006d03041700b0050027812a0920450102f00f804001e40e605802b80e006b64c1c0085030008ba01820b80548290110028a403200d0058028012402a005a403200d005802b8140092007ee06d834019e0c6047013bb01b60d0066831011804c9402a00d003501800a404c0089402a00d003701a80bc052008ad008a0248028013fe0fd070837c1a00c105e82481140608003f41c20df06783041700b004902280815208900c7f83f41c20df06e82e812408afd07083341880ad0264001b40c105e02bc14009c04902280810007883b81d80e80387f83b81a20b7057821c05dc20cf058027c118088,0x193e18da1884182e17d81775171f16fd16a7162a15c715641500149d144713d7138012f5129f124911b2115c1106107c10260fc30f9e0f070e7d0de60d750cdb0c840c550bca0b590ae80a5009fa09a308ff088e07f707a0074906be064d060e05b8055404f0049a044403e0037c033d02c00235021301b0016700e9009f00490000) else (if page < 26 then (0x29009904481a00b00500227f83f41c20de0680334140060dd05a025410805500a4b815c03b01b80c005e02d013003b901a80cc06402100cc0140060025f82e014e0a004c825011008400c7782e815c0ac0558288115e008102080c7c41ca0b805802b41520880147f83f41e20cf05802b40e19c0ae05601380635c0ac01880a7f41e00c005400c7c41de0c005401f8063e20ef05401f8082031f00600104063dc0bd05d82c015e0aa04700bbfc1c20cf06302bc09d6808403c815408803c01c00d404800c0040017c01600a605201c00d2028ff07e83d81dc0de05f01fbf41b80da05d02b414009e04c824811808a042da82b41520a604c82200510007f83e81ec0de05781fbf41b80ad050027413208c042fe82ec1600af056829011802cf006b02d80f20770386e02f014009d04c823010a01cda05d02841320920457f82c015e0aa053023805d40060020008203b01c00dc06bfe0f105b82c015e0a604700bb0016e0af05202640800288003fc1ec0ee05f02ac13c09c04902280fd0007f83d81dc0e006b033817c09e03f017b8419209904a02200ae03700bd9306a01535018a0540228017841ae09904a022010e0188003f41e80ec06e02ec0f9d00d8068032418c088022f402dc1600a905202200517807c03d41000790340160082035a703380dc06b02f013c09a046ec05e02d41600ad04280b3f41e20ee06802c00f2069024fb03781ae0d506302580ade20cf05f02bc14c02efd07883b81920a90384d016807902a80f007003501200178183c00e1a20c4052025010bac0b604b824811e016e2e0f003901c00d40668003fc1ec0ee06f036c19e0c603f013a920e603b01a00ce04f02300bc04d5606b01d80b0057027811806e01fe8471707981a80cd5406a01700b0055029011006b2803c812406e02f0148093fc1e20db067831811c04e9a02d00e803c01c0090047ac0b6057025c05c017a001f40c204101f00f0070030,0x161e15c71564151b14aa143b13cb1375134612e3128d1251122211e6119d1154112510c210790fe20f8c0f360e9f0e490df20d8f0d2c0ce30c800c370be10b7d0b1a0ac40a3909ae094b092608ea0894083d07e70791072006bc0666060305ad0564051b04aa04850449040003b4033602c50254021501b1015a010400ad00640000) else (0x10006082f016a0b004c8103f81de0ea073033815c07eb0038010006102e01600632805401e40d003501800a400bda8e07da810e0550248114084022009002800d4806401a00b004f024801e000ff07e83841b00d005d027010a060ff07e83041780b805b82c01412807802a00e006802080e006a005fd06a82b414009d042fe83601aa0d206202500a9fe0fd06082f01600af0500103c01520a704381c008203fad00c605b82bc13208a044002800d8a0c0042812408a040c002481000135406a03000f206102c013409204001a8052e00fd07683341000710340140061700a5050026412c0880428062000fd07a03b01b80da05a827812408a03e7e83c41d00e106682c00e1f00c804001e40ec06802c0124088038010eb02180f207602f015c09202600b0038010007c002000180099c06e02f014009e046018008001c00c0046002a414a04001a8097f41e20ec0740384160070a603300fa06b02e013c09a031f606f035c1aa0c904b021c0ade80dc06b835418809402a67832415e0a90500230111be0a3b881a00b00500248118088008b883380dc05e02b813c09200ea703380bc05b028013c09a0460077e836817a0ad04f02481150007e83681820be05c02c014009e049022a9c0ce03701780ae04f024803a8c092009d806a82d41520a004c8063f41e20e106c02740c1d80bc05682a814802c9483200d005802a81340920089a035416809904a81d007803801a80ca8c0814e06701b80bc057027812405f0007f83f41ec0e106f03401820b0050024811407e03001025006801c00d405a0290130023300d805c028013408803001000380180088003f41e20e806682c00e17807c01e40e806802c015c0700379401a007002f014809000fc80d4066026812408a0420110048014006d60670218108049023fe83b01820b005180b28c1320790348127f81fa0f807083781b00d00600280100060ff07e83841b80d80678182000ff07083701b00d70307e82c014608c0164001fa0fa07603701b20d506281f2000e106f035c1a00990304001c20d70678280132060,0x17c5176e171816c1165d164515c5156e14f0148d141c13d3137d131a12c41251120811d9114e10dd107a0fef0f990f0f0e780e490dbf0d760d200cbc0c590c030bad0b980b340ad00a5f0a09097e091a08f808a20859081007ac072e071906b505f60592050804b1044003e90360031702ce0292020801b2015b011f00ae00570000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0xee06082dc1600af04380ba9007902c014009204602200a401164c1580a204e00b004401e00e6803041600a204c824811c08c0456a833416a0a9051022810baa0cd05202501100859302dc15e06f01b00b80500270117903901a80d2049021008802400a003001264112028a0030008203e01c00d405a0208003fc1fa0f606f02f813c09c04902280fd0007f83d81c20db06802f814007e0307f83c41820b0057829811c02ea703380c205b028013c09a0460077e83841820b80568102e008003881b80d8068010d3819c06e02f014009e017003fe83c41820b505482800810007f83c41d80e806782c2ac0d603b01780b005702300dc00fbc0be05b828013e0990474a015006802080dc052007ff07702dc1600af05502a405d780aa03e01a8079034017c0b805802b815408804101aff83c41c20d704c81829208602300bc052016004001ef20c806002000d005802a813409204101f00e3841aa0b50548264031c20d705b82a4132018a403200b005002781240880079402a00f206801a80b40520088003fc1fa0f406f837017e0bc03e5e41c008003081780b8058b083200b005502801340920460044001820bc05c02dc15e0a0fd070836019a0c10304001fe0c105c02bc14004086042002e000e106a8334132060ff07e830416e0b005682800814803401600aa050026812408c0088003fc1c20d706482800c1f00a803c81d80e806802c00e006e03501780a40114e06701c40bc057027812405f4e06701c40bc057027812405e00eb003800f206102e01600a0041ff07e83041600af0568280081700a403c010007103401600a004f02581240880300045302900cc034017c0b8058028013c09a0490220030011bb8afa0da0510278138092045016804401e00e0048015ed07eff026412a07e00a8017c41a00cd056828011c088ed4148064021c0f206802a81400920420110048014008fd07c03c01da0e9073032015a068a481540880350148030010005d005802b813c09204401800bc04000c0047f023c10e07e03881bff81700b005202200fc0790348127f814c09904b023811007e024811c00dfc0c105f82d80fc03fef05f82ac14408a0155201fc0cc06401f80d005802801240100059402a00f204902080a4048008,0x19b8196218f1188b181b17c5177c170b1682166015fc157114f31490141f13d6137f131b12c5126e11fd11a7115010ed103b0ff20f8e0ef60ead0e640e000d9c0d2b0cd40c630c0c0bc30b6c0b4a0b000a9d0a2c09d5093108cd085c07f8079506e30631057d0567051e04c8041403a4034002b7026e01fe0181013800ef00640000) else (0x4001fe0f807883b01d00e006883301800b905682a413208804382000f207003081600ac04f026812408804101c00d403000c0040012e816c0b4059821c06e035ff07e83e01e20e807003001720b0043821010007e03c81c00c205802b013409204101c00d40500180040016000ff07c03c41d80e806b83541720b005682a413208704202000f207002c01580a004902200e006a02800c0030010005fd07883b41d00ce06002e4160099043821010004902080e006a0280100030010005c0040013c09204101c00dc05e02000600230015808003601040700350168080018005ff07e83e01e20e806002d016008704202000f206102c015c09a04902000e006e0350140084030008fd07903c41da0e60517f83f41e20e807003001720b0056821c10808003c81c00c806102c015809a04902000d40500180060023801a80cc0640300100079030816009e04d024810006a00c0040016000ff07c03c41d80e8070030016008003c81d80c205802b812408804001c0080011fe0ee06b834019e0870276b8300140088043810006a01800ad501a80c003c81840b004d024810006a005ff07e83c41d00cf05801c37715f414405a02100e804401e00e6a032018a0ad0548294089d00d706a83341920a2049022810ffa0f5075039816a0a2a204c8248114089ff07903c41de0e40516d03581a80d3049015c0ab0007e83c41d80e406e03401780b005101f00e1fe0f7075039016e0a2ea06d033819608a02d813ffc1fa0fb0730390145bb814409e04e02481140860278108044012007802ba81b40cc06582280b604dddc593051010804565414404201173035819c0c704c02180319d8c9a042ce864b021672324810ba01700b005482981480a2049022bf41f60e6072032c14409e04e0248115b40ce066032c11404aea06d033019608a02575036819c0cb045012bc81b40d606982480a5c80d40640314108044f207503981c80a2a2049022810c084ea06d03381980cb0456b03381900c7043011b981ac0ce063821808dcc0d6064031c10c046e606b03381900c70437203501980c80628113c41c00cf0608180052027003f4035c1aa0d006783241440920450216900f607a03781b80d706a832012808503401600ac05402801240100079402a00d003801780a400f980920450218098006bc832015006802c014009203801800a4010005a4035c18e08703401600a00490045200f205802b81540a004f02480a40100059601c80d8066032016808403c01800bc05a0240110078038012006002ab015006c03400f007002d0148090018008f607703a01ce0c60535e01f008003e81e40e605801c00df2683580add00b805802bc1520a2049022810e028,0x1ebb1d121cbc1b6219e018d4184a17c01680163714ea1412130512af123f11b4115e10eb109510250fdc0fa00f570f010e690e200dca0d810cda0c840c450c130bbd0b980b730b4e0ade0a610a1809cf0986093d08f408b8087c083307ea07a10758070f06c6066305e6050004a9046003c8035702cc01e6015c011300a2007d0000)) else (if page < 30 then (0x3e01c00a804001e40e806803081700b00380148090011fa0d505e02b414009d04cde026c0f805b01e40d005802b80f807a03801b80d404d2807f83f41e20ed06082c01500a0043821010007e03401840b004902000dc06a02c0148022f20d4054028013208703a01a00b8058028013c09204401a80a0030008f804001e40e807103701b00d005802800e0061fa0f807883a01a80c105802a0108079030816009a04901c00d4050008002c001fe0fd075035c1aa0ce0660304160099045021c09e04d0200062000ff07e835c1aa0ca06082c013208702000635815807903b80dc059ac0ce057012408e02eaa03500e805c02c0154088035002d241a80b605701a009a04901c00d40600290040016000ff07e83e81e20ef076036c1aa0a203e7e83c41820b004c023006a02500c0017a819c0cc065822809e04dd606702b009204701670035010007403081700b0055028011006a020002c001fe0fd07883bc1d80e406e035414407cbc03e0100079039816007003701aff83c41820b0054826010e02e00c6602100d805c02801340880350168050018008002c001d00d506082c0152099043821008002800c7e83c41da0e806703301820b0054821c108066032014009a04902000d406002801080633015c06c035814009e04d02200c005e02d01300875417e0b805382801320880438210031d80b0056829011602c8003fc1f40ee06b82f80fdfe0f107603a01920b005481240536007f837c1ae08003081600a0020c0040014009a04101c00d406002d0100038011fa0ec068033418809d0265802000fd07603541a00cd04c81e40c806102c014009804502080b00440060027c032018008404001e40d0058028013409204101c00d40600200040016f20a804201e40d004401a80a4028008002e402a010806802c01540a004901c00d4052008002f701f80e407003781a80cc06402100b8045fc0bf03f010407f4809a032016807403401600a004902280f0070035002ea033010e04c0248117f41e20ed060021c10004c02080e006a020f807b83c81cc0d605b01e7fc1fa0fa07883901aa0cd05802880f8070d706a82e014009904380633010e04c0027f83f41e20e806002d81600ae04001c009804902080e004c0200040016920f80600210100079034016008804101c00d4060020006002000b4006002d815c0ac04001040700350180083e01800a804001e40b0050024810407003501800a404000e0060023f41e20ed02600b2920f806002a0100079034016008203801a80a4040008c005402000d004101c00d405a02901000235010e0540027f83f41e40f107403401600a20385201fe0fd07883a01ae0b004c821c10807003401600ac05002481100116e07701f80e006f033013c09a04b0174d016804101d80e006e0350120053f41e60dc06c035c1aa09402a5690660248099fe0fd07883a01800b9058026410e08404001c00b0056028013009204101c00d40500200047e83541780a004e82641198c0af0548258110087a484001fa0f8076037018008003e01e40d005802080e006a0300107702f81600af054823810e02e,0x236a22b9226321b1208a1fa41f0d1e1b1d421caa1c611c181ba71b021a7719fa19a4195b18b7182c17bb174b16a7160f14f6145213d5138c133512c5125411bd116710670f820ef70e530dc90d8d0cdb0c920c080bb20b280ad20aa309be08e5085a078207460694060a05db056b0485040703960333030101db0185013c00630000) else (if page < 31 then (0x7e83d41d40e60720354145e40e6072033c19a0cb0516a82dc1520a004c821c0317007802000e2068028013c05f7906a82e014009904402100d005802801240880350120060018008002f802b010007103601a00a003c0168090019fe0fd06082a4132087042010006a02800c0017f41e00c1054821c10807e03c81a409204001a806000b2c05601c409a03c01a80b40532c05601ac0780300168090019c0c1fe0fd07d81c80d40660325b415802c0030013f41d80cd06082b414802cb682b00580220030012500ff07e83c01820a805001a008003801a80c40520089483fc1f00f0060821c10807903801a00b005002681240700350148060011fe0fd07a03541820ad04c821c0f8040d506082dc13208700c7802a0100071034014009a03801a80b4052008d706482801320940438063fc1fa0f0060828008003101600a7fc1fa0cf066832c1820b004e026411c0870204001fa0fa07603681aa0c104f024811407c8003fc1820b70580264081e008003881a00a004f01800bc04000c0047c021010007903401600aa04901c00d405a008002c001fe0fd07603541780ad050027813208703e7802a00f2069024d201aa0cd06281a00b005002480225208402a812406a024006002000b2807e83341820b00540218108079034012408203801a8023fc1fa0fb07883a41520a2ff07e83c41d80c105802a4132097044021810807903481840b004d0248104011fe0fd07c03c41d80d406082c015208604201e40c2058026812408203500c0022500fe05401f80f206802080d400b0007f83f41d80d505e028013c099046021c0f9fe0fd07883041600a904c821c10807903481840b004d024810406a0180045602a00d806802080e006a02d0148030011a80ac05401b00d005402681040700350045602a00d8068026810407003501680a40110007e83c41600a803c81a40980499483e010007903401600aa04101afc032010007903401600aa050024810406a008002ea03301900a804201a00b005002601240700350040016e014009904982200316808403c815409203c01c00d404800c0040017e01a80c805b02d015c07903a01a00b005002480f007003501800a4010005a483e01a80b605a01e40e806802c00f007003501800a401000594035819c0b605702b00f204902380e006a0290044001fe0f807883b01a80bf05c02d81680b005602a41440a004e026410e08403c81a00c205802480d40500180040012000fd07883341600790348127fc1dc0c105802bc11c087017009e500cc054021c0d004c01c00d40533407a82d00f203c01c00d4048014d606702a00920470144001fa0e906683041600a804c821008003501600a000bfe0f107603241600a902480a6680b403c81cc07803801b80d40492c05601ac09a03501800bc05b0007f83f41820af0568280081b00a004c824c110018ff07e83e01e20ec07483201820bd05802a010e08403c81840b004d024811408003501600a40300089403fc1fa0f807883b01d20c806082c01580a804381e40c2058026812408a04001a80b00520180047f83c41820b0057821c05c027,0x2363230d22b7226121fd2117208d1ff61f451ee11e7d1e171dda1d841d3a1c881b951b181acf1a3819e2197218db185017f9176f16cb163315f7158615151456140013011202119110f910070f7d0ef30e690df80d870ce30c320be90b520a60099408ef077a071606a6063505c4057b04c9046603f50391032d02e401a400630000) else (0x7f03580fc049023801e500fd078830415a0a804281a007003501800a40110007f83f41d80d505e027813809204501f2000ff07e83d81dc0de060827010a07e9604001fe0fd078833c1600ac02680f006a03001680a7fc1fa0df067830417a08594835414009904a022010c06802c013c09203701300600100079602b00d804d01e00d405a029bc03e01ac0b405602a00f207403401600a004d02480f007003701a80a40100060027e83c41aa0d00668214099fa0ec06a834019a0850264b01ac0ae05601c80cc06402b01340840350180018009fe0fd07b83c41da0d70514a01fa0f106082b415008c03400e006a0290130022500ae05602a00f206801c00dc06a0290046a02140a8006f1066830413208e042e702fc15c08f042fc035815c0ac05402180f2068030812407003701400300100078003fc1fa0ee06b83541820bd04c82140fc018ff07e83c41aa0c105e82d815009904281f80f2068030816009e04901b80a0030008003ff83f41e20cd06082f415e08804281f8099fa0f106082d4132040ff07e83c41820a803c81a4092037013801ffc1fa0d706a83281820bd04c82140316c08603c815c08c03e01c00dc04c00e004001e000ff07e83c41d00cc05802b81580a803801840b0055026812408c03e014009801c0088003f41f40f807603901780b405981f00e9fe0fd07883041700a9043821008003601a80a00310006082c015007e02000d8050018f807003501900b8050026412808802c0063841920b004c822c1110c084009ca01fe0fd054026410c08403c81a008003801a8022a80d403c81700b005502200d400bfe0be05802bc15208703780bbb811c07e03781a80cc04e017007801e00a0037601f00e406d03501980c804c0160016e208402681240480140040017b01b80d5066832411804cf806a830410007903401600aa050024810406a008002dc02c0152097044021c06a0280128016f00fe07c035816c08003f01e40d0058020ea82e014e0a004c822010e018b003f41ba0d503c81840b0050020cd016807701f80f007003701a8090029780b005202680ff07e83e01e00d504381e40ee069030816009204101c00d40580180040016f01600a404d01fe0f8078035415208704001e40e8070030816009203c01c00dc06a0240100060010005e806a82dc15209904380a00317807c035816c08003c81a00b0041009db02b808203f011ff82dc15209904381dc07ffe0fd07b03b81ae0cf05f01fa9006802c01400920430045e02800ff07e83e01e00ec06e030010007c03c81a00b004101c00d4060020ff07e83e01e80f007603701800bc04001f2680b403a00e006a024009d201d80dc06682300d005802a81400980490230023d41680ac0528288108035016de01f00d605b02b0100079034016008202cff07e83b01aa0c1056827813208703e4a01ac0ac05401a00ac03801a8022f00f806b02d815008003c81a00b00410145601c80d406603200b000c004,0x21a7215e20b9202e1fb01efe1ea81ddc1d781c6b1c151bbf1b0d1ab71a1219871958190f18d318081770165715cd158414fa147d13e612cc1241119d112c10a2105910370f920f210ebe0e270daa0d460cf00c3f0bc20b370ad40a6309e508be0770070d068f065305fd059a0543045003c6036f02ca026701dc015f00ee00630000)))) else (if page < 34 then (if page < 33 then (0xb805682a414c08804280a3fc1fa0d706782dc15e07ef607703781b60d7067825809c049023801e500fd078030015006802000e006e007ee03f01c80de06a033019009c042017008a6c0b605a81d407c03801b80d404c0168003fc1fa0ee076035c1a00cd06202bc13c08503f0132000ff07d03b81d40e405f02dc14407e8003fc1f40f607702dc14e09703f7603701a00cd0650214099aa0c905b828013208500c4001fe0fd07b03981c80de05f02880fd0007e83e81d80d506281f00abfe0fd07883a01980c806002bc0e006102c015409e049020001fe01b00c005b02a014009904b022010a03800c7f83f41e20e806b83401800b004c82140e00490228102f208602300dc05e016004001e000ff07e83d81dc0de057827012408a03f6b835414009904b0214031fe0fd07c03bc1800b6057028013208e04282000f2069030816009204001a8023f41e60d706a831013209402a7e83e01800bf050021410007e03c81a40c2058024810006a0180046603200d806102c015409e04d024803000fc00d6067032018008003c81840b004d024810006e008003c001fe0fd07703a81c80d705d02bc13c09c04281fb5c1aa0a004f826410a018a703380e406a03301900c2050027813408c04201d008803c01c0090038015fc0bf05c02d81600ae054828013208503f00f80500189b02d80ec07301f00e006e0350135702b00e2031b805b02c015c0a90500278132085014006000f5c07203501980c804201700880140060027e83b01b60cf06682300999c07203501980c804e0210018009fe0fd077036c1820bd04281f80f207702700dee816c09e04e021406c0069482d00e803c01c00d405a02900a7802e016c0b0054828013c09904281e40d204900c7e82f01600ad05202300da02c9402d81580a803400e006a02f0148023f41d80d5067833410a04cf004281c000df00f0057021810007903881a00b00500278124070037017802000ffe0ef06782b8100071034014007c02f013003bc015c08003881a00a004f01f00bc04dfa0f107682600980188003fc1fa0fa078834017c0b705802a414407e037813c05fc0c2000ff07e83c41600a205082600f2069028012406a02f016806001c008ff07e83c419e0c105f02f415208503f4001fe0fd07c03c41d00ce066032015c08603c81c00c205802a813c09a04901b80d405e02d004001f5813008603c818409e04901b80bc030008003fe83c41820a904c0214058018fd06a82f014009d042ff02fc1700b605a028013208804281f80f206801e00e006a02d01480600114907c02d80f2076034016007c03801b80d40600290130022fc1700b705802a41400990468214050018f105f82e016e0b0054828013208503c81a409202800c5c02d81600ae054829011008501780a000fac0b604f025c12408601b801fa416c0ae053828810c026d705c02801320940440062500ff07e83c41820b7054026011c08503400e006a0180044a01fa0f106082a013008503400e006a02600c0022000c105802a00fc07902000e406a018,0x22a4224e21f8216e20f020661fe81f361eb81e471df11d9b1d1d1cb91bee1b571aa61a4219b71961186217ff1727169d15df153a14e413f1134012cf12a01209117f112910b910220fcc0f5b0eb70e540dd60d800d510c790be20b650b1c0a5d096808eb07aa071306b00667057504b6042c037b02f1028e023801e20123007e0000) else (0xff07e83c41da0d706a831015e0a004c82140fc05400c7f83f41e20e806002a00fc07001880b0051fe0fd07883a01c20b003800b8059ac0cc05b01e40ee04cd605b02a00f20770144b019c0ae05601c80cc064027013408403501800b400c004b003fc1fa0f107683a01b80d706a82c013208504001f80e006102c01500a002000c7f83f41f60ed06a828013c099042ff83f41e20ec07403701aa0a904281f00e0064fe076037019208503f0132920fe07c030416c08504001f80f206802c010406a018e0610007f83f41e80ec06e01f00e406a03301929210007e83e81f00f006e02000f807903881a00b005002080d4061f00f507802000f207103601a00b005002080d40610007f83f41e20e906f03701aa0be05482880fc07cf00560104063fe0fd06082e016e0ad0505241fa0f006a030415008504001e40d005402801240820350148023e01900a804001e40d005802a814009204101a80a4010007bc83e01900a804001e40e806802c014009203801800a4010007d605c02d814009904a023c10a018003d201d80dc068033411808503401600aa05002601240110007f83f41e20ef06b83401600a904782140fc0708003fc1dc0de06b82f80fc0778003fc1f40f306f035c17c07ea4835016c0a80340150070030014801ffc1fa0f8068030413208503f01e40d206102c012408203800c0023fc1fa0f106b030416c0a804281e40d20610278124011fe0fd06b83541820b604c82140fc079034812408203800c0022900cc064024811408603401600ae0500260126f00f806a02d810007903401600ae04101aca41f00f006402000f207103401600a004f024810807003701a80c00440120050012e00f004001c40d0050026811406000dfd06a830413a099042ea02d80f207702b8152e00ff07803bc100071034014009c030dc05e028013a0990460216900d506282140d00580280124011fe0fd077035c1aa0c104f026410a07e0208062000ff07e83ec1e80ec06e030413c09204501f3fc1fa0f807803b81ac0cf06082e016c0a704c825010a07e03c81c0031e00e006b02a414e08604001e40e006102c014009e0460100058010007ff07803bc1c00d1060829c10c08003801840b0057028011808202d00b002000fac0b805b028013c09904a0214030007ff07e83c41ac0c105b02a010c079034818409e049004001f5c1820b0054826410a0790348124031fe0fd06b830417a0b704c823810a07ed605b02b815008603c818409e049014002000f820b605802b815209e04c8214050018003ff835c18209f04c823a580d605702b00e4066032015809a04101a801800950085014001af208602b811806e02f004001e000ff07d03d81dc0cf05b827010a07e940300150079034010006a02f003c001fe0fa077035c16e09c04281fa500a803881a0070037014801e520ae04301dc0dc04601b80c005e0290130038010007ff07e83c81e20ef06802c01520a20387f83f41a00c0058026410a079034818409204001a80800112807e83c01dc0c005f02dc15e0a804701e40d004001a80b8011dc0be05782b414c08e0175501a809904a82140e805c02c0154089fe0da05f82dc138085,0x2418236722dd226d222421db211c200f1f9f1f081eb21e001d661c8d1be91b441b151abf19e61928185c17df172d1688162415c01542146a13b912ee125611cb10be10400ff70fae0f300eda0e690dd20d3a0c550b700a7109f4093608b9083c07a5071b06d2062d05fe059a051c04ab043a03d6032402a701e9011d00c700490000)) else (if page < 35 then (0x3f41d80e80728354152085b003f41e20cd04281e40c2058028013008a0410165301fa0f107681840aa05002200b0019f00e404001e40d8068032816008803801a8093fc1fa0f106e03341520a204782140fc07c038003bfc1fa0f1060828811008502000a0030006ba05c02d81440a004f0270128092045022010c03700c001b2602e814409e04e02481140860110048014006fe051024811408603f001b5019806102c014009a04402180d4019980ac036014009a04401a80c001800b9683300d8050026812808800cff07e82140f20690248100030009a204c024811408600c001bfc1fa0f106082a413208503c81a40920400140062c983681740a204f027008402200e70835414009904982200319c08003881ac0d0050027813408c030007510218108023b803c015808003b81c80e2068032014009a0300030013380b404e02100e803c01c0090018009ac087033015809c0470090018009ac0b603c81dc0877807c035816c08003c81c80d406803301900b00410030012900d7053026411c08804381a00b0050024811000d700a004c825811005501a806002b700a6033010007103581a00a004d02200c0019ac07203501980c80560210018009fe0f106082fc1700b405602a41440880430210051700b4050027013209604402100aa03500c7882e01680b005602a414c0a2044021006a02d0147f83f41f00f106082100f2069030816009204101a8060013e00840380012a01440840140012601080180027f83f413208403c81a409204001a8060013fe0fd05802a01400490200027f41e20ee0760384160070fe07e81f80f2069024803c00fd80bc05682a410a02cff07e83e01e00ea07403901800b405482140fc07903a01c00cc06403081600a8049022010406a02d0158070030008ff077033c16e0b005782a405d34066831016808804281d00aa03c01c00d406402dddc57d05101840be04f02100e804401c9702b808203b01800bc05a0260077402d41600a904c8214051e00e805802a413208803800bc050027003c001fe0fd07b03b81da0dd06a82dc10a07e8003fc1f40f6077036816e09c04281fa900ce064026010a06802c01240840188003fc1e20ec06483000fc041018fc03c41920c005a029013008801c00a0031e80dc06a832413208502a4001fe0f1076035010a07002a003ffc1fa0fa07883b81da0d706782880fdfa0e106e833c1740b00490230114088da06802e8160099047023010b48067032015008503401600920288003fc1f40ee06b81f808203f01bd201a80ce06402140d005802a0127541880a404c823010bfe0fd07883bc1da02e0167f83f41f00f106002d813008504001e40d2050024810406a02000c0023001000500268104070035016808001c008,0x1f5a1f041e5f1de11d4a1ca61c1c1b5e1ac41a6e19f11974191018a0184a17a6173316dd16531624157214f514851449138a12e5127511dd116d10c9103f0f9b0edd0eae0e720e430db90d560d000c9d0c540ae00a7d09d8095808e708910807077c06fe0680060f0585052f04be044103c4036102f0027f020e01c5016f008a0000) else (if page < 36 then (0xff07e83c41d40e406802c013007903801a409a04b0248063fc1fa0f107603841aa0a905101f00e1fe0da06b82e814009c049022810e03fe006b01e40ee06001bff83801b00d204c821c0c004f024811ff41e20d50540180050018fd07883841aa0990305381fe0f1077835019c05e02b81500936e0b0054829013208804380a3e01ea0eb06a02d00e9fe0f1077835819c0a905202200e2049023810407e028d6067016809204701d00780380120050018009d20b4054829c14009c04c821c10805501a8063fc1ac0ce05f812408e04101fc001c20d40680324132096049022010806002a80d40314e06b033816c07903b81c80dc06402f015c09a04901100480140060025b82a414009904b02501100188003fc1fa0e105402800c004e02600a25210007f83841b80d4068028013206803001600ae05402801240114807083641a80ce04c81a00b005702a0140092008aa03f41c20dd06a01d00b00550220052000ff07e83d81dc0e106782dc14009204501f80c14c07e83841ba06b028013408800ccc04201300097908003f41f00e106a03401800a804c81e40d006002c01540a0049022010406a02900c5201fe0f107082b013206803001600a004902200b00119c0cc05601c80dc06c03301900a004d023011005800e00600180099c0cc03701b00a004f026812808c0440070033fc1fa0f1070035018009904201e40d206002c0124082035fd07883b41c008403001100820350180050018008002f603801780b005202300c002cff07883801820a6047018005d2907c03801aa0c104c82100f206803001600a004d024810406a02400c5201fe0f1070835014009903401800b00540280124088008a804201e40d005502480d4060029006002000bfe0fd07882c015007002701300510007f83f41f00e106b03501a00c105e02c015009904201e40d006002c01540a004902080d4030005b605601e40ee0570166802fc1700b0053828013a099044021c108018a483e010007903401600aa035014d40210050004ff07e83c41c00b00300144093fc0fd06c03501a00c104201f80e806002c01100480140044001fe0fd07883001600510248102f210007e83841a80d004c81d00d006002c01540a004902200500110007c03501a00c005402100f206803001600ae04902000d40310007083501a00c904c8258124088042018006a01800a7f83f41e20e106082e01400920440180081a808402a0012500b605702b015006801c00d4052008ff07e83841b40c105e826410ffa0e106803241820990300177e015008404001e40d005802a812406a029004001780144084030001338198051024fe83841aa0d00608280132060ff07e83301820a904201300800350140062000ff07e83c41820a904c82100f2069026812408003500c7e83e00fc07c03c81840b004901a8063c018008003881a00a004d02080e006a02d0105c01e00ac04001e40ee07503901c40d005002680d40600060027f83f41e20850248100030009ff07e83ec1ac0d3049014b5819c07203501980c8049023810800c004,0x22e4222621a9212c20e3206620101fc71f491ee61e9d1dec1d551cbe1c5b1ba91ac31a6019e21909186417e6174116d016a1158714d513fd136612a811f711941131104b0f8c0ef50e850d440cfb0c640bf30bc40b610aa30a320959088d07db0751072206a4064105de053a04fe04cf046c03e2032302a6020f014300e0008a0000) else (0x1c80ac03a01a00ca04d02200f006002d0120033fc1fa0f8078835015009903f01f00f205802480d40500188003fc1fa0e105402800c005102480a29c0ff07883bc15005e028011805000ebc05502000ff07e83e01c20d406802800f2068030017c0b005702a8110082035fd07603841a00a804601540920450144001fe0e807083581a00c9063026410a06002b806000f5406a01700b00550290134092035a404001fa0e106802a013206803001600aa0500248118050008ff07e83e01e20e006a02640fc07c03c81600920350140062900ff07e83c41d80e005482140fc07103401800b0055024d202000ff07883b01c00a903401800b00500248110010007a483fc1fa0f1076838018809904281f80f207703a01c00d406403001680a004f023010406a02800e0023fc1fa0f107683801520a203f01c00c0049023801e900ff07e83c41c00a903801a00c005802a8134092008003cb815c0a702080ec06002f016803800ffe0fd07c03c41c00d4060026410a07e03c81c00d206002c01240820350140063fc1fa0f107503901c00c9056026410a07e03c81c00d8069030012408203c0140062000ff07d03d81e20d006702dc15c0a9050026410a07e03c81a409202800c003a580ac054829410a06c01e00c005a00cf807003501900b8052828013208804281600312e05701b8082037017803800ffa0ec070030415208503000b3f41d80c105682a410a02cff07e83e01e20e006a030413208503c81c00d206002c01240820350140063fc1fa0f8078835013207e03e01e40b004902000d4050018fd07603841a00cd06202140990007f83e81dc0b705781f80f207702bd241fa0e106e83501800b805b82a411008503e01dc0e206c02c015c0a004d02481100800350140022920b7054829c10c04600b0038010007bc04001f007e03e01e40e807203801a80d006403001600ae04202000e00454907201d00d8068032811006a02dafa0ff07e83e01e20ec07083501800a9051026411007903801a00c0058024810006a018003ff83f41e20e106082a41320920440180081f007903b01d00d0058028012408c04401c0023fc1fa0f1070026410a06002000a0031fa0f807882100fc07c03c816009203500c4001fa0e106a8340132060e006b018009e049023e002f41740b40560270082035f806c03001680a804c822010808003c816009a04902080d4052018002e402a010806802c013409203801800a4048005a483fc1fa0f807883b01c20dc06002a414408003e01e40d006002c010406a030,0x1ce91c521b941b161a981998191b186917f8172c166e15af14f013a212fe123f11c110c20fb60eb60e380da10d3d0cda0c840b920ad40a7109f308b20834074106d005a7051d04860409037f032802df027c019701000000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2347 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (6523+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6523 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6523 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6523 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6523 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6523 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6523 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6523 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6523 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6523 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6523 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6523 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6523 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6523 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6523 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6523 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6523 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6523 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6523 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6523 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6523 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6523 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6523 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6523 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6523 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6523 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6523 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6523 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6523 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<6523 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<6523 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<6523 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<6523 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<6523 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<6523 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<6523 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<6523 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 43, refAt (2304+i.val)<6523 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2347) : refAt i<6523 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he27_32 : i<2048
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
          · by_cases he30_31 : i<1984
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6523, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2347) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6523, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2347
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88900b480594169e057302b4823041336108103ce8208403ae01e102d681fa411da03a5047a823cc0b22058502c5814e40b1a057b02c083964126a058302d1815940ac6056d02b5815dc0aea07df0641800dc0ffe0a17000881c7203130fe100cd812ec097204b702d58218c10c2085f070980404095e04b504748373c1212055904328284414b60e950263813340a1e018882d5c218c10c2085f07098040404e2013d04748242411aa0a9f06e7802f40ab2078504328085c041e021106528398414b61125074a81334107e0ab102d581cd40dea0ceb087a416ae031e0b7f00a0805cc0b56016903dc806120b57082100a483e0419ee00c5004c8025c0ffa07dd04a14066e1fc20271014e823a41b9e08d50484802f410fe0559042f8218c10c2086504ae813c4152602170253812841e8204c302658133421160291028081654116a088d0709804040313086304308217c10fe08d5014e802f41fc202710148814040b2a08b504468384c111607ab041f804f40f0a058f00c481d3c0e6a06f5067581c2404f200c50785849542079018980c782dfc10c60861042f821fc11aa029d005e83f8404e20291028081654116a088d07098222c0f56083f00da81e140336027909268060403120ca903df81ed4104206eb033f81afc018a125504a14066e10c60861042f821fc11aa050102ca822d4111a0e1303d583f840e72070d040381ed403360181013d811fc0e3a055301ba840420b1f0eeb04248163a0b2b085f043081edc24b9058f84038207c1dbe00c503d483c2c24aa118080a6c494c11d2118b09218373c1212122302ac848340b9205c502d482904096e004d00a6804a40b120c1d02558327c098e0e6102b8416260eae010103a2415c610be0121060e8388c24910129825b812e4097608e9046a8242410fe085f043082194042e0ca50096804a41cc20a5b074a8131c099a059b02cb8159c0e9a070b037b81d0c0f62080700c1803140f52086d043880bec00ae08b5003d80b04245608c308ef81c6a0acf050f02e38242411aa0a9f025782184096e0e2702ce813340b7208e908928160c0afe05a10263816dc0b3e04b902be8373c0b4e00bd02c3821fc0af205a502ac8173410be08630432816cc0b96056f06cd809c4021a010102df816541d3a074503a081c1c018a0e5303d8816240b4601830436821c405f608b502b4815c41fba02c102c7822f41456047d0461833cc08ae05b102a9815b405de057b02d5813fc1276050101bc80c540b0a058102e0816440aee056680c1c217c10ca0cad051780c4c0651014d83cb823a41b9e014d0097804e409560121008d839840e9d014d83cb8373c12120559010b832941cc20a5b0263827fc00a30121008d81d3a009b04b7025c812ec096a08e9046a802f40ab2085f04318218410ca0fe10709809c40202004d003981f0c00a204c90730811dc153604a107a08155c169e0e6f028080a7c05210051825a812ec097204b707f0801cc0f9a07bb03e18218c10c2085f07098040411d20dcf046a8242410fe05590028804dc09560445064f8296c092e04c7023e8388c0582011985c080f9a00a30fe10431812dc10c2085f070980404097604b908b5809c4096a08e9048482a7c017a055903c282194103e0edf006284954029a04a107a08136c1cde083f008c81d3c0d0e06c3008f8250c15620051014b80a4404fe027d02aa80e9c0e310051802c83c2c00a2085506e9805a40e32029f068c40466107e0edf040f80464022e114900a4805a4053e016f00c880a4400b2050104288155c08fe018280a6c12d41fc202710431812dc10c2085f07098040409720edf006284954097604af048482a7c0ab2086505088296c1d2a04c70266820fc0a1e066505588047c0e9d007384318218410be0e130080809c411d20909046a82a7c1b9e00bd02ac82194025e11cd009c812ac088a080d006281ea41cc20a5b074a8125424aa083f05a782ac4053e084901484013610c60861042f8384c020208e9048482354153e0dcf043f815640f0a0865010b8083c04220ca507308296c1d2a04c70266820fc156209ff03e181eec0f9a11cb08b58031410020687039a81b0c0e120df103408013402de007b0039805a402ca00df006a8053403c20a168400c218c10c2085f0709845ac0f0a11cb055f80164100211c90410805240d021040855fc05bc031a0b4f00c08295e08fe04988340c217c0f0a086507858016400ae0801017d8250c195a0329052b81a021563086304308217c1c26010103c282194103e0eeb076f82ff4207a080703d481a1c0cba06c3078582b9402de0aeb08e9805a402ca076b05158053403c20ad3056182a8c157e0aa70558838f417d509ff846a821fc10be0861009a8388c088a049701f3811f410de09fe85fec207c1dbe011703d4845242136014908b44290611d20dcf04848156412ba0a93010b812ac14820b2786b9830740e9d0a418484823a412ba021702ac82a4c09561109042f8218c10c20a41058dc043402021221070942906121208e904ae8085c0ab20a9302558442404e2086502788422c099a04cb026183d04094204a706e78235410fe085f0431821840f0a013700978207c1dd607c303dd81f3405060e13070e819940e9e0687032e81b0c023e0ae50575839140ee60a41044580bd4177a08b5016183f74058208bd023e835c40aa602e7027f80cac17fa07188520c1a1c0dea00c5092a82b84043e0f0b0026805bc00f6007300b48059401be00d500a68078422ad066587758207c022e011900cd40a0e11d2090904328223408a61177045a4066e10ca06c703478218c10be0861033282b9415d60e4503b981e1414820b270138820fc017a0283014880a8c053e0b1b0445822d41fba02c10515811f408ae045302a98322c02d60939041a8066a16370297037c83fa4004a0229058d40a0e107e085f043081e140a020283006c84964111608b5092ec3f740582125b823e8154a24b306f900628495415c2109b00268495e00f60072892ac009424a9) (ReplayFast.packedGroup 2 0x55702aa811fc08fa05af000880e8c074e0b4704608454c0fca0889016182f6c05e208b5015d8032c0f6e034b017d80c741f1e0c85058e8026405de0c970054819540e3a07190592809e4038211e107488061a002305c302e3821841c4e059d02d08218c10be0e1305f28167c0b4e05cd03c2821940b9205cb06cd815fc0b2a08b503d5821b410d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x18f00b9816f411d20909046a82a7c1b9e0587043f815e40b4a055903c2821940b6605c502b7816a4031204ab025083d0409b6059b070f838741cde05bb02cc820fc0a02) (ReplayFast.packedGroup 0 0x8c16fc0282))))
def a0 : List (Nat × Nat) := [(8,0x1e80d605241fe0fd07c03c41da0ea07203841a80ce06602a4132092045021810a07e03e01e40ee07403801b00d006002c01540a004d024811008203801a80a0030006), (38,0x2900ff07e83e01e20ed070835015209904281f80f207003001600a004902080d4050006), (40,0xd6067012408e007), (57,0x14807f83f41f00f107203841980ac054826410a07903801b00d006002c01540a004902080d4010006), (140,0x1d00d8068032418c0b00500238110085), (148,0xfe07e03b00ff07e83c41da0e106a02a413208503f01e40e0069030012408a04101a80a0030007), (166,0x14807f83f41f00f106a02640fc07c03c81c00b005002480d4050018), (193,0x3a01cc0b005702a414808804280bc050007), (196,0xa483fc1fa0f807883a01c20d406702a413208503f01e40e006002c014009204101a80a0030006), (205,0x5241fe0fd07c03c41d80e106a02a413208503f01e40e006002c014009204101a80a0030006), (321,0xff07e83c41c20cd054828011008503f01f00e000e), (691,0x3f81f80ec072038c0ff07e83cc1e20ef07683a01c20d406702b815209904281f80f206002a812408a04101a80a0030007), (696,0x5202000ff07403981c20d6068033813208503401800b00570280124030007), (708,0x1ac0d40660158092045), (711,0x2580e406b033815c0ac03b81d00e4068026812408e04402080d400c004), (714,0x2000ff07d03d81c20ce057023c10a07e), (725,0x2920ff07e83c41c20cc05602a413208503c81c00d806903001540a004902080d4050006), (1279,0xa404001fe0e807303841ac0d006702c015c09904281800b00500248118088008), (1323,0x8003fc1c20dc06802800c005f), (1375,0x25a10007f83f41c20d006702800dc06c030014009e04d023011001c00c), (1421,0x7e83b01c20d0049022810c08502a812408a006), (1427,0x14806b033819006802c0140092007), (1534,0x35819c0cc05702b00e406c03301900a004f026812408e04402080d400c004), (2346,0x7202b00e8068032813408803c01a80c005a00c), (2347,0x9682b80dc03e01800bc05400e), (2349,0x8003fc1f40f607082f813e07e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a3014e80a7c007204c9023b82a6c18f60cfd022b81154088a0e130080828cc026e0c8b00d481f0c103e07e10001805ac169e079d041a812ec15ca0ac3027982bac156e0f41056782acc0aae055103b6838fc06e2099b05518372c154e00dd01d28035c15b50039891180044056e0213090683f8416b208150929823a42316124306e782424017a0559042f8218c10c20865001c812ac1e8204e9027282c6c053a029b046a8218c10c2012f009b81f2c029a00c50540803e406f211e501e08159e1822055080a6c3b7c226203870541400e624460011015b8084c241a0fe105ac80aa4053e029d01388205424a608e908c58490c121208d5054f8373c017a0559042f8218c10c20785001c813cc096a04bb025c812dc1dea0e1300808158c029a083f02b3804dc0272044503e182d420acf0815040f83b7c108a00c503d4849542296016900bb840f20a0f08d504318218419a20555023e80e6c075e03a306e580c4e168e0b4280a6c3f8410c60861042f81564121208e90279812dc1c260101040a802f404e20213015b812ec1dea04b9025a8449416b202a5014e80a64052e029b046a821fc0f0a08650737813ec1076014d018180c940652037901ba821b410e202fb045a83e3c22f208990189815540aa205070543819440de206bd037a83b7c0df206ed05e1832e4026d0313843182184075e03a3007a82fdc168e08c1006580bc2029b029f014d8235410fe031300a64158e11aa08630430814740a3e0a2b063a814ee0fca0889066440c4e056e08150109802f410fe050704958141412520325019480de410ea0ea105ab8354a029b086304308155c0aaa0595023e822d40f56088905a782304025308ed029c400e611d211250484821fc10be086304308219409be0089058d800e2011304cb0263823a411aa0909043f8156410be08610432821b410e202f5017c822d41caa0e4b03db80b040b2a08bd045b8230c126602ef029d80de4240d003982658131c053a029b040a823a4195a0323019480de4062605e10097804dc0f9611eb00794004624a608e908c58490c1b9e1223005e81564241a086502e4817140b52014d014e805cc0286018f009f804f400220129001c8132419da0e610549811dc09420f41025d812dc1cde055702a8813fc0a020291013881d5c0dee0743038d82034018a07a900098037401120056801cc16a40b8a05c908c5848342446124309298053402e6018f009f804f40022012903cb8050c053a08e9048482354153e0dcf005e821fc0ab2086502b3812841e82056302bc844d4141a04bb025b839bc0b12003902bd81d340dee074303d882034018a07a900838015c152e056f027f814040e3610c302bec0a44002600eb0044c02240165057b8138804340522050102b7400e6107e0589002881e5c0f02078303be81dfc03a6013d00c780a74017a055902bd81d340e1606f703a181ec4100e07a9008183c2c13d20a97002581fcc0fee057d0121807c4142a003906484090e0396018700c0820d404860a1482bec20fc0a02027902ab8285408fe0d3882bdc23a411aa0909043f8156410ca02710080815dc052210f903a081c1c0a020375081181654202208b482bcc21941e8204a7047482424153e00bd02ac8130c099604cd08458136c0b6e05778028809c402020291028081654116a088d044481d0421f207b10840806040ae7047f02a94158e241a086509298159c1e8204a10253812ac2316124306e78004400a205a902e2817242446014d00b98063c027e013d00948074c053a05bd04748242411aa0a9f005e815e40ab2086102cc812bc097604b9025b8136c1cde0e27070e816740ac6056f027f814040522027103ab81d0c0dee071b03d48004c169e0a5700e1415be11aa087f0431821840f0a055702aa811f4074603a7046082224058602bb018e842a20ac7057d02cd801440b2e079703be81dfc027a0173014e8462c11aa0a9f005e816940b660563013881d340e160743037b81ec4100e07a904f482a5c169e09fb00b48012c0fe607f70417815a6165201e682b1c15fc0b76059f02c98171c0b4205b502d3823540b0e087f02e68218c10c205c902e5817140ade0d9b02d4816fc0522050102e18155c0aaa0595023f811f4116a05af03d5821b410d6088902b9815a42102099b04608161421f210a902c8823b4074a08f5047982d3c06ee031902c5814e40b1a057b02c0816b40b060577049a8168c0ac5059986e7801440f2e013f00c7823a4121208d5054f8156410ca04f102618132c099a108b02cc816de0eae11150385847c42456047f038d812641c9e05b1822a816ae2102055282ccc04fc031e029d00da82354017a087f013882d640522050102ca822d40f56088b0436822240aea074f067581c2404fa07af038c82a5c06ea00eb05c780caa0aeb0a9f03d88060408fe124d02a981c342102122b038e4159e2316124306e78004400a2059702d4817140b92120d09118494c029a017300c7804fc027a0129014e806d411d208d50484821fc0ab2085f0432831441a920d5505088296c1d2a04bb02638388c0336058909248166c0ace070b037b81d0c0adb080701a5415ae018a07a909174066e11d20a1102668131c1aaa090902ac8066c0e86074503a08493416c1012984748373c11aa0909043f8156410ca0217078d832941a920e61052d83a54098604c70266812d40252050f00288066c0e82070703d8848ac0e2e05658727848c2033708e906a4812ec14b60e6106288066c0dea0ceb038480d2e018a07a909178060a03370865048483a540a1e0d49025d8296c1cc20c5102ac81ec40302047f024c82d3c0f5607a9045a843ec0b2a122b027f81bb20023014d014e8494c11d212430911802f40ab2120d04328462c1fc2027100cd812ec097204b702d580a44002204c90730811dc038304a107a08155c0a020e6e8008c0534053a1223005e848341fc2027108c58490c24a6019b025d812e4096e05ab0148816d410c60861042f8384c0202057d0257812d40021) (ReplayFast.packedGroup 2 0x559027980224098e04cb00c181c2a01af0dcf002881e5c11aa0909043f8156410be0b59014e80a84027201310080811141a5a0495024b832bc1ae20453023f8388c1252051502c481d04098e055503d8834cc187603a30383400e624460011015b8084c24a608e908c58490c121208d5054f802f40ab2120d042f8218c10c2086507f0809c416b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4df02b181bdc0e860371014b80a74150e013102b880bec2492092d019440dc6017a087f042f82184051e10c3013f80dd40aaa0325080882e4a011308e908928242410fe) (ReplayFast.packedGroup 0 0x371825d812e4096e))))
def a1 : List (Nat × Nat) := [(8,0x7f83f41f00f106a02640fc07c03c81c00b005002480d4050018), (28,0x7f83f41f00f106a02640fc07c03c81600a004901a80a0030006), (68,0x3fc1fa0f107603a01c20d406702a413208503f01f00a804101a80a0030007), (107,0x3fc1fa0f807883a01c20d406702c013208504001f80f206803001600aa050024810406a007), (148,0x8003f41f40f406e02fc17607c), (166,0xa003f41d80d606702a410a080024811c08203801a80c0058020), (205,0xbc055029c14c09704b01fe0fd07c03c41d00e106b035019c0a9050022010a07e03c81c00d006002c014008c04402080d4050007), (224,0x8003fc1fa0f107703b41d20de05482880fc077), (289,0x55829c0d606701d80e406a03201780b0057028013c08c04201d00bc04401e00e004801c00a), (393,0x8003f41c20d006482e814009e04c8248114060), (421,0x2580e807302c015c0ac054822010a06c026810406a03001780b4050007), (440,0x10007f83f41f00f107683a01c20d606a034019c0b0054828013208804282000fc07903881a00c005802b81500a0049023010406a0300140060010007), (643,0x2f210007f83f41f40f607703841a00af04c821410007e03401800b00550268124082038), (669,0x1b80bc0500274132085), (689,0x2000ff07e83ec1da0e1068026410a060), (690,0x2000ff07d03c41d40e4068033816e0ae054828814009904281f80f206902480a003000e), (691,0x2000ff07e83e81dc0e1068030417c0bd04902280fc060), (692,0x3700f806002e81680a803a00f007002400a), (693,0x4b01580a905282140d804d02080d406002d), (694,0x12c07403981600ae05602a4110085036013408203501780b4050007), (695,0x10007f83e81ec0ee07483841b40d606202bc15209904281f8030007), (697,0x8003fc1f40f607082f80fc05f), (698,0x1780aa053825c10007f83f41f40f807b03841ac0d4068033815c0a004e02140fc07903701a00c005802a814009e046022010406a007), (699,0x1780a704001fe0fa07c03cc1c20da06b034019c0b0057028011008503f01e40dc06802c01540a004902280e006a007), (702,0x17809b03e016c08103c81d80d005802b810407003701a8094042007), (725,0x2000ff07d03d81bc0da05b827010a07e), (728,0x8003fc1fa0fa07b03841bc0dd06d02dc10a07e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x130818dc1d440eb2079b010a8169c053a021503cd81d640ea205a7009f809c4023607b102d18204411d200bf02ac8288c0522059f03a3812dc1a3604f1019080c6c099604cd084581c3c0a02002d05f7848ac160e00e1038f80b8406d1059f809e820440ea2011b041181d640f36055900808167c09e20a0d025d816820b3f013f00c7806d41022075103d881d64157a073b03648132c099a059f038780604030a01a9001682fbc00ea08330001820640b5300df072f4169e11d2055906b9848e4095605a5868d81d1a0b4708e9005f81cbc0b3208d301bc83f4c0e3e059704cb83154005e0295004f82c0c071606fb0148802a40036009882cec1d6400720669042f821840d26086303648308c15d60ae503a88046c1046027103cd80854017e08b104558241c1206013103a380a740276013d00808288c05220597015b820440b3a04bb025c81686152a06fa82cec19a410be086103498218c0d920c23057582b940276059700da81d440f620759043f8156410ca059d038f80dd40a1a0fc3016180b2c035201ab02cf830141e820555084880e9c0ebe070f00df831120b3f0811009f8063c0ea207b10265813340e1e018505f78057c01d60a9682cec19a410be086103498218c0d920c23057582b940276059700a0804fc11d20759043f800bc160e0d1f005481bec169a113100658025c00120fc301908293414ea04cd091581c3a0b2f072f02cc80de40e3e0c55001780f7e1a3e06fa801cc19a410be086103498218c0d920c23057582b940ea2011b0411809c40f360215005f800e407be081302cb81c7c0b3202b7086d8288c14020295014e800b40bc20a77053d837f40e1e06fb00108040411be088b025c8333406760cc105f48166e071a0a6e82ccc29fc0e5d05978409819a410be086103498218c0d920c23057582b940ea207b1008d8208c0f360215001782e0c1402018b009d809541bfa0d7300c2804340202063303a3822340b1b04b701f840f7e017e021503348217c10c20693043181b2418460aeb057281d44007207b1008d8208c04e20aed055e81cec0f360559043280c3c102203df0457822a411d608e5046f81bec0e1e001b053b80314005a029500c5801e402760b0301488449c1bfa0d730086804040e8e04b701f883b041832058d060280f94094a049f0725816440ebe027d02c9c09fc223e071e82c8c21fc05c610910831416361046079b0261813341c620e4d05e28185c1cbe000304ed40f7e0ea2030f005f80854007207b1008d8208c04e2079b02ac8162c099604cd038783854005a029500c5801e402760b0301488060424560dfd06b9828c40e3e010103af8143405c207470242810f4085e03df068d40c3e017e0215001c81ec402360823013881e6c0e5e08eb053f81c7c0b1604cb0187836ac0e1d058b83cd8156409e20a0d025b81bec0e8e0a7700808111e027601388187c00bc099604cd038782014211a0c14801cc046c1046079b0452822cc120e0131009d829dc1c2a070f001c820441baa0c17038f80c3c19810039838781bec116608ab0397831bc18cd001182ac8483410be086304308219423160011035b845940d6606a3048481e5c181a08e9001c81324194a019b04148111c017a0815015b82d64052e029d014f81614097604b9025b81a940d5e0bf9051982a1c153a061902c3c0bec2231058584748217c10ca08610431845940f2e09090279812ac1466012f03578160e021a12208223c23a40d6e090902ac8218c10c206ab046b82a74153e045504cd8407c0779019b8264823a40d6606b702ac833b41cc20a93064f81a941e8204bb025b8444c0d5e04470412804040f520d0b022b827ea0073120d042f8219410c208630008845940f2e118b035b824240d4606b3035681ac41046011b02bd800e4042602b702c182d620073120d042f8219410c208630008845940d6207b1008d8208c0d4608e903cb81acc0d5a118b035b800e40336029d088e804e40956010106aa81aba0337001108c581adc0d6606a304748483410be086504308218c22ca06b1008d81ec40072057b005e8208c181a027103cb824240ab2029101d4812ec097204b7035281abc101a010103d4804e4152e01b500b98063c027e013d03eb82d3c0932049502388111c0956019a81d4c217c10ca08610431845940d6207b1008d8208c11d206b7048481ab40ab2095d0278812ac094e0f410265813342116111d035381404028a018f009f8201c0302122b023f81aa40aa603a901cb80eac07420b47024c839440fae057f8065803da007306b10411824240ab20217078d8329418a20d4903578130c099a06a5025a812ec020207a9001c415ee241a085f04328218410c6116503588046c104608e90606809c40f2e118b035b824240d5a055903558235c23420c33080c803040d52057b02bf8084c05220583814e81606223a0139008081abc096e0bd082bfc217c10ca08610431845940d6207b1008d8208c11d20c0d03cb80a0c0d5e010103d4802242421057b835b81aac11ae08630430815e604fa0281035a811c41a410089835781ac410460909010b832941a9204c30266812d40976003988ff847220023055909068217c10c6086104328462c10fe1223005e8490c121208d506e78494c11d2001103e781f0410520823041280a0c0e86074103a28384c04e204c9073082a4c08ee0121064f8329409420f410737838840aae04ff0280833740e2e0291084b81c1a0023118b09218373c11aa09090911802f40ab2120d04318218400220213015b800e4011204c9023b831ec19fa044501b881d5c183a029d01478430c09cb027f08ea40dc60f2e0b59014e8307401af0a3303a24022600720797091180044056e021309298462c24860909046a82a7c1b9e00bd02ac8483410ca00510044812ac1e8204e90272804c4053a0b59065580a3c0eae053d013f8430c08aa111e8044c462c24860dcf001c801440f2e1223000880adc102a02130929823a411aa09090906821fc0ab200d703ab80dc40111) (ReplayFast.packedGroup 2 0x79012a80a4404fa028103af8120c19ae039b02cfc0e7c0b3b0bef03874162e235a04c9047e81e6c0ab20ced073082a4c0b1606fb025a812dc02420a7703a381d7c0276111305198127c1c95031b83348217c10c20693043181b2418460aeb057281d6404e20aed03cd8085410ca075104118046c0f62003902ce8168c063605fb015b80c862362))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe4b0715816440a02075f084a816ce04fa071e82d7c0484023605ad80928251c0ebd05a18264809c40f360215005f81cbc0b3208eb070d81c7c0b16081305c182804052a) (ReplayFast.packedGroup 0 0x5b582ac821941bfa01310086804040e8e04b7076080fc4180a03eb01f281294093e))))
def a2 : List (Nat × Nat) := [(8,0xff07e83e01e20d403f01f00f205802480d4050018), (28,0x1fe0fd07c03c41c00ce054026410a07e03c81800b005502480d4052018), (68,0xff07e83c41c20ce06602c013007903801a4092046022006001c00c), (107,0x2900d606603200d005802b0154092008), (205,0xff07e83e01e20d406782a414409803f01c00d006002c0124030008), (391,0x3fc1fa0f8078838015009904301e40e006002c015409e04902000d4052007), (397,0xff07e83e01e20e006a033813208503f01e40c005802480d4052018), (400,0xf806402000f206802c01540a004902300d4052008), (440,0x1f00d6066032010007903401600aa050024810406a007), (468,0x7f83f41e20ec06702a413008503f01f00ee07003401800b004902080e006a018), (495,0x2500e005601a00c003801a80a404c008), (547,0x9481a00b00500248118088008), (626,0x4001fe0fd077038419e0b7050024811407e03c81dc0c0057), (700,0x2000ff07e83841a00c1058028013009204501f80f2077030010006e018), (701,0x7f83f41f00f106702a413007e03e01e40b0055024810006a018), (703,0x14006002f408203e01c00d4060020), (704,0x14807e83c41c20d0067026010a06802c01540a00490230108030008), (705,0x1fa0ec070834019a08502a8130092045), (706,0xa404001fa0f107703b01c20a904c02140d005802a8140092018), (707,0xf807883241800b4054826011008501c00a004a018), (709,0x3fc1fa0f1070033c1600a805101f80e006803001600aa04901c00d4052007), (710,0x7e83c41a00cd065031011804c), (712,0x10007f83e81f00ee06c035c1800a8050027013208503f00e0030017), (713,0x2000ff07d03b81c00da04e02140fc07903b81800ae036), (715,0x9403fc1fa0f107002a4140099034018008003801a80a4010007), (716,0x3fc1e20e005b82640c0040), (717,0xfd06d02f41740af056824811e08a), (718,0x12e07002b80dc06001f00c0052007), (719,0x4b81fe0e006082fc15c06e03000c0052007), (720,0x3fc1fa0f8078838019e0a805102640fc07903001600aa04902000d4052007), (721,0x7f83f41f00f107002a413208603c81d00d006002c01180800350148038010007), (722,0x10007e83c41d00e005801c00c004c), (723,0x5201fe0fd078838015207003401800b00550278124010007), (724,0x1bb8afa0a202d010808203f01d00bc04401c), (726,0x7f83b81c00d006782380c0056027012408e007), (727,0x1fe0ee070034019e08e030012408e007), (729,0x1c00b603c81dc0c0057), (730,0x5201fe0fd07c03c41dc0e0068033c1800a8050026411808503f01e40ee07003401800b0055028012408c038014806002e008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65506764166e0ab20a9b022a8242408ee0cfd026482a7c0792072d0393828cc053a0291013e809fc23aa071481e4c156411d6099b01de802460a4605508045c09c411aa0c7b022281564153604570484811dc19fa04c906e781e6c042a00bf042f8218c10c20e130080828cc036a029d009d806a41446029101e483604056e009100458166c11ca08df07c2813942339059b805f808540f360a7701488218c121208d5023b833f410c2085f0709820940ab20a9b022a813241b9e0785067682a4c1f0a0fef02b1809fc212a06ec81e4c02fc042a079b053b8373c0f0a0d4f02e1817fc11d608130676405662316120d000880c6c121208d5054f821fc0f360215005f8218c10c2015902f08185c0792013b053b838541b0206f70385819540042088b025c822d4199a059b019d40f260e9a07b104118373c0eae0051046a824240f360215005f81564221211bd0222834b4092e049506b8811fc08fa045301e481d0c10d60871034080a54031611f106998061c02b60f33047282a3c141a0255065541a0614ee0e15037b81c2c0caa0ccc830bc0c6c0bc2081106e7823541212079b010a802fc0ab20271030b806d4053a018f009d8288c05220a77070a83754182e02b703c7819540c6604cb026681bac0e12070d0699849340ccb010d00808197618120706832ac239411be06ea8319c373c121205590278828340ac60f8503758487c0dd90617813880c6c0bc20dcf0028823541212079b010a802fc0ab205cd0222834b4092e049506b8811fc08fa0453028a80f242326086b0438804e40202058903a081ec40c2e029500c580a441a66027f087c813340c3303a102aa4185e14ee0e15037981c1c11ca0ccc82f0c373c00a208d503cd8085410be08630430817840e56075703a6829fc0b82082303d881c6c088a002f0009831620bc30dcf0028823541212079b010a8156410c608610138817840b9a0445024a8170408a6119306d781c9a0bc3087f005f8156410c60861014e804ec05220a77070a8178411be04cb02ff8222c09720a0d045a8204c11320b8307fe82efc0e2a033b04a081434074e038d065e417fe1f0a06ef013e829fc0dd905e1853b815640dd607030472836c40b8d05cd8484804c41466013308c9804340b97088d02e4c12dc1775015988c5848340022031b048481e6c042a00bf02ac83f8402b2082904098170c056e0a23014a80a7414ee05d1009781884239d05c387f0809c41b9e08d503cd80854017e0863043081e141a9e0a7f07e9817040b860445051980a7402760291053b83ff4095b11b507c240566241a0fe101388462c0022031b06e7823541212079b010a802fc0ab205c9040880564036a029d00c7804ec14ee0d81060b82dec0042001f02e8812b4088a0497024a811f408ae108301e4412b60f0a08d506e783f8404e202910425817440b9a090902ac8172c09e204ad074e4173604e2029104848156411ca08df037883e140dea0651033e81bac0b9a02750120c0904128504ad813880a441096090902ac813c4141a0a11025a81bc41dbe0f85037a819440cfa04ad0926809d404fa092504a182de404820ca882e8c242410be086304308043402020e13074e848820b9704cd02658131c04e20dcf046a824240ab205cd04728172a0b9b06eb07c281bd4249a0d2282e5c242411aa0a9f043f8156410c6086103c28222c09720c51019d828b4095a038d048d8230405760a2b01658475a02b3118b090680044063605c907f0809c41b9e08d50484821fc0f360215005f8156410be0863043080564088a0d2d024b812541ae2047d022b8114c0a2a11930709804041bfa012701e4821ac10e602cb01f3806a409c601b1053b847340a8f08e505064138e121204cb02a38165409c608b481e4c111411aa087f042f8218c130a0953017480b940ba205d301bf405660b920fe101388242411aa0a9f06e781e6c042a00bf02ac8217c10c6086103c2828cc1c26088d025b8114c07da03ef008680f24025e013303e481f4c0f820823040f81d3c0d0e065d036182c84164605cb089a8301411ca04ad037a83cd412220a770718806c4052a084d014880564037a082f06454172e0d86065d03438207c121204b704468114c07da03c901f781564145608d5067e82044153e0dcf043f81e6c10be086104328130c09960543072a838c408920eeb0160814f40a6e0a29041f8365c126e00cb037a83cd400360a770426803ec013e0159007b802640fc600d90041417261fc2027106e7823541212079b010a802fc0ab20863043081e141a9e08eb053f83f4c0b82044502e1820941466029d009d829dc0b8e04cb06b38283407160fef03764171e10c608610432846741116038702e2c37e41fba03bc82e1c242410be086304308384c111a0453067e83044139505c1847582424153e055906968125c0b77099b060880ef20893090902ac8217c10c2045307ef828ac13f9031b83cd80854017e085f04318218410ca0669034981b240eb20c23057582b94063604c90224816e40bf605ff02dd80adc1446029d02dfc4904146605bd825b81d1a0b7708e903348217c10c20693043181b2418460aeb057281d6404e2087f005f81cbc0b3208d301bc81c7c0b2e0fc305b48265c052a02c304cd840ec052105b98474846b40992079b02ac8327c19da0a93037d812ec096e123b000d8202c0e8e0131009d804f41a3e0a87070d81cba0893031b03348217c10c20693043181b2418460aeb057281d6404e2079b010a802fc10ca05a1040881124105202b7086d82804005a05e1001781c3c0e3e05b781d3832820893086503ac819a410be086103498218c0d920c23057582b94063605a104088132411fa0271043f81e6c042a00bf02ac8162c115e08a30454823ac11ca08df037d81c3c14ee00c503d7800b401f60295009d80a440b5e0b0302da81f240fa60825079a803dc0e8e04bb007080364207e071f028680b840aaa0cd7028a8120c090e08c1016183b0405da03c30224416d6099208fd03cd808540b69) (ReplayFast.packedGroup 3 0x1ce088a05fb07638125c092a0c9f062883554096a04bb02968152c2326007301de8353a0b8708e904848217c10c608610432828cc1c26088d025b8114c116a03ed03db845dc021a01598414804ba0117118b09068004406360dcf046a8242410fe079b010a802fc02b20477063d833f4088a008b07f081d5c0e8601210412804c402760a77070a81bdc0e1606550272c222c18c9008b846a831ec088a04c906e781e6c042a00bf04318218404e2008b02cd81394053a013b051180a4414ee0e1506ea80adc0caa06328272c09c412120477067e813240f360215005f8156414660745060e820a40b86029501488139421f105c3853b838540de6))
def a3 : List (Nat × Nat) := [(57,0x5202000ff07e83e01e20e8070834019c0c905802a414009904281e40d006002c0154092035014802000c004), (69,0x1fe0fd07c03c41a80a804c81f80f807902c012406a018), (72,0x10007f83f41dc0de06e82f817a07e), (172,0xa403200e206802c0124088008), (288,0x3901bc0cc064027810805e022009002800c004), (397,0x7f83f41f00f1070035013208503f01e40c005802480d4052018), (484,0x1fe0fd07883b81bc0dd06d030414009c04902280fc040), (548,0x3fc1fa0f1070833819a0c1057026410a060), (598,0x94035816c0ac05401e40ee06801c00d4058008), (625,0x2000ff07d03c41de0e9070837c19c0a0046022010a07e), (626,0x70833c1600af0568264110085), (675,0x3fc1fa0f1077034015a070), (717,0x1fe0fd07c03c41c20d6067832014009204501f80f207403401800b00550248100070008), (730,0x5201fe0fd07c03c41c00cf06002a014009904602140fc07903b81c00c005802a814009204601c00a4030017), (731,0x3fc1e20cf05b82bc14c02e), (732,0xff07e83c41c00cf05482880fc07003401800b004901c00d4052007), (733,0x4001fe0fd070837c1b40d006082c014009c04902280c0040), (734,0x1fa0f107683800c004c), (735,0xa403fc1fa0f1070032015208503f01c40d006002c0154092008), (736,0x3fc1fa0f107083601820a004902280c0040), (737,0x2900ff07e83c41c20c8054828011008503f01f00d005802a8124010006), (738,0x4001a00ce06082f01600ae0510280132092046022810a040), (739,0x4a02000fd06803381820b605802b81500a004c82140d004001c00d4052008), (740,0x7e83c41c20d0066831011804c), (741,0x7e83c41c20d0066831010a04c), (742,0x14807e83c41c20ce06402140d005802a812408c008), (744,0xfd078838410a0550248114058006), (752,0x3fc1fa0f807883841a80ce054026410a07e03c81800b004902000d4052007), (779,0x3fc1fa0f8078835019c0a804c82140fc07903001600aa04901a80a4030007), (780,0x8003fc1f40f607702ec16e07e), (810,0x7882c405c02c), (814,0x3f41c20c405702b409802e), (818,0x7e838415c0ad02a812408a02e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a681abc13dc0a1e090f041f821fc0ab208630430821941db60ee502098106409ea0a1b01ab8331a00e7013f08f9847d411d211ad0907819a410c20693043181b2418460aeb060982bb410ca090303a38040400e6019b0273844940af5019b845880b2410fe05590432830141e821067064c80c7414360419020e814f200e708b108f98483c0cd2085f043081a4c10c606c9061182bac15ca02c9043f8156410ca04cb026681384033604dd0387848ac1072071f003983b6a0753013f08f9847d411d211ad0907802f404e20669043081a4c10c606c9061182bac18260aed055e81cec0ab20865010b8084c04220f1b089281d1c0202057b00cd82574097604b901d4415ee0e8e0abd039d81b240ab20c05025d82934075306fb00d3c0504027a01730062820340f520a9703f981fdc02ca01a700eb8025c1cbe081b002c4066e116211f30907847d40cd2085f043081a4c10c606c9061182bac15ca02c9043f8132c099a04dd0387848ac21de071f0039c106412a5004388f9819a410be086103498218c0d920c23057582b94023611f506098010c0b4e063b06b94010e23e611f50474846b4241e0669043081a4c10c606c9061182bac182602c9043f81564042e0213078d81d1c0202013504838327c1782095d026181bec096a04bb0062848ca0023055909068218c10c2086508c580044042a079b002181adc0d66056f01d48132408ee05ed00cd801cc105205fb014e816141466102481d4c462c241a0011002181acc0ade0271035b81e6c042a00bf0045815ec053a013d051180a44056e03a9025d812e4096e06a5003281aba0adf0271035b8242410be086504308218c22ca079b010a802fc0ade008b02f6820440d0e02b70500800b4005e00330353816dc0d510687835b811dc0992090903cd815640d0e08af0472831ec19fa06a50357829dc018a0a33003183fc407ca0735825d830120d0f081102ac833b4152606a5025b829dc018a06af003183fda0bdb06b7023b81324121206ab046b82a74153e0581822a80f220adf085f04328218410c61165005f81564053a013b0511829dc1c2a06a5035381954097204cb02788204c056e0ffd03554022e10be086504308218c22ca06b1008d8208c121206ad02c04010e0022079b010a81564241a086304308462c10fe031b0484823541b9e008b04748010c1fc207570090815c40ade0477054d831ec19fa044503a1820940262013d02e18222c05ea04b90676817b4145a111082e1c20440ab206f7006283fda0adf001108c58483410c6087f018d8022c00860571040883f841b9e07570090823a411aa079b010a802fc10be074d0411815bc028a029d00c7804ec027e013d02e180adc0bf210c30147814340d0e0735000d817b4018a0a81068b81f140e16005f02f58374a0e6b08e902ac8218c10c20865037b8222c05ea04b90898828b42402052306058155a0e0f05ed0382c03141edd068780c781d340f6204cb026681c2c14620c4482e1c3f840e9a07b104748242410ca028303a18170c226a0a0d025d818ce00ca06f682e1c1d340f6208110474824240ab204cb02668422c23e2070b0287811fc24560bef038d803840aeb04ff02a9415c62426072a82b7c1d3410460dcf03ab83f8411d2090902ac82194221204ab02fd83a54122605708021c022c11d2118b09068004406360dcf046a8242410fe079b010a802fc0ab2086304308219404e20043023b831ec19fa044502cd8204400e60297014e828cc0b860745060e81f2410520ced054981bcc097601c180628255200e704c90138823a4017e0559051180a44056e0e6100e082a4a008702710045823a42316120d000880c6c1b9e08d50484821fc042a00bf02ac801cc036a029d00c7804ec027e013d051180a4400860633015b815bc0aea1135025b8158c1d3a0745087c8006c04fe0d1702aa815de074e070682bac014404e20291047482424153e055904328132c099a108b0287814040b2a08b50446822242326074102bb815d20adf0215051180adc06360dcf00218014404e200bf0148823a4121208d5054f821fc0f36055904328209402020687089a8327c14220a0d025a812ec096e05630250801941c3a0e6f037c8140404fa056f02aa81bb40b2a10810361c222411690687851180adc04e200bf0148823a41212055904328132c099a108b0287814040b2a08b50445822240aea06f5038481a06005a0d1e8319c462c241a0011018d8022c00e601b5014e8063c0276013d0021809c4017e021501488288c1b9e08d50484821fc0ab20863090981cb40e5207b10319809541a66047f00dc8126419fa0457092381c9a0c67118b0906800440636008b0039806d4053a018f009d804f400860863043f8484c0e5207b10138802fc042a029106e781cb404ea05590474846a40efa086103bf82bb40f02078300b98235410ca12150141812d4097604b9039381bbc0202080b03d48485c13d20169042a84862008702150511823a411aa0909043f8156410be0863043081e140a9602b700218384c111a04b7067e8355409e2054302714010e042a0a2303c28218c10fe054b015b809c4017e029104748242411aa0a9f06e78156410ca0043089a82844141a04b50257812ec0ac604a10715814040aaa0065037c809f40dda03a7084080e840b2a058f84448443a00cb00c507f84010e02020825010a8288c056e08110138802fc052208e9048481e6c0ab2085f0431821840f0a08650265813342116083f04878143c0a020595045a81eac1116088902c782dfc15ca0043037a819f40df206bd03758363c15d607f303fb837ea00870b7f0408809c4017e0291000d803141a3e005f07b6849540ffe004304258426c04fa124d02e6801940e0a05ff833f82de20b9b0b7700c0840f20a97121306a7401ce011608e908c5848340022031b06e7824240f36021502ac8219400e6005102e6812ac0bf60e95052d835541226119302b88162413fd00738474823541212087f03cd808540ab2078502e1812ac00e5) (ReplayFast.packedGroup 2 0x4a7037d812ec096e00c5040681d1c020207a900d38485c13f60a97002c805a406ee01d700f081f5c10aa123d020d8286a06af0073009f847cc23ea08e908d68483c0cd2085f043081a4c10c606c9061182bac15ca0c13057682af40e7608650265813342116070f09158243c0a1e0501038f83aac06ea0747008080d5c097604b9026d81bec224a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x669042f821840d26086303648308c15d60ae5060982bb4157a073b043f8156410ca011b03d88010c053a0173009e80ea416b20291015b801cc06ae0c9f04ad8283409e2) (ReplayFast.packedGroup 0 0x1ce002211f308fa823a4235a120d0907802f404e2))))
def a4 : List (Nat × Nat) := [(8,0x7f83f41f00f106a01f80f807902c012406a018), (33,0x14807f83f41e20d504c82140fc07903001600aa04f02480d4050018), (50,0x9602b00d804d02080d405a029), (57,0x7f83f41f00f104c81f80f807903001600aa04f02480d4050018), (69,0x14807e83c41c20ce04c02140d005802a8124030008), (205,0x1fe0fd07883b81d80d506882a413208503e01c00aa018), (211,0xddc57d0a483541980b405602880e806c02a814009a0440210104070035016808801c008), (224,0x12c05601b008203501800b405200c), (677,0x7f83f41e20e10548264124088030010000c004), (695,0x7f83f41f00f1054026010a07e03c81800b005502480d4052018), (696,0x7f83f41e20e106a02a413209204401800a8040), (698,0x8003fc1f40f306f02f816e07e), (699,0x1fe0cc05f82dc09802e), (701,0x2be85241fe0fd07883b81d00e006a83301680b005101d00e006002a814008804101c00d401c008), (704,0x1fe0fd07883b81c20de06e83681820a004902280fc040), (711,0x6d03401740b004e826411c085), (737,0x12c07f83f41e20d406782c0158054026810406a029), (742,0x14e06701c80dc06a03301900bc050023003800c004), (758,0x3fc1fa0f1067826012408a03f0180080018), (767,0x2b814c06602100d805c027011002800c004), (793,0x12c06a02b00d8054026810406a029), (832,0x12803400e006a02f01680a4010007), (865,0x3401600a004e8238110085), (898,0x9602b00e204d02080d405a029), (899,0x12c07882a40e204d02080d405a029), (922,0x4001fa0f107703a00e006d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bb025c81c3c0ada06fa8092c47cc0cd2085f043081a4c10c606c9061182bac15ca11f504748085c04260e6103a881ec402360559078d81d1c027a120f005e8304c10fe08b1009282934180a06fb025d80636101a0a87017d832b40652071f001f82c1c00260015082d81d7a024b021708fa823a423e60669042f821840d26086303648308c15d60ae5043f8131c0996019b0387821d40305003b88c58004423e611f50474846b4241a120f001c819a410be086103498218c0d920c23057582b94182602c9043f8156410ca003b005c806340992019f015b8072c09d2028b01e28110c1c320d6901f381d7c0c72012501e98460c1cde0c5d049c844840aae071f031e8004c04fa0a5f04e340a2e099211f303348217c10c20693043181b2418460aeb0572802e4182608650098830740b5e075f04508226c050b10f108894072e09920669042f821840d26086303648308c15d60ae5005c823a41826087f091f8376c079e04ab0098830740b5e075f04508227c086e0a1b018e8441a033f04c90474846b40ab20a93064f848ec0261018d88f9819a410be086103498218c0d920c23057582b94017211f50474846b4241e00bd060980b2410fe0559043281d44023607b106b9812ac078a044305e0835a407ce06fb040680384056e0621031c8063409e604b703a383b0c0fae106b01768175c085602e504628231c2306055080c6c0b2410be086502638137c1c46117f082b8395201c304ab04748327c1d2a04c7082b8388a01730907047e801ee1ae60750801dc462c002211f308fa823a4235a120d0907819a410be086103498218c0d920c23057582b941826087f02ac82194042e0213078d839840e8e075103d8800ec194a095d074a8130c098e04cb0266812d4097604b9028781c3c0df6080700c1803140f5202fb002b801ec161e122b03eb815940e3d003b88c58004423e6066909068217c10c20693043181b2418460aeb0572847d411d202170109839840ea207b1008d815641e360747089280844041e11ad0907802f400720c13057682af40e7602c9043f81e1410ca08b104528241c1b8a03cf062d832640df602f9017d80314101a07a900cd8301409760a87005c8063400f600a100e782c3c0fe607f7007080a1c051600eb004c802540016019f001d81c3c14fa10ff038f81d7c0026007d00e28070c10620e5e801dc12bc23e60669042f821840d26086303648308c15d60ae502ac8219400760fe7072781d7c17ea071e801dc20340cd2085f043081a4c10c606c9061182bac15ca075103d882bb4157a073b0164821940396050f0289843c40a36051d0725841340846075f0712838bc032e0e07072f800ec0606112680e5c19a410be086103498218c0d920c23057582b940ea207b1039d8155c0aaa08cb00f481d7c03ea018700e581234028e085d04b2407a605920437082d810a41ad100e188f98483c0e8e07a903348217c10c20693043181b2418460aeb057281d440f62080d058781fdc0fe601cf0050801ec031a016f014b803f4097600c508fa823a4224a00bd057682af40e7602c903c28219403d202730142803840e1e0a7d087f81c7c0ebe00130582807140386030504188470419860e5e8070c12bc23e60669042f821840d26086303648308c15d60ae503a881ec4241e0865007083f9c1c9e03a903af4038623e6120f0406847d411d20559042f82194083210ff0712803840aaa0e4b020dc0c0c1c0d00e1807080e6c01e904198406819a410be086103498218c0d920c23057582b940ea207b1057682af40e7602c904328104c0a1e05130878814741c96104d021181d7c1c4a0e2f00cb8381c246e0e5e8209c155c0aaa08cb0070803d4072e109e80f4c0a4c01320095042d8002c03d20b2d00a48059c030e045d04158079a033711f501648326405f208b108f9819a410be086103498218c0d920c23057582b9411d202170109839840ea207b1008d8483c1826055904328130c098e04cb026e839541c96070f07728415c0ebe019b01d4c1c7c006a01a7806c83f32033708e9043f8219406ea0e4f08078281c0aa602d70039c07d40919003988c58004423e6066909068217c10c20693043181b2418460aeb05728304c0ab208650138801cc017e021500d180a74031e013b009f804f414460291001c823a40c06060508d6816e40ea2011b03d88168c1022019b00d38283409e206fb025d812dc06af006503a34069e0ea207b10301823a40ab204cb02668422c0e1e018105f78143c0c0205f502a94066e102211f303348217c10c20693043181b2418460aeb057281d440f62011b0474846b40c0605f1009f8063c18260aed04328240c0e8e010100d38066c09ce057a80d3c19a410be086103498218c0d920c23057582b940ea207b102ac82194098e04cb02668138409ba070f00c082fbc22fe060102fa841a200730215005f819a410be086103498218c0d920c23057582b9418260865001c829dc1c2a05a1037d81954056e0cec80d1c085423e60669042f821840d26086303648308c15d60ae506098068c0c06035702d381d420347021508f9819a410be086103498218c0d920c23057582b9418260865001c8168403460829031d80adc21b501a38432847cc0cd2085f043081a4c10c606c9061182bac15ca003902d08132411fa0215005f809c41826058b04578228c115208eb04728237c0b5e06fb0387829dc0f5e002d014a82c0c052205b503e4820941e6a0747025d83faa00e7027108c58004423e6066909068217c10c20693043181b2418460aeb05728304c15da0abd039d8156410ca11f50907823a4017a11ad003981d4411fa04c9065280d5c053a01d305ac80a44056e0ced073082a4c193e06fb025083d04097604b7091d839bc22260747028081d7c020207a902ab8155404fa09fb0240812240e3e045d00d1807240742108103c68331c17b601a681abc19a410be086103498218c0d920c23057582b9418260357031d816fa06af08e902ac82a4c247205bc8039c462c00e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x86303648308c15d60ae5047e81d440f6208e90164821fc0ab2086502618131c099604cd0270813740e1e018108bf8060c24560e55076d8392c10ea071f02268116c20ae0e4f084081d7c033701f502a940496027a11f50474847cc241e0669042f821840d26086303648308c15d60ae5043f81564042e0213078d81d1c024a0ca504ae8131c0996) (ReplayFast.packedGroup 1 0x14f07a906f680ce40fee0391022d814f41d1a0273071580a4424aa083d013b8029c165a000b004b40c1623e60669042f821840d26))))
def a5 : List (Nat × Nat) := [(28,0xff07e83e01e209903f01f00f205802a812406a018), (29,0x2900ff07e83e01e209903f01f00f205802480d4050018), (57,0x70037c1b40d606702780ae04f), (61,0x14807003381900680300160092007), (83,0x2f014009a04001fa0fa07c03b01cc0e406c035c1aa0c005e82e81680ab05102500f807903401980b0054026811008404101f00f007003701a80c005a0270110060024004), (92,0x14807883801a20680300160092007), (112,0xff07e83c41aa0d0067032418e0c4054828813209404301c00a8046), (146,0x14907f83f41e20d504c82140fc07c03c81a40c005402480d4050018), (198,0x14909603a01c00d505802b01520a004c822010c085036018009a04602080d405a02800c0038010007), (205,0x10007f83e81ec0be03f017c0ae04f), (207,0xa403fc1fa0f1070033c1520a203f01c00d006002c0124010007), (209,0x14807f83f41f00f106a826410a07e03c81800b005502480d4052018), (211,0xb604301e40ae04602080e006e02f0130038010007), (229,0x14808003fc1e20ec070035419e0a904c82140d006002c0140092018), (244,0x1fa0df06b83541880a004c82140a8018), (322,0x1fe0fd07883b81da0d706a833c1440a004f026410a07e), (325,0xa403fc1fa0f1076835419e0c804c82140fc06803001600a0049), (386,0x53825c0ff07e83c41de0d506882a413208503f01f00c00540280118082028), (427,0x2580e006602b00d806002080d405a029), (521,0x14008003fc1f40f607702c015c0a904c821410007e02080f007003001780a0030007), (525,0x3d81dc0e8073831815e0a9)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f702aa832f40a220e4b082680cd406060e250703413d6027e013b00c7820440cd2085f043081a4c10c606c9061182bac15ca0c13057682af40e760865026581324099a070f03a882fbc0f5e0d17008d8037c01aa018100c28008410660df5072f81d1c0f4e07f7054b4072e09c2081108f9823a4235a0669042f821840d26086303648308c15d60ae5060981564039604bb025c812dc0df6074703d48019400c60d1f03ca800bc0f1e0131038f82c3c09d307d708354072e11d20669042f821840d26086303648308c15d60ae500e581d441e1e0d728270c23a423e60669042f821840d26086303648308c15d60ae50164821fc0e5e0599046980de4217a10070854822fc14d50125801d80854017e118b0008847cc0cd2120d042f821840d26086303648308c15d60ae5060980494028a029d009d829dc1c2a06fb038781954111604b9026580c8c10220dd5060b82efc0e3e0033019d83304071a08a5044c831d408b9032383978234c1b450125801d80854017e003908c58004423e606690906821840d26086303648308c15d60c13009280c8c097604b9025b81bec1e6207468191c462c241a0011001c800ec024a00bf010a847cc0cd2085f043081a4c10c606c9061182bac15ca00b9003a8304c064608af04518239411be06fb0387829dc0f5e002d005b813840ebe012101d4841ac026208250273c3fac0e8d04e183348217c10c20693043181b2418460aeb05728304c0592087f021b8416c12a602e3038f82c0c1fe604df82d781d420647003b08c58483400220039009282044017e021508f9819a410be086103498218c0d920c23057582b9401720075060980b2410fe05590432846b409e204f3015b80c8c0ebe0c1d0221812940c42049f07258318401960485038f8254c0fae08a7074c803c4179606fb026ec03ec177d048586ea81076052a09c68191c0b2410fe0559043182184086e032304a98233c119a0c75084840c8e0ab2018d027880adc017e11f303348217c10c20693043181b2418460aeb057280b2410fe071f06ea803ec052a045d06558144c0a2a0cc708038413406fe0c75022d8355a024b0215005f847cc0cd2085f043081a4c10c606c9061182bac15ca0c130164821fc0ab2072f02cc823ac11a610bd038f846b4005e0323025d812e4096e06fb03a38006c14ee07a90092838240ea200cf014580ef4078a044304cd80e741ad202ed02048402a064711f30397823ac235a0599038f808540cd2085f043081a4c10c606c9061182bac15ca00b9003a80b240ab204f1040982e0c039a018d03af80484183a0013013e80f14088601c5031c835a2031b10bd04698218c10c20fd9082683fea00eb11f303348217c10c20693043181b2418460aeb05728304c15da0abd039d80b2410fe0865026581324099a070f03a8820141c2a07af00168208c0236018b003c80604030a0b03003a801c410660bc5040c8397c024a07f704ee81e9c0f4a0747074e83faa024b072f02cc8234c1fe6071e801dc00e42316001108f9819a4241a085f043081a4c10c606c9061182bac15ca0c13043f8156410ca11f50907823a4235a003b00a280a7402e6014300c7804fc027a01d3009280634083a032302558129c09420f41022e812bc097604b9025b813a424760e6f037d81d1c101a07a9054380bec0902075f071081214152e07b703d781ec40f1a070f03a88100c14fa0489038f812d604fa01c28242c1f5c090a0375072780cac20de0a068242c02f40e3e09c7013e815f2090302c9021b8415c1d1a03cf05b341176017a11f302ac813c418c202b7006580a3c1956053d02268116c08ba075f04e38164a08bb0fd9084883b24141600dd038f40c8e23e6120f005e847d411d2087f02ac8256c09e60815015b812ec097204b7037d81d1c018a0a87017d832b40646071f01bc8271c16a60a0b03af81f5c01ba104d087883b22083b11f30474846b40cd2085f043081a4c10c606c9061182bac15ca055904328130c099604c9026681c3c0ea207af09158046c0e3e0181021581074094e0f41026d83b6c1c9e0ee5022d816aa083b11f3026581c3c100e04c70474819a410be086103498218c0d920c23057582b9410fe0183020e80bd405f604bb025b81bec150e07468215c07d4090a075e820ec47cc0996070f04038131c11d20669042f821840d26086303648308c15d60ae5043f8156410ca117f00c1825741db60e4b017a80bec08b20c61037d81d1c060b00cb05f1406362316120d0008800e400760125009f8063c053a11f308fa823a4235a120f005e819a410be086103498218c0d920c23057582b941826087f0458823f40ea2011b03d880c14031a003d027580adc051e041703af8271c0e3e0375050380c9408330017090d4105e028a0669042f821840d26086303648308c15d60ae5043f810dc209a105b04a7842cc05c6071f0583800fc01560329050580bd4062f00c5037d4063623e60669042f821840d26086303648308c15d60ae5047e81d440f62090303a3822c4027a11f50474821fc097604b90273806340df5003d88f9819a410be086103498218c0d920c23057582b9411fa075103d88240c0e8e08a504588050c017a08e90164821fc0ab2086506028129c09420f4106308032c007a075f018b80f4c14360953017680c6407520017017281c3c075b03ad01a640f4e082e0d0481d4c1c7c01b20339813e82fd2062f075f03348217c10c20693043181b2418460aeb057281d440f6208ab0452822c4027a018f057682af40e7602c9043f8219419320bbd017d80c5c063a06fb0503820340f520017054b8017c160e07f303fb80cbc0e1e0a7d01a680eb42151032f80258019c1cbe00a780f880602007b0c610452822c40282029d00a2819a410be086103498218c0d920c23057582b940e7602c9043f810dc1fb2104d082d8401c129e0ec9069780b8c063a0319038f8037411da0b07064c80ecc006a003d01e783314014e06fb01c680cbc209d00a786308032c017a0785043282034014d) (ReplayFast.packedGroup 2 0x5590432800e409e60f41022e400e62316120d0008821fc059211f3001d802fc042a01250474846b409c201cb027a804f4053a0145001c819a410be086103498218c0d920c23057582b94182605590432822c4115609070481823f40e8e0751008d800f409d602b702fc81c1c22fe028f065581bec22620607054780bd41ad600cb04a08282c0bd6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b005f80854024a04e100e5804f40072003d825d812e4096e0357037d400e62316120d0008821fc059211f3001d802fc042a01250474846b409c201cb027a80a74028a) (ReplayFast.packedGroup 0 0x73))))
def a6 : List (Nat × Nat) := [(28,0x7f83f41f00f1070035413208503f01f00f206002c012406a018), (30,0x12c07e83c41da0e0030010406a029), (58,0x7f83f41e20ef06a834015009904281a00c005802480e0052018), (83,0x14e06701b80b6057028013c08c00e), (198,0x10007f83f41dc0ec06b835418209904281f80f8018), (386,0x2580bd05601c409a04101a80c005a024), (395,0x1c00ac030010407a035), (401,0xff07e83801600af05682640c0040), (407,0xddc57d0a70338144057028013c08c04201780b4056027011007803800e), (412,0x13605b01e40ae03e01c00dc05e007), (468,0x26c0e005b01e40c005702080e005e007), (470,0x7f83b81600af053027c11c02e), (489,0x8003f41f40ec06c835418a07c), (523,0x14907f83f41dc0e8070035c1aa0b0054828013208504001f80ee0600230104070035014006001c008), (524,0x52416e0a9053825c10c0570230038010007), (526,0x12907c02000f206802c015c082037), (533,0x1fe0e006f81800be04f), (576,0x14c07e83cc1ae0d5066026410a06c02a014009a00c), (578,0x3e015008003c81a00b005702080dc052007), (602,0x15606b01e40bc05802b811806e016), (622,0x141056829410a06801c00c0052008), (623,0x1fe0ee070034011c060027012408e007), (624,0x1fe0fd07883541520990428180080018), (627,0x7e83b01c00d506802140c004c), (628,0x3541920b704c8214042018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87f04468114c116a049901b68100404ab082303aa403a62316120d000881aec075e04ef03b3824240abe11f303ae813d4053a018f009d804f400360b59015b809c4017a029100da82aec1aee0773046a8217c10ca08610431845bc0f2e0671034d82bb410fe06d104128040406da0457022581154191601a900048000c04aa07630090809f41ba2019300df81c8c06ea02ef016b836740fe607ad058382c5c061600e9083f82a5c0af707a9037f40956104a018f035d81d9c11aa0d03021d82f7c08ea025503aa8051c0adb011b020cc1ec4030d036d83b38242411d2055f027681284094e113500c78235410be086504308218c22de0797043f81264092a0e51021d81d8c13260121013e81c8c06ea056d02628290c176a07130476823bc0f5e036f020c80db2099f00170583413160eaa07b100fa80604098a04ce82b6c1d8c116e08bb0444822d40802075502b2c07d40915051b80b9806d40eba0271055d82ae40ce2069b057681d9c0e7e06d1022b8112c08a6045508e98322c0352016b042c8002400060835056682b4c15460aa70555838ec155e0ab5056282b7404aa0763013c81406191a04f9857182b7a04ab0abb06bb81dcc0d760767046a819c40d360aed03688340c1b8e043b05ef811cc08ea0723017681d541b3a001503d881fcc01b60b16800dc23a40d760767046a8157c10be086504308218c22de0797043f81ccc06f20fd305b48315412f606ff01c580954017e1015000d82f8408db0d170389409560ece06bb04318218411d20909046a8157c0e660379061b810ec0ec6097b01c480e2c18aa0b6907e9847cc0eba0271043f813e409320c0f04cc82e240a7a090b0236847b404aa106d03a54095610be086504308218c22de075503d8804840dfe08e90412806040a020255011d8203c17c60b99038980bec01760b5f03914140611d2113505f98133e099e0d7c827cc1aec11aa073301bc82da410c60861022582f74147a0d870824413d60ece08d5042f8219410c2086308b781e5c02660495022981d2c104a0101009c804840236076305ef81d520267085f04328218410c6116f03cb810ec088a07630519804840e9605830099413be11d206bb03b3847cc0eba0271055d835dc0ee608d502af8242410be086504308218c22de0797033881a6c15da087f039f81b44042e0215010983c6c226604ed062881d2c097606ff0412804040f5204ef005e80314101a04f303b18048409ea013500b9804f4152e01650543801640fe607f700eb80bec1cbe0cad0194820640e46003f07e6413d623e608d502af8242415da044506968125c092a0457022582d3c1a3a01b703f981fdc191601a900c9800241b3a08c704c2413ce0ece11f303ae81d2c02020825055d835dc0ee608d502af824240f2e0671034d82bb40da20d03021d82f7c176e0473023a834b4092a0755022b82d3c02360d1d00db806440fe607f706458061c106a0d9c8277c085411d206bb043f8217c10ca08610431845bc0e66037908528362c16d2086d04388403c21ae08b481d7c1d9c23e6075d02af8242410be086504308218c22de07970374802fc042a03af025c812dc0dfe074b053b804ec024903af837480854017e076708f981d7404e208d502af8242410be086504308218c22de0797043f80ebc053a013b0146829dc1c2a06ff038981954111608b5024f82044056e0bbf063482502093f06e9053b838540caa06ff039983f94170e045d801781c8a075f021503b38235410be086504308218c22de0797009281d2c111a045305e480fb4021a04950099810ec1ffd0125810a81d9c11aa079704128040414660dfd022280484023604970027c1d8c0073046f03aa40046241a085f04318218410ca118b02ac80044007206b708b28242408a207970515800ec039606b5009080494079a045d009e8127c097604b9025b81a940d5e00c5040681ea4104a0a87002c80bec009e0065026d4013e0f52003b040680314028a08e9005e815640d6e045100e58242410be086504308218c22ca004f03eb8235c152e0ded007881ebc0f6202b7035381ac409de03af023b8438a009f07a904068074c031e0c0d035a8192c10c60861033a82bb41596076b035b828ac10be086508b281ab40d3e0a9f054d812640d62047f03d88061c152e014703f981fdc15860ad1055b82b541566076f071f82aa4155a0771055282b5c13c208b9044482b24116a004b002780b041ba606a90275c09f41bb104db84748303410be086504308218c22ca04c702658136c030606a6824fc0a74121205590228828ac23fa0815015b832ac240210b1029e411760d6e090902ac81144145603cd047483034007600bd00e581ad410be086504308218c22ca079701c181f5c11ae08d1063a81174097204b7035281abc101a0825060e812ac078a043f068580f9c0d620e4103d88244c1d8602b7074a41176017a045102ac847f418c2053d040a80adc086b00cb0546832aa079b08e90606821940d3e06ad03258218c10c20675057682b2c1c8a0773042f845940f2e090902ac8085c042a0213078d832941cc20c51052d8131c0d621193035281a9c0f62102100c180b0416dd012588c58483400220039001d81adc121205590228828ac10be086504308218c22ca07970351815bc017e0215040880c0c024a013b053b838541b020dd5060b81a940d4e0655001081aa40066088b019d833341982038d046082284153d03038351812ec097204b7035283cc40d5d0125835180854070608af009280c0a070706b70228824240d5a0559054d82544087e111c8181c1a8c042a00bf02ac81adc08a201cb035a800ec10be086504308218c22ca07970484813cc09e20829015b83074087e04a5024f8188413520d2d072581f5c1ae20c61074c80e0c0d4901cb821a83422024b06b70228824240d5a05590432813241db6111d01e6813e4087e0b6d0658835c2007706b704848156408a20a2b0431821840d5608eb046b82a7c13f21017061e400e60022120d08c5847cc0071) (ReplayFast.packedGroup 2 0xbe106294006e2316120d000881aec075e04ef047481d9c23e6075d01388157c1212087f042f8219410c2086308b781e1409ea01b5014e805cc031e013b009e8006c017a0b59014880adc09da04ab0253812840802074b04128040401d2036d070e80c7c08ae01a9000480aec0f56088b05a78146c045206fe8200c23a40ece1135046a8157c1212))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x116f03cb81ccc06f20b6904bd830dc0716052d021d811140932076305198303c1196029d009e81d541fe207b1007481c8c063f00bb068c403a606f2087f042f821842022) (ReplayFast.packedGroup 0 0x6db0271046a8157c1212085f04328218410c6))))
def a7 : List (Nat × Nat) := [(8,0x3fc1fa0f807881f80f807902c012406a018), (13,0x3f41f00f107601f80f807902c012406a018), (28,0x1fc0e106f835c0fc04e), (29,0xff07e83c41aa0980428180080018), (39,0x1fc0e106f81f80ac04e), (116,0x80034019c0c105f82dc1600a9050027813208502000a003000e), (146,0x29010007f034013207e03c81800b00550268124052007), (153,0x2900fe07e83b01c20d9068026410a07e03401600aa049), (229,0x4001fe0e106e035c1aa060), (298,0xfe06701f80a2049), (385,0x3f41e20ed05402600d004101c00d4030008), (399,0x17807c01e40e806802c015c06e035), (438,0x7f03f41f00f107683841600ac054826410a07e03c81b00d006002c015409a04902000d405a018), (449,0x14807f83f41e20d5050026010a0680300160092018), (471,0xfe07e83e01e20a804c82140fc0790300160092035), (486,0xff07e83c41c20a904f026010a079034812406a018), (524,0xa703380bc050027812808c007), (538,0xf807a830017a08003c81a00b004101c00d4060020), (558,0x1fc0b603f00a404e007), (566,0x12807f02b80fc06801c00a4048007), (591,0x2500fe07e83c41c20a804601f80d004001c00d4010007), (610,0xa703f81e20ef073037c19c07e02b814008c007), (615,0x14904b82180ae0460130038010007), (621,0x1fe0f107783b41520a404c0214050018), (629,0x15606b01e40bc05802b811806e007), (631,0xfe07e83c415208503f01e40d206002c012406a018), (633,0x7f03f41e20d7066028813209204501f80d806002c01240820350180038018007), (634,0x29010007f03f41d80d004c82140fc06803001600aa049), (636,0xed471707903980e4066), (640,0x1da8e8471707301c80d4066), (690,0x7f037c1b40d606702780ae04f), (694,0xa703380bc0500278128092007), (701,0xfe05601f809a00d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xedf037c804c4053a0265014680a3c184a118682c5c00742405054384828047411f607db046a8156c0be20f4908d7825c40dc206e7036f8041418f20441022880adc025e049b014e8099421ce0f8307bc8150c180606d681c8c22b4120a011d02da822cc0fb600bd02f883d240722058b033780adc1eb6060d832980e1c176505b5846a8457c0d19058b848280474072208110459823540ab600bd02f883d240b16029d009d829dc1af20d11089f8467c1c5202b7063c811441eba0cab052983e220b1708fb0482822cc0fb608d502ad802f40be20f490097804c4020a113f08cf80adc18f20441022883d6c1dbe049b068880e1c08fa0f4b071440e46120a07db046a817c41e9211af04b881b840dce0105063c83d74056e012f014e83e0a023b00bd02f883d241466029d009d82d64056e009386b6844fa00ab055f005e817c400220f4908c581d9412e60669034981b240e76066b034a81b2c157a09d108ca81b9410520813057680074232e0d7903ac803ec052a0063004f804ec04ba028d065580a3c04ae0259050e809ac04de0843059d82cc4023a009303a383ed408b20f4703d08031407da0ec105348227c1122005f02c583a64135a0a0b03f981fdc00d2081903878397c00aa04d703f5823c4126202470726818340721058b834a81b2c0cd60e57005e83d740b0a0401838f8271c0ebd0093805e81b940d96119506bc80a54051a05f108cb81d64003a069503358395c237e07a300828480c15ea0443004984812023b013b034a81b2c0cd60e5703728204c1052119504e8817c41162011d020081d1c11fe08f7009881d44022e023b011e81d7c0e1e0c6b07548300c059b02cd01bf4157e00220f4908c5834940abe055b046a8162c153e05f90905816d40bd6062f031d818841c520743074b8466c0bf604530299814dc11520a27065a8181a0c77088704418196c0c73045301f7418be11aa055b02f883d240d32068503488180c1052045306dc804ec1536044504f681a220c4308d5054f8156c1a4a0e2908cd817ec1152062f005f818820c5f06dd09258181a0c430d25071482354153e055b08cd817ec115208e303108114c07da010d0303418860be211d1078b81bcc003a07a107a24181e2416045306dc80fb40a6604450302c24841c5905f782ad817e411aa1251037184774022e124482dac157c0ab6120b07a4817dc0c02075b04da83a5c0e56068d03318204c1af2013b0692838a40abe05f70300802fc104a08d502f883d240bf607d904548238c0b6a010506bc804bc02da0f61022282e441b72098b05e381bda0c0308d50370846440db505f782af817c41e92010102eb804ec0c0605f70433818040c9d06038434819ec0c0300bf07de417de0276029d013882354153e0d250714817dc0f0e00bf0148818041a9e0ce706bc41806017e0a7702ad817e411aa0a9f08cd83d5c18820c1702fd8238c0df204ad07f1809fc05b6039701b980c460622036882fdc2354153e119b02ad81684077a0987024c417e608e20d0282fbc34941c5208d502ad846bc0db607a300028466c15f60023001481b5411c6033b01de817d6111e099a82ebc0404104a08d502ad817c41e920cff0519804e4088a0dad07838125c0bae0477032f8045c0ccd05f183cd81e64235d05d78692838a41cae01010412823540ab60f490519804e4088a0dad024b8125408ee045108f180b6c0bae05eb88d281cb20baf0f13005f834941c52082507a48168411c608dd076f8467402da0bf907b04162e2316001102af823541e9207db045982414120208fb089b8162c0dba11d1063981d04017e05bf8794835e418f205b9809d827b40e89058b88c5800440abe08d50459844dc11f6090503ed8156c1e9205a302c58219c0cae065f080083ef402760a330098826d4022e0c7904ec4168e11aa08b3089b82414115a055b043481a0c1e0e1001022083ef41a5209b482c5c2354116611370482822ac0fb60d2507a4838a40b1605b50082804bc027605a3005f835e414ee0f5706734168e11aa055b03708168c0db505b583c3823540ab60e9706a78168e08820451024d811f408d6119b079c4162e1a4a0e2903c382354116611370482822ac0fb6055b07a4809c402020a33014e804ec0b1600bf075c80a4414ee113f06a7829ec1ea2002102c982dac095905a1846a8156c0896045508cd830f20b2708d502ad810ec08e2050b06188126a0b1711af036d81e8c000a0afb0011800a40b070b6b036a4157e1a4a0f4903b2819ac0d2a09d108ca81b940e5e082904098395c0f3200bf000e815741af20295004f804ec023a055f03a38160c1e8a075907ae811641e8e071f01f683b0414d208a9044f83d540ea2058503af8045c04fa013101488110c04e6053d0213814440a2611830317838c20b0b08d302ae810dc18d6109d04b08001c18ea0c61029e80e2c1e29058383a381cbc11a6055d037281a540cd60d2503d581e840df603870471835fc067603bd063880e4c073a0c1902bec3b041181055f83728204c1af20063014a8234c003a00bf03cc827440f460105090183d1415ea0759000383d7408860c6b017681c7c0ebe02d5013e83e1c052206fb028dc089c13cd011d809d8234c0aba07990372827440d2a066b0452822ac08020747047f823dc1d72013103a881d64023a011703af80b74086e109d04e683ce409e7040904fc41006027606e5000e81e6413a207a300828480c1e8a0af5009c823e40eb2000703a88006e18d612088008c462c241a086504308218c10be0011035d819c40d3606d1039f82aec22de0767043f82bb41aee079704848157c11aa11f303b981d7404e203af0474813bc003604bb025c812dc0dfe074b03d4820940202036d005e8203408020139014e805cc027e013d014882d3c02ca006505438125403ae01e1017d810ec0ec6027d039180dd40656030b017f81c4c0f5e1127054b812860fe60e5e8200c04840f2204f303b140db6096e074b025c81bfc097606bb01d7813bc11d2076708f980db40eb9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x497023b816fc1022088107838478c1682047d069f8115408a60a9f005e817c41e920613054c80ba412a603b701da8325c05ca099506fc846dc0f0e0b4703d580afc227e0a8b015b832ac23da0a01015180a74053e02a908d38389c0ffe0c8b07ca804e423a6016b012c81f740f3a083500bb805561646015482dfc02f40be20f4904b881b9c0dbe06e3077b80adc17310391846a802f40be20f4903ed82414120208fb01c881b7423a20c7302df81d02072308fb0482822cc115a08ab03ed823540ab600bd02f883d24023a05b501c8833840a86058b089f8467c056e0c790220811441eb6049b0683811f408d6062103338194c0cbe0ecb008b8008418950621889f817c41e920e29079c81e1c1a6e) (ReplayFast.packedGroup 0 0x3b78412809c40202011d02228125408ae))))
def a8 : List (Nat × Nat) := [(8,0x1fa0f807881f80f807902c012406a018), (13,0x70035414009904a022010e060027812408e018), (42,0x3fc1fa0f8076038015009904201f80f807902c012406a018), (73,0x12807802a01080700340104070035), (142,0x7c03c01900a804201e40b00550268124082035), (170,0x3280d405a027012c084022009002800c004), (358,0xf806a83001720b6054026412a038), (392,0x7b02f81700b704b021c06c027), (438,0x1fc0fd07c03c41da08503f01e40c0058024810006a018), (456,0x1fe0fd07c03c01d80e106882a013208403e01e40c0058024810406a018), (475,0x10007f83f41f00f007603841ac0d406803041500a004c82100f807903001600aa04d024810406a018), (512,0x5e01f00e006b02d810007903401800b0041), (592,0xddc57d051016808404101d008804201c), (633,0xfd06b83541a60c105e827812408a), (653,0x2580ac03a81c409a03501800b402a00c), (673,0x3fc1fa0f807803841a20a804c82100f8079030016009a04902080d4060028), (687,0x3fc1fa0f807602a013208403f01f00f2058024810006a018), (702,0x3f41d80da06803341880ba04f024811404c), (705,0xfd07603041600a80520230058028), (706,0x2680ff07e83b01b80d706a8304138099049023811408804381f00f203801a8090030005), (709,0x6402a010806802c013409203801a80c0052005), (713,0xff07e83841ae0c1058026412408a03f01dc0c0040), (720,0x3fc1fa0e106e8304160099049022810e040), (721,0xff07e83841a20a804c824c10807e03c81a00b004d024810006a018), (730,0x1c209904982200a8018), (732,0x4a41ac0cc06401a00b00500278130092008), (735,0x7c03c01ac0d406702a014009904201e40e805c02c014009204402080d4050018), (747,0xa403fc1fa0f807803841a00a804c82100f807903001600aa04d024810006a018), (757,0x8003e01ac0d4068030015008403c81a00c0058024810006a018), (760,0x540210092009), (762,0x7f83681820bf056824811a08a), (763,0x5201fe0fd070834015009903401800b00550260124050008), (764,0x4001fe0e106b8340132060), (765,0x1fe0fd07603841a00c1058026412408a04381f00c0040), (768,0xfd07083401500990300150080028), (769,0x9403fc1fa0a804c824c108079034010006a008), (770,0x1ea0d40640314108044), (771,0x4001fa0ec070834019a0c105e026411808403e0180098044), (774,0x1fa0ec06082c011602c), (791,0xff07e83c01c20d606082a013209304201e40c00580260124080035), (796,0x7e83b01c20d0066832811804c), (797,0x1fa0ec070834011604c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ad04ab80d3411e20a78811ac27440f0e0765074280f8c0579011d845881d940056081504b981b2c232a07990109820a413a20c0d03d180414023a075907bd81c7c0a86075f01ee808d4025e0b3d05304150e138e029d0097804e411f204b3808b81d42046b09d1045883dec0e3e09730365846540f3207650109820a40d2a066b0606810dc1d5202dd063580de4000e02c501ee830b400460235037d40f7613a202dd045281e1c0eca082901ee823e416e602bd03a880f8e0e1e0385859f80d0e01b21026811ac22cc115608b1005e81e64025e0c2d00a280a740052028d04e382814145a008d04ab847ec1415011d836584654020a07a3045981d94102a097303cc8084c105209d1000282d641e5602a90579823e407c60259001481d440652023b002dc0c040e1d002b8365846540f3202130414827440e5e055d046980de4186608e707b9836dc16d20997038f802fc1026001d038780e7c0716038901c280e1c00560c89037d8018c00f2009f009d83dbc0f420a55064e81d1c00ae075103ac81164167a0897047b83d541e8e03f4802ac004423160f49002a82cf400b6055b046a80474046a03430905817e40966081102a181d6c233e082902c54150e017a05f107a48150c0f920829089f835b4003a0f4482a1c3d240686055f03a48150c0b470477067e4157e1022055e8259c156c1e92125101c940d0e0fb6090103a481b7423a20c7302c5408d6023a118b00088015400b608d502ad817c41e9202350905817e40bd60343025981d0c0eb6119f03ab8114c175e08290409835e4153605f68259c3d240ab605f90905817ac068605f1025981f240faa082908dd844fa0967027107a48156c0bf2120b02f580d0c017e062f02f8812cc000a010b075c83aec1102044508f180a441b7210f9016d826ca0967027107a480d0c017e08d5054f8156c0bf20b3d02f8844fc23a20813022981304175e0a9b02228181c0f0e119b062080efc233a0295009d8097405220f950097804c404b60109042283b7c1dd60bd7011d81d3c04ea103c81dfc0e5c06e603be81a1c156c241608d502f8846bc0dc21251036e80014021604c105d781b54088a002303d0830b2046b055b02f881f6c116609050480823ec0e4e06dd08e8831cc0d0a0741080083ae41af204b302dc4047623160011002a8016c0ab60b3d07a482094046a03430905817e407260811008e81d6c233e058b815b828dc1af1011d8408817e4104a08d507a480474088a0497023b8150c0abf02b705018288a0a8700bd02f883d240c250393805e81b840dce06e3013882054056e0bd281a1c02f4104a005b046a8156c167a05f107a4822ac115a08b30482823ec023a05b501c9820440abe058b063c8110408a2113f024d80adc08fa0f5b012b80aa404ba02650655829ec02620021076f80d1c1dfa0343029c8221418e903938373820540a85023584128462c00220055002d823540ab60b3d07a480e4c24160235030081d6c233e00bf040981e8c020a058b06bc8111402da0b50811ac462c00220f49002a8016c0ab6039302fc8482c0bd608d5054f82094167a05f10138804040bae029d009d809940c0605a3005f8288c14ee029107de83d5c0f0e119b06bc82dec008e0c170620844fc003e084b012d818f411c606f90328819f40de206eb013a808d41285063d846a8156c23360c410433802fc1ea205a104bc80ef4233a097d04cd80b9c14d905a3809d8180c053a027108d78033c0f460005047182bec076f0023036a40e4e104a118b00088015400b608d502ad83d24115608b30482823ec0b46039301db802fc0966055f0220811440936046b030381e1c0b7e0d4f06738162a0c0f05f107de8274c187209d882dfc23540ab6086708cd80ef41d0e099a82afc1d6c233e081302c5412ce11aa055b063c810ec08e2072b04da8198c0b42049a81dbc0e4c00220f4908c58015400b605a30482822cc104a08d502ad817c4235e0971037081b6c020a04410228804bc0936029d02358033c2336027306e080ef20727001107a48462c00aa005b02d182414116608ab06928209411aa055b059e817c404e20a33014e804ec04ca00cf005f83ae414ee029107de844fc10ce07870409829ec1a9e025b060b800841ea20593025680d1c068604b3062080ef407260335003380e460e1a027d03804033e0ab6064f036d840041ea2029102c9843da00b70b3d02f883d240eca06cb04e8846540dca08290409800741af200bf014a802dc00c6025d012b8096c0572097303978234c07220747026081bec0f420b9b002d83d14019e0759062083d740e1e071f0034808ec047e006703a8823dc1cce0efb03af40e460e5e08d3003180a54017e06cb08ca800740cd60695072b827440f46010507a282bd40eb2000707ae831ac0e3e075f013e80a4404e6008f07af83fc40df5005582f8800441e92118b02af801540ab608d501c88482c0bf203b702df81d0c0eb606e108cf81d5c08a6082904098476c1af105f7809d847620b7f03b702ad80e440bf2120b046a802f40be20f490138816fc0bee0607041480adc232e0a2308e880a54053a11cf0229829dc021a0a9b024a83024088a0621876f804c20c0f0271005e817c41e92113f03a481d841ada001d00028042c08a601b1014a804ec1e8a01ab014881eac0f9201bd07c6417de0be200bd0138816fc10220f4902fb820a4056e1197051184744052a02a905d78360414ee0257050e811140042001f01168436c1ece0f6882fbc2354153e055b02f8844fc13aa074906b6800740216119b07a281eac0c0d05bf82ad817e41e9206e702fb81b8c056e029d05cc40ede0ab6039102fc8482c11aa00bd02f883d24076e075b04da81b84233e0757040980adc10fa001d06bc81e8c020a058b014a82bd4088a10c300038254a076f082502ad80e440bf2120b046a802f40be20f49013880404023a0445024a8125c08ae047702df80edc239e0b59015b8184e227e075303b0835b402760e0c81dbc23540ab603910905817e4076d) (ReplayFast.packedGroup 3 0x543840a825cc0f320213041482d641e5602a905b9809640e1e0f79011f80f8e1cce075081eec1d94005609730365846540f320213041482744181a08b101f181d1c0f460105008e800740bae075907bd81c7c0a86075f063580f74000e0c2c82ebc0074000a0af3051140f8e114a08b103b2800ac102a09730365846540f320213041482744181a08ff047b83cac0ea2075907bd81c7c0b16075f016e80f8c046a0d5b02dcc09941c1d058b852e8271a07c709d1045881d94105206cb08ca800ac12e6021303cc823fc1e56075907bd81c7c08b208f703a8822cc114a0815005e81a540cd60c0d021b83aa405ba0c6b01bc80b14046a087b070780a7404ca0cab04e38281404b20f79011e81c3c198a))
def a9 : List (Nat × Nat) := [(21,0x1fe0fd07002a413208403c81c40c0058024810006a018), (42,0xff07e83e015009904201f80f807902c012406a018), (45,0x1c00a9053821c0c002e), (103,0x5e01fe0fd07c03841600a804c82480fc07903a01a00c005802000d4050018), (142,0xff07e83e01e00e006882a413208403c81800b004d02480d4050018), (282,0x3c01c00c6054825811c08804202000d0060028013c082037), (417,0x3c015c08003881a00a004f02080dc05e026), (450,0xf005702a414e08404001c40d0050027810406e02f), (456,0x1ac0b605701e40ee02e), (457,0x7c03c01ac0d405401e40d8068028010406a028), (475,0x1580a801a80a004a005), (479,0x8003fc1820bc05b8280132040), (494,0x7f83f41f00f0070034415209904201f00f206002c012406a018), (497,0x7f83b81c00d7068021c0c004e), (601,0x1c00ce030015c092047), (673,0x1fe0f807803801ae0d0054826410e07903881800b0055024810406a005), (687,0x7c03c00f207103601a00b0055028010406a029), (709,0xf806402000f206802c015c0a004f024810406e008), (721,0x7f83f41c20d00678334140060), (732,0x17106b831c10e06802c0140092008), (735,0x7f83f41c20da06a8304160099049023010e040), (747,0xf804202000f206802c01540880350148030010005), (771,0xff07e835819c0c8054026410c08403c81a00b00500248100070035), (784,0x5201ac0ce06402b00d00580280124058008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f0616806d4053a0d910011800a4135e06ef022b8238416b6072d03b780cac063e09ce83b7c030406ea0291039cc09f40e2906cb8395809c411aa055b0222836b4120a0bcf03968469c063e07148348c04140f320825046a8156c181a037906198239c1b6e0b6904cb8378c1e4e061f01ce80e2c025e0691009e804140f4607990365841140e720f7303b6c26840ed7002305f141ce60f3200bf077341b2e13aa075b06c883dca0d1308d502ad844fc07ba0379047382da4073a06890348c31e4088204510213c482c093608ab02358109a0d1303dd046a80de411ce099701c482da4073a0c0d02ad83c9c0c3e0de304c8830cc104a0d2508cf809c402020a9908a28401c19ea0b4101728219c0bf605a1063a823ec0a7a06910097804dc0f360689076f41a4611ce099701c58378c13220d25014e804f40d2203d5018f81be20d230f6f0344c3e2c06550427846a8303408820f0702ad80de4186605bf050382d0405c903e9808281e8c0f320825060680fa41346072b0138800140bae04270097830b4053a0023001480a340dde00c1005d82384139e032a8213c1cac04e208d502ad811141b5a090505e781cb4234e0ba1038a40fa6020a07a303cc8209411aa055b060680de411ce0de307938109c0c3e012f013280fa4174a0631813881bda0c3f08d50222824141f820c3682a1c23541e4e043b02388401c09360007063e4109e13aa075b02eb83dca07d3029d013280a34174a00bb01ea40f761346078706a740f560ab60c33018cc378c0dd9024f8138806d4053a01a90146800240182100680b1c084c227e09d507b881cc20257005500088462c0eca06cb08ca820a40426002b04b98058c0e8e012b059e813040df6002303d080796018a0f748095c462c02c6074700088015407ba076500158205412e600bd0365846540f320213041480c640ebe012b03eb8229c115e08d300f28116407a901e583a381d94102a0973005e81b2c232a0799033481a540d26066b05768084c10520abd039d81b240eb2027100028042c1e9a0b59037d80a6c0546029d015480d6c01e600f100d4806ac02720259050e81e7c0186046104168045c023e01e5072f842e4049e0197806f8091a0257031903af81d1c07ba07650015825cc017a06cb08ca81e640cd206950349819ac15da0213041482744157a073b0364830340a860759022c83dec0e3e09c7013e80a6c0532029d015283d1c07da0ec1053481eac1152089f044881bec004600c5031881e2407d2012b0221834bc012a0e8f004d809cc084e061f05408282c0fe607f700518397c032e01c4830fc15740c3e048788c1814f207d307650109825cc138e02a9014e80a6c102a0829034a819ac0b16013103a8842e407b603e902018121c18ea068705058037401b20e81038741a1e0aba0f528318c1b2c232a079903ac80a741e8e012f009c82bcc08860127008b8001c07ce0751062e812a409460f7c82a1c02f40d96119503cc8274402160f4d05ac81bec053a09ab009c8225c0965031983a380f740eca002b040a825cc017a06cb08ca81e640426082904e88150c0eb20459018c81f5c114e08d301eac0fb41e8e0145014e83e4a063309d10365846540a860759021b80b740e8e0765040a825cc017a0787034a819ac181a0ea9063583dec1a5e0379000381c7c0d0e063107d880f541cb6089f018c80af20d0f074704b9802f40d96119503cc81d940426082904e881e2c021e03ed044f822440df600c503428383c028a029d00a08282c1f4a028e8342c1d94102a09d1011a83a140ea2070f07338036414ce10b88318c1e6404260829009780a7404ca028d014783b6404ae0a1d0137809ec1f6a0411801181e8415f5016380088462c0eca005500158205412e600bd0109820a413a20c0d020881d7c0c620163059e8095c17a602a901388271c0eb2067b87bd81c7a0c6306cb08ca804140f460765040a825cc017a079904e881e1c04260829033481f5c114208d3075e83a8c02720117008f81d4400de09c7038f8150605b60b5c8037c2054053602a90585803cc04b20a1d085c81fbc00de0fb681adc02f4000a0b59057980a6c00520a8480b1c1d94005603dd020881d7c02c606cb08ca804140f46081504b9802f40f3202130414827440d2a066b039d81b240d260c0d07bd81c7c04fa09c7014d80a74054a02a90097804e404ae0a1d05d28110c024e0117008f808840df60d2f03a8842e411c20897020181014183608b504d281224090e0d37044783e1c1e9608c1063a815040c62066701a08257c00520081057980d6c000e083f048a824f405da09b1072382d0416e10667834a819ac11820669034982bb4157a06cb036480cc4065a0e4703878036401e60bf703f9836720c63010503d181e64000a06310579838cc005205f680b1c1b2c232a010503d181d94102a0973005e81e640426082904e881a540cd607590138800141e9a0b59079582f4c0df602a3014e80aa415e601a9009c800a402c6015d00938045c0ea210b9031ec225c08060405060d8121c1c660d3702fbc24c41a55041181ee81d940056081504b9802f40d96119503cc8084c105209d1060680b740a860759021b818f4179e02ed0175810440e3e000701bc82cf40bee025705b98098c05520fb3038780a340cb700d90329c02341415063d84e880b740d961195008281e8c0eca081504b9802f40f3207870109820a40fae08a1046983af41d46114f05b980c1c0e1e071f006c83d3c0c5d041184e881b2c232a0765001580f740a860759021b80b74020a0973005e81e6404260829060682f3c05da02eb038f8001c06f205f705b981c3c01b2062f07bc810441a79062f838781d94102a09d103c381d44136e0e67059f842e4205206138131810560f7a00f28208c1d9410520f7908fb8098c0822041505058032c135905f7836584654020a07a303b28205412e600bd03cc8084c105209d10097830b4028a029d01328008c051a0259037d8023411c20a0b006c803741f72070e82a1c150c0ec9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x31f063c8110408a2120b07bd81cb409360a9b048281c5404fa047f023e81ca4025e00bb008b80a7403a6029100e1809cc168202ed000380b14185a0c750011814e4068e06ee8013c2cf41a4a08d502ad8303407ba03790473836dc16d2099704c88378c1e4e061f01ce80e2c0712052d054d82d6c004e044102134009e227e082506068467c15320101067a81df4025e013703cd83b7c0656002704bf41df6208a013d01328096c00ae0771837a808ec0dd5005783d48015c1fe20b9c8344c209411aa055b034481e640f46010503488268c0cae0683039880c7c0882045109058126c11560905023e811ac1e72012f069b804f40dde080f001182e32063f09a303cc8156c181a072b0138800140d96) (ReplayFast.packedGroup 0 0x42783cc81e8c020a069104d18195c0d06))))
def a10 : List (Nat × Nat) := [(19,0xff07e83c01da0e10548264108068030016009a04902000d4030004), (43,0x12c05c02c01580a905302200d804d01e00d406002d), (55,0x5e41fe0f0060023810007e03881a00cc05002701040700200060028010006), (149,0xff07e83e01c009904201f80f807902c012406a018), (177,0x3f41e00a904201f80f2069024810006a018), (203,0x2dc0ee03f01bc0d4066027010407e01f), (242,0x7802b010007103601a00a004101a80b404800c), (295,0xa483e01ae0d4050026411008003c81a00b805802a811006a018), (396,0x7e83841820b805b010006c02c), (399,0xff07e83e01c20d406002a413208403c81a00c0058028012408804001a8060018005), (429,0xf807603001600ad046021010007903401600aa04402080d406002c0100030010005), (490,0x1fe0fd07083041700a9050010006c02c), (494,0x600210080004), (500,0x7f83f41f00f0070835015209904202000f2068030016009a04902000d4030005), (520,0xa482100880350168050010005), (522,0xa0030010004101f00e006000f), (531,0x8003fc1fa0f807803b41c20a9050026411008403e01e40d006002c014009a04902000d4030005), (579,0x4001fe0fd07a03b01b80d606982480f8052), (672,0x67832416e0a904c822010e006), (673,0x2000ff070835c1a80b805a026411008403000d4030005), (763,0x3b01d60cb05e02b414802c), (777,0xb8830010004101f00e006000f), (783,0x4001c20c906082e016009904902200c0040), (791,0x7f83c01c00d706803241800ae054825811008404001a00c0050027010407c038), (792,0x1a80ac03c81d406a02c), (798,0x7f83f41dc0ec068033c1980c6056829012408a043813809402c), (809,0x14006002000ea04101f00e006a025), (813,0x2800c004001d408203801b80d405e025), (819,0x2800e006d03301960c005682ac13c09c040018009a04101c00dc06a030), (829,0xe006a82a4140099043818006c018), (834,0x7f83c01c00d706803181800a904b023811008404001a00c005002080f0070037), (835,0x3fc1fa0fa07603681aa0c104f024811407c), (836,0x3fc1fa0f807803b01c20a904c82100f807903401800b004d024810006a018), (869,0x1fe0fd07c03841a80c906002a413208703c81a00c0058028012408804001a8060028008), (924,0x1800b603c81dc0ae040), (949,0x12c05601c409a03c01a80c005a005), (950,0x2580ac04302100e204d01e00d4060005), (951,0x17807c03001720a904c81e40e806802c015c080035), (952,0x19c0ae05601c40de02c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28f012b80c3404d6026f059e814cc044209d904e9838a4138e0f790442825b41ba609d68110c219c0f0e0d3708ac40276104a118b000880154025600270025802f40ab6009d03cc80414057e02710002808e4116608e102fc8469c16b20291015b827540dfa0761011081044035601bd009c40afe020a07a303cc82094009608d502ad81d6c136a0815015b80afc088a0dad048282f3c0eae0495024b8430c08ae0453023b80a74053e02a900b5836840e9902bf83ad80adc102a066304da81a34020a07a303cc82094017a055b009780514053a0265065580a34051e025705d282cf40dee0a8b004780afc16b6053303ab80e1c218602f387cc8282a057f08d5060582d1c0fce0893016a80bcc073a03b105054023e0f32008d0047830b20473010503cc82094017a055b013880014047202b7014683cac120a11a6811cc001404e2010503d181e64104a08d502ad8303413aa022100d48115c15360b5b03a981d84022e0139014e8364415f602910014809f423de07208110c2354036a02a3051980a44088a0dad05e78332a013b082508c58004400aa012b00138012c11aa055b089f8467c102a02b7008082d64054602a905d28095c04b20a1d011080274116608e1046d817e413420651035e819f40de206f9037581e1c04760239037a8250c153601950061c115c1915009d80088462c00aa012b00138012c104a113f040a80adc233e0b59015480c3404ae0b3d015180a6c02020271005e823540ab60c0d004e8030c0f8607cb03cd834c4088a090507e083c1c092e0a9f024a8478c1c52047d06058115c08a60455043b821e40a2a01a9045a80024057e01b3069b82a2c19a60989007983f2409f603a504af824cc1979030d812c808f4217100c388c58004400aa012b0013802f40096113f015b8467c04e20b59004e834c40f2e07cb04128205405520257011082cf4143a025905d280a7405360101046a8156c026e081f006182a6c16b60edf0186803c4019600c7029b83e441766050f01b182d34067602f7027d40d8e0a2a051302ad822ac111e0a2b063a821a40c92067908b082ba2061b0845040f809c411aa055b01bc8437c070e0a09029b80e6c0a1e05170775808ec0e9e103d038c809d400fe022f80ca82c7a01870825089f820540552025908cf80404053a01370422834c40f9607c3012b80884143a029f015180a6c11aa055b06068115c08a6045500d48322c02d607dd00048000c0f3a0177041a842e403660dcb00788030c045e037504a980eac1e4e02ef02498123c0aa202d704ca831d2045f081f069881e5c045e030d08ad825b401b60a168186c32cc22a9022f840f8065402460943081e833741f3501b3822a8112c11aa055b060680de41e4e02e90249826541c52099b08cd80f02013b0825089f8205405520259014f80a740546119f0080823540ab60c0d0519804e4088a0dad048283f04108a0f07024a8125c234e11e3022b8114c1a7e0477060581f74001200030645838a400a207e90174821dc06f208b503d5805ac0f3a0177041a847a40fe6006e8025c23540ab60213089f819bc0d320799002581d241b660453048081d6c15360b5b024a828ac153e0005008581d4c0ec2044504118045c026a0411034881bf2010b08d5054f8156c181a0379060880c94078211b304cd4012e0426113f03cc81a640cde09d5010a8343c11aa055b0606820940f46010502138338400960c7902208114424160f7b03b08126c153608ab0459824140e42047f023e811ac0ea6027d008b804d403a601c305a080bb4000e02c5057d831d411820023001481bf419b209410516834dc061a092f025f83dfc0a71004b8109844fc020a07a3041281e640e7a06cd034b819b40422020f005e823540ab6075b013880014036608b304708236c0bf206fd038881d84004600c5057c82bc415ee0f25004e806a403560f0b002f8021410ba045700eb80784133e004b054d828ac09320083050a81d4c08fe00d903f98003e001e07b3058c406ce0426113f03ad800140d3209d5010a8085c11aa055b0606806cc18ee03250183821e405de096b01b1831f4045d01b38109844fc020a082503cc80844041e0215046a8156c06ea01b305a2808ba0367113f03ad8001404e207a3022b806cc03520b3d02a1c06dc169d022f810981c84227e075b0002809c4020a07a304128326c0ee6066d034c81a5c0cde0aed03cc81cf40d9a09d5010a8343c017a08d5054d82d6c0ea60761008b809f4026a01b500a18074c15f601a90647800a403ae01e1066c8397c167e0d65005ac01f4016901b381ba81c8406ee113f03ad8001404e207a3039e81b3413aa00bd06068115c19f601a90659806cc036e0af103b082d3c23a600230014809f4045e0cd9059c82cfc1aca10468213c084c227e010503d181e6413aa0215010b802f411aa0c0d01bc8239c18ee0325001480c1c10f2072105d68281c05de043b03ad8001c06c6076101388336c15e6027d0076c03b4052500278095823540ab6005500088462c02c6002702138150c0cae0683039881c9c10520db30229824040e560a9f024a828ac02160445018f81e840dde06918470830241cba0d3704e04150e004e08d502ad80de411ce099702a1836cc0882045104d98126c0bf7046b08cd4150e181a055b01bc823541e4e08e7030f8378c1322099706db830cc004e042702a1817ec0a5a0a9b034881a240fb609950608812620d230799009d81a440eb609b5038d81bdc0e16104507b9802ec13c5069181bc8239c132e038901c582da4073a0c0d0793809c4228a0b41017283dcc017e0ce9079041a260f32012f00988042c0eae011703a6417ee181a055b02138239c06f2099102a182354132e038901c582da4073a0f27030f8378c1b6e0c3303cc81a2404e2114505a080b9410ce0f7302fd802fc19d207db079141a260e8609b50331824040bf50427846a8156c181a11d101ee8114c1202037904738265c153e0995051583c9c13f10027846a8156c181a082503448109c004d) (ReplayFast.packedGroup 2 0x347076f827241ede0f0b048b8247c13860eea815fc44fc056e08150412804bc026e07c303cb8344c10ce0f7b010c809a60552025705d282cf41dbe0267869b83ce2043302b7005e80a34051e026b013782124056e0815041283e7422a20837050e8086404ce026900b481e740292084f08f081d3a0473113f015b82054017a029d0132832ac051a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x113f015b82054181a0f0704128344c10ce0f7b01348219c00a202b7040a82094017a0cab014680a3c0842026b042480b1422a208c1063a820f4143a0cb1029c8097c0196) (ReplayFast.packedGroup 0 0x134c14e40702034708c483e2204bf))))
def a11 : List (Nat × Nat) := [(7,0x4f01780ae05002780f806e030010007c018008), (19,0xff07e83e013208403f01f00f2058024810006a018), (37,0xff07e83e01e00e1054826410807c03c81a40c0058024810406a018), (66,0xff07e83a01c20df06803041600a904c82481140870420180050018), (71,0x6402100ea06802c014009204401e80d4018005), (78,0x1fe0fd07c035013208403f01f00f2058026812406a018), (90,0x13605b01d807c03b01c00dc06a026), (97,0x2a80fd07083741a805802a8148088035), (118,0x2f00f806081e40ec07402c010407a038), (217,0x7f83f41c20dd06082c01520a204c8250108018), (268,0x17807c03c01ac0ce06602d80f207103401780b004d024811c08804101a803000c004), (272,0x2e00fd078036817a09e049021c10007703901c40d00640280134060004), (279,0x17907901e80ec074039815c0aa032), (284,0x14908003fc1fa0f807803701b40d606702c01520a204f024810807c03c81a00b0050026810406a004), (303,0x10007f83f41f00f006e03681b00d606a83381980c405802a414009e04c823010807c03c81a00c805802a013409204702080d4030004), (307,0x4001fe0fd07603681aa0ad0500278132092046022810e07c), (308,0xbc04001fa0fa07c03d01e00ed06e03581760b604001f00f207103401600a004d02080e006a020), (351,0x5202000ff07e83e01e00da06b035419c0cc06402a414009e04c824811808403e01e40d005e02c013409204402080d4030004), (377,0xa003fc1800b7054826410e08003b8104078038), (390,0x17007f83c01de08003881a00a0030), (531,0x3e01e00e106082a413208403c81a40b004d024810406a018), (673,0x15507e83841ba06c028013408800c), (765,0x7f83f41c20df06082f4132087), (836,0x2900d606a033819006802c0140092005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e3038780ef40c3a0077003881844047e033d028e8155a02a70759013881d940dca0813005f806d40276024f00d482e0c12e60009038f81cbc06e61006807bc009c10fe085f04318218410ca001108c58085c042a02130107808441e9207650816819b40d2e06cd064d8156c11aa0797057681dcc15420055005e80d8c0eb600f7015f81d24111a04530480833f415360b5b054f812541456047f03a9801440ec2044503d880dac026a03cb060480fb407e610e1037e82cf4096204bd071880544018a0153003f81c8406ea01d104738236c0e22000d01438070c1aa201d500e780c2c17b20067019380bec00b90287839e81b34050e0275064a82b74158a0ab50557838ec15560aa7055182b640fe600df058a803c2001b07b104318218415da087f04328003405c202ef016180da41b3a024503fb81e941a9901d18192822d405fe02c0803fc40b40ea607b103b08014404e20797039e81b3410fe085f013e8004c09d60d5100ea80744006a0bd903888236c09ae11250124844ac00fe0b3a81b5c40b40ea607b103b081d24017a087f042f80514031e01d300c0813ac0e420375018381f6411ce08e1046d81bf40e2200c5012280da405de001700e182c1c050e006b007a40da6111a086304308219410e602c301f6831d4210204b1025e841c206c70765046a8156c205a087f042f8218c05920c7902208114405da076100f8c126c12a6001700a1c11f405c900f7841280044004e118b010981d940ab608d5002a840b40f2e0f49010a8085c0eb60101007b82a6c16b6005100a182d1402690143881681d9411aa0a9b03a981ec416b60761005e8326c0ee6066d0431821840d2e0aed039e81b3410ca014500a18063c027e01d30001807c4060e08b303ec8239c11c208db024c81bf40e22047f006281ea4030e0a9700a381fcc1cbe1127006a81e4c1416028700e140c1e06ea087f042f832b4064a087101858133c05dd01f183b081c84060e027d00098078603e201c28001c1f94000607a700f081fdc018e0b12807bc084c0022075b0080809c4104a002708c581d940ab608d5002a802f4205a079707a480854042e0455009581d84024201f3009a80a7401ed01f383b08326c0ee60765046a8156c0e7a06cd034b819b4205a085f04318218410ca044504828125c1ae21249023b811f40a2a0e2303a983924124e092902aa80e84074a03a3039083f34006a0710807bc0044004e021308168462c042e021507a4820940eb602710080804ac0ec2012103b2811540896045702ad8235400aa0797043f8217c10c60861043280514036a017300a18074c191601a900c9806540012000300f981d4c08ee00f701ba8420405de02d7063a8154c0aa20367027f8141409a2032701aac0be41c5500f78001800440426102d03b08048402020271005e83d2423160721013e8004c052601c30678803dc11b60347838880cce01b20bf4807bc084c0ea60765022a8112c104a08d5039e81b340422020f043f803dc0fce0c0100fb81eac23a60b36807bc084c0e4200bd064d81dcc0cda0863043081a5c15da06cd07a482194206a0d9d01bc81fcc01b600b380598021e010e00f680f9c074c02860761064d81dcc0cda0697057681b340f62030701ba80bbc002e02d7058383674061607f300f980c94162e08db006f81c42060f0761005e8326c0ee6073d036681c8404fa001306478099e1cbe0239803e8034e01a600b28095c1d9408aa045703ad840b40f2e08d502ad821fc10be08630430821941b8e043b0238836b40bf2072105ef822941166075306e28046c0f6201b500d48002405da02e3016c82c1c168e0c75001f8448c19b20711017c8334407460355027e8140c013b03330715401561e920213039880de4186608e705b480e742069002780088462c00aa012b02ad82354004e004b004e808e40f3202bf0133831e41b66044102288482c0e9209b303a282f3c15360905015b81c5c0b160740815fc1f6c1052082303a48168c0ea50267846a8156c04ce02a3014e809a415360b5b05a281a2204d304570229826cc0e860eb107dd4099e017a025f015b820540f3208d502ad82d64051e074304da8114c12020cfd054d82d6c092a074d03ab811140b1610c3013f81a2406ea02db01838439c0a8a0368812fc1e640ef6077903bb81dd411aa055b0367827540cde0c9b034c81d6c0e920773013880014021604530480833f41c8a11a705ad8125414560a9f057580a440ec20445013f809f418860721020880dd405b60307037e80da406d608e10604834dc112204c105a6839740a8a0fc9048d838e20473009d08c58004400aa012b00138012c017a08d502ad83034227e11d1041482054056e0db302298240419fa119f054d82d6c092a0a2b054f834fc04e20b59022280a6c053a02a906ad80c340c7602390086830241d8203ed0534822a404be0e290689826841e4e0131006280de40f9600f0812fc21a411820c7504ce832c40a6e11ed0476823bc1c6205550499813ec121a0923048c83ab4195a0375016d80c1c0be60974811cc04bc026e07cb0689821a4020600cb04fc803c2020705370299831d40c0a0ec0804ec462c0022005500958009c009600bd046a8156c181a0825004e831e41b66044102288482c1e0e0a9b024d82294115608b30482834fc08fe047d02358040c0f320105009780a7404ca0239040a80adc19560257018682e94167a0533012f8276413a609c707bc825b414fa09d6812fc219c1ef60d3707c4408e603a6029d03cc830341e0e09d5033781d840ea60f7b008b81c8404fa029100e1809cc168202ed000380b1408220c75037e834dc0a710103860683c1c104a113f040a80adc047202bf00808041c0206025f009881eec0f960797013480a840552025705d282cf402b6018704e98197c04ce06f48134c041c0202081d015b82054181a0f070412802f41956028d01478108404d602c50134836d41f7e115b04ec8274c04f2115d068a409a6056e0cab005e8219c1ef608c1063a809a41961) (ReplayFast.packedGroup 2 0x55100a9c135404b5007780088462c0eca06e50409802fc004e078503348218410c6069303648308c15d60be70609820a401ee087f03ac809c4020201e300a9828cc0272043d0093804840236079103ca81d44182e0a010241806c4052a016d003c825cc03520c8b014881cbc0012050b0176810cc05b2063502068118c178e09f9044481bec1882))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf7043f8217c0592043708268113408b6100704a9831d40e3e0b830017809741fe607510241806c40e5e037f04b980d7404ae01cf859e8318203630c7503438266c167a) (ReplayFast.packedGroup 0 0x1d585f38304c1052))))
def a12 : List (Nat × Nat) := [(1,0x292055026810406a01d), (6,0xddc10007f83f41b80da068033819a0b805b828013c09904281f80bc05a02b814009e04c023010406002f01680880300170090028010007), (19,0x7f83f41f009904201f80f807902c012406a018), (42,0x8003fc1fa0f0050026410a0790348124080018), (59,0x4001fe0fd07c03801ba0d706a02a014009903f01f00f2058026812406a018), (63,0x3fc1e00e806b033819a0c4054826410a07e03c81c00d406603201780b0055028012407803801b80d405a028), (67,0x2800c002080f807003501980c0040015), (78,0x3c81cc0e405d82bc1560a2), (89,0x28013606002d80ec04101f00e006e035018008002c015), (105,0x13605b01d808203b01c00dc064016), (123,0x7f83f41f009903f01f00f206902c012406a018), (129,0x10007f83f41d80dc06a034019a0c805e027812408a04201f0098044), (149,0x1fe0fd07803a01ba0d706a02a413208503f01d00e006903001600a004902200d4050018), (161,0xff070837c1ac0b604b824810c016), (169,0x2e00ff07803bc19e07103601a00a0030), (216,0xb804001fe0fd07803781b40d5067830413c09c04902280fc07c03881a00a0030), (231,0x4001fa0fa06a82f00f806d), (232,0x3a01a00ce05c02dc1600a9050027811808a044021805000e), (234,0xad010007f83f41f00f007003741ae0d5054028013209204502140fc07c03c81c40c005802480e006a0300148060014004), (240,0x15606b01d80b605802b813c08c016), (248,0x10007f83841b80d806b028013209704a0248110086030015c030007), (249,0xff07e83c01d00d6064827013208503f01e40e006002300e0030008), (284,0x13605b01d808203b01c00dc06a016), (303,0xff07e83e01e00e106a02a413208403e01e40e006803001600a004c02480e006a005), (307,0x37715f426c0b605101d80b404202080e006e0350110078038016), (308,0xaa03f41c20dd06a02100f2058026012406a005), (323,0x2d283c01c80da060028813c07903b81c00d406903301900bc05a02b810407803801800bc02c00e), (351,0xff07e83c01c20a00300144098049), (387,0x5241d00b705802a4140099042815c08c02800c0038010007), (409,0x13605b01d80ae04101c00dc05e007), (419,0x4d81e00b605701d80e005702080e006e007), (426,0x3c81d40e60548294144085), (433,0xff07e83c01aa09904281c00c0018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf00e2802c416060489041880754073e07f1003e81ebc03ee01f9007340b1e0f0a066904308218c0d2606c9061182bac17ce06e5005f8204c00f2018b014a81cbc02420c1304148217c0ea207b100ea80a4404fa071f07a8823740e1e023b0016828c4160501d583c2819a410c20863034981b2418460aeb05f3804ec1ae60c13043f8217c04e20a2103ac841ac0e3e002f07f9401e60dca072f05c1838540e3e0c290387401de004e078508c5819a410c20863034981b2418460aeb05f38304c002207650414803dc10fe007900d8802f412e6081500ea81d440906007701ba827c40a1202df0803828840586028d014e80aa40262030d083d80e8200ef118b00ea81d440906001103b28009c01ee086103348218c0d2606c9061182bac1826007900d88205412e60077041481c7c066a0759082680b1c053a02a9012b82cf406d6040d837d80f46174a03a5881781d1a06d702c9043f8316c1782012e8163c1d6405920765040a825cc017a078503348218410c6069303648308c15d60be70609820a419560a0504e38350c222e03c701638385a066b118b00ea81d440906001103b28009c01ee086103348218c0d2606c9061182bac1826007900d88205412e600bd003b820a416b2029b014e80aa4061a0257059e82514066a0747019fc23dc07e5033583b2820a4102a025705b281d4410c20669043181a4c0d920c2305758304c10ca0a3305d280f4411f206fb08988100c149608e1017a80cfc0196089d049880cd40bce03b080eac0044231607650013803dc10c20669043181a4c0d920c2305758304c00f201b1040a825cc00ee078505f3820a410fe01d503ac80b24209a036b065580a7405520d7301868095c17820b3d05b281bec174a03a481b5c1d6405920765040a825cc0f0a066904308218c0d2606c9061182bac17ce082906a18445c078e0d730163c1d1c04ca10e705d2831d41ad606fa80eac1e140cd20861043181a4c0d920c23057582f9c02360765040a825cc1826082905ac80a740552013901868095c02020b3d05b280e920363078503348218410c6069303648308c15d60be7043f81cbc06f20c3304738401c1b6e071f04cb8288410e202c7016581c3c0176038b01c384034006a01d5037d401e600ee002703c28462c0cd20861043181a4c0d920c23057582f9c002207650414803dc0dca00bf0409801e412e6009703a88120c0362071f016f841f420b6070f03ac83cb41c2901b18372802fc0f0a066904308218c0d2606c9061182bac17ce0c1305c1800bc090a0295009d8280416b20cab0502828840eb21117070b4025e12e606e503c2819a410c20863034981b2418460aeb05f38304c0eca0829008d8025c0e3e02df082d81d6416b2055f014e82cf416ca0139008083e340e8d009784b981d940dca0813005f81e140cd20861043181a4c0d920c23057582f9c1052073b05c180a5421820b5906558098200f3001108c581d940dca0813005f801dc004e078503348218410c6069303648308c15d60be70609820a401ee072f004f81c7c17060295003c804ec04ba009703a88120c06d607590164810dc209a10bd00d881024216a0d6881b5c1d440906078503348218410c6069303648308c15d60be7001781d94102600bf0609820a404e20291013e8142c06d607470446823dc07e60b3d012d813540aae0ff9028f842da07e7088d086a40dae0ea2048303c2819a410c20863034981b2418460aeb05f38304c0eca08290080828cc0272043d01e881e44085e02d901b58324c1ff209f9029d40dae0eca086304308135409a6025b038782d94044e0071037d80e7c199e0dea804bc1b94017e081303c2819a410c20863034981b2418460aeb05f382e0c0276009706b9809c404e60261888b81d6200ef002703c28462c0cd20861043181a4c0d920c23057582f9c1826001103b2820a401ee087f003b80dac017a0973040a8098406ea09f104a781424200e0437051080b0c0eb2028d014e80aa414660d73018681d1c0ea2044f024180e862102054e8130c0044231607650013803dc10c20669043181a4c0d920c2305758304c00ee036b040a825cc017a078505f3820a40e3e03a105ac828140eb2104d02268116c11820c7501f981d44090605570668842e409aa070f013080fde0f5e122a81f9c1d640f0a066904308218c0d2606c9061182bac17ce0c1303b2820a410be011b01e583344074601e9076480f3c1a7a030c81e5c1d941052102b038740e860e3e0765040a81e140cd20861043181a4c0d920c23057582f9c18260829043f80a6c052a029d015480c3404ae0b3d05b280e84018a0ba503a380e940ea208f701e18228c0762002f068f40f0e0ea205af04a4804c20763071f03c2819a410c20863034981b2418460aeb05f3821fc116a089b044e81c3c213e00d9007a40e960e8e078503348218410c6069303648308c15d60be703b2820a41ef20d730387823fc078608db051a841ca074306fb0914844c4019605230885803d206d7078503348218410c6069303648308c15d60be7043f81cbc06f20c3304738401c1b6e071f04cb8288410e202c7016581c3c0176038b029684034006a122900eac40dc1a3d0077801381e142316066904308218c0d2606c9061182bac17ce0c13000881d94105200f70372802fc102601d503ac801dc04e20747044680fdc08be044f01ae825cc16b20a01014a80aa4005e002d0023829dc061a071f0387800840df61091046c80da60a46033a81aec1b94102600bf03c2819a410c20863034981b2418460aeb05f381cbc1336009f038f82e0c012e029503a880a440906050b02a9831d41136109c804fc3d44077e08a308514025e0f0a066904308218c0d2606c9061182bac17ce07b1008d81cbc0dca0813005f8304c10fe085f05c1800bc052a0079004f804ec1606029106b980054015a00a9021e80bb4170a02cb004b80e2c188201e3852a81c3a03ab001108c581d940dca0813005f8009c0f0a066904308218c0d2606c9061182bac03a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7af001a8311a015f072f03af81e140cd20861043181a4c0d920c23057582f9c105206e5005f8204c00f20295009d80b1c183a00af07a880efc072e106b045180e241fea075906eb809c418ea0291013f8154a015f01cd005b80a54017e072f03c2819a410c20863034981b2418460aeb05f381d7c02420c13042f81c7c04fa00130017813ac0522) (ReplayFast.packedGroup 1 0x58c153c11920cbc8057c1e140cd20861043181a4c0d920c23057582f9c0ebe012106098217c0e5e00af01bc830cc11ce0db7038f82da40e1e00bb013e8004c073e))))
def a13 : List (Nat × Nat) := [(59,0x4001fe0fd07c03801ae0a004c81f80f807902c012406a018), (60,0x9404001c00a805002640d006002000e0060007), (75,0x3f41f00f007003701ae0a8050026410a07903401800b004f024810406a018), (79,0x4001fe0fd06b830416e0a004c82140fc040), (87,0x4001fe0fd07c03801ac0a004c82140fc07903881a00c0058024810006a018), (88,0x4001fe0f607702f815609c049023c11407e), (216,0x8003fc1fa0e006b82a414009904281e40d006002000d4030008), (234,0x4a41c00a004c82140f207503401800b004f02480d4052018), (241,0x97038015c071030013c07c026), (304,0x7a03801b80c904c82140c0054), (415,0x148076037019e0cd04281a00b00550280130092008), (430,0x4001fe0fd07c03801b40d7054028013809904281f80f207403881a00c0058024810006a018), (436,0xfd07d83b01ba0b0056829011802c), (437,0x5201aa0ad054826410a06802c0140092008), (466,0x7e83b01c00d506782140c004c), (472,0x5001c00d006782d81600a90500264118085040018008203c01c00c0050018), (481,0x5201fe0ee070035c1a008e03401800b00500270124010007), (485,0x7c03c01c00ae04302000f2068030016009e04901c00dc010007), (488,0x2e00fd07803b01c00d5067821410007103401800a002d), (505,0x14807603701a00cd04281a00b00550280130092008), (507,0x4b815c06e02080dc05e007), (518,0x2e00fd07803b01c00d506782b010a08003881a00c0050)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30b002080114074e0a0b00788335c0fe607f7021580394001601c903f18205c013605ef00ce402ae012e118b003b815740e5e00bd0008833840eca02b9001381e140cd20861043181a4c0d920c23057582f9c18260aed041482af40e7600f7043f8217c10ca071f00cc802ac053602a3014c80a74054202a9066180c3404ae0b3d05b2807540906031d01a48282c01e200db006e803640fee0e5f038781fac11b6089d05f880f0c069e0131047b80f640e8e0a4b04988391a069300cb006280542063b03cb06a0835ca03ab07650414815740e5e0ce1015c8095c16ca0b3d012c82874017a078503348218410c6069303648308c15d60be7060981cec10fe085f03a88046c07960d73011b804e4087a084100ea81d64016202c901b5828941a5e0b35037d80bec018a0f0c80eac1e140cd20861043181a4c0d920c23057582f9c0ea20d7306098046c02720113046d81ec40aba072f005e8146415da0abd039d809c40202074707c6823fc07e20ec1060c82ec40a520459023082264118203a3004080546226206fa8040c330c10fe0861043280314150207f303fb8397c1c9a015104988061c12be08310040806b422560009005bc0ddc200d00ab88c580044004e00f7004b801dc0aba072f038f80664017a051903b280ae410c20669043181a4c0d920c2305758304c10520b59014780a341db20a0503ac809ec04de104d005581d44090600b701318099406d606fb00628282c01ba00d902a68068609a6070e805bc1d440e3e072f067081cec0d920765050e80c3404b20257059d8335c167a0b65012380374074a0ba5037d8238405ea0941051680d24076500ab88c580044004e00f7004b801dc0aba072f00cc81d9405720b5903ac8416c05c6087f005e80a3414421007013780a3c04f60ed9067081e140cd20861043181a4c0d920c23057582f9c18260829042f8046c0f6203cb046d802dc04c60265058480dac015606fb0073c031401e900b783c2819a410c20863034981b2418460aeb05f381ec402360759082d80b8c0e5e0ce1060981d941052073b042f82874061a0257059a82cf416ca00b100a282c1c005e00ab020b803d4063a00cb00628470a0163078503348218410c6069303648308c15d60be7008d81d6418260765041481cec06d60d73009c81bec078a0ba500884025e2316007702ae81cbc017a00110670814640eca02b9001381e140cd20861043181a4c0d920c23057582f9c18260829007b81b94016200b7014a80aa401ce0047070a829dc04ae075f001081c3c0df60b3d05b2841f411b20751019d814a4012d00b7805881b940e5e00bd067081e140cd20861043181a4c0d920c23057582f9c18260765041481cec10fe0b59014780a340eb2050d0135809bc1442106b04a9810dc0ebe01210242809e4183a0145009d8074c04ca0e9b00238305c1c2a0a1d01868096404ae07f30010802340f26070f059d826c416660b6508838282c074e024700728103c0a9a07e3021580674039100b1837281cbc017a0ce103c2819a410c20863034981b2418460aeb05f38304c0eca0829039d821fc0e3e0dd50242800bc052a00b7012e81d7c14020b59014783b64143a030d012c809bc144201d503ac809ec1676100701238416c06fe00d90171841d200ef002703c28462c0cd20861043181a4c0d920c23057582f9c18260aed000881d9410520abd039d803dc10fe085f0432801dc0ebe01210057802f412e608150058806640e3e037500d08005c0eb2027105ac82f4c053602a3014e80aa4167a0b65060e804e4061a0259047c8044c020201f905f481d1c0f5e0f8d01f883b0408c21081016f822d4135608e7037d82a04018a07f303fb8282c01aa006b072f82bfc03260335817084534035902df843182184113603fd0163c31d40aa1001781ba81e140cd20861043181a4c0d920c23057582f9c02420c1303b2820a410fe085f08358281c183a0017013280c3404ae0b3d00fc81ebc160e030b0016841fc081901f983878069611b6112c80d0c02c4231600110013803dc00ee07650057806640e3e0375040a825cc0f0a066904308218c0d2606c9061182bac17ce075f00908304c1052075100d080a7405520c1d009c83de4061a0259012b841ac0226070f059e82d940eb208db01d3804041ba60a7d03a382294113203f107608306412620c7507188154402f6048c80d0c1d440eca081504b9802f40ebe078503348218410c6069303648308c15d60be70414821fc16b2028f03ac809fc20d60a07060e80b5c04ca0f79018681c3c074e054f0215832ea03330765040a825cc0f0a066904308218c0d2606c9061182bac17ce075f00908304c1052073b043f8217c04fa001304e38417c053a02a5015481c3c183a0139027580714143a0259012b8236c0226083105b28210417e207510647808dc03420759016480dac088606fb06b482e9403320c4880d0c21840cd20863034981b2418460aeb060981e1417ce075f009080a7402720841059e8307410be0013082f81c3c054a0aed055e81cec10ca010105a58069403420747059c83e3411fe0bb101168113c08be08990062836740fee01f783d282c420163001108c581d94004e00f7003b802bc102a0973005e81d7c0f0a066904308218c0d2606c9061182bac17ce0c13041481b94090a071f007382d640162075908358307402760265060b8385414ee030d001981c3c0df603a700e6c2274210900e7837281e140cd20861043181a4c0d920c23057582f9c02420c1303b2820a4052a029d01548011c182e0e15053b830740272030d012b800840066070f037d841ac02260b3d05b280e9c11b20ccd03ac80cec069a010101c68229411320bab03a3402c623160751001381e140cd20861043181a4c0d920c23057582f9c002200f703b2801dc015e097303af81b94090a071f040a802f418260829043f82d64051e028d03ac809fc144201d508358011c1c2a0a7706b9800840e1e06fb0132837d4074e088b06b5823641282030d0203802c41169) (ReplayFast.packedGroup 2 0x1b7007702ae81cbc017a0011067081d940572002703c2819a410c20863034981b2418460aeb05f38304c1052073b007b821fc10be0b59014780a340eb2050d0135809bc1442106b05038401c05c2075f00cc8048404f20c1d000b80514028201d3013281d44143a030d012b81ec41ef209b1059982cbc165a0b3d058381c3c0692))
def a14 : List (Nat × Nat) := [(11,0x3fc1fa0f0070035419e0b7054828013208504001a00c005802b8124060018), (59,0x2000ff07e83e01c00a004c81f80f807902c012406a018), (64,0x1bb8afa1540a705002680fa06d035c1a80ce066832c1880c005f02f01760a9050026410a08003a01700b0055028013c08c04202080e006e035016808803000e), (75,0x1fe0fd07c03801500a004c81f80f807902c012406a018), (85,0x1fe0fd07c038016c0a004c81f80f807902c012406a018), (88,0xb805202880f007002a413208504001a00c806002c015009e049), (91,0x6b82d41520a004c8250110018), (109,0x2f00ff07e83e01c00b805b82a414009903f01f00f206002c012406a018), (115,0x140060020008203e01c00d406002d), (168,0x3b01c00bc05482140c002c), (204,0x1fa0f807803801ac0a9050026410a07c03c81a00c0058024810406e035), (208,0x1fe0ef070033c0c002e), (210,0x3fc1dc0cf05b82bc15202e), (230,0x3b819e0be05782b414c02e), (251,0xbc82700b803c016808003a014), (252,0x7f83b81c00cf05b82a40c002e), (355,0x4001fe0fd077037817c09e04e024811407e), (367,0x4001fe0fd077033c1960be04e023c10a07e), (410,0x5501a80b805b828013208803a01700b005502900d4030017), (420,0x760380152085030010407a035)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e505a382a6c073e087f030f836dc1bc60c33012380f44002202bf007b809dc0eb60fe103ab81c6c2212104503cb8427c07fa002f0809409de120208d5047380de4132e038901c58156c0776039d04c8827941b6e0de30619809c4052210f90080812f4027a0141013d81304205a1045013b4130611ce0379084f842a4097f02cb05cb409ee1bc60eed01ea409de22a60785081c809f404f60277037c83fa40f520839092a412f6120210f900808217c10c60861043280ddc026e07c303e681e5c1dbe102d081c8089c04fa116b03478380c0d8e11708258c462c00220017046a80afc01ee0027043182184081a00cf014a80a7408c102bf841280afa08c3055b046a80f4408c6086104318091c081e02e703cd83d8a05cf086104318091c07a208d502ad8217c081e079b00238008406ee0a9f017383d44077e039704518118205cf086104318217c07a2024702ad8103c0f360377046a81234095a03a3017381114183904ad847182374233902e7846a8218410c6085f01e88091c06ee0a9f02ad821fc0f0a03a30222804bc1466010d07098114c143e0a2b01738309a091b02b9038e40dde120a090101bb828cc2189040f884c81b8c0f2e0121060e8241424890247846a8156c08760bb702fc82d6c114a08b3022a84274137101ad881681b9c1c2a0b83038881c8411ba0f508067c462c004e086104318005c081a08d502ad803dc0f0a001101238033c1052040f012e80994035a0d5f06a781b6c20f20c170244c1c540f2a04330098841ac0e5501ad846a8156c07a201ad0231c1b841fc2079b053b83854079706f7078481c2a035b08d502ad8218c10c20271014880674035a03cb087b81e6c008e0a770010812b411c603870620827040b8e10f90482828ca081b08d502ad802fc017606db07e2810340db1046186088375c13f100cf81238218c0fb2081306738033c07a2044f813881b82081f118b00088009c01ee00170123823540ab6087f042f8218c0f0a010906a78103c0e5601f18164831e4088204510176807c40e59040f836d81e141a9e0d5f046a8156c10fe027101488103c0e5a0121013e81c54086601b500c7804ec008e0c17053b8424c0042078f037781c0c111608d9066680e9c08be08fb022780b2408820952822fc2364111608d5043f8218c10c20a9f045a8226408b70b47066a4113e0e520703013e81c541abe08a504808421c0e4e023d00808096c1a66044d80c2806e4087b015d0645410ce1abe08d50098804e4088a0905008081254082f045303934103e11aa055b063c810ec1b5a05f905ad82f7c12020457039481c9c1ae6010100da804ec135e1079000480fc612a607148084c23540ab6085f04318218407a2010907f080fc40eae0407038d83d44081b03bf01cb822cc1146038101c483044153e00b08203c04840dc2079b046a82e0c005e0013009d82c0c026207b10222830d40e9903fd80ce842ea07e303d107f081b8411aa055b021d836b4013e0bdf08668442207b3013b05c14042607a208630430809c40522019d00d680f2c021103d1846a8156c10c60861022081144241610bd024d822cc137503cb887b81e6c11aa055b047d811dc153a0c35054f833f408aa0445087c8266c14660173009d82fe4095a03c384718293a021310f703cd823540ab60109038c81c74022e016d009d8011c14ee002103768222c11c60387062080cec0e020b3d04fb405b6026201390222804041b7210f88084c43dc0f361153046a8156c10c60861013e809ec04ee074f015c805b40276037700848111413160db901d18162421f208e3009c82f1c1dbd010983c2835cc025e03a1008482cf4229203b381198096a07470a9f02ad81254092e045502dd40e8606ee012f051981624071b045301f940dde120a0901018ec1624025d02b9851f83e141e12070c80d6c156c0359024782ad8218c10c206e701b181cc4017e075b013880a44033a0721013e81d84035b05f904598164a033b08d502ad83d44077e050d01cb822cc1146038101c4837a4182200b186eb8230200ef06e7013e82e0c0ec2013b06d6835ca002f00f70013800442316076504148005c0fae08a10453822bc116208d3039783384017a0973003b802c402c3029b0154803c404ae00db859e80d220163072f04b9802f410c20669043181a4c0d920c2305758304c0eca082905ac80a3c051a07590135809bc01620263013282a0406d606fa8058c1d640e5e0ce10430819a410c6069303648308c15d60c1303b2820a40e760a1d012c8095c10860b3d059a80d2401e2014501b5802c40df603d103a8401de0e5e0973005e8338410c20669043181a4c0d920c2305758304c0eca0829037283a640df60077014d80a54055200f105df8095c01ab00cb0819401de10c20669043181a4c0d920c2305758304c0e5e00bd04b981b941d3206fb074d833840f0a0be703b2820a40e76087f05ac80a3c051a07590135809bc1442007703a88025c143a030d012c8095c0b5e0843059e804c402720b3b01d282894048e016105df802ae0f5e09dc804bc098c04ba0a910078401de0e5e00bd04b980a3414420b5903ac832ac10c20669043181a4c0d920c2305758304c0dca0e99037d83a6c19c2078505f381d941052087f008d81ec41ae60139074f8445c144a045905df81d1c04ba10be800bc009c0f0a118b03348218410c6069303648308c15d60be7060982bb400220765041482af40e7600f7043f8217c10ca0077015c815740e5e0ce1005e8025c01560375006d80a6c0546029d015480c3404b20257059e82d9406920a0b007880eac0f7a07f303fb8067403f200d500358397c03aa075f00908005c02720aff03ac80b8404e2010100c980bbc0e8e02cb07c681184035901d5828483e5a033b078503348218410c6069303648308c15d60be7060982bb40eca0829055e821940ea2011b06b983de40272106b03878044c0eb208db053e804041ba608a5044c81d1c17d200dd81f883b0412620e4d06ce4036e012e00ab01ba8462c01b5) (ReplayFast.packedGroup 3 0x87f04318218418f2043b05db836b40bf20b5b0455822cc1202045703938040417f201a903778002405ea0bbd01768387405b2091d05a4409de11aa0121008d81cb41a0207288067c009c0f0a003706a78357c23160011000b82354057e055b007b8218c10c2040d00678339c0db60295014e8305c17060488801bc462c00220017046a80afc0ab600f70013821fc10be086304308219407a20247025880de4186608e706db80eec13ca0997030f80e7407120b4704fc82a6c153e0901013d809dc053a110901bb81e6c0f2e10390709845cc02020871009b8308406560eeb001b8402204f700bf005d8410c2071027788c58005c11aa002704308218c096208e701bc8265c0ab603bb01ce827e4153e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3a7043882e54197904cf839882294120208fb039381ca4020207b1025e8113604b6044d00c0412f6047a023b053e81c0a09630b3d011381226226206ee81ddc23540ab6) (ReplayFast.packedGroup 0 0x9a3089f01608374c197e))))
def a15 : List (Nat × Nat) := [(11,0x7f83f41f00e004c81f80f807902c012406a018), (27,0xff07e83e018209903f01f00f2058024810006a018), (59,0x2000ff07803841500a003c81dc0e0068030016009e04901c00dc060007), (75,0x17106002a0100075034010407003501800a4040008), (85,0x94814006002f0100030010007), (88,0x3781b40be05d02dc14009c04c824811c08a), (103,0xff07e83e015009903f01f00f2058024810006a018), (106,0x1fa0b0056829011806d02080f406a02c), (109,0xfd07002a410a06d030010407a035), (110,0xddc57d07e83b01b40d006703341880ab051027812408c045013c09802200f007002400a), (132,0xbc05c01fe0fd07c03c01c20c1054026410a07e03e01e40e206803001600a004902000e006a030), (176,0x17907e83c01c00c0054821410007103401800a004101c00d4060020), (182,0x14807e83841ac0c105b02640f207703401800b0055028012408c008), (206,0x7f83f41c20c105b826412408a03f01dc0c0040), (214,0x12808003fc1e00c1054026410a0700340100070030), (234,0x7f83f41dc0d706782f816e07e), (248,0x8003fc1fa0e106a8300140099049022010c0850300100030007), (291,0x1fe0fd070835c18209904902280c0040), (315,0x1000708300132060024811c080007), (317,0x2e81700b605802b81520a004f027013208503c80e406a018), (348,0x9404001fe0fd06b03041500a0034015808003801b80d4052008), (351,0x7f83f41e00e105001800a2049), (371,0x5202500ff07e83841820a804c82140d006002c01540a004902000e006a030), (398,0x5201ac0d406603200d005802b0140092008), (443,0x2900e106b03501a209204502180d005802a8140092008), (454,0x2900fd07603841a00cd04281a00b00550280130092008), (464,0x5201fa0ec07083581a80c804281a00b005602a8140092008), (465,0x7f83f41c20d806803041600a004902280c0040), (473,0x17007801c40d806b034014009e030), (477,0xaa05301fe0fd070835c1800a904c82140f807403881800b0055024810006a018), (481,0x4001fa0c105f02b4140040), (485,0x2000ff07e83501820a002a010005c02c), (488,0xff07e83841aa0c104c82140c0040), (492,0xa482a00d003801b80c0052007), (504,0xd80600280132094044010006c018), (510,0x3fc1fa0e106a030413209204501f80f2077030015c0a8040), (515,0x1fe0e106a030415009904301a00c005802b81500a004901c00dc060007), (518,0x1fe0fd07082a013209204501f80f206002000e406a018), (519,0x5202000fd070835815009904281a00c005802a8140092028), (523,0x1fa0e106e8300098040), (537,0x29010007e838418009903401800b0055028012408c040), (542,0x2a80d403681600aa052026812c088035), (550,0x1700aa05381e00d406701dc0e206e03401600ae055028013c09a04602200d406000e), (551,0x1a80a803c81d406a028), (557,0x7e83841b40ba056828013c0990490230114085), (559,0x1fe0fd07083401740af056826410a060), (560,0x29012807f83f41e00e106082a013208503401800b00500248100070035), (561,0x4a02000ff07e83501820a805002140d00540248100070035), (580,0x3b01800bc054821408002c), (582,0x9404001fe0fd06b030416c0a805001a00ac04001c00d4052008), (598,0x2500c105b02c415006801c00d4052008), (600,0xfd06002f015208503881b409a040), (606,0x1fe0c005b82c015208e03881bc09e040), (607,0x4d016809904a82140e803c01c00d405a029), (608,0x2680d606082d81680ae054828013c09904281d007803801a80b4030007), (615,0xb8055029c0ff07803841a80d106002dc1600a903b81a00b005702a814009204602000d4060007), (616,0x8003fc1ec0ee06e03381800bc05b82c01520a004f026412408f045021810a07e02000b805000e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x381087080e5c04e200bd046a80afc0ab60863043082d64052202b7007781434205a0761037e81e5c02da02df060880bae185e0498816fc240411f6074903a981ea40f620a9680b6c1e5c0ab6085f043182184183a03770222835c201f3118b00138218410c6087f000b8004401ee0037003b806ec06f2038f0138802f411aa02bf02ad8217c0512029d015280aa405d60815015b8095c167a00f903cb80ddc06de0c1d00908111412d6016d024b8174c14c900f9846a80afc102a02a9012b82cf4053a029b04308218c10fe01bb047380de40ab6085f007c80fbc0f7607cb016f8384c111a04530480833f4116a0a9b051583044148a02c0816fc2354057e0815012b82cf4061a08610431821fc0376037902ad8217c02020ba501dd82a7c02460309009b4048e0ab6086304308045c0246014d023b82a7414960403022a8266c05bd03bb8482823ec077503ef814e80e3c10fe085f04318218406ee03ef01c68384a07df029d046a80404146611a7022280f06001202e8807cc2354057e0815012b82cf410c20863043f806ec06f2038f04738156c10be036f03e580fbc099e00c505d2803e41c26039f067e83044078104cf891381be207df0815012b82cf4120a0901047d81d140b120ba501ddc0534026d036f81c7823540ab6087f042f8218c10c203a101bb80c26088a096b024b8174c028502eb846a8217c10c60861081681c840ec207970090813ac183a0377023f827d205130271005e82d64052202b70665406fe04fa076080ddc239c06f208d502ad810ec176e0b5b01758115405b201af84cd834d200ef0271005e82354057e055b043f8217c10c6086103c2801dc05460295014e80aa4019e040f03cd82044008e0c17053b83e5416f6001f00dd80dcc21be038f037e83e1406ee02b702af82a7c143a02590423806bc1c2a0c1d0375825ac17aa0dba80d7c2cf40cfa065107b28250c045a01950080828cc233201ae80ddc1e6c017a081100238008414ee04ad00dd837540e4206ed02af82cf402b901bb805e81e6c095a081100238007c00420b7b053b8305c0f0a102d015b8157c061a0a1d059e805740dda103108ce83d940062098301168227402020edf06fe4057611160b6a8067c23540ab6085f04318218408760dad05ef836e4221a079b04088305c02620a3303ca8384a00ef0271005e82354057e055b043f8218c10c2086505ac80a4419e202b7081681b9c0cda0697036681cf41936079703b98391415d60077039080e5c06e60a09037e829dc027600c303b080484188601390222804041b7207488061c10ec16c50077846a809f400ee0761068081d4a006f118b00088005c11aa02bf02ad803dc004e0785001b8353c04ee01f10395810cc0186029d00df4030e006e118b00138005c002207310067807c40e560271007b8156c11aa02bf03c28353c04ee043300da805cc0776072d01328063c017e00bb038a8135409fe0037005d81c54018200bf08c58009c002e001103988033c03e2072b0138803dc0ab608d5015f81e141a9e02770219806d402e603bb03968074c10fe085f0430809440186072704468114c12020cfd045a82a6c1456047f03db80b0403860cbf01708356201870731026a807c40e56055b046a80afc0f0a0d4f013b810cc036a017301dd81cb41abe087f042f8218c10c2010100ae82a7c051206ef044580bd420fe08b5065f80c24061600c3065681edc11360b07069b80b842262096b06c94030e0e06018f00da81cac0ab6072903d880b04160e023b05158377c037600c28144c1cb40ab608d5015f81e141a9e027700f881cac0866026500e9805cc0e62087f027e82fe40e060499065f811fc10e201c3017080bba02bb026500c7806d40e56073103c28353c10be08a5047d81ca40f6204bd012d80604030a022700ae81bbc035e107f00dd8486a04a30731005f802ec0e2a04d502ad82354057e078506a7809dc0e56043301328063c036a0863043080a240a1a04cf01868095c04b211d5059e81ca41ef204bd03818374c113e0cbf01d382264197a0875017a811540dde0ba504b4407c60f0a0d4f046a8156c10fe085f0431807c2037f118b000b8156c006e002703c28353c04ee00cf000881cc41abe08d5015f803dc04e20433014680a44036a0173009d80eec0e5a076f013e809fc0e2a038f0128806fc130208e1001680d661a3e06ee80dfc1cc41026071502ad82354057e078506a7809dc0866026500c7806d410fe085f043082194099e01bf03938223408a60cfd045a82a6c1456047f03db81ca405820d3300c380e9c05fe04d7011d8155406a60511028a8158c08be033702f480fba037f08d5015f81e141a9e055b013b810cc036a018f013281c540e62081302678357c10be086304308040406b20a9b08ea8115c09a601af0381806fc1b99035983988204c0e2a078506a7823540ab608630430821940e5207b10226812f4047a023b038180e9c05fe089906e98155406de0cbd0287814440a2a045505ed8117c066e05e501ac409460ab608d5015f81e141a9e0277021980994031e017303988135404a204ff84598260411c207af0377813f40e4e0453067e82a6c08fe0da70394413f60e6202bf02ad813ee17f20227054d8263404b504d58407820240dde04d1838180bd4197d038f846a821fc08820a1a8128c156c11aa02bf03c28353c04ee043301328063c036a087f042f82184099e025103938223408a60cfd045a82a6c1456047f03db81ca405820d33065f80e9c09ae087502aa8158c07d90251846a80afc0f0a0d4f02ad809dc086601b500c780994099e0a9f00808134404a20477054d811540a4605aa8128c156c11aa02bf03c28353c04ee043300da8063c04ca04cf008081344153e013d03988357c10fe0863043081ca40f62044d0128808f40476121d03818374c14560cbf01d3834dc1a960cbd037780e3c17c504d1813281cc40f0a0d4f06af82354057e055b043f8217c10c6086102588487404b60a9b051581ca40f6204bd011e808ec09a1) (ReplayFast.packedGroup 3 0xc26026206f7022283d6c1b72074280b6c0adc102a08d502ad8218c10c204410228842f4071e049b01da811f408d60c750343814e4167a10e48091c217c1fc20757020381c6a01f3036303ad403be11aa02bf02ad821fc10c60861063c810ec1b5a0bdf00dd81d6c1fc21109037080adc0f2e10dc803bc00dc017a118b00088005c11aa02bf02ad803dc004e087f042f8218c10c20271003b80de411ce038f00dd803e421be0d6f087080e04071200ef014d80a7405520309015b80c3404ae0b3d01b78134c02da03ef070981f2c02020ba501dd82a7c1ae201230222804da09a704cf01cbc2e940e89036f84808304419f90309846a80afc205a016d03b0403be0712))
def a16 : List (Nat × Nat) := [(27,0x7f83f41f009903f01f00f2058024810006a018), (59,0xff07e83e018209903f01f00f205802a812406a018), (97,0x3841ae0c105b8264110018), (103,0x29012807f83f41c20d706082a013208503401800b00550280124082035), (119,0xff07e83c01c20d7060826410a07903401800b0054024810406a018), (124,0xff07e83c013208503801800a8018), (145,0xff07083581a80c105b02a013208503401800b00540280124070030), (174,0x7e83b01820b0056829010a02c), (182,0x3fc1fa0f807803841aa0c104c82140f807903881a00c0058028010406a018), (215,0x8003fc1fa0da06082e01600a004f027012408a), (221,0x7f83f41c20d706082a413209204502200c0018), (223,0x1e00d603c81dc0e0037), (248,0x1fe0fd07083541800990428180080018), (296,0xff07e83c01c20d406002c015209904281f80f207703401800b00570248100072035), (324,0x5e01f00f006b02d80f206802c0154082035), (367,0x5241e00e106881c00a00300168080010007), (373,0x8003fc1fa0f607083781a00be05e82800fc060), (388,0x2900fd07803841a80c105602a013208003881a00c005802a014009204601c00d4052008), (428,0x2500c005601a008003801a80a404c008), (439,0x1fe0fd07083341820bd0500248114060), (455,0x1c20d505c026410a018), (459,0x2e00f006b033010007103401580a002d), (477,0x1480a003f41d80e106b034415208504001a00b0050024811008203801a80c0058020), (480,0xd805c028013208802a80d4030015), (615,0x7e83b01ac0c105482140ac02c), (616,0xc005b82b4152099042810005c028), (617,0x2e00fd07803b01ac0cc06082a410a08003881a00ac050), (618,0xc005b82a41320850388100062028), (637,0x1700a604001fe0fd07803841800a003e01c40d006002a814009a04902000c005e02d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c3010c4004e017a0ce1015b800cc11aa02bf02ad8218c10c2086507f0819840d1606c5039b81d5c00260aed0550803ac028a029d013280a34051e09c7061280c3404ae0a1d01378143404f20b33059e847540e9a0f79038580e9c0a9e0555023e811ac0a2a0f6b063a82d1c0ee607e5044480b0c05e20e83006581fcc14160ad9007282a8c0fc60aa7056382aac1582010d8557838ea01d70fe1001981d5c02420797046a80afc0ab6086304308307402720445048281254092e0a9f02298115408ee047f023e81d0c2102074d063a81ec400da0555013f80a3c054202a900c38038e02b602568036c08f412c6030c8019c2354057e055b04318218418f2043b0238836b416b60bdf022a844240e9a029d013283de4140a030d082e81c2a000700370008801dc19c200bd08c58005c11aa02bf02ad803dc004e085f04318218402ee0003015b82d640536029d01548095c167a003306d98114424160a9b048280dc405c60e13008082e94146607cb01dd400ce000600f708c580044002e08d5015f800dc00ee0ce1015b82d6405520257059e80964143a030d015280a7402ee055b00138217c10c6086100198031c0f2e0377054f801b4071a037103a28111402420495024b8115408fe047d063a813ac0e2e108104a68155405c200df813f8070a00db08d5015f82e9400d900c7846a80afc19c202b701548095c167a029d014d802f40ab6085f043182184008200c707098223408a6038d054d80fb4179207cb0086804dc1502014c8063c2354057e0ce1015b80aa404ae0b3d018680a94053a029b005e8156c10be0863043082194174a006d03e5803c401e600cb0063844c40df20651033e81af415ca0aeb0041837ec0fce07ed006f8038c0fe20c750375815440a0e0477013f8053403850083846a82224058604550178401b6020208d5054f8156c10c608610519804e4088a0497023b811f41dbe006b869b844c200830257059e8217c10c60861048080ddc1c2607cb008082e9407750033859e80a94053a0295005e8217c10c60861020781e6c16f60047060b829dc1f2a0377000f8211c239e0101011682ce4071a0589070980484032a02750012c1e4c0389000380bb809c4006e0011003b83384017a118b000b82354057e055b007b8009c10be08630430840b406c6076103cb8048409fa01b5014e8063c02760b59014880a240a1a0279013a800cc04fa0041054f8000c0e920453067e82a6c1456047f03a981ec41a66018700128420418ea00828012c213c205a075303d881d24111a037500e9804f4028a0761039e81b340cda0ce1043f8217c10c20865045c81f9405860ccf017880bbc0dfa00cb017080724160e019300368236c0e22006b0033837b40f8a005f04f480094167a0071859c808c200db084f045a80b04074e006d026b809241ba605550125809340a220df300ab817a4066d000388c58005c11aa00110013800dc017a00770670809c402ee076104308218c10be00f702ad80afc205a0363027e80a7416b202910144809e404ea01b500c7804ec0066027d002082a7c06ea050d043f80404249a00030840801c415360a2b03a9831d40f620d330041c155409ae02450388401c611aa055b022b806a4001202e901778123c05ae0dea8001c000c11aa0a9f01ba8074c027a018f034b8218c10c2066d057682a84205a0761009081e5c0e7a06cd015f8156c10fe085f03c282194116e0889016181154199e02f1017782a6c0dfa00cb017081d4c0f5201c903d8834cc030e0a9700c982c1c029207f301858325415b20aa3055382aac1c760aaf055a82b1400e208db0388800b400ce005f017d8009405760327048d82b7200e308b5002b80b040452006d026b83ada0083050d00c7806d4205a0121064d81dcc0d2e08630430819b415da079701b181b3411aa02bf02ad821fc10ca0901047d81d240ea60101000181ec40082095304a680b0c059602d700d4806ac08ae01d700dc8126c030e046b00af836740fe60a968020c40b411f6075303d8822cc114a0375009f81a5c10c60861033682bb411aa055b043f82194092604910020801140aa605570668842040e2207eb01228020c0756007105f781bf406160ba28041c1c4411f6075303d8804fc19360773039e81b3405be07f30075829441cbd00458431821840a260c7508408375a0083102d047d81d4c0f62090103a4822cc115608a501ba80504027a018f064d81dcc0d2e08630430819b415da073d03668235410fe085f016182f6c199e02f1017781bf4019602e103d480b7c160e07f301858015c043e022905978267c0082004500168026400be0711040d833140bca00828020c21940082032b019780bec00bd00338138802f40522050d0816804840f2e08d5015f8156c10c6086103738011c182e0a77070a800840f1e0033037e81c44111608d901d38333408be08a50480823ec1772074903a98135c02020181023f8374419a20dd7022b8333c18e904fd83b0804840f2e08d501bb830740272044500808125405b3045303a4405de006e0011003b83384017a118b000b82354057e055b007b8009c10be08630430831e40876047106d6817e416b60bdf04808115c08aa02d9015b82d640536029d014f80aa404ae0259059e80b8c02ee04078709835cc0e810177822b8040414660bf9009b81f0c0f96016b0078805dc019603ef889881bd205c70b59014e8217c10c60861088681e6c21b60a33070940b6604e2087f042f8218c10c2102d03a981d240f2e011b03d8835cc020201b5014e806a405220009028580bb412a602e3016c81c84160e0c75001a80e0619a20710803bc00dc23160011000b82354057e055b007b8009c10c60861003b803bc01f202b700b683f840eae030901bc8239c002610df06b781bdc0702038901b781d0c174a0265060e80ed6088a090506b84004e0eae0121046a81c6c21860013013e80a74054a01c3060e811fc1855030987f081d5c02420797015b82054017a08d5015f81b8402460373086f843740611) (ReplayFast.packedGroup 2 0x2c906d98110408a2120b024d8254c05da0a9b04558241408fe047d023580064053a026508738317c174a10f1007583e2200330b27000c4039600a20130800cc217c10c602e5016480adc10c20e13007280aa404ae0ba5059e803ac0df200190376403ae10c608610667834dc1ff500e5842f8218c10c20e13015b81e141956042101e7804bc026e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8ab048081a9c0d5e0809011d81e8c04b60afb059e8005e0052033a8001c004423160027043f803dc002e055b046a80afc006e00bd003b83384000600f9015b800cc0026) (ReplayFast.packedGroup 0 0x33))))
def a17 : List (Nat × Nat) := [(1,0x3fc1fa0f804c81f80f807902c012406a018), (9,0x7f83f41f00f0070835018009904281f80f807903881a00c005802a0124082035), (11,0xec05e02c015a08c01a80b004a005), (12,0x5c02920fd07803841a20bc05802b815a09804201c40d0050027811006a02c00c0050010005), (18,0x15606b01d80b0057029011804e007), (25,0x1fe0fd07803841ae09904282000fc07903881a00c005802a0124070030), (32,0x5c029014007e83c01c20d606a034415208504001c40d005802a814009204101c00d4060006), (34,0x1fe0fd07d837816e0a004e026411c085), (53,0x1fa0ec06d02b415209e049022810a02c), (54,0xff07803bc19c08003881a00bc050027811806000e), (56,0x3b00f807203801b40d40660320130084022), (65,0x3f41c20bc04e826410a01c), (99,0x2f20ff07e83c01c20d606a030015209904281f80f207103401800b0055024810406a006), (111,0x15607b83580f205e02c015c08c016), (113,0x2e00f004001c40d0050026812c08a030), (114,0x2900d606703200d00580280124010007), (117,0x2000ff07e83b01b80da06a82b414009e04c823010a07c), (134,0x1a68c92042), (364,0x1fa0f007083740e004c), (369,0x3e019c0cc06402a010a08003c81a00b00550280124082035), (388,0x3fc1fa0f007083581a80c1054026410a07903881a00c005802a0124082035), (448,0x10007f83e81ec0f006f01f80e002e), (474,0x2000ff07e83841920ba04e026410a060), (503,0x3b019c0bc054821409c02c), (515,0x52019c0cc06402481140860340160098049), (638,0x5202000fd07803841ac0d404c824811408603801a00c005802a8140092007)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde301c380de4180e06e90116c38540e250229809d81ccc0ce60671034e81a6c0da606d1039f82aec1aee0773072282bac18260e29057381e1c1aea0005020881bfc1bc6037b01bc81ba40433001d053d4000e0ce60671034e81a6c0da606d1039f82aec1aee0773072282bac18260767035d8000c0f0a0be700eb81d8c02420c1d009c8111402020db903a54075e0ece05610339819c40d3a069b036981b440e7e0abb06bb81dcc1c8a0aeb06098235408760bdf06dc81d540e96014d808d836ba004f0673033881a740d3606d3036881cfc15760d7703b98391415d60c130482824041466074a8001c09c40ece05610339819c40d3a069b036981b440e7e0abb06bb81dcc1c8a0aeb060981aec1cae0e29057381e1c1aea0d95000281114120a003708d1846ac10f2001d001481ba406f208e70195400060022118b000181a840cee06b7034f81ab40c9a064b033a81ae40ab60aed04148084c15960e4503b980534053a0265001381acc08a201cb035a80004017a0815015b8439c051e0a1d012c80a34184a0843013783daa0003000308c58009c0d6606b702ad81144039606b500088053404ca013d00c780a740cee0675035681a840d3e0e4305778192c0c9a000103c282f9c0d720213041481aac11ae0a9d035881ec403ae0a9f05158259c13f20d3306208271203af06b902ad81aac11ae00f7035081a7c0d5a0675033b819340c960aed0565839140ee601d7010c8096c04d6026f0139808cc047a023b011b83dac0d4e053901cd81544043f047d0235827e2004f118b00088000c029a029d035c8084c004e02b705ac4009e04e2118b00088000c029a0265009e8063c02e6029d033b819d40d5a06a1034f8390c15de064b0326800040f0a0be7035c8084c105206b702ad81aac11ae02190013811dc08e2047f060881ac40d6a0c4103d88369c0d4d0027835b81aac11ae0a9f02ad819340cee0499067e811540d5e099b0013408660d72055b03558235c01ee0901047d81abc0d6201d7012d808f4047606a706db83104073600c101c580e1c052206a500f383dbc0d6a0b9f003b4079e08e210d080ebc24040d5e08b3035582cf4044e06a506f180e1c170e00c108988329c06f9014d833b819d40d5a06a1034f8390c15de064b0326800040f0a0be7035c8084c105206b702ad8053403560815015b806540d66045100ab8072c02be0a2b035a81f5c114208af04688307418ea043f00bb8342c1ae2030d012b81ac4167a0f790630807160d4e01b984788337a032b06b90109806ac056e0815033b819d40d5a06a1034f8390c15de064b032681e1417ce0c13041481adc0ab60b59015480c3404ae0b3d00dc8040414660195009c822840242011b035a82ea40d6101b980a6819340c960677033a81ab40d42069f072182bbc1826038d0357406ae0d6e014d033b819d40d5a06a1034f8390c15de064b032681e1417ce0c13057682b2c0d72082902ad81aac11ae0157007b832dc032a06af0229833f406de038d054e811c408fe0c41059e81ac40d6a06a703d8808ec1a76025a80cac19340c960677033a81ab40d42069f072182bbc182606b70080828cc02720dad00c9c04840d69014d83568241411f6111c8000c1a840d3e06ad033a819dc0c9a064b057682b2c1c8a0773035c8084c105206b702ad80004017a0815015b80534053a026505ac80a34051e0cab012b8287404b206b30135809bc10860b3d0228843a2029b06b9000080adc102a00bd0109820a40d6e055b0326819dc026e06b302288072c0d6a015700a6828ac02be07d70468831d402ee0257059e8318402fb0435029e405de017a02630154805a601e20cab0065c032c0a71015f835b8072c0d6a014d03268192c0cee0675035681a840d3e0e4305778304c153604950358810fc13d9014d83268192c0cee0675035681a840d3e0e4305778304c120a08fb00a64055e0d6e055b02288072c0d6a064d0325819dc0cea06ad035081a7c1c860aef0609800dc153a014d80988045c0d610137835c80adc102a00bd089d825bc0c9a064b033b819d40d5a06a1034f8390c15de0c130109820a40d6e055b008583d341e560b59009c81a94120a02a301548049c061a0257059e804dc0292011707bc81ad40d4e047106d6810e411b207d70453828ec06b6045103d1809a2029306b1044b826fa026f0b590151819340c960677033a81ab40d42069f072182bbc18260f2b00858001404e206b702ad8235c1f5e0dad00d481ad408ae0117000cc2a6c0d61000183268192c0cee0675035681a840d3e0e4305778304c0d720213041481adc0ab606ab046b800640d660c79022881ad4153606b1008b800dc0262018f00008126412ce0c110620836a40d4d0001835c81adc0ab606ab046b803dc0426064d0325819dc0cea06ad035081a7c1c860aef0609800640d660c79035a81144153606b1008b820a4006e0131089d822cc120206af00828000201ef06ab0407820240d4a0f0903534000604ca029d035b8156c0d5608d7035981144153606b1063c81ad40d72000103528378c070e0b87062081aa40d4e027d011d8096c167a053300608277a0003113b035781e8c04ca01d300b981ad40d6e06ab046b825bc0d720411011382f1c0002025b00b4820bc03ce023d011d805f40d4e0dff054b81aa41656027d0647400de11ae0136800cc1adc0d5608d7089d819340c960677033a81ab40d42069f072182bbc182606b90109820a404e200050085800640d6a00f70097800dc026f090505c8403de0d56113b014e810440d4a0de3047180304170e0291003bc09f40d510037835b81aac11ae064d0325819dc0cea06ad035081a7c1c860aef0609820a40ab6012f009c82414022e0a9f0358811dc153a0cfd022b811540d5e01a904cd806dc004f0bf901e181a920033113b0085800140d6e06ab046b819340c960677033a81ab40d42069f072182bbc182606b904148156c18f2047106d6804bc036a02650208806a40d4a0457047180e1c153604990620800640d61) (ReplayFast.packedGroup 2 0x6d3036881cfc15760d7703b98391415d60671033981aec0022076908c581d9c1052021303998000c0452078505f3823ec0eaa07b1008d824040e9608b3009d8063c02e6029d01388158411aa0e57021d8030c176e0723005d80a340462049b0239811d413f2018104bc8094c06f2023385c181ba20463073302b0823540d3a0673022a82fe40dfe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbe703aa81ec40e660561035d823540ed2027d039180dcc170e0be101c781c4c208a023b0226408c60e660213022582fe404620237837f803041bc50181800081a740d36) (ReplayFast.packedGroup 0 0x122c1dcc1c8a0aeb0338819cc0f0a))))
def a18 : List (Nat × Nat) := [(0,0x1fe0fd07c01f80f807902c012406a018), (1,0x2900fe07e83040fc07903401800b0055028012406a018), (12,0x10007f83841b80a004c018009c018), (19,0x14807f03841a207e03401600aa049), (27,0x1fa0e106a8324182060), (59,0x16c09803c81dc0ae018), (101,0x10007e83e81e80dc03e010407a035), (123,0x10007f83f41400980388100062018), (155,0x5201fe0fd07c03c013008403c81800b0055024810406a018), (164,0xff07703841a00c604c021c09c018), (166,0x29006802c01540a004f0268124010007), (171,0xa403fc1fa0d506082600d006002c0140092018), (175,0x14808003fc1b80d505002600d006002c0140092018), (180,0x2f014008003f41f40f806e030010007c03c81a00b004101c00d4060020), (187,0xb884001fa0fa07c037018008003e01e40d005802080d4060020), (190,0x2000fd07d03e01d80dc06002f410007c03c81a00b004101c00d4060020), (192,0xfd07c035c1a207e03e01e40b0055024810006a018), (201,0x1ac098024811c030007), (202,0x2900ff07e83e01e009804281e40c005802a812406a018), (213,0xa403fc1fa0f004c02140d006002c0124080018), (220,0x3b817a0bb05802bc11c02e), (226,0x7702f41760b004c023805c018), (235,0x2900fe07e835c18209903f01a00c005802a8140092007), (243,0x8003fc1dc0e106b82f80fc077), (268,0x9402a00e204901c00d4052005), (271,0x7f83f41c20df06082f412408a), (276,0xa483f81fa0e104c82100fc07102a8124080035), (278,0x12807f02b815007e03400e0052007), (280,0x14c09403f81fa0e106e82640fc07c03c81c40aa04d024810006a007), (281,0x12807f02a00fc06801c00dc060007), (283,0x1fc0fd07083040fc07902000e406a02c), (290,0xe041700aa05381fc0fd078038419c0b0051024810a07e03c81dc0d005802b81540a004d023011008404001a8088030012)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7703b98391415d60c13046a8084c10520e57071482b9c0f0e013300e981274011a074b07a3830240dfe002303d0803141eea0b3d01f680fd41d8208a9044f803cc0136047901fd80fac07fe03f905da8028c07ce005f079d82f3c094604a9039183eac1c560e37014d813dc0a6a0a0b0478823b401b20126802fc1bfc0ed202b7040a81a740d3606d3036881cfc15760d7703b98391415d60673072b819c401f6029500318097414160fab002f809641ac600688051c1d8c0dfe076904148084c004602b703d0803141eea0223010d81e1c0d760441040a802f40ce60671034e81a6c0da606d1039f82aec1aee0773072282bac182608d500988047c01460bcf06e481c8c1f56029b014c80aa414160f0d012c8036420ed00a3837f803140f42002303b480adc102a00bd0339819c40d3a069b036981b440e7e0abb06bb81dcc1c8a0aeb06098084c10520e570374838441e760fab007d8018c04ba0d6305058017c04b20069803481c4a01370763048581bfc018a0023035d811040ed202b7005e819cc0ce2069d034d81b4c0da2073f055d835dc0ee60e4505758304c11aa021304148395c0eaa011700fa804e40262048b03c480b5411960a0704c280d7c030e0bcf039183eac04fa029b014c80a941416009b00518070a030f0755037f803140f42002303b480adc102a00bd0339819c40d3a069b036981b440e7e0abb06bb81dcc1c8a0aeb06098084c105206e9079d83a6403160063012e81ef400be025907bc8061c0c1e023d0093c0d3c0e2500f38369819cc0d3a0e2903c381a6c0da2073f055d835dc0ee60e450575819c415ce0769015b802f4182606bb046a8084c10520e57016e8383c1966046f075480af406be0755007981c8c1ef60d63079d81c4c01eb025d07bc403ce0da60673034e838a40ed20365061f80dfc1d0a0343038940236000206bb08c581d9c11aa002703ae8110408a2001103b4820a40426069d034d81b4c0da2073f055d835dc0ee60e450575819c40ce60ae700e98127402660e29002c80adc102a00bd06098395c0f460105009c804bc024e008d03b18045c0eaa08970234811ec08f200f5039183eac04fa029b014a80a7c054a02a9079d8095c04b20ba5059e81bfc1a6e08e104d583bf4176a01c7007983ddc140e0227800e83eb2038f08e1044b81c4c09b2030100a7c0cb406a100f3837f82384198606d3033981a741c520763008b81d54112e069b036881cfc15760d7703b98391415d606710573804140f460787040a820a40d760e57057680364047e0bf70079810140fe60e5f00a78391c02d60931041680d04038e031505a08362201eb069d034d81b4c0da2073f055d835dc0ee60e450575819c40ce60ae7071481aec1cae0f7b016d8252c01e9008d834e81a6c0da606d1039f82aec1aee0773072282bac0ce206730573804140f460e2903b480adc017a0c13035d8235404260829072b83d6416ea046f01af81d54044e0b73004681c4c04a7028d0114c0aa41ef10227834e81a6c0da606d1039f82aec1aee0773072282bac0ce20673057381aec1cae00f5890281ba2011b06bb034e81a6c0da606d1039f82aec1aee0773072282bac0ce206730573838a41eb20d9903b482054179e0b73039181c4c01b20f79013182bf4011a00f480e9c19cc0ce2069d034d81b4c0da2073f055d835dc0ee60e4505758304c120a090106c1404ce0ce60671034e81a6c0da606d1039f82aec1aee0773072282bac18260767001b836e41b050029808281d2a004f0011000081da400b202b7040a819cc0ce2069d034d81b4c0da2073f055d835dc0ee60e4505758304c0d76118b03b3823540426082905ac80a740552002700018095c167a002903c2813d402660be7023283434009e013900988040421d9004f80908046c009d00298008800040ed20213041480164056e081505ac80aa404ae0b3d012c8462c053a000303b38009c052a029b005e819cc0ce2069d034d81b4c0da2073f055d835dc0ee60e4505758304c0d7608d5072b82bb41c520ae703c3835d41b2a0d8d000283cec1e9a0139022282f3c0dfe0127068681c8c11c209ab0661822d4179a074b03d582bcc005201d303b18045c0eaa0469023c82ed41a6e0d2b019880cb40e2600d9011f82fdc01e6040503f98391c1cbd01d383c383d64229e0b7501af82a6423ce041f01f34063e241611a6802cc00040d3a069b036981b440e7e0abb06bb81dcc1c8a0aeb035d8462c0ece08d5000881da40426082903398395c0ce2073302b0801640eba0db30220811442416003703a58126c11f6075500c0804ec031e0785016480e3c17ce095301bd80de40e46108f03744063e03a606bb0220819cc0ce2069d034d81b4c0da2073f055d835dc0ee60e4505758304c11aa0e57071482b9c1eba07a3008281c8c044e0763008b807d404fa01c305a08281c031e02ec8113c1a740d3606d3036881cfc15760d7703b98391415d60671033982b9c1c5206bb046a8395c19660ea900c7c366406f20afb000e81ba203030c130097835cc020a0be6802cc462c000207670399815840ce60671034e81a6c0da606d1039f82aec1aee0773072282bac182606bb046a800440ed2021304148000c02e6018f009d8074c0452078505f380164044e043b0125808ec0932045300c0408ee0ec6012103998158411aa069d0339808ec08f60c0f02758093606e607228125c239c11c606e90124c370c0dfd023b83b1804840e66075503d8807d409d60d330391808ec048b03730118c2f840e25022783b381ccc0ac208d506dc812540303023103a5401660002069d034d81b4c0da2073f055d835dc0ee60e450575819c40ce606bb000881da42316076704148084c0e660003011481e1417ce0265009e804fc031e029d00da809c40ac208d504598240411f6074b03aa804040236018103b180914052200c1005d8378c16d203b9039181bfc072a039901c58203c0f520227002c81c4c14aa006780338096a048b069d034d81b4c0da2073f055d835dc0489) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x673033881a740d3606d3036881cfc15760d7703b98391415d60c13046a800440ed2021304148395c00be0785042f80b2417ce02ed04a981c8c002a0063024e8013c118e0139009880b94022601e88031c241411f60d7303aa4017e2316000103b38009c0eba0451035d8110400220769002c80adc017a0673033881a740d3606d3036881cfc1576) (ReplayFast.packedGroup 1 0xbf08b30480823ec10f6074b03aa81e8c020a0f79011e8023c0e26034d075a8282a002b118b000081d9c004e075d022881aec0882))))
def a19 : List (Nat × Nat) := [(10,0x2900fd07c01f80f807902c012406a018), (19,0x1fa0f803f01f00f205802a812406a018), (20,0x1fc0cc03f012408a005), (39,0x3f81c20df03f012408e007), (44,0x1fa0f803f01f00f2058024810006a018), (47,0x1700a003f81e00e1068832018e0c0047021c10808003f01d40e206f03401600a004902080e006a005), (49,0x14807f03841a207e0340160092007), (51,0x2e00f003881b00d005001800bc056027), (122,0x9483c0100071034014009e02f), (167,0x7702ec1600af056829811c02e), (192,0x15a02900c804501a00b0050027813409200a), (199,0xbc84001fa0e106802640e806803001600aa0500248110028008), (227,0xfe06782ec15a0a904381f80de02e), (233,0x2900fe07083440fc06802c0140092005), (275,0xb805802a412e08804380d404a005), (276,0xbc83c0100071034014009e02f), (280,0x10007f03041700b705001f808002e), (285,0xab05381fc0fd070837c1ac0b004c81f80f207102c0124080007), (290,0x10007f030416e0a004c81f808002e), (292,0x2500fe05602a00fc07903400d4052008), (293,0x12807f030416207e03c81a006a008), (294,0x1fc0c105c82640fc036), (297,0x7c03c010007903a01c40d0058028013c07002f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c50829805ac0976017b0627826f2018b0213010a8284c0ab20f2f010b8346c194a04ed0265812e40a5e0fcb003ec0e7c07790005810a837bc1a1e0213010b8000404da0005033481a4c0d92073b033581a54157a06e503b282744232a0aed0474815641a360e6103a381d440f4601050051802f4056a00c900628471c1f3e071f006c81f5c0fe607f7003e8397c03b2014700798050602e6016a803ec02f400fa0cc3007f80a6c035211f90149403ce042a0d0f08ca8028c042e0213005e80ad40eca05590372823a41a36074703d18031413a211c707cf81c7c01b207f703f9804141cc20751034a819ac0d260669057682af40e7606c90136803cc0ebe027d014980a6c053e0cc300b58047e028e0e5e8079c085c042a0213068784654014600bd015a81d940ab206e504748346c0e8e07a3006282744238e0f9f038f803640fa207d70082839840ea2079906f7831ac1d52000708e28049c12ba06fb048382d541cf100d988ca81d940ab206e504748346c0e8e07a3073081d440f3209d1034a819ac1cea070f0265838041cee0c048062c0324017a0d0f08ca81e6413a2021303b2808540dca0def010b8234c06f2061504bb8308410f205d9050383c940eb100a384e881b941ee6072e8002c08541bde0d0f01098085c0002026d0159803cc053a020500a0800141e92066f033681a5c0d9a073d064d81a6413aa0163057681dcc0ff600bd00648369417fe01fb01498077c0eb60f9f039080a0404fa0761021b80b741d8a0957021780f5c0ea6112903f4801f4198e01a88002c03cc040a0145000080acc1a1e055900518047c0ff600bd0064827bc01e2000503ec8036201470559007980814000202b3010980854042e08d305098028c17f600c5068d81fec13de0f2f03a0826cc06f20c7f0099c3aa40e8900f3800080acc04260215010b809b401e6011f03fd802f40192013307a4844fc13aa0ce103cc803c401fe0203014d82ffc0526075b07d183e7c03b7002307d081c820267000100798047c019200bd03fd80acc1a1e021502ac804cc000a00d903ec823a411ca00f1089e81b54040607a107398070e05560da4806cc1564017a07fb010a837bc04260217068d839841e5e11d104d9831cc0e82079907cf83abc01e2071706028080c09960c7f075283a24187e09768002c0acc042a026d006c83c6c11d2113d03708076c000a01b780858269a0267000100798047c019200bd03fd80acc042a0def068780844041e0213010b809b403ba09ef010180a9c040e02010523803c41416029303e681f64100e10fd0730804cc037a08b104838070c10ce086907cc806dc031601050052809f4026a01a9073d838041dd501c384d0829d413ad01b783ec839840ab20d1b0403802f404da0293006481e1c1f32018b07028029404fa01a900db406f60ab20213010b83294220a04ec80dbc454c0e9e0d4708a4406a6086e0c6b06978349a031706ed053a81c020267055901098085c000200f3008f81fec017a02b30064827bc040600f103ec8346c100e07c701038082c03ba026d00998041402ca04bb06028132c1dd2070a8099c084c042e000100798047c0ff600bd01598032413de0203007881f641cc20559068d80854148e10fd040381f340f8e026d015380a4c040e020b00ee837bc233e010100d48322c22f60009088d82574180a013504588132c037a0fc304eb81bac1cfe0708808fc0acc04260215010b809b407ba09a3089c81b6c0e6208e902ac8346c1cc207270394807740f460105008f83e7c0e2a00bb00bc81cb4026607d70458827bc09da020700c3c12ec02c9017980f6809f402770a7304f5404ce13460215036d8085c056603dd089c8084c0e6205590474839840e520d1b039380774023e0f9f038a802ec020a07a306f7808441cca04370754834bc024e06ef0736812e41ce2027d07344049e0f46022b076a4047e042602170398808540db608e9068d81c9c020a07a30731839ac036e090700b28044e097604ec8079c08541bde0d0f01098085c000208d305098028c017a00c9030a803cc1e92066f034c844fc13aa0379063b83804064a05d903888359410f2080706408281c01fe0c9d03ad403ce01460213010a8284c11a6055d06f78085c00020d1b08a08031401e60f2f04d980de401f70fa904bb403ce0426021705fd81574042a0a13068d818540c4607fb046980acc1bde0d0f00ee827bc01e60379063b83cdc140e05d904c783cfa01e70207089e81b7c0f46010500b580594026a0179025d82c3419c60c048062c157404260217010a8284c1a3607fb0159809b4018a00d988e8826cc0e860eb100ed83b72018b1141030a802f4042602150509837bc1a1e00c501bc831dc1e6e05d904c783cf2018b0213010a8284c042e0ef3089e4028e0146016307a44028e0aba0213010a8284c1ea2000101598085c04da0d1b05fd8009c03ba118d0008825c40dbe1001002f8026c0c9e0ef0804dc43dc0dc602930047c07b41b7d005f826180166095e0c048013c157404260217010a8284c1a36118f079740046002211390109808541426055d010b8463420020ef28008c084c042a0a1302ae8085c227e11af08c68346c23a1000188c580044000206bb0369819cc0d3a076903b38395c10520213046a80164102a02b7001381d7408820451000a80a7404ca0cab012b82cf400be02c901768254c08420425087583eac10de087501e3810240852104d03a583434174a08b305a481bfa00bf0011000081da410520059015b8084c102a0015013280964017a029d014780a340276014508c581d9c0d76002703ae811040d3a069b036981b440e7e0abb06bb81dcc1c8a0aeb046a819cc1cae0671071482b9c1b1a0f3b05e781c8c1f5609c7014080b7419660ea9016280de400be04730233811bc1182075507bc808f40e2608db0046c0c0400d30351047a80d3200bf076904148205404b206d3033981a741c520d8d034d81b440e7e0abb06bb81dcc1c8a0aeb033882b9c0ece0d0d02178351400bd) (ReplayFast.packedGroup 3 0x986f781cac020200f3009a84194036a020506ae827bc001207d703e283f0c20a60375025d82574180a08a5082c403ce0ab20213010b808540db608e9068d81c9c03ba078506a7837bc120e0c9f0844813b4098e04cb03e281f44097604b90381805940dde018300b7803340bb60a888062c085c04260559002f8001422ce085f043182184042a0def06878000404da08d3050982fec14fe117508b18346c0db20f2f080081b7c21920ee1006281b84217a0a4907e7830f2018b0213010b82fec042a06df03d88046c142605590797807741fa20d1b015980404018a0907009a80a7402e60205009f82c1c052609ef00fe835ec015a))
def a20 : List (Nat × Nat) := [(0,0xfd07c01f80f807902c012406a018), (2,0x1fe0fd07c038013208403f01e40d2058028012406a018), (4,0x8003fc1fa0f807883a01c00d406603001600a904c821410007d03c81c00d206102c014009e04d02481180800350140060010007), (8,0x1fe0fd07c03c41a80c104c82100fc07903481840b004d024810006a018), (19,0x7f83f41e20c104201e40d204c024810006a018), (44,0x4001fa0f107703ac1d0070), (47,0x4001fe0fd07883ac1d0070), (52,0x3b81760b0057829811c02e), (62,0x8003fc1820bc058028008003f), (70,0x7702ec1600af054823810e02e), (71,0xbc838010006102e01600ae04f), (77,0x1f00e006b02d815008003c81d00c205c02c013c070028), (81,0x3fc1fa0e004c82100c004001a80a0030005), (98,0xff07e83e01e20e006082640fc07903481840b0050024810006a018), (108,0x1fe0fd07403801800a204c8210100070030012408203801b80d4050020), (121,0xff07e83c41920c004c82140fa07903481840a0049022010006a008), (125,0x3c41aa0b8054828013208804381a4050018), (137,0x8003f41e20e806802c00e006d), (143,0x1bb8afa0a2027813409604201d008803c01c), (147,0x6602100fa05c02801340880350168050010005), (153,0xd506602e01400990438158098018), (157,0x3e01c008003c81d80e806102f01700b0038), (160,0xa483300b8050026812808800c), (188,0x7c038010007903a01840b805802b813c070037), (195,0x2980fd07883b419805c028013408800c), (197,0x1fe0fd07883a016c0b003800d805c02c), (219,0xe006a02000e806102e01600aa0500248080028005), (222,0x1fe0fd0788340160079034812405c02c), (225,0x2c00fd07001f40f206d03081600a0041), (237,0x2f01600a404d01fe0f8078035416c0a904382000f207403801840b004901e00e006a02d0100060010005)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe610358815641a36067703268192c0cea0aed0565831340d5a06a1034f8390c15de0c13002f81adc056602110107825bc22760ed703d180414001607d703e881fe40fea0c33076881aa412ba0c0504558131c1dc60053005d800fa00a706ab035081a7c0d5a067703268192c0cea0aed0565839140ee608e9035280e1c18ce03bd019e80bdc1b0a0043802982b82007f01dd01598033404560165014f805bc040e0e0500fe807ac1c15000b835c823a41cc206b103da81adc0ab20d1b033b819340c960675057682b2c189a01dd035081a7c0d5a0e4503b98017c13de020705868059410060d47025d81a9412ba0c0501c3822ac098e033b0004c0bdc15c10005810980854042e00010687837bc000a078504308218c10be0009002e819a40d2606c9037281d94184608e902ac82bac1a360e61060982f9c0e8e075103d88046c014a1235016480304007e004300058241c088603c5007080f9a007f06fb03c2819a410c20863034981b2418460aeb05f381b94019202b5005e8217c04da0145014e804f414160293009680bec195a0329038f800fc015a0b068005c0024017a0001015a8001410c2005d03348218c0d2606c9061182bac1826021303b281564042e02150372823a41a36074703c282f9c1cc2075103d8802941bde00c1037d844040fee07f303d4808ac246a02c9089282bb4157a073b00648343c0422020f01368010c1b8a0107008880bec025a02af014b805bc01420293004a802640016011500ec8397c01fa0121840b8282a022b02ad00b38215c10a60b2c8088c1e140cd20861043181a4c0d920c23057582f9c04260765010a81b9411d2085f010b83264195a0329065281c7c007e00ff8263828e20183078503348218410c6069303648308c15d60be703b281b9411d20a4d053a80bd4098e01830387402960f0a066904308218c0d2606c9061182bac17ce021303b28085c042a06e50474839840ea2011b03d8815641a36074706098217c1bde08d3091280de412ee0c2105038177c0bb202f502ea82c14025a06fa802ec0004001200c9015a802f4000a086103c2808541bde0d0f01088083c04260217013681fec014a0f49034b81b340e7a102d03cb8030419c200f1007e803fc0406029b04f78369417fe029303a48077c0556075b044680f1c1bee02c9050f82ef405f202fb037e80174012a009900058216c022a0b2d0088820f4225d00c18109840b40f2e0f4903fd80ad410be021506f78085c0aba08d305098188c06f210a5086583084064a0761043880bd402420fc3017781bf4217a05d50856842ac0ea610af06b780d9c0a4e10948052c00240ff60001006480ad4017a000506878084c042e05590060804fc11d20d1b0730806a4059200a5063981d0401e2020305ff831fc1f4e0745021b843cc1d1a01f58602806d622fe0e548052c23a403520217010a8449404260e6102ac8346c0ff600c9015a802f41bde0d0f01368077413de020301538081c0402020505058291c01e2029303e38201c037a08a504558241c014a0165025d80874180a01b500e4c132c0e1100a584748041c18b61107037580bec09960099053e802940dd901b582ac8084c042e08e9068d81e1416fa016500b5837140976079d0602845fc09960e55035f819fc107e0df080d4c156404260217068d81fec019202b5005e806a418e6074300788080c17fd01a981098085c1cc20559068d81fec019202b5005e809b403ba09ef01018082c054e020701028291c01e2029303e38201c037a090700da8040422f60165060280874099601a90384406d60dee0a750385406a60ab2078501098085c22da0dc500b2805ac1fc204bb03ce8269c19160c0503ee8216409960173835f837c2027f055903fd80ad404260215010b80314040609ef05ff83cbc0dba06e1045983fb2018b0a47087e803c201830559000481fec000202b5005e8001410be08630430808541bde0213010b8234c14260bfb03118346c018202c9006280de4214a097706108281c0bbe05d9043a80bd40baa013f07458384c0e82065903a28304c00a207b10580831fa027f062703fd80ad4017a026d04f780a9c03fe020d0149804b40dea0edf037c807b404fa01c90376818941ade052b02988108a025b022b0079c2034150d00c5815a81fec0ab20213010b82fec0c4600c1016480854142608d303c2837bc1e5e1099036f827bc0f2e011b00ff808142196013504558041c057605d9006280dcc21be0d6f036a8203417d900c5810a842640f2e0213010b82fec0dbe085f08638429a01830213010a8284c11a60def010b8030406f2122d061040306042a0f2f084c81b7c0dc209ef03cb8046c1b79000980028085400aa00090907401560426073102ae8234c00a90009800080acc000a1167010a837bc0426021702ac803140db608e9068d839840e4e072900ee80024059200c100b98081413de01fd03eb81f14025a01ed00b281cb40976043704ae8301412a608a5026584162018300010002803140012078506a78084c042e0215036d823a41cc2072903d8815641a36072701598459c1bde00f3062d81bbc025a07a904f7804fc161a00c1005d8200c12ee071500bdc0bfc0e05012d8000808541bde06db062d81bbc019a012d02ac8084c042e08e9068d81c9c03ba0e61039481e141a9e02b308b38343c0fa207d7082a805ec0e5a105100f681c5413d60cad00ff8352c1511017b82ac823a41a36072700808358405920437082d807a420ae106106b483264085a02f900a3c39540a9d00f383c28353c04260217010a81b6c11d20e6103948046c01e60134809fc0b240f0a0d4f01098085c042a06db0474839840e5207b1008d815641a36072700ee844940d8207250159837bc0422020f0136827bc211202b101538081c041201ff01008241c05260de5009a8358418b60c9903778352c019a022b03d48283c0132016701568215410b6081b028b829c20013078506a78084c042e0215036d823a41cc20729008d815641a36072701598459c0011) (ReplayFast.packedGroup 2 0x6a1034f8390c15de0c13010981ae40ab20217010a81a8c11d20d1b057682b2c189a0e610358830340d56005308ba81ec4203207a9002e81a9c100600a503fa81fe41c8a07730810830cc0d5200bb042f80844041e0101080e800fc120e0c9f017d8136c09d900a58586827ba00bb05590627814bc14b1005383558084c0d720217010a81a8c11d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbb014b80284160a0293004cc02a4013100ad83fa81fe4100607a901158077405660165076780a7c02e201910702833e42095003f835b80acc0c9a064b033b819d40d5a) (ReplayFast.packedGroup 0 0x2a6070e02f5030580d120143))))
def a21 : List (Nat × Nat) := [(2,0xff07e83e01c009903f01e40d2058028012406a018), (4,0x703075039815a0a905281a80cc064), (5,0x7f83f41d00e006082a413008003e81c00cc06402c014008802f0100060018008), (31,0x3fc1fa0f807002600fa07903481600aa050024810006a018), (33,0x70307503981c80ab033019005e02b), (41,0x3fc1fa0f8070026010807d03c81a40b0050024810006a018), (42,0x1fe0fd078026410a0790348124080018), (46,0x1fe0fd07883a01820b005781f40e0040), (76,0x2680b403b81d007803801b80d4048017), (80,0x12d07c02d010c08003c81d00b004601e00dc06a0260120038010007), (82,0x7002000fa06102c014009a0300100038018008), (84,0x3f41d80c105802b415208c04281f405a02b), (86,0x1f00ce06602b80fa07903301900c2058028013c09a046022010807003701780b404c022010804801c00a), (96,0x1fe0fd074038015a08804281c00c0028), (98,0xa003fc1fa0f1074030015008003f01f40e004101e00e0050020), (121,0x9602b00d804d02080d405a024), (127,0x7f83c41de0b6053828810c026), (144,0xa0030010004101e00ec070033), (150,0x9602b00fa04d02080d405a024), (163,0x2000ff07b03c81e20e406f02f814407e), (185,0x5701e40e406a034812408402e009002800c004), (189,0x1800b7054829c08002e), (218,0x3fc1fa0f207883bc1d80e806a82a4144085), (228,0x1fe0f1077833809c02e), (250,0x8003fc1fa0f207883b01d00d5054828810a070)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x100702e780b4417160ea904d0400b611d20559046980de412f6052f054980e240a4e052b04f980e7413ca0c55060683c9c1fa60a7f015380a741a4a02b308a38219c1f8e0e7d07b9827e4003e07cb04f782ffc231e0e970481813c4211605490011c20fc1431001f86068349411a6037904f98451c14fe08e9078e83b4c1d520ecd02558450c0c41000b800080acc0ab2000501368002c017a00c903fd80a3405360295014c80a74054e09ef05ff8007c01e20a4703ec8205419ca002306394007e019200bd02ac809b40c4606150314800b40be2001f000e400b611d600bd001681e6c14ee006108be804ba005b109906b9846e2003f08eb005e817c4025e0eb308d78467c23a2081106c0829dc120604b707a182dec003e0787075f4002e000202b302ac800141a4a000b033b81a7c0d5a064d0325819d40d4606ab0721802fc0f36093f047582bbc052a0a770352812e4070e001d03c28400c11160ffd05f3800b4005e033d035381aa410260c6908024007611d606a304b7844ec003a09590024820141e0206a6804ac132c1e31000b800080acc000a026d0005818fc0202078508c2802541a9e06db005f8204c21b2093e804ac0404230a087f00008002c0c7e02b302ac8001404da08d30475829fc2002028d014a80a74053e02a70154804c4025e062d03158045410260a7707fe802540de6119d07ea8359a022b029d0431821840c7e10990886835cc183a08fd026481b8c09060a4b020181904113e0107036e80446096e0ec1081f80f2407d90107815380a7c03ba09ef01128190c0f8a01668080c00040016063f0159800140be2010101ee81b6c017e08130708824fa020305f100008002c0c7e0d25015981564000a026d0469823ac14fe1001014680a540532029d014f80a9c05520fbd0098821f400620a7b0409829dc0bba001d060b8178c012a0ea70481803341b2e119d08188379a019b0a7704758227c112a0c6708ce402560c5a055900ee827bc044a064300fe81f141bc2016703238133402fe06410525803f2006305f1031f804bc0c56061b089e8307c020a078b008581b74012a06e10481812dc019a045905d381b52001700010159800140016078508c2800c41a9e06db005f824fc052a029d0849829dc0e0606ef032a8132c19da0a0d03948241c1ae500318005846141a4a0001015981564000a026d0469823ac14fe1001014680a54053a02a100188011c14ee0e9d054980184120605c70056c132c09e10061853b831cc1ffa06f28023c23ac10be0559036e846e421320903025b8346c1fbe0d73008d81ec4152604f105e481294249e04cb072a8149403de10a107ee8433a006300050000809b405660559047584004051a02a7014a829fc11a6000b08c2807741af6004707fe829dc182e06ed08ce840c4006204cb01cd8359c06a609830297831a2008f000101598001404da0559047584004051a02a704f781ef40f8a01dd00fe80a7411a6000b08c28217c1f8a1099005481b7c221a063700308011a015308eb06928156409920a930676814840a5e1113062083f6a00c310990475815641f8a000101598001404da1001014680a9c13de07c500ee807f4053a0295053f8234c230a08630430835cc0142009b01f080f94020204630164842f41fae0d69063180ef2008f109900ee80a84053e029d014a829fc11d608d3042f834940ab20bfb002e81b7c221a06d708508028402360907061d80404030a0e9502318056c0901000b800080acc0ab200050136817c4001603dd036d80074017e093f077f80a5403ba0d79053b81c9c0fb20ce50011c3a740043090302784002e0be20d25000080acc0ab200050136823ac14fe0fd3080080a34052a0299014e83ef400160007053b83c5c1d3a0903068d813c40996119d0448831b418cd000787e9823ac11a605f1069281564227a06dd025b8346c1e220a9300668008c012a000703c48307c1eb20f13009c4002e000a05590475840040be20001013680acc051a029507de80a9c053e029d053f8234c1a4a01dd04f7807f41af607c500058018414ee0d79002380084015a00a9007e82a4c19da0ef90376403f60dea071901c3828fc01770c410384402a6052a0a7f0469817c40ab201ed00f7802a4091900ad8475817c40c6e04b7009783c1413820f028054c0b74053a0e0f0433823ac1a4a0559005080404233e0eef021b8328c0296043107f38102415260e348050c0a7c053a0d9e8030c17c40ab2113d0082804e4025e063700b2805ac09760175001ac2a4c0dbd000b80028000404da02b302ac823ac2002028d0153807741af605f1014a83ef414fe005d0005829dc233a004701c38008414c5000b85fd80a34053a0a7f0475817c41a4a055907e2844f40dbe0179008283a4c01350005810a8084c000a0827037281d9411d211ac8002c084c042a02170000800140d420677035b81a7c0d5a064d0325819d40d7206a301598390c15da05590606823a415de0acb068d8398418260c4d0358800d40ff6000b03c282f9c0f62003f080c81a9422060053817a832b2007f07fb040681ea40149000b800281adc00020213035c81564042e02150351823a41a36067703268192c0cea0aed05658313403ba003506d280814040e07fb005e81a840d3e06ad072281dcc1cc206b1072182bbc18260c0d002f80acc0422020f04b7844ec0f46010500b2812ec0456021d04ae830140d4a090702638132c026a0ae103538045c19de000b073d400d6042e0213000281ae40ab2005f010a81a8c11d20e61068d819340cee064b033a82bb415960c4d035883b840d42069f0356839140ee60e4305778304c181a0001035b80acc0422020f03558014c10be1175080c81ec4023607a9002e81a9c20420803061981aa40176101b001a80294007e06b30524802b4020e00610652813b421a60b6f026d40186006a0ddd0401823a400ba055904558018405f60183064c8131c059e0c0504cd814bc0779006183d4808ac019a085f0474809b401420a890030812e40151) (ReplayFast.packedGroup 2 0xf73001781f2c17fe0e97076683b4c065604a702ee80bf2005f08d301bc825ec181a0f2704f980e741a4a0fd3062a81824228e086704fc83dcc0c7e052f01c481564003e013103228225c07b60c868016c234c06f2097b029780e2401a20c55062b830341e4e0fd3053f809b40566028d014e80a64052a08e902ac82a4c005a079b02fe804c41e3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f83cc80a9c053a01dd03d18041403fa012f0255818dc17f600a10358400b604da02b3014680a9c053a0d250474830340ab208d307e980de413e60c55001681824228e) (ReplayFast.packedGroup 0 0x498098804bc022e010f008581ad41d8206b302058116409ee0423029f80d8405a5))))
def a22 : List (Nat × Nat) := [(2,0x3fc1fa0f807001f80f206902c012406a018), (3,0x5202680ff07e83c41820a804c821c10807d03a01c00d0058028013009204001c00d4050018), (5,0x1fe0fd07c03c41c00a803f01e40c2058028012406a018), (14,0x9403fc1e20c1054026010806801c00d4030008), (15,0x29010007f83e01e20ec06703041680ac054827013208403c81a00c205802801240800350140060010004), (16,0x4001e20ee0760334160070), (17,0x3e81ec0f4079836c1aa0b2), (22,0x7f83f41f00f1070030415209904201f40f206803081600a004902000e006a018), (23,0x5e41fe0fd07883801820a904c02000fa07003401840b00500268124030005), (24,0x14809a03f41e20a805102100fa07403881a00b005002480e006a028), (26,0x10007f83c41d80b005401c009c028), (31,0x38010007d03081600a004d02080b401c008), (35,0x5382900ff07e83c41820b6054028813208503f01f40f207003401840b00500260124050008), (36,0x5202000fd07d03cc1d80d0066832013009204201a00b0050027813009203500c0050010005), (41,0x7402dc1600ad054822010a028), (48,0x12807e83c41980c105402140d004c01c00d4052008), (74,0xff07883041600af047021c05c027), (84,0x3fc1fa0f8078833c1820a805002180fc07d03c81c00d006102481000700370140030010007), (86,0x8003fc1e20ec06802c015e070), (93,0x10007f83381820bc050013808002e), (102,0x2500fd078830416c0a8052023c10e06801c00d4052008), (126,0x9404001fe0fd067030416c0a805001a009c04001c00b0052008), (131,0xbc83f41e20e004001f40e206102c014009a04a), (136,0xff07e83c41dc0de068033c19a0c4060828012408c04501f8098040)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x14307990024c19dc11d205590481812dc1a3604f10549812ac1e82108b03588307c0091
def a23 : List (Nat × Nat) := [(36,0x5201fe0fd07883341520a204c02100e006802c014009804901a8060010005), (80,0x2900ff07e83c419a0a9051026010807003401600a004c02480d4030005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2351 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2351 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2351 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2351 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2351 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2351 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2351 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 49, outRef (448+i.val)%2≠0 ∧ outRef (448+i.val)/2<2351 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<497) : outRef i%2≠0 ∧ outRef i/2<2351 ∧ newAt (outRef i/2)=i := by
  by_cases he0_4 : i<256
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
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases he4_6 : i<384
    · by_cases he4_5 : i<320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<497 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<497 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<497 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<497 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<497 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<497 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<497 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<497 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<497 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<497 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<497 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<497 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<497 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<497 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<497 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<497 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<497 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<497 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<497 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<497 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<497 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<497 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<497 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<497 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<497 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<497 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<497 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<497 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<497 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<497 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<497 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<497 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<497 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<497 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<497 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<497 → wantedMask (newAt (2240+i.val))=get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 47, newAt (2304+i.val)<497 → wantedMask (newAt (2304+i.val))=get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2351) : newAt i<497 → wantedMask (newAt i)=get4 s24 i := by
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
    · by_cases he27_32 : i<2048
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
          · by_cases he30_31 : i<1984
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
