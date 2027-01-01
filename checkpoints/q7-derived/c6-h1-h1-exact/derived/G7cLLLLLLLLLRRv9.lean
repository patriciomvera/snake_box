import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 6 then (if page < 3 then (if page < 1 then 0x1f8001db001d8001d7001d1001cd001bc001b9001b8001b7001ac0019700191001900018e0018d00184001830017f0017e0014d0014c0014b0014a00149001410013b0013a00132001310011600115001140010b00107000fa000f8000f7000f5000cf000ca000c9000c8000c7000c6000bf000be000bd000ba000b7000b6000b1000b0000ae0009f0008b0008a00089000880008700072000700004000029 else (if page < 2 then 0x557005560055500518005160050300501004fc004fb004f8004f7004f5004f2004ef004ba004b9004b8004b0004af004ad004a70049b0042400410003f5003bf003bd003b00039d0039700361003590033400333003310032900328003260032500324003230032200321003200031f0031e002df002db002d8002d6002d5002d4002a00029d002970027700276002740026d0026900255002510024f0024a else 0x86400838008240081a007e9007e7007e5007e4007e3007e1007e0007840077400773007720076e0074f0074c007420072c0071b007190071800715006d1006cf006bd006ba006b5006b4006b0006af006a5006960068500683006820066100649006410063d0061c0061b0061a00618006170061500613006110060f005d8005d7005d6005d5005d4005cd005cc005ca005c90057c005690055b0055900558)) else (if page < 4 then 0xa4500a4200a3900a3400a2f00a2d00a2900a2700a2300a1a00a0d00a08009fa009f9009f8009ee009ed009ec009e4009e2009cb009c6009ba009b100995009890098700986009700095500949009480094500944009430093b0092d0092c009290091f0091b0091800916009150091400907008f3008f2008ef008ed008a7008a2008a00089e0089b008990089600893008900088f0088d008870087500872 else (if page < 5 then 0xc6e00c5d00c5700c4b00c4300c3800c2f00c2d00c1800c1600c1100c1000c0e00be000bde00bdc00bdb00bda00bd100bc800bc200bbc00bba00bb500bac00b9f00b9700b8200b7a00b7900b3b00b3900b3800b3500b3400b2d00b2a00b1300b1100b0d00b0a00b0800b0700afc00af900af700ae200adb00ad500ad200ad100a9b00a8100a7800a6f00a6e00a6c00a5d00a5c00a5600a4e00a4b00a4900a48 else 0xd7100d7000d6f00d6e00d6d00d6b00d6a00d6900d6800d6700d6500d6400d6200d6100d6000d5e00d5d00d5c00d5b00d5700d5600d5500d5300d5000d4f00d4d00d4a00d4900d4800d4700d4600d4500d4400d4300d4200d4100d4000d3f00d3d00d3c00d3b00d3a00d3900d3700d3600d3500d3300d3200d3000d2f00d2e00d2b00d2900d2800d2500d2300d2200ced00ce200cc100cc000c7200c7100c6f))) else (if page < 9 then (if page < 7 then 0x17440173c0173b01735017330172f0172901728017200171f0171801717017130170e0170c01709017080170501704017020170101700016ff0159b0159901592015890157b015670154c01529014fd014c70148601439013df01377012fc0121001169010af00fdd00e6000dfc00dd900dcc00dc900dc200dc100d9800d8400d8300d8100d7e00d7d00d7b00d7a00d7900d7800d7700d7600d7500d7400d73 else (if page < 8 then 0x183c0183a0183901838018370183601835018330183201831018300182e0182d0182a0182701824018220181c0181b01818018100180b017f5017f1017ec017e6017df017d7017cf017cb017c4017c2017c0017bb017b7017b5017b0017af017ae017aa017a5017a4017a2017a00179c0179a0179701791017900178901788017810178001773017720176b01769017620176001758017570174f0174d01745 else 0x190e0190b0190a01908019060190201901018fe018fb018f7018f4018ee018ed018ea018e6018e5018e4018dd018dc018d8018d5018d4018d3018cc018bd018b8018b301be0018a50189f0189e0189d0189c0189a018970188d01888018820187e0187d0187c0187b0187901878018770187601875018740186301861018600185f0185e0185a0185201851018500184c01bde018470184401843018410183d)) else (if page < 10 then 0x1a1401c0a019f5019ed01c06019e301b58019db019c8019b7019b601c3801bfe01b48019b1019aa01b4001bfb0199e0199701bfa01a8c01be50198e01c3601be201be101a8601a8501a8401a8301a8101a7f01a7d01a7b01a7901a7701a7501a730194a019480194701946019450194301941019300192e0192d0192c0192b019290192801927019260192501923019220191c0191a0191901918019120190f else (if page < 11 then 0x1c5601c6201c5501c6101c7201c6001c5101c3501a5e01c3301bd601c2e01c2901c4701a5901af301af201ae901c2701c4601bc401bc101a5601bbf01add01a5501ad701ad601a5301bba01b1c01c2101ad301c1e01ace01c1801c1701aca01ac901ac801bb001ac701c4101bac01baa01c4001a4a01c1301a4701ba401aba01ab901b9b01b9a01a4301b9801ab701ab401c3f01b9401a3201a2c01b8a01b85 else 0x1c7901c7801c7701c7601c7101c7501c7001c6f01c6e01c6d01c7401c7301c6b01c5801c6801c6701c6601c6501c57))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := 0x1d8c3b0875f0eba1d6c3ab87490e861cbc39587270e3e1c3c38487010dfa1bc437386e10d9a1b2435f86b50d561aa434e86890d0e1a0433886690cca197c32c86550c9e17ec37987510bda1d3c2f386fb0d2619dc315860f0d2a193432385bb
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0xcc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033 else (if page < 2 then 0xcc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033 else 0xcc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033)) else (if page < 5 then (if page < 4 then 0xcc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033 else 0xcc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033) else (if page < 6 then 0xcc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033 else 0xcc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xcc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033 else 0xcc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033) else (if page < 10 then 0xcc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033 else 0xcc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033)) else (if page < 13 then (if page < 12 then 0xcc033003803300cc03300cc03300cc00b00cc033002403300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033000003300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc03300cc033 else 0xcc03300cc033001803300cc01500cc03300cc01400cc01300cc033004803300cc01100cc01000cc033003c00200cc033000403300cc03300cc03300cc03300cc03300cc03300cc033001403300cc03300cc03300cc03300cc03300cc03300cc033001003300cc03300cc03300cc033) else (if page < 14 then 0xcc023002003300cc033003402200cc03300cc033008403300cc02000cc03300cc03300cc03300cc03300cc01f00cc01e00cc03300cc033007403300cc03300cc01c00cc03300cc033006c01a00cc03300cc03300cc01900cc03300cc003001c03300cc03300cc018005c03300cc016 else 0xc803100c002f00b803300b403300cc00c002803300cc02c00cc03300ac03300cc03300cc03300cc03300cc03300a803300a403300a003300cc033009c03300cc03300cc03300cc033009803300cc02500cc03300cc024))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 6 then (if page < 3 then (if page < 1 then (0x9902c80e403a01a00cc0440129702b807c03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede02f015803ef015809c01f2c05600f006002d01500900192c05601b007803001680a80192c05601b007802d01500900192c05601b00780300168090019b405a02b012ca815406a01d00b80560220056b01d80b4057d80b405600bbc05a02b005f602f01680ae5006801c00c00520260120022500a801c00c00520260120022500a803400e00600290130022500a803400e00600290120023380dc052027dc052027003e701780a404f780a404e007dc05e029013c94207240520190068028012808800924052019006802c01280880099405a029012da02901280163c09e01f008003e01a00b003a3c09e02f008003e01a00b003a3c09e02f00f804001f00d005af807c03600ff806c02e00f8e027007802000e806802800c8e02700b803c01000740340148e02700b803c010007403400c8e02700b803c010007402800c8d02680b403a00f006c02400ab603b00e806ed807403600bec03a01b005db00f8074037d807c03a01b8c016007002000c80580280088c026007002000c80580280088c02600b002000c80580280088c02600b0038010006402c0089902c80640133203900c8026640b201900acc80e40320159900c80540133201900b8056b80dc032017ae01900b801f700c805c00f5c03e01900bee01f00c805ea8074032015e806402a00585022809402a00d003801800b83021808c02600b0038010007,0x117c111810b410500fec0fbe0f910f2d0ec90e650e010dd30d6f0d410d140ce70cba0c560bf20b8e0b2a0afc0acf0aa10a740a470a3109cd0969093b090e08aa084607e207b40788072406c0065c05f8059405660538050b04dd04b0044c03e80384032002f102c2029302640235020601d801aa017d014f012200f400c800640000) else (if page < 2 then (0x2c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b805802800830817c0ae01fc205f02b813eba103ae03700f806002e81680a804cfa05d0268077e81740aa01dfa06102e80770817409a01dc205d02a8077e81740b601dc205d02d8077c8164092019f206102c806708164092019f205902b8066c815c092019c205902b8066ae141ab03580ec05e02c015c08c016be04f023803ef814409e04bcd036817409b9606b027812f2c0b604f025d242834806401a00b005002481180119206902881271c0ae04f023e702b812408f8a0490228017140ca049022e28154092045a084ee82137a084be8212da084a68211fa0847682119a084468210ba0841ff01d80dc03f0407e02f00fc101f80dc05f0407e03b00fc101f80ec05f0407e03b01bce817403e01e00ec06402a00d4e817407a01f00f007602a00d76033015806fc80e4052019f204101c8066080e4052019f203901b8066080e406e0199b02d807c03801b80c804c0169b02d80ec03e01c00dc04c016ee037013805fb80dc066027,0xc520bee0b8a0b260af80aca0ab40a500a2209f409c60998096a093c090e08e008b208840856082807fa07e407800752072406f506c606970681061d05ee05bf059105620533050404ee04d804c204ac04960480046a0454043e0428041203e503b70389035b032d02ff029b0237020a01dc01ae01800152012400c0005c002e0000) else (0x2d4132095042e502a813408e046022c0158c0a604b023811008700362029012808c0440214009020710308106040f2071020c081f40c20418103e81c40830207d0388186040fa079030c081f40f2071be8506f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3e81d40da05dbd84aef611bbd03e80fc07b03901a80b403abc8506f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f206902cf903b815c06fe40ee06702bdd426775092dd42070207d03c81d6e80f403c01d40e406402a00d2e80f403e01d40e406402a00d3e81e40ea065b88506e00f003881b80d806802800c2e00f004001c40dc06802800c2e00f004001c40d806802800c2de163b703b80fc06f035019809c02ee206f02780bf881bc0ce04ffa06d02680b76819409a02dfa06d03280b7881b409a02dfa07103680b7881b40ca02dfa0710368197e81b40d602de206d03580b7c81a4092029e206902480a7c81c40d2029f2071034812748194092029f206903380a7c81a40ce049e20690338127c81c40d2067b1840ec2141b002000c205e02e01600a0020b003800c205e02e01600a0020b0038010006102f01700b0020,0xe5a0e2b0dd50d7f0d290cfa0ccb0c9c0c6d0c3e0c0f0be00bca0b660b020a9e0a700a5a0a4409e009ca09660902089e086f0841081307fd07e707d107a2073e06da06ac0696063205ce056a055404f004c2049404660438040a03dc03ae03800352032402f602c8029a026c023e021001e201b4018601580142012c00c800640000))) else (if page < 4 then (0x30417e0af04fe082fc16e0affc06002f41740ac04e00f3f417a0b5056fe830417a0b5c105e82d415bfa0bd05d82d6f41760b5056e082f41760b5fa05f02ec1640aa04d00eaf41760ab04ddf82f417609bf905c82d4133f20b905a82a6e416a0a904cfc82e416e0b5b905b82d4133720b705a82a7d81700b7059029812c036f605f02dc1640a604b00db0417a0b905afa02e016a0b205202500697a0b50528256f41720b504af803001620ae05602a00617c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc15408e0177602c015a0aa0520230059d40ba05702ac14408a0157402e01600a90530290111700b005482981480880147402e01520a60520220051d00b805802a414c0880147402e01600a90520220051d20a905280a6c41520a7014f482c41520a7e9054829c14bcc0b6057029c1440860135b82bc14e087b7054829c10f5e0a9053821edc15e0a9053de82d415a0a5b5054829410b7c0a004f826812c08e00f6f028013e09a04b023803dbc0be050027c12c08e00f6f82fc13e08fd805c028013209604a0223601700a004c8258110018d905c8264033720990448066e414209900cec826412a0199904a82240334209904a80676413209700cdc826412e0199904b82240333209704a8066dc132097043cf826412e087,0xf1a0eeb0ebc0e660e370e080dd90daa0d7b0d4c0cf60cc70c980c690c3a0c0b0bdc0bad0b7e0b280ad20aa30a4d0a1e09ef0999094308ed0897084107eb0795073f06e90693063d060e05df05b00581052b04fc04cd049e046f0440041103bb0365030f02e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x2020f105881c6020f107781c6020f107783a7f81de0ea073033815c06ef1077833c15ff80f007683a81c80ac0367883b419a0adfd07883b419b0107c83c41d3f00f007483981c80a80347c83a41920a9f10748324153f20f10748326000e106f03701b00d00507083781b80d806802800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083841ba0618083841be0618083841be0d9e106f83741b3fc0e006f83681ac0ce02f7f037c1b40d606702780bdc20df067827ff01ba0da06a033013805cfd070837419b0107c83841b3f20e106c8267841b20c904cef034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dbe0cf047813fbc1be0cf027f7837c19e0c7ef067832c11fd80dc068033419408c0267603701a00cd0620230099da0dd0668237b419a0c5046ee833418a08ded06e833418bba0cd0658237341960c5046ee83341960c5cd065822c0979e0cd065822f601a00c90630310110048e806c03401920c60440123a01b00d00648310110048cf064831c10f9a0c90628216000c105f02e01600a00204041820bd020e082f4142041c105e82c4083820bf05e8106020c105f82f7f81800bf05d02d815c03ebf05b82bc13f7e0bb057827efc1760b704fdf82ec16e0af,0xf020ed20ea20e720e1c0ded0d970d680d390d090cb30c840c550c260bcf0b790b220acb0a740a440a1409e409b5095f090908da08840855082507f607c70771071b06c5069606670638060905b3055d052e04ff04d004a104720443041403e503b60360030a02b40285025601ff01cf01a001710142011200bc008d005e002f0000) else (0xe68133960cae5812b920c8e481238e046e283138a044e0830382040da80d3660b2d482a352028ce827332098cc806202081fd03ef981cfbc0dfda06de9034ef817f740bbb2059d1028df80fef407b7603bb901cdb80dec40635e02fad016d580ae9c04f4a025a1010cf807e6c0372e0179500ac7803e3401b1600b87003c28016020fe07e03e01e00c00404041fc0fc07c03801800808083f81f80f007003001010107883841830107c83c41830107c83c41c30107e83c41c30107e83e41c30107e83e41e30007e83e81e80ec06e01f2020fd07682f6000f907b03d01d00b803c4001f20f607a0360170078f107703b01d00d005801c2000f107703b01a00b00384001e20ec0740340160070,0x860084a0834081e080807f207dc07c607b0079a0784076e07580742072c0716070006ea06d406bf06aa06950680066b06560641062c0617060205ed05d805c305ae05990584056f055a05450530051b050604f104dc04c704b2049d04880473045e040703b00359032902f902c902990269023901e201b2015b010400ae00570000)))) else (if page < 9 then (if page < 7 then (0x5f62f1de42e8de22e7dd02dd888ee716e44471102880456e8b4f6e0b4b698b27690b23648aff640afb5f8ad2213848124012ad0555aa853f105d542a0c1408a005540295881e9f14ae06043001a950816040420013f81f80f303f01f3f81f00f303f01e3f81e60f003f01c3f81e60e003f0183f81e60ce03f013bf81e60cc03f0133f81e60c803f0123f81e60c003f0103f81e60ba03f00ebf81e60b603f00dbf81e60b403f00d3f81e60ae03f00bbf81e60ac03f00b3f81e60a803f00a3f81e607e011ff03cc13c07e00f7f03cc13807e00e7f03cc13007e00c7f03cc0fc013f106683240e204d024e6832415204d02480a7c41c20990388184033e20c904c81c4092019cd064826409a04900cfc83141320790228067c418a0990388114033920a904c8124052019f80784380198e60724331f80f007103821b40d90663c01ca0e407103801b20d40670333e00e407103801b40d90663fe07efc83e3f2078f883c3e2070f08383c2060e7833b9e04e,0xb7f0b670b4f0b370b120aed0ac90ab10a990a810a690a510a390a1409f009d809b3099b09770952093a091608fe08da089e0862082607ea07ae0772073606fa06be06820646060a05ce05920563052704eb04af0480043703ee03a5035c031302ca02810238020801e5018e011d00c600b0009a0084006e00580042002c00160000) else (if page < 8 then (0xc401fe009f006cf017803e7807c01f7807c01f3c01e007f803c00f3c01e00bbc01e00bf803c0173403a00db403a00de803400bd006802eb00d802eb007802e4806401348064013900480167007801e2809400b3f03f80fde48effdf8ed7da8eafd58e87d08e5a26b9a81d406ae58717133ccc0e603371838189978b1c044cb3203900c9c08ddfc00ddbbb8db225bddc6dbdd86d712dcb40da02d6d8361895f6c1b176b1b0e5606b015b621abc4abb08d5a2559501a8054d5c69bd58699d34687d30685d0c673d08671cb8649cb4647c90635c8c633c68621c6461fc4060dc3c60bc185f9c145f7bf05e5,0x750073d072c071b06fa06d906b90698067906580638061905f805d805b9059a057a055a0539051904fa04da04b90495047d0465044d0435041003ec03c703a3037e03590335031d030502e002c802a3027f025a0242022a020601e101bc019801800168015001380120010800f000d800c000a80090007800600048003000180000) else (0x2c411f1e08dcf057823ebc13e08faf047821e7c11e08bcd05682373411a085cd046822f2c13608bab047822f24132089a904c822664112085c7053821f1c12e087a704b821f1414a085c504a82165411a0859504482162c10f16085f606b015e9033809fa819404ba40ca025b101c80d4066032008bd816c037740b601bf605d02ddd02d812ef81740b75c08e017ee05f02bf502e8156e81640ab6c0af5c0abc40c2051e2051024e102881270814409b4409a049e2051027e1028813e8813c0934409e04de2041018c101880a7880c405b0406202dc405a029c405e02dc202100ec10108076100e8066100f807620050018008001c00c00451018d1004e2009a200da200f,0x822080d07f807d607b407920770074e072c070a06e806c606a406820660063e061c05fa05d805b605940572055d05480527050604e504c4047a04590438041703f603d503b4039303720351033d0329030802e702c602a50284026302420221020001df01be019d017c015c013c011b00fa00da00ba0063004f003b002800140000))) else (if page < 10 then (0x72c09e04de84719075039af808003e81ac0b803c015c001e20ee076023c0e1e00e507203881c00da06c835019cb403a011007803600a0030012000e106e03241400990304780bc03e010007c02c00e8003e41ec0f406c0304132078e405a02b01500440120050018009c80ac05401d808803a01b00300120403b01100740360060024400a0041014806401c00cea05d02b81560a204572c19e0cdfc07003741b40d404e6a02701300950490213901580a80528288109c50668326c00e004001e40c205e0280067c989fe8812408a043021204022009002800c004e28134093fe0f007383901c60e006d0364198ce465dce065bf3059fd83cfdc1e7ea0f3f3051f983afcc1cfe60e5f3049f9836fcc1afe60d5f10708347841a20c9f10688337841a20cdd10668327841a20cfd10678337901a80c80628210089e20c1058f882c4153820b1054f882c415b620ad054f882c415f820b1057d882bc153620af056f08284133820a104cd0827c133a00b00500238118088d1058e88286c411ba208f,0xbff0bdc0baa0b530b090a980a3609df0988092408b5084607ef0798074f072c06e3069a0651062e05ca05b20576052c05090498048004680453043e0429041403ff03ea03d503c003ab03960381036c034a0328030602e402c202a0027e0235021301f101cf01ad018b016901470125010300e100bf009d0054003f002a00150000) else (if page < 11 then (0xf307882c414a084fe079830414009a04701f806e02e00c805ff81e60ef0478212500fe07983c41d20c903f00e006002400cff03cc16a0a503f01c40632807f03cc15007e03400e006002400cfe03c01b40cc03f81e60cd03f0122c010107f03f41e60f107001f80b805000cdc01e008003881b0092041014d0415007d03c819407803801800b4053c80cc06401d80b405602200900180092807f03cc17e0a804f82640fc06801c00c005e02d0148023f81e60ee05802b014c08e04501f805dfc0f3060829012807e02080d2000f106802c00de06df305d027013608af306082fc0fc02e00f7983c01900a803c81a6e00fe07983c015c08003881bc0d004f01878027010007d03881a00a004d02080f004001d00a5801c008003081780a00490100067cc17c0b7057827c10e036be05b827c1340990475c01e008003e81c40d005001800b7cc19e08f04271419a085f305f02e016e0968003e41e60f005c02a00f12805401a008203801480980110007c83cc1e20e106e02c014e0a00470183f81e60b602080fc07710027812408203000f8064019fc0fc07982040f20418003cc1e20ee07083701600a705002380c1e60ba05602ac115f80f007203881b207882a4132071f007203881c00d906a01e2099038fc03cc1d20c80547983c41de0df057827bcc15e08f0427c02000f2076034012408203e01e00e0060019f306082dc15e0a9f007382000e106f03601a00a0ea05702b01560a20454780bc04101b808003e0190074400a004f02080c003e00c0045f028013e09a04b023abe084f7813e09a04c825811dbc0a004f826813208e043d1027c12408f04266828812408d0435f01f808003e81e80e806c00eca015007903880e005202600cca015007903880e005202600462029012808c0440216b4144092046821bf81e609e030817c09fe20ef07303901be0d606702bc14409eee07502c015e0ac053028811c08a0177702c015e0aa053023b7814009f04d025811d9907603841b80d00668310118061de065828013e09c04b024811c01e,0x1770173416aa166e15e3158d150f149e141313af133112b511f61179111610cc109010470ffe0f730ecf0e5e0e080dbf0d4e0d1f0cfc0cc00c690c050b7a0b310acd0a8409f909bd094c08db089f085608270790075406f006a7064305df0596057e053504df04a304670403039f033b02f202b6026d01f00173012a00e100700000) else (0x1cb03c01c00a083f81e60cd04c01f80f806402e813007603401800b4056025e586da29589944ae255111884c3fc1e00e4070036819808803cc0920300100030014008e582650a083f81e60af05202600fc05c02080f00760340158032650e005041fc0fd079833415809803f013408203c01d80d3f81e60f107601f80f805d0268077f81fa0f307882d40fc0690338126820fe079833017a0ac03f00d2f00fe07c03cc10007e03a01a00b0038e586c3132896c26c0fe07982d80fc03e01c00c80337008083f81fa0f307082000fc06c03381400834107f03cc17a0b905602a40fc07d02680d2820fe07982f41580a503f01f409a034a083f81e609d03f00d3cc1a00af05482801180880427c038019c0a083f81f00f306803341500a504c82140fc07d02080e0068030f007103801b40d906a03380f904c81e7e01cc0e2070036819c09403f81f00f306803341880a804c822010c07e01c00c00492807f03cc15007e03c81240700300120067f81e60e806c02e00fc078,0xbb50ac009a408d6081607a6073606d2065405ad0515048a040c03c2035f026c01ee00e100560000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<723 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Right) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Tail) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedAll : ∀ j : Fin 723, refAt j.val<7290 ∧ rawSeed j.val=rootMask (refAt j.val) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<723) : refAt i<7290 ∧ rawSeed i=rootMask (refAt i) := by
  exact seedAll ⟨i,hi⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (h : ∀ j<7290, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<723) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7290, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<723
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c702d88039c006a002f01a0807bc068604190177800cc000a002d025a810d4075204b302dd80e8c097a04bf01e98135c07a203cf01e680f2c09fa04bb01de80f04077603b501708166405d600b30054812e4065a0365026080cd406ea0311026480ba4056a058f003680bfc024a011f018c80c24078e031b01e480c4c0a9a04db01a980d1406aa03dd02d141746015a058d016380cc4067203e702cc816c40b9a00b3025b80ec40b8205cf017780bb408320565003680ad20b9f04b701d8817040972032d01b281304066a0375025e812fc07a604d701e880f3c079a03cb027e812ec077a03c101dd80edc075a04b3005681634066202c7019c80f9c065e05b102dd80e8c074e03a101ce80e64099a039501c880e340712038501c080df406f2037301b780dac06ce0363025a8148406d2036d01b880ddc06f6037f01c180e1c0716038f01c98132c072e039b01cf80e94075e03a902cc8173405b602e1019e80bac019200b302648130c0b9202c500fd8075c03aa02b502c7801b400de02ff02bb8019c063203c702d980f220b9b033101978103c097204b301558137c00660459022d80b3c01da00f1011980d2c095505cb81f3802cc015a04c9026180c14063600ed0184800cc083602ab003680754056905c9816d816340662032f020780b840b32033901f380b1c067a01690083802cc015a032d016c8131c068201ef01a18106400da007102e380c140636017300768036406120167027d800d40862015b015780f84020a015d007c800c20b8f02e101758132405d205c5017b80d14062604da82e2c0ad40682058d019880cbc081e02e101f380cf405d600ad005580cd4099202e9026180f7401b605c3018980c6405fe00f1001a800cc07c202ab0002807540586001f00058003c09e905c381978036c07ba02b501af80cc4081e033d025c81324098604b301788153407aa04df01a98075406aa02c301ac80d6c003e036100058003c0022033301ab80cfc08aa020301ae8155400c6033a82e0c12e4065a0365026080cd406ea04bd025f80f4c09ae03d101e780f34079604fd025d80ef4078203bb01db80eb4096600ad02c680cc4058e033901f380cbc0b6205bb01d180e9c0742039d01cc81334072a039101c680e24070a038101be80de406e6036f01b580d9c06c6035f029080da406da037101bb80dec06fe038301c380e2c071e0393026580e5c0736039f01d280eac076603b901df812d4075e03a9020780b840b32033d0175802a4062204c9017480494025a011f018480bfc078e031901e480f14078605bf01a0807bc05de0343018d81064062602f101798153409b6034501ee80304017e02f501a98133c06aa030101ac80d6c08460361020580fcc07de035701ae811520b7f03d3026b80f44079e03cd01e5812fc067205b1008f80f1c079202e1009680bfc06320599009280d34095a04b5025e813f4097603bd01e080eec076e04c1019a80dd40972032d01b28148406d2036d01b880ddc06f6037f01c180e1c0716038f01c98132c072e039b01cf812cc015a058d019880b1c07ce032f02dd80e8c074a03af01d480b6c067a02eb0064802d4099202e90162807ec03ae04a102d980bb4041a0213014080a0c0ac602d302de803b4060a05b701a2816d40b7105bd816980ce40832058d01988103c07ce033d0059802c4015a04c90261800d400660027015580ccc03aa02b5003980ae400c2033b023c807340366033702ba802320b77040f0003803bc006505b981ee812f40966043301d180e94075603b301dc80efc078a03c3006d80304018d05b7826d8099c062e030e82dac10640802042301a4809dc06760061004d801ea0b67034d0250812b4061204bd025f80f4c09ae03d101e780f34079604fd01e080eec076e032f017081304066a0375025c80cb406ca052101b480db406e2037701bd80dfc0706038701c580e3c072604cb01cb80e6c073e0311026480ba4096a04b3018d80c4c05e202f3026d80d1407ba00bb01d180e94075603af01d980ea4077200db01df80f14078600c1017a8133c06020423006380b4c021e028101a780a5a0b6304bd025f80f4c09ae03d101e780f34079604fd025d80ef4078203bb02c680cc4065e040f017081664067203e7016380cf405d600c90059802b4015604c1019a80dd40972032d01b28148406d2036d01b880ddc06f6037f01c180e1c0716038f01c98132c072e039b01cf80c44099202e9025a8130c096604b701a8807dc03e602ef01a180d040832059f017f80c640b5a03c901e38019c00e60071015a80b54023a05a901a680c4c05e202f302a68136c09be034500ea80f74017602c301d180e940b5e03b101db80ebc075200db000f80044087a033f017a8077403c204cf019b80d3c0602011b02118031a0b5f035101988131c0986002f001a80b3c01ca028d01a580a4a0b5b02e1025d80ef406a2034102cf80bfc06320339020c812f4097e03d3026b80f44079e03cd01e5813f4078203bb01da816340662032f020780f9c05d600c9005c802b4015200a7026080cd406ea04b9019680d940a42036901b680dc406ee037b01bf80e0c070e038b01c780e4c0996039701cd80e7c062204c90174812d4096604b702d380b540b520313017880bcc0a9a04db01a280f74017e00bb01a980e8c06aa03a502d580ea4075e05a301db80a940056006501d881354006a044102218000c012a03ed01f580b2401320543019d80ccc0aa905ab826080cd406ea04b9019680d940a42036901b680dc406ee037b01bf80e0c070e038b01c780e4c0996039701cd80e7c096602eb01708132405d20313017880bcc068a00bb01d180e940756032f01ee80cf4062204bd025b810d401b603b101d980ee4077e03c501e18030405ea04cf01808108c018e010d02cd80d320b5304c7026180c1c0636024b018580a34052505a7825d80ef406a2059f019c8106405c2058d019880f9c016604c70261801b400e202b5003080cec0b4202cf02d280c1c0636030b013880a4c0519) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x39701cd80e7c096600ad02c680cc4058e033901f380cbc0b6205bb01d180e9405b604bd025f80f4c09ae03d101e780f34079604fd025d80ef4078203bb020780b840b32033d0175802cc099202e9025a8130c096e006d003880ad4057205d901d880edc075a03af01d380ea40742039d01cc81334072a039101c680e24070a038101be80de406e6036f01b580d9c06c605c90162807ec03ae05cb00ea80aac09be003302a6803c4062602ff018c41766015a058d0198816ec05b6040f019e805a4016e032d019a80b64098e04c902618039c006a00330157800bc00520447001680aac000a034101998059402ce01d500f680514058602c901028080c069e0143019d80cfc03ca014700a580cdc09a6007f002880034010d05d78259802b40b1a0331016380ce407ce032f02d8816ec074602db025d80ef4081e02e102cc80cf405d60169005b802cc0152032d019a80b64098e04b502648130c0b9a05d1021a8039c07520035001980abc005e00290223800b4000a03410199807bc05de0343020c8174c03aa02c302ea8059402ce007100a280ae4069e014300f68079403c2014700a580b24040a0337019f8134c00fe033b002880034010d05d5825e812fc07a604d701e880f3c079a03cb027e80f04077603b5025c80cb406ca04c1019a80dd4062204c9017480494025a011f018480bfc078e031b018c80f240626054d026d80d4c068a035501ee8168a0ba70339019e81634066203e7005680cbc081e) (ReplayFast.packedGroup 1 0x176e0bae02d5026080cd406ea04b9019680d940a42036901b680dc406ee037b01bf80e0c070e038b01c780e4c0996))))
def a0 : List (Nat × Nat) := [(724,0xf087003300fd07983b019a07c), (728,0x2820fe07982f415809803f01f00c8034), (730,0x9703f81e60f107781f80dc051024810407602d), (732,0x3961ab44ca25b0a403cc19006802b8140092019), (733,0x8e02700fa05501e007403200c), (734,0x5041fc0f307482f81700b005601f80b804101e00ec068019), (742,0x8e03f81e60ec066827013009503f01f407800c), (747,0x2820fe07983b017a0ac04c01f80c8034), (748,0x2820fe07982a814807e03e81b00c805b01e00d003200c), (749,0x7002820fe07982f415809803f0190068030)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61b82c680cc4058e00ad019c80f9c081e033d02618132403aa02ab001980b3c0be2017f00c28063c0322061301a68106c0b3202e30175802bc015204c1025c8186409ce040b019b80f740926034500e0812a40356058b028c41866099202e9026280b2c085e0427021880d140692030501a58097409b604e301318093c042602d1019980bbc0a4e04f7019f80b9c035201da830bc184c0672034d020d817c40b32058d019880f9c05c6033d009e802c40152032d019a8132405d202d901618075c03ce01e300ef80bbc0686034f017380cdc067e0175028a80f6c022e005700278015400b2004500238185409ce042f0213810c4068a034901828136c09c60314830ac106c08020137009c8047405ae04490084804d409a6013301f74184e0672034d020d817c40b32058d019880f9c058e033d009e802e4016200ab005480cb4066a02d902648130c05f202f70254811a4085e05f9017f80c6405be040f01ee8102c05520605019b804640c12035100fb807cc0686034100468151c00b2004500238182c07ae02b5030680cec0c1e061100ea8079c03be034f019f8150c02ea00e302978015c0106008100a7815ac004a009702758001a0c230331020780ce4083603e70059802b4065a0335016c80aac030a003901578009c09d2033300848068c040e033f002b815ac08920071008e4183e099204c300c68064c03a9060d81a1802a40662033901f380d34085e041b01ee8103c081602a9015e80fb4039e060302444182e066e00b100468151c01520331019c80f9c069a041b02078102c0552046f02b08181c07ea004f019980cfc0ad205528304c0d340836012502fb4181e08de0483019b80ce4069a041b009e802c4098e04c300468151c056e0567016b804ec027202d5009280b7402ee0351014680d2c049506058054816340662033901f380d3405ee042f020d817e405fe0319016f80f74081e040b0154817c405f2046902cc812a4058e033d009e802cc098204b902648130c03c6031d02fe8049406a201f700f980d0c0682060100ea80ad4034a0073015c80f7c00c2033b02498180c0b16051900d5806f4039602d3013580b5c069e013900ba4180e0662040f02178041c015a032d019a80b64091e048b01a580ccc01be0177007e8009c07e200fb021f803e4007200e90002813b20c03033d019c80d34058e059902f880bdc05f204a90234817e405fe0319016f817f4024a035100f980d0403ee02d5018e8078c0152058d019880f9c085e041b01ee8103c081602a9009e802b4098e04c1025c81324098604c501558074c0322018500c6805fc0066003902fd80b3c055e0027014680ccc05ba01a3009c80b240bfe04830249808d40412055b01608076c035a0349026a808820bff02c90260812e403820489028c806ac035a020882fec0cf403c600a902c680cc4067203e701a6810bc083603dd02078102c0552013d005981304097204c90261801b400e202b5015c807540322018d00bf817ec027602d7003b80cec0926058b028381464035505fb8169804540b0105f982f880be408d20599025480bdc0672034d020d81634066203e7016380cf4027a00b3005681304097204c902618049c0646006d003880ad40bea03510078817dc03c601d50155805fc006602b302068104c0822033301a580d0c0a360245024e812240332051900c0417de069a042f019b80464026e02dd00b580d3c0a9201e682fac0d34024e02f7020d807dc03e6034301a080184067605f3019b815bc05ba017501a78152403cd05f381a680bdc085e02f902348078c0652049300dd80b4c04d6013701a7805d20be3059902c680cc4067203e7016380cf405d6013d0083802cc099202e902618131405c2032f02f1817940bce05eb01a8807dc03e6034301a0810640bda0313017c80bdc063202ff0214804ac00da007100238112c00c20337019d8124c0bde034d009b80b7402ea034f00f2809ac051105ef8214812a406a2027102ce80cac04d202810149815c20bdb031b02d480c2c04e105eb82cc8178c0bce05e50170816340662033901f380b1c05d6016900598132405d202db0094817a406260305018d803b40612041b00b7801b402c6044c82f4c178c0b1a033101978103c05c2033901f380b1c067a00b1005681324098602f7018c80f7405fe00f102c7800cc055601d501618075c0b220343019b81064008e005900894179e05e202f3026d802f4068905e582f1816340662032f020781664067203e7016380cf4016600ad025f812e4099204c30259812ec05de02ed00eb807dc03de041901078084406a203410094801b400e202b5003080754067602ab026f8173400720459022b809d4004e04ad01998122408f105e382c680cc4065e040f02cc80ce407ce02c7019e802cc015a04bf025c81324098604b3025d816c405b605d7016a809d4095a05e1017780bb403ae01ef025081064042203410036801c400c202b5019d80754055604df001c8116408ae0027024480ccc08f105e182d8816340662032f020780ce407ce02c7019e802b4096e05db020c80d0c03de034102ef80ec401ce002f001a4177e067a033902ed81064068601ef01a08105406760417019b814b4067e01d701708106c0612031b01ff81014081205d7016a81304066a0375025c80cb406ca052101b480db406e2037701bd80dfc0706038701c580e3c072604cb01cb80e6c073e04b3005681634066202c701f380cbc0b6205bb01d180e94075604bd025f80f4c09ae03d101e780f34079604fd025d80ef4078203bb02078166405d600c90059802ac014a04c90174812d4098603b701d980eb4075e03b901d380ea4077e03a1000880e74073204cd01ca80e44071a038901c280e0406fa037901b980dbc06d6036701b180d7c0bba02ab000280754056a058f00d2801bc05fe035300328019c0632035501e380c4c06b2035b01e48136c06c203c501a280d74078600c102dc81154089e0357000041776065e001101708008c0042008b006d80c340ae5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x617015a8186c0b1a03310163802b4067203e7020780cf4098604c900ea80aac006602cf02f8806440c26034d02cc80b8c05d202e5031080b2c085e0427021880d140692030501a58097409b604e3010980c5405dd0621819b80cf4098604c9015a80754030a018f00c8816340662040f01a68106c07ce0159009e802a4066a02d902058006c07ba03d9000e80d140c3e01bf013580d3c02ea013702a88054c024604390025805040291061f81a2812a4066e033b01a68106c027a00b50260812f4056e061d0244806d40b02021d00ba8118c026e01b100358152c00fa02c8830ec0adc066e033b015a80d340836013d005a8130409720483028c806ec035a026b019f80d3c013e0175003e804dc00d5) (ReplayFast.packedGroup 2 0x312c1634066202c7005680ce407ce040f0155800cc059e05f100c28063c0322061301a68166405c602eb0057802a4099202e90260812e4098a04e70165810bc084e043101a280d24060a034b012e8136c09c6026301278084c05a2033301778149c09ee033f01738076c035a01b7028c812220c47))))
def a1 : List (Nat × Nat) := [(755,0x38a0fe07983340fc065), (758,0x78438019807e83cc19a07c), (760,0xa083f81e60bd05602600fc034), (765,0x7f03cc1b00b803f01c40d2049), (767,0x3f81e60d0066830017e0ba05c02c01520a40500238110028), (775,0x3cc16a0a40508264068019), (777,0x1c90a083f81e60f005e82b00fc034), (778,0xb803c010007e03901c40d006603200b805a022009003c00c004), (779,0x6642820fe07983c017a0b905601f8068019), (781,0x5041fc0f307802f41700af056029014007e02080d003200e), (785,0x1990a083f81e60f005e82b014008e03f01a0082034014009403200e), (786,0xa083f81e60f005e82e01580a004a82380fc04101a00a403200e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a70307807e406a201f101a0807d4068602bb0207802c4015a00a9019680cd4096604b701638196401da066301618074403ce01e300ef80624032a019701a780cdc067e00e1020e80f6c020a02d10333819a4090202a9023e809940816024d01f280f8c0cd6034d0139813e40502057b029a81444042d066b816f80f6c027a00b1017080c9c0a2a0117002a80164026e04d300908013400910669819881994006a02a701f481224068e04aa8333c0cdc0936049101a680cec0a2a004e8332c0abc004e01a101994198e067a02e1016f8183c0b1a033102078041c015a04c1025c81324098604c500ea80aac0322018500bf800dc055e002701998146c034202d1008280384069e02868330c07e406a202df02078130c098a02e101a58196401da00fb016680384069e01e701434197e0696058d019e812cc096e02e1016f80b2c0856042d021881094068e034501a680d2408d2065d00fc8069c08e60273024d813840c1e0489011a80a0c046d065d82c680cc4058e00ad020180b7c081e034b021580d1c0862034d0327800cc055602cb020480cf401660339032d80bbc05da01d700f78083c0aca020d01a080ad40b7a006d014080b520cb702df017081634066200ad02018103c0696042b01a3810c4069a064f00198005c0556042501a48138c085a0345026d80bdc05960307017180cf405d604c901748130c0ca204f7015a80b9c03aa01e2832cc07d403f2034301a8805ca0caf034b008380b7c0b1a0331020780b84058e00ad00198006402060017000a80aac006a033d02648130c067205990324819540ca6034d030b8192c03aa02b4832ac0afc082e0419020a80cdc068601e300f781234042a034102af8009a0ca70339016880abc05be058d01988103c067a00b30058802a4098204b902648130c05c2040b0154800f40666048b028e814140a32018900c38122403aa049f024b80ad4066e005d019d801cc00e9065181a680ce4016600b10204810b4084a006d01a280d2405aa04db02bc8138c09ee028101738127a0c9f04c7026180b3c01da03510146809c20c9b02df02078041c015a02e10019803ec0031064b81a580ce40b1a033101f380b7c081e033d0083802cc015a04c7026180b84058e041b0218801b405aa012501a8807dc051a03430167805dc006600fb000c419260696033902c680cc407ce02df020781664067a00b3005480b84058e02cb024081214095a04a50254818e4069a061701a480d14083603dd00368102c024a03f701fc80d440666033b00fb8190c0686064500bb4191e05de02ed010941916068a034b02188041c019200a901ee8155c01be018b02058034c0bf600c68321c02cc0672034d020d81634066203e70163801cc067a006d009280d4403e6034100328049c05aa040f02f881664020e00ad019680cd405b204c70261810040c8202af02b0811b400720035023780014003200070167808d4051a04ab025280b7406960349007e8039407e600f7027641906067a033901a680b1c0166041b02c680cc407ce006d009280d4403ee0343003980ae405aa040f030980ac40be20599017180bac027a010700588131c098601a302828081c0c56033f0044818ec0496028d016e8095c0522034f031e818fc066e0575008b418fe098204b902338124c0336048900e981464038601aa831ec1304097a04b9025d80b4c04da013902338124c05ae04890283814640355063b816880d0c05de04c90174812d4096e030701a58094c02ee00fd02ab8136409c602cd01a280d3c0b0204db0135813dc05cd0639830b816340662040f030980d340be20599019c80f9c058e02e3019e80bac020e00b300568132405d204c3015a807540556019100c2800e4055e0629017780d0c0c4e0401031b80fd407f2033301a48141409c6024f016880c1c0696017702ab81364068a034f02c08136c04d604f70173418de080200b3019e816340662034d02f88130c099202b500ea80614015a033901f380b1c081e02ab001c818a4096e0033022280ec4055e02cf00c78106c0b32013d008381304066a0375025c80cb406ca052101b480db406e2037701bd80dfc0706038701c580e3c072604cb01cb80e6c073e04bd025f80f4c09ae03d101e780f34079604fd0263812d4096604bb019d818cc00e202d500928048c06a203bd00f980a3407820341016e80eec004e03b701998068c0a0a02d10315818b4008a063501a5803f401d200d901d180ea4074a03ae831ac0b740802034d020d80cb4066a02d9012780a440692034f01f98045c0c2a01390097418ce015a058d019880ce407ce02c7020780cf4098604c9015a80754055600390157817c4030a04c7015c818c40a460333001380d0403d9063181fe810040166033d02c680cc4069a05f1026181324056a01d500c2802b4067203e701638103c05560039031480d0c006602cf00c78064408360599009e802ac0152062f01998009c0076052501a080d2403e60201025280d44067e00ed00b8815440112034b012e80b4c004a029f02c0805420c5f02c9019c801ac068604b7019880b1c015a03e70207800cc0072044501d880abc059e02b5009e802dc015604c1019a80dd40972032d01b28148406d2036d01b880ddc06f6037f01c180e1c0716038f01c98132c072e039b01cf80f4c09ae03d101e780f34079602d9025f812cc0976050501028081c068201fb019f8019c0126008901e380f240c56062d00228011c077a059501d280e8c086e00e9001280d2c04ba000d016e815ac0b25062d819b817fc0925062b8168812d4096e04ab02528094a0c5302af019c8106c07ce02c700fb807bc06a2034100928009c00e2033300308068c0abd06278056816340662033901f380b1c081e033d030b8130c099202b500ea80aac007202af02f8805fc030a018f00c880d3408360599005a81304097a04b9030d80cec0c4a0337031180b4c0bf601bb00df80d1409060487015b8087408c604d500d880a940a9602c9003e801e40572013100be80d240441) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5fa833cc14fc011e035101988103c099204c5019b819d404be067703388126c0cce034d019f8145403b602b6833bc0b44098204b5025c812dc0a9e051b0128419d6066204ab0258812bc068e034d02ae815620ce7066d01828041c067a058d01988198405c202df00d38183c03ea03430177807e403e202e30058802bc015204c9017480b0c03a201e700f18077c032a019701a780b9c066e033f0333819bc09ce02a90338812ac094e04af01a380d2405f203450268813fc062906718259812dc04ba048901678093408e5066f815d8103c098204bf025c80a9c07f603e901a3812ac04ba0489012f80b440a4e0333028d811e408ea05110272808ac038d066d808380cf40b1a0331033080b8405be) (ReplayFast.packedGroup 2 0xcff033d017080b7c034e060f00fa80d0c03f2058d01988041c016204c9026181314058e06610336819cc03aa02ab00c88063c030a017f033e80d3c050d067d81a880cc4081e053f033c812640cf6025f0338819da0cf703310255812c4095e034701a680d140ab2))))
def a2 : List (Nat × Nat) := [(789,0xfe079837c1a20cd), (796,0x1990a083f81e60f005e82b014008e03f00d004a019), (797,0xe406d033816007f03cc1c00df066830017007e0388140040019), (799,0x1e60e806c034019a0bd05c02d415e0a9050026412c08e), (800,0x2820fe07983c017a0b805782b014009f04d025811c07e02800d0048019), (803,0x7042020bd), (804,0x33214107f03cc1c00d105e82b00fc034), (805,0xcc85042000fe079838017a0ac03f01c4068024), (806,0x6642820e004e02000c205c02800f003a00c), (807,0x10007f03cc1e20cd03f01840ba01d), (809,0x6642820fe07983c41a00cd05602500fc05f02800f0070034018006c018008), (810,0x4001fc0f305e82d413207e01880b403a01b), (811,0x1990a084001fc0f307002f415807e02e014006800c), (812,0x7f03cc17a0b505682040fc061), (815,0x33214108003f81e60e005e81f80a2034), (818,0x1fc0f306f028012c08e03f00ec03a01b), (819,0x4a01fc0f305882b415007e03c80e006e019), (820,0x8e03f81e60e106f02c014009c04b023811007e02e00f0076020), (824,0x10007e03cc1c20d806802c015a0a004e0238110060), (827,0xfe079837c11e084), (829,0x3f81e60e106c034417009c04001f80fa05002080f0040014), (831,0x33214108003f81e60bd05681f80a0034)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cf021f80aac000a0019000a8001c002e0263013080924032e02dd034e80d3c03aa040b015a80fac00da04ed02698033c087600f500ab803cc02c106c582c680cc40d32033901f38166405be040f019e8041c015e00ad005480cb4066a02d90260812e405c202c7035780c1c0c9206b1016e8191c0c9a02cf0074803b401d600e501a8807dc03e6028b01a180d04083206b3035b80a3c061e034f026c80b440d7a06bf03618120c0a3206b5035c80a8c0666050d00138027401f20349001c809dc000a0013019d813b4008603ec8361c0b440672041902c680cc407ce033d0059802a4097204c9026180b8405be0235011981b040912049f024b80cdc067604e7003080fd400e60333028080ad4031201d48360c16340662033901f380b7c081e033d0059802b4065a0335016c81304097202e102458183c0666050d015a81174004e00f901a4801cc0072022100328001409aa04ed015141afe08fe02a9023e8139c08160233019b80f74068a02170134815ec050906bd819c810640b1a033101f380b7c081e00a9026480ba405c2027d013f81aec0552047d02738102c046602e501ee80c7c05ee02f1029b41aee0b1a033d026480ba4098204b3025d80b8405be06b90244808cc0c1e045d018f8137405e204a3029c80c9405ed06b9816880d040662033901f380b7c081e00af005680cb4066a02d90260812e405c20519023781ad40546033302868009c013a00f901a4800e4047e000500098118c09da004302b380fb20d6f06b3034c80ce4067a058d019880b1c07ce06b1016e8193401da035100fb80d0c083201f301a080a2c0982033501ba812e4065a0365029080da406da037101bb80dec06fe038301c380e2c071e0393026580e5c0736039f0259803a4074603a5025b80394076200eb0167819240b3202df020780b8c05d601070059812f4097e03d3026b80f44079e03cd01e5813f4096a04c90261812ec05c2034d03098185c0c7601d5015a801b400e60123003080ef4067603c101dd80edc075e03a9006c803f401f200f7019980d2409160479035a808d404660501011081174030204d4835ac122c098204b9028c811bc0a3a05608359c0cf40b1a0331016381a64067203e7035880b740c9a00ed01a8807cc068201f702cc80b7c081e02e301758041c015a04c1025c80b84055601d100c28063402fe0039001380ccc0a36066501688155c09b202f701a7818ec051e034c8358c163406620699019c80f9c0b32033d00598131c099204c3017080b7c058e06570167803b40c9e035101a68185c03e6028d020d8192c068202d5015a801c40c1e01d50030818e402fe033b029841abe0b1a0331034c80ce407ce0599016f8103c015a02c7035281a9c0d5a003500768193c06a2034d03548106a0d5b0699035381664095602e10247816340662033901f380b7c081e033d0083802b4015202c7032a81aa406a200ed001980064002a0017020580aa40d560105034d8194c0c7106ab82618131402e6016d01a180d3c048e04ee8354c16340662033901f381664067a00b3026381324098602df016380b6c0496028d016a809c400da0617015a807520d4f0599025580b84091e058d019880ce407ce02df020780cf4016600ad02638130c058e02ab00c8805fc006600390167803b40c9e0655013280d440cee028d031c80b5400d906a581708123c0b1a0331034c80ce407ce0599016f8103c067a00ad0260812e4099204c3016380b7404b60259034e81a7c06a201f700f980a2c0526029101a180d04069a061701a78023c0d4601d501558061402fe003903328009c0a3603328351c0b7c069e00e1019880ce407ce040f00ac802cc015a04c1019a80dd40972032d01b28148406d2036d01b880ddc06f6037f01c180e1c0716038f01c98132c072e039b01cf812f4097e03d3026b80f44079e03cd01e5813f4096a04b3025b812ec056a006d00398048c023a006101de80f1c067603c101e480eec0d420035007480394074603b101d280edc075603af01d980ea4077203bf01e280f0c029a010b00aa41a86095602e1024781304097204bb01578009c06660479028e814640a060489022e8124c09b9069f834c80ce40d3a02dd02cc812ac05c2048f02c680cc407ce02df02078041c015a00a90163803b400660035015580064002a001700828194c0816069b0154818e20d3b041b020c80d3406860298834dc16340662033901f3802cc0ca6006d01a6804920d3302df02c680cc4081e033d0083802b4098204b902648130c05c202c700fa807c403f201a701a080d440c1e067f034981a4401da0695034b81a3c03aa02ab00c2805fc006e0027033280ccc0a350697816e80b8405be029b014e803ec04de01e70166803840b010695816e80b4404b200fe8349c1324098602e1016f8063c032a01d48348c0d2c0cfe033d00d3807e403e201f502648130c05c202df016381a3c03aa0191034541a3e05ba033d017080b7c0c1e035101a080d0c0576058d01988103c015e00a90260812fc058601e700f18077c0312034f014f80cdc067e054302588126c0d1a02a9023e8139c07d2034701398071c0572046b00e2811e4066600270021800220d1b033f016f80cc4081e00d7005b802b4066a02d90260812d4097202e1024480a9c0a1e04730343816ec0546034700028004c003200f10334800d405a20027027580ccc029e024f004280354069202b70061805ea0d17034b033f80b74067a02e1016f8069c0c1e01f901a8807c4068201f501a1816340662040f0058802b4058e02ab00e88061402fe067b03418023c0d0e068902448126c0d0a034c8344c0d2c066204c1025c8146c0cee033301318009c059e00368343c0cc4054e0473001980d1c01e1068582648131409320667019b80cfc0a2a01db015b41a0e0662040f016e819ec027a00b1026481314069e0581014a80b4c069a0559020f80d1c0272047303408122409320491019b80cec07b6008d02a380adc009e01db019f41a06069a054f029880d240ab5) (ReplayFast.packedGroup 3 0x339016381634066203e701a08120c098204b902cc8146408de053b036281b1c0d9202b1017080d2c091e056100c08148c0d9a06b5012780d24095602df020780cf4015206cb020580fe40676055f00fd81b3c03a20191012e80a4c0c7206408367c0b84091e02df03548095c0526019b030b41b360832041501a18157a0d97034b025580b84091e02df01ee80f6c068a033702798091403c6020b00cd817fc03a506c9816f80cc4081e00af005680b8406660027001c8004c0082003f01fa80b240146033b00e680cfc035d06c78260812e40a3202a301a080d2c095602e10247816340662033901f380b7c081e033d00ac802cc015a00a9019680cd405b204c9026180b440d6a03330013800d40072))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3e702cc802cc016204c7026180b7c058e0497024a8124c069a063901a1807ec066e006d016d8092c011a02d502ba80a34022e029101a741b4e068202e1036280d2c091e058d019881a64067203e702cc80b7c081e033d005681304097202c702418146408de053b036381b240d6a0181036880b3c049602550019807ec055601d700cd41b460d32) (ReplayFast.packedGroup 0 0x36ac0afc05c2048f02c680cc40672))))
def a3 : List (Nat × Nat) := [(832,0x5c01fc0f3078023c10808003f01bc0d0030), (835,0x4701fc0f3056827011a07e03e80f0040014), (836,0x4701fc0f306c034014009c04782100fc06001e00ec040014), (838,0x1990a083f81e60e106802d81600ad050027012c08e04401f80fa07901f00f0076038), (841,0x3320f305a8290112034), (842,0x5802020df03081700a0020), (844,0x1990a083f81e60bd05681f80a0034), (846,0x4041fc0f307081f806202d), (852,0x1990a084001fc0fd079838417a0ac04a01f8068030), (853,0x10007f03cc1c209904081f80fa061), (858,0xf306f033417409f04e026411c08d), (863,0x2200fe07983c41d80dc068033411e07e0380140098041018008003200c), (866,0x33214107f03cc17a08803f01840a0034), (868,0x6642820fe07982c015409e04e023810e07e02f00f007600c), (870,0x3f81e60bf03f00c405a01e), (873,0xcc85041fc0f305e82e811c08d04401f80a0034), (874,0x1990a083f81e60e105e82e81620af05602380fc034)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34902108108c068e0345010b41c9e067a0693017080b7c0c1e058d01988103c015a04c90261812240d0e02ab000b8075403ce01df00c480d3c0a86068c8392c0cf4098204bb017080aec0e460467023281a4c09b90723815d816640676070101658100c05be058d01988103c05c6033d0083802b4099202e90260812e405c202c7038d810b408620425017b80d14069a0349026d8125c09c6047b013b81c7405ba0647038f80d4401da0033000c81c84060e0101018a80b4405ce0241011f81bec04420219026a41c86098204b90247809640912023f028c808620e3f04db013880a4c050a0307013480c5405cd071d81a680d140e0202cb0260812e405c2065f01418123c048a0489028c808bc0432021e838dc0aec06760701020480cf4098604c5017080d2c091e070501a881c64069e01e7012380a1c052a034d03768109c08f60348838cc0c1405760599019d81c040596040902c680b8c067a02eb00588132405d202e1016f81c440c8e0717023e814c408f604770150805fc0a9a06fb01a480b9c066e042102118109c0b0e0091017f80d140612021700bc8161405690717832380cec0e0a0351017080d2c091e030502cc81c040596040902c680b8c067a02eb00588132405d204c1025f812e405be06ed014c8125c0686048900478146408de0713017b80d1409b60245038a8089c045a02fd0131813dc05ce01e300d5809a40a12063f0299806020e2b04970260812fc043e021b0231809ec0a110713819d8125c080e04c1025f8108c06920277028480adc03560337008d8151a0e23033b015d81c1406a202e101a58123c0b320701016581024080202df02c680cc4081e033d005781c3c0dda070d024b80d0c091201d700f78085408de034102b080b240abe01ff00fe8009c067e004302be41c3e0696048f018280b2c096a04b7023d811e406060349021180d14048a052b0168809420e1b02df004780cec0576070501a880b840696048f02cc81c04059604090203816340662040f0058802b4098204bf025c80b1c0dda049702448146408de07070385814240e1202b700d58144c066d070b8260812e40596034b02478125c0912051901828100c066204bd025a812ec04ee030301a48108c068a04f3012280b3c045a052b001a8087c0a1602af0230808140a45070982378125c098204bf028480a0c0a7a02308383c0cec092e02bb01658101c016a00b1016380d0403f6053b010680724039a02d7015b806ac08c605b5019b80d140a8e0245010e80b4a0e0b02e101a58123c0b32070101658100405be058d01988103c067a00af00fb807cc0496034301a081c0c0526034d030b8186c085e042700e980d140692024501318066c05a2024f015680ccc004e00408381c0d2c0b32024b01708123c0e0202cb020480b7c0d52025d00c841c06067a04c1025d80b840d3206ff0233811940d2604dc837fc163406620699019c80f9c0b3202df020780cf4015a00a9017080b1c0d8a034b0247812ac0df202a9037e80cdc0df60531033b80cec082a040b01ee80054068a0033012280b3c04c506fd820b80f6c081506fb80bf81324098601e300d2807520df3069902cc81b14069604ab01708123c0b1a0331019c80f9c05be040f019e802a4098204b9016381b5c03de01f301a180d44083206ed037781bc4052a06f701fc80fd406920333012781bcc0302051901a781224011e027f037a80c220def04ab01708123c098204b9016f8102c09ce03dd019b80d1403c6049f013480914091201bd010e8146408c506f5819e807cc06a201ef01a180bbc095602e102478163405c604c1025c81324098602df01fc80fd406920333012781bcc0312018500c0807540a320489024f815fc0b1106f3828f8067c03d106f1817080d2c091e02df01988103c015a00a903708102c07f203f501a480ccc049e025f01308062c059e051f001a80aba0ddf0699017081b140696048f019e81b5c03e60351019c807bc06860419037681634066203e702cc81b94052a06eb01a741bb60b1a0331019c80f9c016602df016380d340c720125003641bae03de0343016f8023c067604ab01708123c098204b9024b812240a32046f037480f7407b60345019b8078c0356026900de41ba60676048f0058802a40dce02b700d58118c066e054701698046c068a0245010e41b9e06760497019c81064098204bf0284809dc06920525019980814030201cd0291807aa0dcb06c501a580cf4098604c5017081b8c069e01e7012380a1a0dc702c700568163406620699019c80f9c0d8a06e1019d80cf40dae01ef01a18106403e60351016281664069604ab01708123c016604c1025c80b7c0a7e008f036d801b400e20639024b812240a320471023781b7a0dc302e101a58123c05be0331020780f74002a03450019813cc059d06df815c80ad4067604c1019a80dd40972032d01b28148406d2036d01b880ddc06f6037f01c180e1c0716038f01c98132c072e039b01cf812cc015a058d019880f9c05be035102dd80e8c074a040f019e805a4015600a9025e812fc07a604d701e880f3c079a03cb027e812d4099204c5025b812ec05c2040b01ef80d740dba013f01de81764078203b101dd80edc075a03af01d380ea4074200dd01ce80e64099a039501c880e340712038501c080df406f2037301b780dac06ce036301b080d6406aa0353000280114004a033701568004403c601ab019f8076a0dbb02b9016c8131c02c6051700738114402b6006900af41b6e0676041901a5812ac05c2048f019880f9c015204c1025c80b7c05aa012501a68125c050602810244809dc05a6051901a481b640666053302a08097c068a0244836cc0cec092e02e101a58123c05be0331020780564015a02c70102806040a4602af00f5800d4007201cd0167805840032054502cb41b5e0d320599036280d2c095602e10247816340662033901f3802cc098e04c3016f80b1c068206d3024480afc0daa033b0030801cc00e20639016a8128403f602db012580a4c0519) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2e5011c80c5404c202f3011641cd606920301017080d2c091e0305016f80cc4081e00af0056814ac04ba02d1012780b3c0666003300508004c09e10733817c8132405d202e1016f80b9c062a02f1017980c84045e0535014041cc606920301017080d2c091e0305016f80cc4081e00af00568091409e6052b016780b44049e003301998004c014204f08397c0aec057a00b500598018401360071003d8158a0e5b02e101a58123c0576072b0380810240806033d005980b7c058e01f3038180d0405260061031c801ca0e570701016580cf405c202df016380cec0e4a033900fa807c403f201a7024880d0c06820351030781a4c0e5204890393811cc06960347021541ca608fa0531023d805fc0a22) (ReplayFast.packedGroup 2 0x39cc0b840696048f015e80b2c08060401025f812f4048a04f303988097c04620427014180b5c04760278839bc1304097202e101a58123c05960489028c80a8c060a02bb02048100c0802058d017180cf4016604c901748130c05be042f021180d2409c60731017c81ccc03c6073500c58064403aa02b5003680b540506028100d9806e402f6))))
def a4 : List (Nat × Nat) := [(880,0x66423810007f03cc13807e03000f0018009), (883,0x4401fc0f307882f41760ac053028013208e045021c0fc05002080b8018008), (886,0x1990a083f81e60f005e82b014008e03f01f4068030), (888,0x66428210007f03cc1a009c04701f80c005001e00c005e00c), (889,0xde05e82ec14009f04c825811c01e), (893,0x1e60b5054826410a034), (894,0x88014005a029010006401c00c), (896,0xcc85041fc0f305e81f80a0034), (900,0x4001e60f107703841a00cd05782b014008e04681c00c002e), (903,0x10007f03cc15e09904781f80c0051), (911,0x7283901c00d9067033210107e83c41dc0d00668324160070), (915,0xcc85041fc0f307083401600ad05202380fc07d02080f0076034), (917,0xcc85041fc0f305e81f806802e), (918,0x6642820fe07e83cc17a08e03f018006802d), (919,0x14108003c41a00b002080f007603001780b401c00c), (920,0xcc85042000fe079834019209c03f018009c04101e00bc01c00c), (922,0xcc85042000fe07983601a009c03f018009c04101e00bc01c00c), (923,0x1c00cc85042000fe07983c419a0b004702200fc079030014409204101e00d005e02d), (924,0x1990a084001fc0f307883341920b004e02340fc060028810407802f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8d03ad80d3c03ce0247014a80a1a0ebb02e101a58123c060a02bb02cc81cac0e02040902038100c0b1a0331017180bac016200ad026080cd406ea04b9019680d940a42036901b680dc406ee037b01bf80e0c070e038b01c780e4c0996039701cd80e7c07a604d701e880f3c079a03cb026480ba4097e04bd0259812dc097602df016381cb406a205bb037680e8c074a03ab03a08191c0532029501a180d3c011e0759024f80b9c066e056d01de81d6c05ee0345026d813dc05fa02fb027180d24019a00cb01e380ec4079203b301dc80efc078a03c30029804440a8d075b819b80cf4099204c3026280b8405be0583008d80ad400b602b7002780cfc03be01db00ea806120eb302bb017080d2c091e0701020481cb406a206ed03a080a64068602df014a80d3c011e06470182816640e5602cb02c680b8c067a02eb00588132405d204c1025c812240a320753017b80d1409b6024503ab80b9c09ee04e301a481d520eaf01e301348087408c6046100e18066c03a5075581a580d14048a04db017b8130409720519024780c140596040902038132405d204b50262812dc05ce0337027b80bf405f6022901138034404c6021f010d8094408c604610169815a400b6004f019f807620ea704c1025c80b840696048f038080b2c09120519014c80d0c05be029501a78023c0c8e0305039581024080e04030200816340662040f017180cf405d600b50058802bc015a04c901748130c058e042301a48138c0e8a02f903a38078c0e92074b00c58064403aa02b503a681d3c0ea202e500de813dc04f602f301208089a0ea3011b002f8013a0e9f04c9026280cfc03b5074d81a480af4056e046300d6808fc067e02d7004f801e20e97048f013180b3c04520033012180aac08c2019a83a4c1324098a02d1012780ccc01420527027880cfc055a01db00d641d1e099204c5019b8046c00b60743015b8013c08c2033f00ef8076a0e8b042301a480b84091e0409020380b7c018a0245010c81d0c03c60269018e806f40376045f00e98066a0e8702a3019b8016c056e004f00bd80cfc03050741815d80b840696048f0380810240e5a0351037681cac057a02cb020181004067a00b5005980b1c0e7e034300eb807bc0942021501a080b2400c20071003d8158a0e7f02bb017080d2c091e0701020481cb406a206ed0182816640e5602bd01658101c08060401016f816340662040f0171802c4015a04c901748131c098204bf025a812dc058e073b024f8083c05ce03370177807ec011a02c5039e8108c05ee0345026d8091409e60315012f80b3c05fa02fb027180b44006a0225011180944055e021b0294807b405a60568839ec0b9c060a058d017180cf405d604c9017481304098604bb017080b7c06920731039a8138c05f2019700c8813dc03aa054d026e41cee057602e101a58123c0e020409039680d440dda0599039580b2c0806040102c680cf4058e0489039780d0403de02ef039c80d1408460737039a80d3c048d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c901d980ee4077e03c501e18014c0222054683b0c0d2c05c20245023f8123c057602bd01658102408060401016f80cc4081e00ad026381304097e04b50264812dc0e6204f3012f8109c047a02cf0168819dc069a003501288114c0e5e02af00ce814a4068201ec83afc1024080e033d02618131405c202df02178108c069a034902a781bec066e) (ReplayFast.packedGroup 1 0xec700b101e98135c07a203cf01e680f2c099202e9025f812f4096e04bb017380cdc09ee056d017e80bec077a00cd006580f1c0762))))
def a5 : List (Nat × Nat) := [(929,0x4a01fc0f306302a013208e044021c0fc06801c00c005e008), (932,0x4781fc0f3070837c19e0b8054821c0fc041017808003200e), (935,0x3f81e60b805302580fc036), (936,0x25007902480e006e03001780a4048008), (939,0xf106c03401920bd05a82c01520a004c822010e048), (941,0x19909403f81e60a803f01e409203801a00c005e008), (942,0x6642820fe07982f411c08803f018006802d), (943,0xcc84a01fc0f3070823c0fc051024810406802f), (944,0x66428210007f03cc19209c04781f80c005102080f005e02d), (945,0xdae1e00e407103801b40ce05041fc0f305401f80fa079027810407803801800bc05a008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s6 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  have h4 := step3 h3
  have h5 := step4 h4
  have h6 := step5 h5
  exact h6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newAll : ∀ j : Fin 51, wantedMask j.val=get4 s6 (outRef j.val/2) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have ne : wantedMask i=get4 s6 (outRef i/2) := newAll ⟨i,hi⟩
  rw [ne]
  exact good _
