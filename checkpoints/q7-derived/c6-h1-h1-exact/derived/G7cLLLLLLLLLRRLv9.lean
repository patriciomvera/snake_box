import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0x2d8002d5002d4002a00029d00297002740026d00269002550024f0024a001f8001db001d8001d7001d1001cd001bc001b9001b8001b7001ac00191001900018e0018d001830017e0014d0014c0014a001490013b00132001310010b00107000fa000f7000f5000cf000ca000c9000c8000c7000c6000bf000be000bd000ba000b7000b6000b1000b0000ae0008b0008a000890008800072000700004000029 else 0x6ba006b5006b4006b0006af006960068500683006820066100649006410063d0061c0061b0061a006180061700615006110060f005d8005d7005d6005d5005d4005cc005ca0057c005690055b0055900556005550051800516004fc004fb004f8004f5004f2004ef004ba004b8004af004ad00424003b00039d003590033400333003310032900328003260032500324003230032200321003200031f0031e) else (if page < 3 then 0xa3400a2f00a2d00a2900a2300a1a009fa009f9009f8009ee009ed009ec009e4009cb009c6009ba00995009890098700949009480094500944009430092d0092c009290091f0091800916009150091400907008f3008a7008a20089b008990089600893008900088f0088d00887008720086400838007e9007e7007e5007e4007e3007e0007840077400773007720074c007420072c0071800715006d1006bd else 0xd5b00d5700d5600d5500d5300d5000d4f00d4d00d4a00d4900d4800d4700d4600d4500d4400d4300d4100d4000d3f00d3d00d3c00d3b00d3900d3700d3500d3000d2900d2500d2300ced00cc100c7100c6f00c4300c3800c2f00c2d00c1600c1100c1000c0e00bde00bda00bc200bba00bac00b9700b7900b2a00b1300b1100adb00ad200a7800a6f00a6e00a6c00a5d00a5600a4e00a4b00a4900a4800a39)) else (if page < 6 then (if page < 5 then 0x1717017130170e0170c01709017080170501704017020170101700016ff0159b0159901592015890157b015670154c01529014fd014c70148601439013df01377012fc0121001169010af00fdd00e6000dfc00dc900d9800d8400d8300d8100d7e00d7d00d7b00d7a00d7900d7800d7700d7600d7500d7300d7100d6e00d6d00d6b00d6a00d6900d6800d6700d6500d6400d6200d6100d6000d5e00d5d00d5c else 0x183201831018300182d01824018220181c0181b01818018100180b017f5017f1017ec017e6017df017d7017cf017cb017c4017c2017c0017bb017b7017b5017b0017af017ae017aa017a5017a4017a2017a00179c0179a0179701791017900178901788017810178001773017720176b01769017620176001758017570174f0174d01745017440173c0173b01735017330172f0172901728017200171f01718) else (if page < 7 then 0x192b019280192601923019220191c0191a0191901918019120190f0190801901018fb018f7018ee018ed018e6018dc018d8018d5018d4018bd018b8018b301be0018a50189f0189e0189d0189c0189a0188d01888018820187e0187d0187c0187b0187901878018770187601875018600185f0185e0185a0185201851018500184c01bde0184701843018410183d0183c0183a0183801837018360183501833 else (if page < 8 then 0x1c4701a5901af301af201c2701bc401bc101a5601bbf01a5501ad701ad601a5301b1c01bb001ac701baa01c4001a4a01c1301ba401aba01ab901b9a01a3201a2c01c0a019f501c06019e3019b7019b601c3801bfe019b1019aa01b400199e0199701bfa01a8c01be501c3601be201be101a8601a8501a8401a8301a8101a7f01a7d01a7b01a7901a7701a7501a73019470194601945019410192e0192d0192c else 0x1c7901c7801c7701c7601c7101c7501c7001c6e01c6d01c7401c7301c6b01c5801c5701c6101c7201c6001c5101c3501a5e01bd601c2e01c29))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := 0x26f84db09a6134426484c709861304251849f0936121c230843d09ce138426e84d7090611d423784b3092e13542678443
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a) else (if page < 3 then 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else (if page < 4 then 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a))) else (if page < 7 then (if page < 6 then 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a) else (if page < 8 then 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else (if page < 9 then 0x6801a006801a0068006006801a001401a006801a006801a006800d006801a006801a006801a006801a006801a006801a006801a000001a006800c006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else 0x2c01a006800a0064009006001a0020002005c016000401a0068015005001a004c012006801a006801a006801a001001a006801a006801a006801a004401a004001a003c01a000c01a006801a006801a006801a003801a001c01a))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 4 then (if page < 2 then (if page < 1 then (0x10407e037017c101f80ec05f0407e03b01bce817403e01e00ec06402a00d4e817407a01f00f007602a00d76033015806e080e4052019f203901b8066080e406e0199b02d807c03801b80c804c016ee037013805fb80dc0660279902c80e403a01a00cc0440129702b807c03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede02f015803ef015809c01f2c05600f006002d01500900192c05601b007803001680a80192c05601b007802d01500900192c05601b00780300168090019b405a02b012eb01d80b4057d80b405600bbc05a02b005f602f01680ae500a801c00c00520260120022500a803400e00600290120023380dc052027dc052027003de029013801f701780a404f24052019006802801280880099405a029012da0290128016f807c03600ff806c02e00f8e027007802000e806802800c8e02700b803c010007403400c8e02700b803c010007402800c8d02680b403a00f006c02400ab603b00e806ed807403600bec03a01b005db00f8074037d807c03a01b8c016007002000c80580280088c026007002000c80580280088c02600b002000c80580280088c02600b0038010006402c0089902c80640133203900c8026640b201900acc80e40320159900c80540135c06e01900bd700c805c00fb806402e007ae01f00c805ea8074032015e806402a00585022809402a00d003801800b83021808c02600b0038010007,0x1085105710290ffb0f970f330f060ed80eaa0e7c0e180dea0dbc0d580cf40c900c2c0bfe0bd10b6d0b090aa50a410a1309e509b8098b095e08fa08960868083b080e07e1077d074f072206f406c806640600059c0538050a04dc04af0481045403f0038c032802c4029502660237020801d901ab017d0150012200f400c800640000) else (0x2ea125ba840e040fa07903add01e807803a81c80c805401a5d01e807c03a81c80c805401a5c42837007801c40dc06c03401400617007802000e206e03401400617007802000e206c03401400616f0b1db81dc07e03781a80cc04e01771037813c05fc40de067027fd036813405bb40ca04d016fd036819405bc40da04d016fd03881b405bc40da065016fd03681ac05bc40da06b016f90348124053c40d2049014f903881a4053e40e2069024e90328124053e40d2067024f1034819c09363081d842836004001840bc05c02c01400416007001840bc05c02c01400416007002000c205e02c01400416007002000c205c02c0140041840be05700fe102f815c09ff40ba04d00efd02e815403bf40c205d00ee102e815403bf40ba05b00ee102e816c03be40b204900ce102c8124033640ae04900ce102c815c0337c09e047007d242834806401a00b005002481180119c0ae049023e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0842e82107,0xc260c100bfa0bcb0b670b030aed0a890a2509c109ab0947091908eb08bd088f08610833080507d707a9077b074d071f06f106c30695066706390623060d05a9054504e1047d044f042103f303c503970369033b030d02df02b1028302550227021101ad017f0150012100f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 3 then (0xfd05e82d415bfa0c105e82d70417a0b5056fe82f41760b5c105e82ec16bf40be05d82c815409a01d7c82e416a099f905c82d4153720b50548267e41720b705adc82dc16a099b905b82d4153ec0b805b82c814c09601b6082f41720b5f405c02d41640a404a00d2f416a0a504af803001620ae05602a00617c0b005782a814c08e0177702c015e0aa053023805dd00b805802a414c0a40445c02c01520a60520220051d00b805482981480880147402e01600a90530220051d00b805802a41480880145882a414e029e905882a414fd20a905382979816c0ae053828810c026b7054829c10f5e0a9053821edc15e0a9053de82d415a0a5b5054829410b7c0a004f826812c08e00f6c02e014009904b0250111b00b8050026412c08800c5c8284132019d904c82540333209504480668413209500cec826412e019b904c825c0333209704480666412e09500ccf826412e087b504c825410b940aa04d023811808b0054081c40c20418103c81c40830207d0308106040fa071020c081f40e20618103e81e40e37d0a0df01f808003e81e80d805c01e5f01f807d03d01d00d805c01e5f01f808003e81d00d805c01e5ec2377a07d01f80f60720350168075790a0de01f008003c81d00d005801c7c81e40d2059f207702b80deea133,0xed40ea50e760e470e180de90d930d640d350d060cd70ca80c790c230bf40b9e0b6f0b190ac30a6d0a1709c1096b091508bf08900861083207dc07ad077e074f072006f1069b064505ef05c0059105620533050404d504a604770448041903c3039403650336030702d802a90293022f01cb0167015100ed00d70073004400160000) else (0x3f40fbe6073ef037f681b7a40d3be05fdd02eec8167440a37e03fbd01edd80eee40736e037b1018d780beac0574e027a5012d080867c03f3601b9500ac7803e2c0170107f03f01f00f00600202020f90788306020fd0788386020fd07c8386000fd07d03d01d80dc03e4001f20f607a03a01700788003c41dc0ec06802c00e10007883b01d00d005801c3c41de0cf057fe03c01da0ea07202b00d9e20ed06682b7f41e20ed066fc03c01d20e607202a00d1f20e906482a7c41d20c9054fc83c41d20c9e106f03701b00d00500182000e106e03601a00a00304041c20df06cff03801be0da06b03380bdc20df067827ff41c20dd066f08364192099ef067832c11fd80dc068033419408c0267603701a00cd06202300999e0cd065822fa01b00d0064831811004880030417c0b805802800810106082f4083820bd05081070417a0b1020e082fc17a041fe06002fc1740b605700fafc16e0af04fdf82ec15e09fbf05d82dc13f7e0bb05b82bff01800bd05d02b013803c,0xbb20b9d0b880b730b5e0b490b340b1f0b0a0af50ae00acb0ab60aa10a8c0a770a620a4d0a380a230a0e09f909e409cf09ba09a5094e091e08ee08be0867081007b90762073306dd06ae067f062905fa05cb059c054604ef04bf0469043a040b03dc03ad0357030102d2027c022501f501c601970168011200e300b4008500560000))) else (if page < 6 then (if page < 5 then (0x5902bed7e2b4884e12049004ab41556aa14fc417550a83050228015500a56207a7c52b81810c006a54205810108004fe07e03cc0fc07cfe07c03cc0fc078fe07983c00fc070fe07983800fc060fe07983380fc04efe07983300fc04cfe07983200fc048fe07983000fc040fe07982e80fc03afe07982d80fc036fe07982d00fc034fe07982b80fc02efe07982b00fc02cfe07982a00fc028fe07981f8047fc0f304f01f803dfc0f304e01f8039fc0f304c01f8031fc0f303f004fc419a0c903881340939a0c90548134092029cd064826409a04900ce482a41320490148067e01e10e00663981c90cc7e03c01c40e086d0364198f007283901c40e006c835019c0ccf803901c40e006d0364198ff81fbf20f8fc81e3e20f0f881c3c20e0f081839e04ee68133920c8e481238e046e283138a044e0830382040da80d3660b2d482a352028ce827332098cc806202081,0xa770a5f0a3a0a1609fe09d909c1099d09780960093c0924090008c40888084c081007d40798075c072006e406a8066c063005f405b80589054d051104d504a6045d041403cb03820352032f02d80267021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x9e00f005de00f005fc01e00bb403a00dac03600bac01e00b92019004d2019004e40120059c01e0078a025002cfc0fe03f7923bff7e3b5f6a3abf563a1f4239689ae6a07501ab961c5c4cf3303980cdc60e06265e2c701132cc80e4032702377f00376eee36c896f771b6f761b5c4b72d03680b5b60d86257db06c5dac6c39581ac056d886af12aec235689565406a0153571a6f561a674d1a1f4c1a174319cf4219c72e19272d191f2418d72318cf1a188719187f1018370f182f0617e70517defc1796fb178ef21746f1173ee816ec447738b72223888144022b745a7b705a5b4c593b48591b2457f,0x7480727070706e806c806a80688066706470628060805e705c305ab0593057b0563053e051a04f504d104ac04870463044b0433040e03f603d103ad0388037003580334030f02ea02c602ae0296027e0266024e0236021e020601ee01d601be01a6018e0176015e0146012e011600fe00e600c1009c007800600048003000180000)) else (if page < 7 then (0x7882c415be20b1057d882bc153c20a104ce082841334209f04ce802c014008e046022344163a20a1b1046e8823ebc13e08fcd05682373411a08bcb04d822f24132089a904c82271c14e087c504a82165411a0859504482162c10fa40ce027ea065012e90328096c407203501980c8022f605b00ddd02d806fd81740b7740b604bbe05d02dd7023805fa81740ab740b2055b6057ae055e2061028f1028812708144093840a204da204d024f1028813f0814409f4409e049e2031016c101880b7101680a7101780b70808403b0404201d8403a0198403e01d88014006002000700300114406388026880368803f1007f8026780bc01f3c03e00fbc03e00f9e00f003fc01e007,0x827080507e307c1079f077d075b071206fd06e806d306be069c067a06580636061405f205d005ae058c056a05550534051304f204a80487046604450424040303e203c103a0038c037803570336031502f402d302b202910270024f022e020e01ee01cd01ac018c016c0115010100ee00da00c600b300a2008100600040001f0000) else (if page < 8 then (0x3f81e60c105202500fc04101a4001e20d005801bc0dbe60ba04e026c115e60c105f81f805c01eb803f81e60f005702000e206f034013c0616007002000c205e0280124040019f305f02dc15e09f04380daf816e09f04d026411d7007802000fa071034014006002de2833410be60be05c02dc12d0007c83cc1e00b805401e2500a803401040700290130023f81e60b602080fc077f008003c81d80d004902080f80780380180067cc1820b705782a63c05e02080dc04001f00c803a20050027810406001f0060022f814009f04d025811d5f0427bc0a004f826813208e043d1027c12408f04266828812408d0434a015007903880e005202600cf702c015e0aa053023b7814009f04d025811dd08e320ea0735f010007d035817007802bf007283901c40e006d03641a80ce5a01d008803c01b0050018009c80b405602a008802400a0030013901580a803b011007403600600240807602200e806c00c00488014008202900c8038019cb0678337f01c00dd06d0350139a809c04c0254124084e283341936007002000f206102f0140033e4c4ff4409204502181090201100480140060027f83c01ce0e407183801b40d9066339197738196fcc167f60f3f7079fa83cfcc147e60ebf3073f98397cc127e60dbf306bf98357c41a20cde106883374419a0c9d10678337c41820b1f105882a7041620a9,0xfae0f4b0f010ec50e7c0df10d800d2a0ce10c700c4d0c110bba0b560b0d0a760a3a09d609720929091108bb087f084307df0796074d071b06c4065305f10582051304bc0465044203f903b0038d0329031102d5028b021a020201ea01d501c001ab01960181016c01570142012d0118010300ee00cc00aa00880066004400220000) else (0x1cb03c01c00a083f81e60cd04c01f80f806402e813007603401800b4056025e586da29589944ae255111884c3fc1e00e4070036819808803cc0920300100030014008e582650a083f81e60af05202600fc05c02080f00760340158032650e005041fc0fd079833415809803f013408203c01d80d3f81e60f107601f80f805d0268077f81fa0f307882d40fc0690338126820fe079833017a0ac03f00d3961b0c4ca25b09b03f81e60b603f00f807003200cdc02020fe07e83cc1c208003f01b00ce050020d041fc0f305e82e41580a903f01f409a034a083f81e60bd05602940fc07d02680d2820fe07982740fc034f306802bc1520a00460220109fc0f3074036017007e03c4a01fc0f307883a419207e01c00c0048019fe07982d414a07e03880c6500fe07982a00fc06801c00c0048019fc078036819807f03cc19a07e0245802020fe07e83cc1e20e003f01700a0019b803c01000710360124082029e406603200ec05a02b011004800c0049403f81e60bf054027c13207e03400e006002f01680a4011fc0f307702c01580a604702280fc02e,0xca50bb00a9409c609060896082607c2071b068305f8057a053004cd047703ec0396031802a7021c01b8013c007d0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<535 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Right) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6Left) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedAll : ∀ j : Fin 535, refAt j.val<7290 ∧ rawSeed j.val=rootMask (refAt j.val) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<535) : refAt i<7290 ∧ rawSeed i=rootMask (refAt i) := by
  exact seedAll ⟨i,hi⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (h : ∀ j<7290, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<535) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7290, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<535
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb021c802bc0062002b012b805dc04b203250109800bc000a002901c880cec057e038f022180ae40732039b017480ec405ce02e5017180b8407960397016980b5c05a202cb010281084041e008f004280e540486027b01ce8092c0516022f01d28083403b60419002a8087c01ba00d9011b8089c05ba0239016f808c407da03b501348096c04d602f30215411660112041700f58091c049e02f90210810e408aa008f01c980b1c08920457010980844064a03ff002a8076a08af0393016381124072a0243013d80e740496028b01cc80e6c05d203b1017380b9405c602e101e580e5c05a602d7016880b340586038f00448105c048e01eb012780be4048a0439022180ae4057a02b7015980abc075202ab015380a8c053e029b014b80a4c051e0289014280a0404fa027901c880f6404fe0283014380a3405220295014c80a74054202a5015480e9c055a02b1015a80aec058a02bf02108115403fe020501298083c0142008f01d280e7c08a201e900c08059402c601db020c8015400ae021f020780144046e02dd021d80b7a08ab0247012280c6c072a038f00e980edc005e035901ad807cc016600b700cd8098407150453817c8023c011203a501cf8088c047200b30113800bc064e01d3002a8058c03b5045180ff8105c048e0245018d808140842024f017c807ac04a6011500628023c0112024300fe80e8c04ae0177012c80c9400aa005902278088c0472011d005980294044e011301e4800c4066e010b00ea80bdc0186010d005d800b2089f0205010780e94041a044d010d8096c046203b48226c076c04ae041701238091406360205017c8094c041e008900438092c074a020d01cf80bcc014e044b0118808dc043e00b70018800bc05ee01d300028058c03ce001b0004800340789044b81228029c05e601db013a8091c0636025301ca80e94073e038f010a80fb405d603b701348058c04d601e70137809c400360277000480034001e024901368095406aa0185013980fcc009a02508224c0e540486027b01ce8092c0516039901cd80ba4076202e7017280b8c05c203cb01cb80b4c05ae02d1016680b0c071e0089020b8091c03d6024f017c8091408720443015c80af4056e02b3015780ea4055602a7015180a7c05360297014980a3c051202850140809f404f2027501ec809fc05060287014680a44052a0299014e80a84054a02a901d380ab4056202b5015d80b04059202cf016a80e44058a02bf018d8081408420253010780214045e03a501068037401ca00d901138087c05ba0237016f80b6c05b20447012b805dc04260259011c80c9404620215010b80fb4076a025b01798027401360219013480eac04d602210137809c406520277018b80c0c05fe026d013980d52088f02e901d880b9c05ca02e3017080e6c049e0439006c80b7405be020500728087c046e0421006e8098c071a039101cc80f2c072e02d3016b80b44059a039d012580a2c072a0243013d80f6404fe0283014380a3405220295014c80a74054202a5015480e9c055a02b1015a80e3c011204170123807ac05f20245022180ae4057602c5015f807fc04a6020f005080244074a020d00f48060402ca0385021d80844031a019300df8070407fa01f70222802cc0446043f012d810f40881044580fb8093c064a0417012380c6c05f20253004780234011203a501cf800c4005e002300e98092402c601db002d8077c0096025101b4805740296024d0206801ca0887031b0003802d4005d0441817980e64071e0339015c80aec058202c9016780b5405b602d9005380274013d043f81da806bc046a022c821ec0c94061e0329012f806f404a2004b003e8018a0877026301c280e34044e039901cd80ba4076202e7017280b8c05c203cb016b80b44059a0245010280e740496028b01ca8090c04f603d9013f80a0c050e028d014880a540532029d015080a94055203a7015680ac4056a022f01d2808340722038f011c808c4042a021701da8096c05e60097015c80aec058202c5016480afc059e00a7016a80b6c05b2009d010c80eac04420329004f807dc019601bf01328072a0873039901cd80ba4076202e7017280b8c05c203cb01cb80b4c05ae02d1020b8091c048a031b010281084049e02f900f58094c041e00a1004780224010e039d012580a2c072a0243013d80f6404fe0283014380a3405220295014c80a74054202a5015480e9c055a02b1015a808bc074a020d01c880e7c071e03930133805f402f20213012c8095c064a0427010f808dc086a02df016e8014400b6005900ed807e401ae04310131808c4042a021701f680ed4076e025b00b180bcc012e01e7015c80aec086e02c7016680b14057e00a7000d8003c06820255010c805a402da03ab012680994044200d501948027a086f0267012380e8c073e002b0018807cc015a01c5013080722086b020501cb80b4c04ce025702138087c046e024f019280e64073602e901d880b9c05ca02e3017080f2c05ae02d101658105c048e0245018d80be4041e00a1004a80224010a008301ce8092c051603950121809ec07b2027f014180a1c051a0291014a80a64053a02a1015280aa4074e02ad015880ad4045e03a5010680e44071e03930217807e408620231010a8085c07da03b5012d80bcc01360097013480ae404d602bb021980afc058a042b01668073c004e004f016380ebc0062034501a38000c00ee02fd017d807b400f603e501288092407e5043381ce8092c051603950121809ec07b2027f014180a1c051a0291014a80a64053a02a1015280aa4074e02ad015880ad4071e020f010280e94041a0231010a8085c04b60097015c80aec0582024501798094c045e039901c980cec014e02c7016480b3c05aa02db016c80274043203ab011080ca4013e00c902118098a086303a301cf80894047201a30114807140391042f81cb80b4c04ce0427012780c94040a0417012380be4011e03a301cf8015400b201db002580944085201f30216808940472022900db807240389) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2ad015880ad4071e0089020b8091c03d6024f017c8091408720443015c80aec03fe039901cd80ba4076202e7017280b8c05c203cb01cb80b4c05ae02d1018d808140842025301078023c074a020d01c880e7c07260055002c8076c03be0461016380b34058602c5015e80afc056e02b3015780ea4055602a7015180a7c05360297014980a3c051202850140809f404f2045100f48060402ca045300b18074c076e002f01f6802dc0462021f011b411860112041701238110c03fe031b012980454012602430125807f4074603a501cf802bc0062002f00ea800ac004a034b00148074c000a02570124804440226016300ba803ec03ce01ed00c38061404ca00f901288095402e200fd008080934075a006700208002c00d9045f81c780224082e024700f58093c05f20245021c8110c057201ff01cb80b4c0636020502108094c041e011500498023c010a02430125807f40746039101d280e7c08aa0459019d802bc057e00310017807540056002501a5800a4000a02570124805dc0426025901928116c02c601e7022e8044402260059007d8077c04ca00f900ba805c402da00fd0080807b4030e024d012a80eb400ce025100208002c00d9045d81cc80e6c05d203b1017380b9405c602e101e580b5c05a202cb01ca8090c04f6039d012580a2c045e03a501068037401ca00d901138087c05ba0239011b80b7c046203ed01da809a404b6026b0179810aa08b7024f01298105c048e02f90044809140636) (ReplayFast.packedGroup 1 0x118e08be01f901ce8092c051603950121809ec07b2027f014180a1c051a0291014a80a64053a02a1015280aa4074e))))
def a0 : List (Nat × Nat) := [(536,0xf087003300fd07983b019a07c), (540,0x2820fe07982f415809803f01f00c8034), (542,0x9703f81e60f107781f80dc051024810407602d), (544,0x3961ab44ca25b0a403cc19006802b8140092019), (545,0x8e02700fa05501e007403200c), (546,0x5041fc0f307482f81700b005601f80b804101e00ec068019), (554,0x8e03f81e60ec066827013009503f01f407800c), (559,0x2820fe07983b017a0ac04c01f80c8034), (560,0x2820fe07982a814807e03e81b00c805b01e00d003200c), (561,0x7002820fe07982f415809803f0190068030)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a3820b8091c03d60089012780be40636025301cf80e9402c601d30017807cc08f201250094804cc026a049b013180c9c0842020701078022c010a039d01ca81284077a0317012680bcc06f6025b00ab80e24028a041501e941286074a020d01d0807bc066a032d019b8096c04be02230130806ac076a03bb00d680694032601f501248084c07be03c7012a8082c02860166824fc126c049e02630193811e408420417012380be4040e0253007a80234010a0243012580e94041a01fd00f38059402e6016f00b58084c04b2026501058093404aa011f01e880bc401a20045001f8010c008e0039001d81274077a0335019680cdc04b6025f011180ed407760232824ec0c9c061e00ef00788035c03f6034d0063803b4075a00eb017f4126e049e02630193811e408420417012380be403d60253007a80254011a008700428090c049601fd01d280e7c043a021b01c480d84066a0481010f808dc0406031b017980c5c03a2048d01268034c0922026700be805e404b20257003980f9c008e0039001d8124c05da01db024a80944092e049900b1805cc02d60265012a80f94023e00ab01f18011400d600690081810140042007901e08001a09330247018d8093c064e02f90047802240486024b00fe8074c0252003300ea8008c077e02490063804f403120255002281014069a0059006b4125e074a039f0098804dc02c50495812c80214048e024f017c8098c066a0327017980c6c062e01d100f080bf402be048b01b94124e049a008d003980f9c010a0247012780be404c60327018d80c5c03a2036501fd8123c060a003f012480954080603f08248c098c064e00dd023f4123e06ca036d01268093c04c60327007a802340746039f003980f9c03ba040100fd803cc01e201f9006e808040242026700e2809840345048d80428105c048e024f017c8098c04360335019381204043e0237010180bcc0636031700e8811e4043a0361021080e2403d60253007a8023c073a039501d280e7c02de023b02428037404ce017d00bc8096404ae048900b18076c027e005b00ef80bd40096025101bd8122c082a03d300a28054c02b601f700d9807ec04ca00f1008f4122e048e031b019a80314011202430125807f406f2037501308092401520121005f8008c060200bd01a1802ec006600b1000280f0a0913025301278098c03d60421023c8086c043a038901b081204043e023701018121401ba026700bc8095c02fa01f9011d805bc010a0417012380be4066a0327017980c6c062e01d1007a802240746039d01ca80e94073e03a100e980584026a0129009880494005e00330241807cc03aa002300e2809240402013d0078807b4090e036d01bd80674031603f700f28059c028e025f01d780662090f01ed01ce80e5402ae037301e980514028e018a8242c094c02de0085020b8091c049e02f9013180cd4064e02f3018d80c5c03a200f5004780e74072a03a501cf8015400b201db00ef8058c026a013100928120c01e601fb002f8094406f6041501e780f4c0289048380fb8033c08250481823c8087406c2042101c48086c049e026301938105c048e02f900f58094c01ea008f004480e74072a03a501cf8037c047a0055002c8076c08fa0267005b811fc02de016300e980494005e01d9018c80c7c063a024901308096407aa01a101c080dcc027203d30093411fe04c6033501268034c01de0201008b8099407d20172823ec098c01be021b0193805f402f20259012b8012c04a2047b01268101c0402011f013280fa402e5047b81318086c066a021d01b0805bc047e037b00a8807dc036600ef01328047a08f30421020b8091c049e02f900f58094c041e00f500628023c074a020d01cf80e84040a02450235811b408de04730133805f402f20259012b80c9408ea0231010e8086c046e021f01978038c00aa0059001d80d3c0096024d012880dec08ee0263007780804023e026500b8806cc03850477819780e2404ce01b7021280904036201bf00e48102208eb02390218808a4036d04738210811ac08de046d01028105c048e024f017c807ac041e0115004780e94041a01ff0070811c404620223011c802cc044e0327008c80154021e03508238c11ac082e0247012280c6c040a024f017c807ac04a6008d004480e94073e021b011b80bcc043e00b7020c800bc03a6016300f38059408360259012680c94007600470066411be042a021701da8026404b5046d82358105c048e0245018d81084049e02f900f58094c011e008901cd80e54074a039f01c780e5c0426021100b2805f402ee032500c78064404ce025700708015400b201db00258058c04a201d301db811540066035901ab806ec0046038d012480dcc06d1046b820b8091c048a031b02108093c05f201eb01298023c0112039b01ca80e94073e038f01cb810e403fe045f00fc806ec071a046901098084402ca017701c280c9403220257002a80164009601db01288058c03a603b7001980d6406ae002301b98092406d10469821c8105c048e0245018d8093c05f201eb0129802240726046301928096402ee0257023380b1c015e002b00184119e04a6024f023180c9404b20177012b80c8404a20323012680f8404aa0165010280c9c044e0239018680c4c062a045f00fc80e740496028b01ca8090c04f603d9013f80a0c050e028d014880a540532029d015080a94055203a7015680ac4056a038f00448105c048e01eb017c8091408720443015c80aec0582039901cd80ba4076202e7017280b8c05c203cb01cb80b4c05ae02d1018d81084041e00a100478021c010203a5010680e44073e02cd016480b0c058a02cf015e80afc05aa02b7000780acc055e03a9015580a9c0546029f014d80a5c0526028f014480a140502027d013c809d408ca01d300028058c03b60419009f8015c043e0269002780144046e026b016e808c404de0271016f80ed404ee02db012d809cc05b2009d022080d5406a6026d000041196048a000f01028007c003a00710053808ac0815) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x49f00ed8128c082e024700f580224049e02f9018d8094c073e03a500b18074c005e01f3023c804d40936026302108081c041a02090254807bc066a032d019b8096c04be02230130806ac076a03bb00c9808cc042504a981268094c073e03a500ed8058c02520133009a8105c048e031b013180c9c05f20109007a80214049601fd018b8005c05e602ef000c8096c094e015500d980994023e00ef01f78041c01b6033f001e803dc01fd04a7812d80e24049a0251013180c9c01ea009101ce80e6403ba04a501b98053408260197008f80d7401de0149002980fac00ca01ec8252c0774049a025100ed8098c064e00f5004880e74072a036d01e980544028e01b3012a8099400fe011f0032803bc00a5) (ReplayFast.packedGroup 2 0x256c105c048e01eb00448093c05f2031b00e9800bc03e604790094804cc026a049b013181084040e020f004580214074a020d01ce80e54074203bd00f780cd4065a0337012d8097c0446026100d580ed4077601ad00d28064c03ea0249010980f7c078e025501058059c028e014f01e980dca0957))))
def a1 : List (Nat × Nat) := [(567,0x38a0fe07983340fc065), (570,0x78438019807e83cc19a07c), (572,0xa083f81e60bd05602600fc034), (577,0x7f03cc1b00b803f01c40d2049), (579,0x3f81e60d0066830017e0ba05c02c01520a40500238110028), (587,0x3cc16a0a40508264068019), (589,0x1c90a083f81e60f005e82b00fc034), (590,0xb803c010007e03901c40d006603200b805a022009003c00c004), (591,0x6642820fe07983c017a0b905601f8068019), (593,0x5041fc0f307802f41700af056029014007e02080d003200e), (597,0x1990a083f81e60f005e82b014008e03f01a0082034014009403200e), (598,0xa083f81e60f005e82e01580a004a82380fc04101a00a403200e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x24f0131807ac011e0327020b8091c05f20055006e8099c02fa0259002d8077c03f2031b024d8075c08f2042101038083c01ea00c5004680e8c073e013d01e6806240966025500378130c034601c50100806a4038e026502628131c049a040d00684131e073a039501af80dec0276037300b080f4c02b201448262c0e740732039501cb807dc036a00f101af80dec03f6037301e780f4c028904c380fa80964042603a5010680e440726022501308069c024200bf01fa80ecc077601f1012d80994082603b500d980f1c041504c1824f8105c048e031b024d8098c08f20421012780be403d6020701298083c018a008f004480e94041a039f00ed8058c03a601350094800cc03aa04b1010980964095e030f025f80c1406120249012f80f34077601a500fa8089404c2012101fa80ecc04b60265020980ed4036603c70105412fe061e008f01298105c048e0263023c80e7c074a01db00b1804a40112024f017c807ac063601d30019812c40726002f01a480b1c03aa01f3009980c9c084200f5006280e740496028b01ca8090c04f603d9013f80a0c050e028d014880a540532029d015080a94055203a7015680ac4056a039901cd80ba4076202e7017280b8c05c203cb01d180e44071e03970128812ec00b201f9006e8036c04ce02d300bc8071405ae0257010080b44004602cd0124804f4079a01f50259812d4007204bd0130802fc016200a5015c80afc057602c4825ec0804061e026301938090c049601fd00d28071c04be0265018180344093a00f10073412ee0112041701238093c05f201eb018d8094c073e03a500ed8058c03a6003300ea811e4025203a300ef812e407b6024900118095c02e904b9818580c3c011e0253020b8091c04c6047901cf80e9403b60163009480224049e02f900f580c6c03a60033025880964005e01f30099804d4064e0421007a8021c010a04b701248008c006a03dd012b8097c02f2018301c38099c04aa00b3008d80fbc00de026100d5807dc004201cd020980412096f01ed01278014c04b203930123807ac011202f9018d800bc0066034901638075403e601db007a8024c010e039d012580a2c072a0243013d80f6404fe0283014380a3405220295014c80a74054202a5015480e9c055a02b1015a80ba4076202e7017280b8c05c201fd01cd80e3c072e03cd00c38062404ae0181012a8014400ea006f016e80b7c096604b5001c800ec05a6041f015d80ae4067a00b10010809840356000b010081014083904b581268121c06f504b380fa80e440726038b01c38069a096301d5012780c9c05f201eb00be805dc04ce0257006e8008c00b202490025804f407f104af80448105c048e024f017c807ac06360253024f80e7c074a01db00b18074c006601d5023c8049402520133009a8098c064e0421004880e7407320395025180944095a024d0255807dc0906015100aa8096c06da037100ee8065c06ba03af00a48073c07d601ed00328018403be00e900918097c0331) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x247018d8081403d600890017800540182001300088074c0062025301d280e7c049e042102688137409b60263024f8134c02c601da826ec078c0646032501908093404b2016f00bb80ddc032a025701fc8008a09b7024f00fa8075404060417012380c6c04a6008f004680214073a039501d280e7c040a031700e8800dc0492037501eb80f3407a6012d009580dcc02c6038301be8076c049a004901288016c00b904d981318093c011e008d018a80ccc06560055012d8097c03f203b5020880eec078e01bf010580e0a09af03a301cf807cc0166026700e2806da09ab0203018d80314011202050017802f4002904d381308093c082e0247017c8080c0636025300628023c011203a301cf8081403d60327019b8015403f200dd0133805f4038a025900f980484005e00bd000a4134604c2024f020b8091c05f20203018d8108404a6008f00428081403d601ef01b580dbc071a038701c48130404c6049f012f8096c064e02f3002a80c5c01ba030701848099c0492025100be8132c04b204cd00904133e0426021100c94133604b60261019b8031401420085017980fd40152012f018b8028c0906009e8265c023c049e026301938105c048e02f900f58016c04a60055006e8099c02f2025700278037c03f2031b023c81084018a008901218092c03fa03a301cf80c3c099201d501fd80d8c0066003101b280014002a000700f980674038a038b01c38080404c2025f005f802b4060600b901e14132604a6) (ReplayFast.packedGroup 3 0x139e04c20417012980e3c072602050101807bc06620333019b80cac04ba025b01318097c06c204e500bf8050406ce01b901bf80ee4092e037300ce80704033d04e5820b8091c03d6008901888080c06360261019880974066e0263026b800bc03a601ef018a8094c011e024f02718084c0422016500bb8063c07fe018d012b8076c088a005500df807e209c7020301028105c048e0089018880c6c04c20331012e80cdc04c604d700178004c03a6032b012f80eec0666025b01da8086c03de022501038094c041e03a5010680e7c09b203c700ed8082c02c6016e8270c05ec02fe025901338047209bf026100628080c082e))))
def a2 : List (Nat × Nat) := [(601,0xfe079837c1a20cd), (608,0x1990a083f81e60f005e82b014008e03f00d004a019), (609,0xe406d033816007f03cc1c00df066830017007e0388140040019), (611,0x1e60e806c034019a0bd05c02d415e0a9050026412c08e), (612,0x2820fe07983c017a0b805782b014009f04d025811c07e02800d0048019), (615,0x7042020bd), (616,0x33214107f03cc1c00d105e82b00fc034), (617,0xcc85042000fe079838017a0ac03f01c4068024), (618,0x6642820e004e02000c205c02800f003a00c), (619,0x10007f03cc1e20cd03f01840ba01d), (621,0x6642820fe07983c41a00cd05602500fc05f02800f0070034018006c018008), (622,0x4001fc0f305e82d413207e01880b403a01b), (623,0x1990a084001fc0f307002f415807e02e014006800c), (624,0x7f03cc17a0b505682040fc061), (627,0x33214108003f81e60e005e81f80a2034)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s3 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  exact h3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newAll : ∀ j : Fin 26, wantedMask j.val=get4 s3 (outRef j.val/2) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6Fresh]
  decide +kernel

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have ne : wantedMask i=get4 s3 (outRef i/2) := newAll ⟨i,hi⟩
  rw [ne]
  exact good _
