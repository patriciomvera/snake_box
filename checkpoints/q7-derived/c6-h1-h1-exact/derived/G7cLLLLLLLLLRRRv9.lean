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
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0x4f2004ef004b9004b0004ad004a70049b00410003f5003bf003bd00397003610032800326003250032400323003220032100320002df002db002d8002d6002d500277002760027400251001d8001d7001bc001b9001b700197001900018d001840017f0017e0014c0014b00149001410013a00131001160011500114000fa000f8000f7000f5000c6000bf000b1000b0000ae0009f0008b000870007200070 else 0x944009430093b009290091b00918009160091400907008f2008ef008ed008a7008a00089e008990089600893008900088f00887008750087200864008240081a007e5007e100784007720076e0074f007420072c0071b00719006d1006cf006a50069600683006820061700615006130060f005d8005d6005cd005c9005690055b0055800557005560055500518005160050300501004fc004f8004f7004f5) else (if page < 3 then 0xbd100bc800bc200bbc00bb500bac00b9f00b9700b8200b7a00b7900b3b00b3900b3800b3500b3400b2d00b1300b1100b0d00b0a00b0800b0700afc00af900af700ae200adb00ad500ad200ad100a9b00a8100a7800a6c00a5d00a5c00a4b00a4500a4200a3900a3400a2f00a2d00a2900a2700a2300a1a00a0d00a08009fa009f8009ed009e4009e2009cb009c6009ba009b10098900986009700095500949 else 0xd6800d6500d6400d6200d6100d6000d5e00d5d00d5c00d5b00d5700d5600d5500d5300d5000d4f00d4d00d4a00d4900d4800d4700d4600d4400d4300d4200d4100d4000d3f00d3c00d3b00d3a00d3900d3700d3600d3300d3200d3000d2f00d2e00d2b00d2800d2500d2300d2200ced00ce200cc000c7200c7100c6f00c6e00c5d00c5700c4b00c4300c2f00c2d00c1800c1000be000bde00bdc00bdb00bda)) else (if page < 6 then (if page < 5 then 0x17620176001758017570174f0174d01745017440173c0173b01735017330172f0172901728017200171f0171801717017130170e0170c01709017050170201700016ff0159b0159901592015890157b015670154c01529014fd014c70148601439013df01377012fc012100116900fdd00dd900dcc00dc200dc100d9800d7e00d7a00d7700d7600d7500d7400d7300d7100d7000d6f00d6e00d6d00d6a00d69 else 0x187b01879018770187601875018740186301861018600185f0185e0185a0185001bde0184701844018410183d01839018380183601831018300182e0182d0182a01827018220181c0181b017f5017f1017ec017e6017df017d7017cf017cb017c4017c2017c0017bb017b7017b5017b0017ae017aa017a5017a4017a2017a00179c0179a0179701791017900178901788017810178001773017720176b01769) else (if page < 7 then 0x1bfe01b48019b101bfb0199e0199701bfa01a8c01be50198e01be201be101a8601a8501a8401a8301a8101a7f01a7d01a7b01a7901a7701a7501a730194a019480194601943019300192e0192d0192b0192901928019270192601925019230191c0191a019120190f0190e0190b0190a01908019060190201901018fe018fb018f4018ed018ea018e6018e5018e4018dd018d3018cc0189c018970187d0187c else (if page < 8 then 0x1c6f01c6b01c6801c6701c6601c6501c5701c5601c6201c5501c6001c3301c2e01c2901a5901af301af201ae901c2701c4601bc401add01a5501a5301bba01b1c01c2101ad301c1e01ace01c1801c1701aca01ac901ac801c4101bac01baa01c4001a4a01c1301a4701ba401aba01ab901b9b01b9a01a4301b9801ab701ab401c3f01b9401b8a01b8501a1401c0a019ed01c0601b58019db019c8019b7019b6 else 0x1c8501c8401c9301c8301c9201c8201c7c01c9101c9001c7b01c8f01c8e01c8d01c8c01c8b01c8a01c8901c7d01c8801c8101c8701c7a01c8601c70))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := 0x14cc298852f0a5a14ac29385190a2613fc27d84f709de137c26c84d1099a130425b84b1093a1264247848508f611e4236845908ae11442208439086a130c290851f0996118c2238465
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0x9c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027 else 0x9c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027) else (if page < 3 then 0x9c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027 else (if page < 4 then 0x9c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027 else 0x9c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027))) else (if page < 8 then (if page < 6 then 0x9c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027 else (if page < 7 then 0x9c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027 else 0x9c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027)) else (if page < 9 then 0x9c027003c00e009c027009c027009c00d009c027009c0000008027009c027009c00c002c027009c00a009c027009c0270004027009c009009c027009c008009c007009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027009c027 else (if page < 10 then 0x7802700740270070027009c027006c027009c027009c027009c0270068027009c019009c027009c018009c017000c027009c0270018016009c027009c0270054027009c014009c027009c027009c027009c027009c013009c012009c027009c0270044027009c027009c010009c027 else 0x98025009002300880270084027009c0050010027009c020009c027007c027009c027009c027009c027009c027))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 4 then (if page < 2 then (if page < 1 then (0x7d02e816c03b840ba05b00ef90308164033e40b205700ce102c815c033570a0d581ac07602f01600ae04600b5f028813c0979a06d02e81372c0d604f025e5816c09e04bc903481440938e057027811e82137a084be8212da084a68211fa0847682119a08447f01d80dc03f0407e02f00fc101f80dc05f0407e03b00fc101f80ec05fe407202900cf902080e40330407202900ccd816c07601f00e006e02600b4b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b015803c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240064a815406a01d00b80560220057602d015802fb01780b40572803400e006002901300900112805401a007003001480980112805401a00700300148090011b80a404e007ce02f014809f701780a404f25081c9014806401a00b004a0220025a02901280163c09e01f008003e01a00b003a3c09e02f008003e01a00b003a3c09e02f00f804001f00d005a3809c01e008003a01a00a00323809c02e00f004001d00d00523809c02e00f004001d00d00323809c02e00f004001d00a0033b00f80740371802c00e004001900b00500113205900c80566407201900acc806402a0099900c805c02b5c06e01900bee01f00c805ea8074032015e806402a005,0xec70e990e6b0e3d0e0f0de10dcb0d670d390d0a0cdb0cac0c7d0c4e0c380c220c0c0bf60be00bca0bb40b9e0b710b430b150ae70ab90a8b0a5d0a2f09cb09670903089f083b07d707730746071906b5065105ed05c005920565054f04eb04be045a03f60392032e02ca0266020201d501710142011300e400b50087005a002c0000) else (0x1d00b805802a414c0880147402e01600a90520220051d20a905280a7a41520a7052db82bc14e087b7054829c10f5e0a9053821ef416a0ad052da82a414a085de050027c134096047007b7817c0a004f825811c01edf05f827c11fb00b8050026412c0940446c82e4132019b904c8224033b209904a80666412a08900cd0826412a019d904c825c0337209904b80666412e09500cdb826412e0879f04c825c10f6a09904a82171814c096047022010e006c405202501180880428012040fa061020c081f40f2061be8506f80fc04001f40e806c02e00f3e81d40da05dbd84aef40fa03f01ec0e406a02d00eaf2141bc03e010007903b01d00b0038bc03e010007903b01a00b0038f207702b80dfc81dc0ce057fa07903a8196e2141b803c010007103701a00a0030b803c010007103601a00a0030fa07103680b7881b40ca02dfa0710368197881b40d602df206902480a7c81c40d2029f206903380a7c81c40d2067b08506c008003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b805802800830817c0ae01fc205f02b813eba103ae03700f806002e81680a804cfa05d0268077e81840ba01dc205d0268077081740aa01d,0xea50e4f0df90dca0d9b0d6c0d3d0d0e0cdf0cb00c5a0c040bd50b7f0b500b210af20ac30a940a650a360a0709d809a9097a092408ce089f0870085a07f607c807b2074e073806d406700642061405e605d0056c050804da04ac047e0450042203f403c603980382031e02ba025601f2018e01600132011c00b8008a005c002e0000)) else (if page < 3 then (0x10107083740c301070837c0c301070837c1b3c20df06e8367f81be0da06b033813c05ee106f833c13ff80dd06d035019809c02e7e83841ba0cd8083e41c20d9f90708364133c20d90648267781a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04edf067823c09fde0df067813fbc1be0cf063f603701a00cd0650230099d80dc068033418808c02676837419a08ded066831411bba0cd0628237b41ba0cd062ee833419608dcd065831411bba0cd06583173419608b025e7833419608bd8068032418c0c40440123a01b00d00648318110048e806c03401920c404401233c1920c7043e6832418a08580030417c0b80580280081820bd05881070417e0bd020c041820bf05edf82ec15e09fc105f82bc13f820bf05b82bff01800bd05d02b013803cfd05e82d415bfa0c105e82d70417a0b5056fe82f41760b5bd05d82d415b820bd05d82d7e817c0bb05902a813403abd05d82ac1377e0bd05d826fe41720b504cdc82d4152099b905b82d4133ec0b805b82c814c09601b7b02f816e0b2053025806d820bd05c82d7d01700b50590290128034bd05a829412b7a0b905a8256f81600af055029811c02eee05f02c015e0aa04700bbb01600ad055029011802cea05d02b81560a204500aba01700b00548298148088,0xef90ec90e990e690e3a0de40db50d5f0d300d000cd10ca20c4c0bf60ba00b710b420b130abd0a670a380a0909da09ab097c094d091e08ef08c0086a081407be078f0760070906da06ab067b064c061d05ee05980569053a050b04dc04ad047e042803f903ca039b036c033d02e702910262020c01dd01ae0158010200ac00560000) else (0xe083036a034d982cb520a8d480a33a09ccc826332018808207f40fbe6073ef037f681b7a40d3be05fdd02eec8167440a37e03fbd01edd80eee407362031af017d680b6ac0574e027a5012cf807e6c0372e0179500ac7803e3401b0e00785002c041fc0fc07c03c01800808083f81f80f807003001010107f03f01e00e00600202020f10708306020f90788386020fd0788386020fd07c8386020fd07c83c6000fd07d03d01d80dc03e4041fa0ed05ec001f20f607a0360170078f107703b01d00d005801c2000f107703b01a00b00384001e20ec07403401600708083c41620718083c41de0718083c41de0e9fe07783a81cc0ce05701bbc41de0cf057f883b419a0adfd07883b419b0107c83c41d3e20e906482a6000e106f03701b00d00507083781b80d806802800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060,0xa580a420a2c0a160a0009ea09d409be09a80992097d09680953093e0929091408ff08ea08d508c008ab08960881086c08570842082d0818080307ee07d907c407af079a07850770075b070406ad0656062605f605c605960566050f04df0488043203db03840354032402f4029e026f0240021101e101b2015b010500ae00570000))) else (if page < 6 then (if page < 5 then (0x31a188719187f1018370f182f0617e70517defc1796fb178ef21746f1173ee816ec447738b72223888144022b745a7b705a5b4c593b48591b2457fb2057dafc569109c240920095682aad5429f882e0a045002a9f14ae950816040420013f81f80f303f01f3f81f00f303f01e3f81e60f003f01c3f81e60e003f0183f81e60ce03f013bf81e60cc03f0133f81e60c803f0123f81e60c003f0103f81e60ba03f00ebf81e60b603f00dbf81e60b403f00d3f81e60ae03f00bbf81e60ac03f00b3f81e60a803f00a3f81e607e011ff03cc13c07e00f7f03cc13807e00e7f03cc0fc013f107082640e206100cf883241320710248067e418a09903c8114033e20c504c81c408a019c9054826409202900cf803941c80e207003641a80ce0667f20f8f881c3c20e0f081839e0cee7813b9a04ce5832b9604ae4832392048e283138a044,0xa0609ee09d609be09a6098e0976095e0946092e091608f108cc08a808900878086008480830081807f307cf07b70792076e0756073e071a06de06a20666062a05ee05b20576053a04fe04c20486044a040e03d203a30367032b02fc02b3026a022101d8018f011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x6102881270814409bc40a204fc2051027d102781268813c09bc408203182031014f101880b6080c405b880b4053880bc05b080740331002800c004000e0060022880c688026880368803fc01b3c05e00fbc03e00fbc01e00bf803c0173403a00db403a00de803400bd006802eb007802e48064013480640133f03f80fde48effdf8ed7da8eafd58e87d08e5a26b9a81d406ae58717133ccc0e603371838189978b1c044cb3203900c9c08ddfc00ddbbb8db225bdd86d712dcb40da02d6d8361895f6c1b176b1b0e5606b015b621abc4abb08d5a2559501a8054d5c69bd58699d34687d30685d0c673d08671cb8649cb4647c90635c8c633,0x7bb079a077907580737071606f506d406b30692067106510631061105ba05a60592057e056a05590538051804f804d904b804980479045a043a041903f903d503bd03a5038d03750350032c030702e302be02990275025d0245022001fb01d701b2019a0182015e0139011400f000d800c000a80090007800600048003000180000)) else (if page < 7 then (0x88014008202900c8038019d40ba05702ac14408ae5833c19bc80ac0540294144084e283341936007002000f206102f0140033e4c4ff44092045021810902011004801400600271409a049ce465dce065bf3059fd83cfdc1e7ea0f3f3051f983afcc1cfe60e5f3049f9836fcc1afe60d5f10708347841a20c9e10688337841a20cfe406a032018a084022788304163e20b1054f882c415b620ad054f882c415f820b1057d882bc153620af056f082841334209f04ce802c014008e0460222c411ba208fb1047c782373c15e08faf04f823ebc11e0879f047822f3415a08dcd04682173411a08bab047822ea41320899904482171c14e087c704b821e9c12e087c505282162c10bec0d602bbe05d02df702f815f881840a3c40a2049,0x8d808810838081507cc07a90745072d06f106a70684066c0654063f062a0615060005eb05d605c105ac05970582056d05580536051404f204d0048704650443042103ff03dd03bb039903770355033302ea02d502c002ab0296027402520230020e01ec01ca01a8018601640142012000fe00dc00ba00a500840063004200210000) else (if page < 8 then (0x5e01fc0f807982000fc07403401600714107f03cc13a07e01a7c038019c0a083f81f00f306803341500a504c82140fc07d02080e0068030f007103801b40d906a03380f904c81e7e01cc0e2070036819c09403f81f00f306803341880a804c822010c07e01c00c00492807f03cc15007e03c81240700300120067f81e60e806c02e00fc078f307882c414a084fe079830414009a04701f806e02e00c805ff81e60ef0478212500fe07982a00fc06801c00c0048019a082a00fa07903280f007003001680a6500fe07982fc15009f04c81f80d003801800bc05a0290047f03cc1dc0b0056029811c08a03f00ba000f106802c00de06df305d027013608af306082fc0fc02e00f7983c01900a803c81a6e00fe07983c015c08003881bc0d004f01878027010007d03881a00a004d02080f004001d00a5801c008003081780a00490100067cc19e08f04271419a0859402a00d004101c00a404c0088003e41e60f107083701600a705002380c1fc0f305b010407e03b88013c092041018007c03200cfe07e03cc102079020c001e60f107703841b80b0053828011c060f305d02b015608afc07803901c40d903c4152099038f803901c40e006c83500f104c81c7e01e60e906402a3cc1e20ef06f82bc13de60af0478213c01ce08003841bc0d80680283a815c0ac05582881151e02f010406e02000f806401d10028013c08203000f80300117c0a004f826812c08eaf8213de04f82681320960476f028013e09a04c823810f4409f049023c1099a0a2049023410d7c07e02000fa07a03a01b003b2805401e40e203801480980332805401e40e20380148098011880a404a0230110085ad051024811a086fe07982780c205f027f883bc1cc0e406f835819c0af051027bb81d40b005782b014c0a2047022805d9907603841b80d00668310118061de065828013e09c04b024811c01ee5813c09bd08e320ea0734001e20ee076023c0e1e00e507203881c00da06c835019c8003841b80c905002640c11e02f00f804001f00b003a000f907b03d01b00c104c81e3901680ac05401100480140060027202b015007602200e806c00c004,0x186f17f117a716b416361529149e1448140c1382134612c8124a118b110e10c41088103f0ff60f6b0ec70e560e270e040da00d150ccc0c680c1f0b940b580ae70a760a3a09f109c2095e091508b1084d080407ec07a3074d071106d50671060d05a90560052404db045e03e10370030002dd02ab026101f00199014200de006f0000) else (0x1990a084001fc0f307002f40fc05101a7f03cc17a0b505682040fc061cc85042000fe079838017a0ac03f01700a00340064001fc0f305e82d413207e01880b403a01bcc85041fc0f3078834019a0ac04a01f80be05001e00e006803000d80300110007f03cc1e20cd03f01840ba01dcc85041c009c04001840b805001e0074019990a084001fc0f307002f415807e03880d0049990a083f81e60e006882f415807e01a7042020bda083f81e60f005e82e015e0ac050027c13409604701f80a00340120067cc1d00d8068033417a0b805a82bc1520a004c825811dc80da06702c00fe07983801be0cd06002e00fc0710280080033990a083f81e60f005e82b014008e03f00d004a019a083f81e60f005e82e015e0ac05202800fc04101a006401d990a083f81e60f005e82e415807e01a00679214107f03cc1e00bd05601f8069e60b5052028413203400cff03cc1a00cd06002fc1740b805802a41480a00470220051fc0f306c02e00fc0710348126820fe07982a814807e03e81b00c805b01e00d003200c8e02700fa05501e007403200c9703f81e60f107781f80dc051024810407602da083f81e60cc05e82b00fc034,0xd850d070ca40bff0b740a810a10098508ed086f084c076606b505e90544048503fa0389033302750212016000fc00640000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<536 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6Right) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6Tail) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedAll : ∀ j : Fin 536, refAt j.val<7316 ∧ rawSeed j.val=rootMask (refAt j.val) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<536) : refAt i<7316 ∧ rawSeed i=rootMask (refAt i) := by
  exact seedAll ⟨i,hi⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (h : ∀ j<7316, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<536) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7316, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<536
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35d016180dcc058202bf015e80aec071e035301b380d8406b201f301228103c082204170087807240076003f0054800d4055a0233015880aac054e02a1014d801dc0126008f0046808ac0482033301928121402ba015b01c980524061a00d301b8412160666035f01ab80e9c063603ab01f04120e046a03fd01148076408d2023101678120403de0423004280924024e023900958100403e202e700fa807f40136005b01af80d5c03e601c100858035c01ba00d1000d8004c045603a9021a8078c07ae037501028091c082e01a901224120607fa02290234808c4059e0401011a8018406ca036701b0807cc03e201d9021580784010a04250124809140822012700d380bbc0842023900f380724007a040d0087800d4082a00d1011980eea08ff03fd0114811a4046202cf0200807c405ce005b00ec811d408ee047d000b80214084a02490122811e405dd047d8234811dc0802034b00f980cd407fa0229011880b3c03e202e7011a8026c00b6005700ec810a408f20249004280054001e000b000680b94037e047b004c811ac084e0414823dc0d8406c600cb0064808ec048e016d01c2411e607fa0229011880b3c08020235003080d9406ce036100f88076403da017100d38079c031e003b020880724021d0477820080d2c03e6033501fe808a4046202cf00f880b9c046a0061002d80d9406c201d900e08038401a20015000d80784010a04250214806240492044700d38105403ce003a823ac07cc066a03fd0114811a4046202cf0200807c405ce0235002d80d7c06ae036701b08076403de017f00be811b408de024900958049c034a01ad00d5808ec0472024502088091c0092047300878070401ae00d1000d810d4002603a90115411ce03e20247003d808a4046202cf0173802f400c2005b01af808b404ce035701138095c075e025b012f8098c04d2026d0138809d404f2027d014080a1406d20289014680a4406b6035d016180dcc058202bf015e80aec071e035301a880d5406b201c9001d800fc015200a5001a80ab4056e0233015880ae405560471000b8020400fa0295015180a5c054e029d015080a94053602a9015780ad4056600b5004e802e208e3034b00f980cd406be035701ac807140026022b019280eac074e0395019880c34067203788237c11a40462046d00f781004069601f3019a80ff4045202cf00f880b9c0136005b002b80764010a0015000b80704001e000b000680264084e02e50235806fc0829046d817780bb4048a023b00d8411ae07fa0229011880b3c00c20427001d809140155046980f880ff4045202e7011a8026c00b6035f01ab80d9c06c201f300ec804a4024a012d0078808e40492040d02278118c08c2008502328119c08be010f00e08035c01a200190009810d4045603a88233c07bc03e601f100d9806d40122018d008d8077c00f603f28232c07bc03c6017d004a4118e06ce036100f9807c401be00e30087411860486044f011a803c4025a0125009480d9c06c201f300f88076408be010f00708116a08bf01ef011a807cc03e2040d0124808e4047601cf01fe808a405ce005d002b80d7c06ba01d5008d80464022e00d90123806dc045e023701e680d3c0682045d00df80ca406fe02d1011f80644020a01cd018c8040c064a022b0009800840009045d811b807c4045202e7003a8019400b6022d00f580d7c06a6035700f980cc4037a039d018f8115c080a01bb011f800040012000f0043810e4002e01e3000980e04045600b700ba8011400e6024100e58019c019d045b81218113c03de023500f9807c401e2040d009680924024a02390094808ec07fa022901738017c00b601d900e08042c01ae00d102258114c00920457022c80cc4068204550122411660486022901af80d5c0752044701158061c002601e1000c4115e045201bd018f80054047e0086822ac0d9c06c6033f021b808bc046e03a3008a8072a08a702290173807bc089600b1002f80d9c06c6024701f9806bc03ca024501ec80bcc047e00af018f811440662033f019b808bc046602c5002380f4403960029008a808da08a3024501ea80eec048203da8227c08d403e601f10078810340252023b009680ff40452009b002f80d9c06c2036300ec810c4087a044300878070401c200df006b80344089a024700d14113604920229017380f240892033f02258060c088204468225c08a40696034f01a6808fc048a023d01ec81022089303c9002480924045202e701b380d8c045e044500c18111c08820341021b80914046e03a3008a8072a088f01e301af80d4c06ae035501ea80ea402ed0445811480d2c069e034d011f8091407ba03d88221c10f40426009b011a80ff40452043100f9807c401e2040d0094808ec03fe012d0092807d400be005d002b80d9c03f601d500858046c02320117007180394048e01f90117808dc086e043f01bf806fc0882034b01a480d34047e02410103808f406da0391010d4110606a2035500c080cc403c20173018f410fe039e02e701af80d7406ae01bd016d80b44047e034b00c080cc4030601e301da808ac07520325019080e7c06fa01530082410f60136023501fe808a4086201f300f8803c4081a012d01248049404720129011d8073c05ce005f002d8015c044e022d01a880d5403b2042d0042810cc03aa010b008d80464022e00d9007180394048e022f011b801ec05e202c5004c8078c086e04390196806fc065201890172805cc059a02cb021d809140322038d00ce80fb4077e039f009f410ee03e202c500588017c03e6022501d180284005a002f005680dbc014e00270012410e604520435000b806f405a20331011f80d2a086f022f01a080cdc048a023301d1800a2086b01c50009803b404550433811a807cc03e2040d01fe808a405ce009b002d80d7c06ae036701b080d8c021e01c100708035c01a2001900e28004c045603a900768078c0132007b01238068a0863012d0124807c405ce036101b1807cc0486042d00428024403be007b01238046c0345) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1bf019480dfc05ca015b00fb80b1c043e0205010080f02091703fd011a80d9c03f6035f01a880d6403e601f1024480cc402b6040d01868087c06f2020101a380f0c044602048244c078c04720229011880b3c03e202e7002e8016c044e022d00f580d7c06ae01f301d380c6c090a01bb011580e6c0026004f0047809040036016500008002406260383001080f9405a904878241811a40462023501fe808a403b202cf0240807bc084600850124804ac047602ed0093808e4034a035f01168099c06ae0227012b80ebc04b6025f0131809a404da0271013a809e404fa0281014280da40512028d014880d4401020295014b80d5400fa02a3004180784083e040100f880b9c03ea01fd004d8018406b6) (ReplayFast.packedGroup 2 0x124607fa0229011880b3c03e202e7011a8018400b602270116807ac06be035700f980ccc081a022b01cd80724061a0013004780904007e001b00a4800dc0002037101c1806ea091f032b00df80ca406fe02e500ad808bc058e023d009f8062c07da01a08246c08c405da03fd011480b3c03e202e7002b80d9c03f601f300cc8066c0916))))
def a0 : List (Nat × Nat) := [(538,0x1fc0f306f028012c08e03f00ec03a01b), (540,0x8e03f81e60e106f02c014009c04b023811007e02e00f0076020), (544,0x10007e03cc1c20d806802c015a0a004e0238110060), (547,0xfe079837c11e084), (552,0x5c01fc0f3078023c10808003f01bc0d0030), (555,0x4701fc0f3056827011a07e03e80f0040014), (556,0x4701fc0f306c034014009c04782100fc06001e00ec040014), (558,0x1990a083f81e60e106802d81600ad050027012c08e04401f80fa07901f00f0076038), (561,0x3320f305a8290112034), (562,0x5802020df03081700a0020), (564,0x1990a083f81e60bd05681f80a0034), (566,0x4041fc0f307081f806202d), (572,0x1990a084001fc0fd079838417a0ac04a01f8068030), (573,0x10007f03cc1c209904081f80fa061), (575,0x6642820fe079838417a08803f01840a0034), (576,0x66428210007f03cc1c00bd03f01840a0034), (577,0x6642820fe079838017a09503f01840a0034), (578,0xf306f033417409f04e026411c08d), (579,0x6642820fe07983c01c00bd03f01840a0034), (580,0xcc85041fc0f3077034019a0ba05802b013808e04681f80c205f02d015008203c), (582,0x7e03c01c00cc85042020fe07983c41d80dc06803341740ac04401f80e206102f81680a80500260104078034), (583,0x2200fe07983c41d80dc068033411e07e0380140098041018008003200c), (584,0x33214107f03cc19a0cb06282b014207e030817c0b405401e00ec068030)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f10024808cc039e04d50124807cc0486033502008134403ba02e3017080ff4045202e7002f8016c06be035d01ab80764097a033d019880e9c063604d7026d80e5c09b201cb007980e84045d04db81af80d5c03ba0243019a80cf4066203a7010980b7c0452035b01a980d6403260211012080bdc047a038900b58078402aa03b9000b8051c073201c50188804d4076104d9818d80cf406be035d01cb8067c078e0158826bc08cc067a01cf00ee80b8400c6005f00ec808e4025e03c5009c8041c021201e900e5803cc062604030117808f407a2016b00a28079209ab01f3012180cd4080204d100ee80b7403e203fd011480b9c046a005d00958049c02e2023b011c8134c035a024502088104c060202fb0086808f40482016b00c38039c03c6017500e1808ac0026001e8269c090c0802017100f980cd409a201dd0171807c408f20181007041346046a035f01ac807cc08d204cf018b80c5408c603788267c0ff404520469011880b3c080201f10173808d400b6005700f980764092a0243019a80d2c099201bf0266808bc099603bb0223808cc05d202e501638002c047a001500b580784030d04cd817580b1405c904cb806880d9c06c2011900778043a099304690200812540486034b00f980cd407fa0229011880b3c03e202e7011a8015c06be035700ec8129c02460127011d8092405da04bd025f81304035e04c7016c80b5c0482022b00ba8130c01a603a7012380cc40092019b02628085a098f034b00f980cd406be035700f880b9406fe02c70117808f40232034300c5805ac066200ff00a280e9c062504c5811a8049c04920123011d807fc069601f3019a80ff403ea035f01ab80d9c06c201f1016c80b5c0482022b00ba8130c01b200d700698043c074e033101a180fc407f504c381d6803ac023904c180f98090c066a01f1011480b9c00b60057025880b9405b202d70120808ac02ea018300c28036c03c203ad000b80712097f046900f98125404860335011a8129c024e024901188048c047602ed025e80ff4045202cf0200812d4035e04bb0123412f607fa0229011880b3c00c201f100ec80914082a00ab001d412ee0246023b00f8801240466034b00f980cd406be0357019e80cc4074e031b025c80b1c058a023d01178046401e6018b007f412e604660335002f8015c096e01cb007980c4c045e03d100f28028c047a016b00a2412de0466033d011880bb406be035d01cb8064c048203b30115804d401a6010901d88047a096b04950121808d406c2036300f9812cc048e011b00b68068a096701d9002d80ff404520469011880b3c092a04b10119808d4094e0123011d80bb4024e024900eb810040486034b00f980cd400c2035f01ab807c4079200490255800ec007a0415019e80cc4074e031d018d812ba096301f3012180cd403e20229017380b1c0016023d000a80e2403c104af80e6807240466035f01168099c06ae0227012b80ebc04b6025f0131809a404da0271013a809e404fa0281014280da40512028d014880d4400b603fd011480b3c03e20249020280a54052e02e7011a8031c00b2005701ad80d7405860373016080afc057a02bb01c780d4c06ce036301aa80d6403e602e5016480944095a00b301568101c056202a3015580a9c053e02a1014c80a6c05260079014780a2c06d602870141809fc04f602770139809bc04d6026501308097404b2025501298093c049a024b00008008c0022022f00e18001c023200f3011b80452095b01cd00f580d94018a03a5003f80c24017e00390060412ae046602ed012180d2c03e60335011480b3c00ae035f01ab807c403ce00ab012280cf4033e019d01988064c03ca03a70120812a4045603bd01e58060c047a016a8254c08cc067a01f3012180cd403e202290173802f400b601d9009a8034c076201c5008f8005c0036010900f08030c001e03cf01ff4129e08d20401024a8090c069601f3019a80ff40452023101678018406ca036100f880764047204a301988074c094a0233001a800fc007a041500f380d14025e01ed00b8806b4034d04a580e9807cc066a03fd0114808c4059e040100308017c06ca036100f880764067a033b019c80914082a023b0097808bc007601ed00b88011c03ce03eb00d380284035602468251c08e403e60495012180cd407fa02290234808c4059e040100f880b9c046a005b01af80d5c03b2032f01d380c6c078a0497024c8121401a604a100f0805c402f20015009780704022200e68250c11a4046201d901fe808a4059e0239019780d7c06ae040101d380c6c078a0495024b81264038e01f3012180cd407c200d301d881274090a0175012080d2c03e202e7011a8015c093602e5016c808cc07be012f024f8042c01c2018100d6810540835049f80f980cd403e2047900bd806b401ce0410824ec0bb405d2023b01ef4126e0486034b00f980cd403e202c70162808f4045e038900b580464026e00e7020580432093301f1011480b9c00ba005b00f9808ac0026001b00048007c003a02d700ed8015404660109011b803da092f035f01ab80e9c03760239012180d2c03e6033501fe808a4046202cf00f880b9c046a00bd00308016c00ae02270116807ac06ce036100f18121404560013000b8006c03c2030700e080004001e000b000180034030e018500b78039403de046d01238043c05ca01c90169800ec0706036f003780c14011600bb00448030a092b03fd0114811a4046202cf0200807c405ce0235004d8017400b600570113808b403d6035f01ab807cc03b2047f010a8107c090201ef020e8108c03c2008100428020c00fa024900958049c034a023b011c80bb40906048700d480864048e037500f181234091e0493019780e9c090a048900dd808ac0736001300278023c0482001b00c9800040012023301c18008405a9049380f1808c405da03fd011480b3c046a0061002b80d5c06ce036100f9807c402ba015b024880cc40686033d0117808cc06fe0035016b800fc0456039300e480364021d) (ReplayFast.packedGroup 3 0x24900f98090c066a021302008134403ba02e301fe807d4046a01fd002f80d9c03f6035f01ae80d5c03e204bd00d880cf404760331002480e9c063604e30102808f406ee016b02728053c02aa020b00c380e2c03f2011900798062c072e041901de8034a09cb033d01af80d74028e014301898065c072d04e3811980cf405c2035f01ae80bdc0482019301cb8072c01e6022f005180f4209c3023300e781354049201f3012180cd4080204d100ee80b8c05ba01f101fe808a405ce0235002e8137c097a04dd019e808ec066201110091804f40636023901f08076c07be013300988004c046e002101f74137e0486033501098077406a60355019380c9404220241017b808f402d603b900f1805da09bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36300f98090c066a04d50124813a4048e011b00b68068c035e0245025e80bec064e02408274c084c039e040101198134403ba02e301fe807d4046a01fd002f80d9c03f601f300f881384083a04e7019480eec064e032300dc8034407a604cb0120807e4045e02f5017b80bec07f2004b0106808f4042e013f006680fdc039104e7820e808cc09aa) (ReplayFast.packedGroup 0 0x275c073c046604d10171808d406c2))))
def a1 : List (Nat × Nat) := [(588,0x6642820fe07982c015409e04e023810e07e02f00f007600c), (590,0x3f81e60bf03f00c405a01e), (600,0x66423810007f03cc13807e03000f0018009), (603,0x4401fc0f307882f41760ac053028013208e045021c0fc05002080b8018008), (606,0x1990a083f81e60f005e82b014008e03f01f4068030), (608,0x66428210007f03cc1a009c04701f80c005001e00c005e00c), (609,0xde05e82ec14009f04c825811c01e), (613,0x1e60b5054826410a034), (614,0x88014005a029010006401c00c), (616,0xcc85041fc0f305e81f80a0034), (617,0x66428210007f03f41e60bd05601f80c0034), (620,0x4001e60f107703841a00cd05782b014008e04681c00c002e), (623,0x10007f03cc15e09904781f80c0051), (629,0x6642820fe07982f411007e03000d005c02d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x36301178028c0062051300e5800a406220237008b804520a2b02f70120807cc066a02e30170807c400d2016b00a08144c0232018b010e803fc01fa030f00868039a0a2701bb0117800c4039600290067808dc01a9051180e7807cc04860335026880b8c09fa0249025e813ec03a201dd016f80b74046a00630030807640a1e023b00888048c068a013d011c8076c006a003d002180f8a0a1f01cf00f98090c066a04d10171813f4049204bd01098100409f601d100ee80b8405be02dd00f880ff4045202e700fa8017c00b6036700fd80d9406be035d01a980d5403b2050b01a1804ec03f2022f00ff804bc008e01d7028680bdc040a023d01bb805ac0712021b00c1807840416020901bd8078c002e014d00a5805dc038a014301db8048403ca03e68286c07e4042603fd00fa808d403fa036700fd80d7c06c2035900f9807c404820501028280dec040e00e5007080e2c021e03d301bc4142e039e01f3012180cd409a202e3027e80924097a0401027d8077405be02dd01fe808d403b20331027f808e4024601ff0284808f405ee050702828091c02d9050980f98090c066a01d100ee80b7c05ba035d01ad805ac0712050100c18056405f6019f00f4805840329050781af80d5c03e60243019a80774066203a700dd8084c039e02e3016f80b7407fa01f5011a8018406ce01fb01b0807c4060202f7012080dec0a0202070281804640a0a00db00708043c0392003b00f38067c033a00f9007d8033c03ee015f010d80614040601548282c0904041e01f3012180cd4042601f1011480b9c00ba005b01dc8060403c6017500f0808ac002a0053000480e1a0a07020701b3807ec03e601f100fc8086c0402020301108055c077e019c8280c0904041e01f3012180cd4042601f1011480b9c00ba005b00b580e24077201e100f1805d4002a022b00048014c070d04ff80e78074400c60061001a80134007a004301f1413f603e60243019a8073c09f604d1017180b7c046a006100f880764024e04d3011c806b4006a0415001f413ee09a201dd011a807cc03e201d90119813d4046201290092804b401e20337011d808e40492040d0231813e4066204f7018f8090c047e02fc827cc0ca407760327006880e7c048202f5017b808fc047a013e827bc08d408c601f300f88103407fa022901738016c06ce036101988115c0382000d00878046c022e00d9012380f3408b904f5811a80d7c06b201f300e7813cc062e0315023180de209e701cf0200808cc09a201dd016f807c407fa02290173807d4046a009b002d80d9c03f6035f01ab807cc03b204eb017f80c0c05f20205011e8091404820377019e80dec064e01930276807bc083a04ef012480214002a000f027880854012e021b00f1807e402ce0165026580524028203708278c0d7c06ae033500be80cc402ca03a700a0413be06ee018f00d680684042a018b010d807e209db0245011e8134403ba035f01ab807cc085e019f019a805ac066203a700ab80504028d) (ReplayFast.packedGroup 4 0x405025e80a54052e029d028881074036201af011d8091c0092052901a1807e4045e03e90156814ac040a023d01bb80e2c0416020901bd8090400da006b015b80a8c057202a5015480abc056a02b300158027c07a1052b8117808d406ce036101b1807cc03e203f5005180724006201cb0014808dc022e011500878035a0a5301cf00f98090c066a04d10171813f4049204bd0288806c4047601f100d78091c0092041d01098100409f601dd01fe807d4046a01fd002f80d9c03f6035f01ab80cc4074e05230102808f406ee016b0293807e40716037b0120814920a4f011900c5805140626031100808039c021905258121808f402d60377010280d7c06ae03a7019a8084c03ba02e3017080d9c03f6035301b180d5403f2022f01c58082c0412015100a7801c4030e014700a1805dc0626031100f280f9c00620029011b8044a0a47035f01ab807cc04860335026880774066203a700d8808ec03e201af012380124083a0213027d80b8c05c202df016e80ff4045202e700fa808d403fa0063002f8017400b6036700fd80d8403b202f7012080dec0a2a0207028b804640a32051b006d80384021e01c9028e8147c0a4201f7007f80e2c032e020300b38053a0a4300a30019800a20a3f036701b1808dc0229051d81208074403960313007a80594046e01e90028801020a37033500c38078402a2001500b480704062200e6828cc0d9c06c601e300ba808ac00a603b501c3808dc03860115007a4145e06ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b9015280aa4055e02b50159800ac013e03d08298c090c03e6016b019580cd4039e01d100ee80b8c05be02dd00f8808a405ce005b01b280d7c06ba035301b380d540a02038900c180bec02c601e100f18111c048a001700bb80c2c09fe01c5007480edc047201208297c0b8c05c2023501b080d8c03e601f1018080bdc048a024101ea8132c045e004702958091c0236016d00d78068a0a5b01f3012180cd4042601cf0200813ec09a202e3017080b7c07fa022900fa807f400be005b01af808b404ce035701138095c075e025b012f8098c04d2026d0138809d404f2027d014080a1406d20289014680a4405860373016080afc057a02bb01b3807ec06ba035b01a880d5406b201f100ec813f40492) (ReplayFast.packedGroup 1 0xa67005f016180dcc058202bf015e80aec06ce01fb01ae80d6c06aa035900fc808bc071603e9010580824055a006d003580adc0546))))
def a2 : List (Nat × Nat) := [(631,0x7283901c00d9067033210107e83c41dc0d00668324160070), (635,0xcc85041fc0f307083401600ad05202380fc07d02080f0076034), (637,0xcc85041fc0f305e81f806802e), (639,0x14108003c41a00b002080f007603001780b401c00c), (649,0x4a01fc0f306302a013208e044021c0fc06801c00c005e008), (652,0x4781fc0f3070837c19e0b8054821c0fc041017808003200e), (655,0x3f81e60b805302580fc036), (656,0x25007902480e006e03001780a4048008), (659,0xf106c03401920bd05a82c01520a004c822010e048), (661,0x19909403f81e60a803f01e409203801a00c005e008), (662,0x6642820fe07982f411c08803f018006802d), (663,0xcc84a01fc0f3070823c0fc051024810406802f), (664,0x66428210007f03cc19209c04781f80c005102080f005e02d), (665,0xdae1e00e407103801b40ce05041fc0f305401f80fa079027810407803801800bc05a008)]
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
theorem newAll : ∀ j : Fin 39, wantedMask j.val=get4 s3 (outRef j.val/2) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have ne : wantedMask i=get4 s3 (outRef i/2) := newAll ⟨i,hi⟩
  rw [ne]
  exact good _
