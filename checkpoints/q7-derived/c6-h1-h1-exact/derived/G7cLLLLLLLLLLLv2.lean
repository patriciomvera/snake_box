import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x44000430004200041000400003f0003e0003d0003c0003b0003a000390003800037000340003200031000300002f0002e0002d0002c0002b0002a0002800027000260002500024000230002200021000200001e0001d0001c0001b0001a000190001800017000160001500014000130001200011000100000f0000e0000d0000c0000b0000a00009000080000700006000050000400003000020000100000 else (if page < 2 then 0x10100100000fc000fa000f7000f5000d7000d5000cf000cb000ca000c8000c6000bf000be000b9000b6000ae000a7000a5000a10008e0008b00089000880008700086000710006f0006e0006d0006c0006800067000660006500064000630006200061000600005f0005e0005d0005c0005b0005a00059000580005500054000530005200051000500004f0004e0004d0004b0004900048000470004600045 else 0x1ec001eb001ea001e9001e8001e7001e6001e5001e4001e3001e0001db001d8001d7001c5001c4001c3001c1001b9001b8001b7001a0001980019500194001930018f0018e0018d0018b00183001820017f00149001410013c00137001360013400133001300012f0012e0012d0012c00127001260012500124001230012200121001200011f0011e0011d0011c0011b0011a0011600115001140011300112)) else (if page < 4 then 0x31c0031b0031a003180031600314002e7002e6002e5002e4002e1002dd002dc002db002da002d9002d8002d7002d6002d5002c1002be002bd002bc002bb002ba002b9002b8002af0029f00299002760027400273002700026f0026e0026d0026a0026900267002660026400261002600025f0025d00254002510023a0022f0022e0022c00229002250021b001f7001f6001f5001f4001f3001ef001ee001ed else (if page < 5 then 0x44e0044d0044c0044b0044a004490044800447004460044500431004300042e003df003dd003ca003c9003c8003c7003c6003c5003ba003b9003b7003b4003b0003ae003ab003a8003a7003a60039d0039c00389003820036e0036d0036c0036b0036a003690035800357003550034500344003430034200341003400033f0033a0032e0032d0032c0032b0032a00328003260032500323003220032100320 else 0x55b005580055700556005550052600525005220051b0051a005190051100501004fc004fa004f8004f7004f6004dd004dc004db004da004d9004d8004d7004d6004d5004d4004ba004b9004b70049a004990049800497004960049500494004930049200491004800047f0047e0047d0047c0047b0047a00479004780047700474004630046200461004600045f0045e0045d0045c0045b0045a0045900458))) else (if page < 9 then (if page < 7 then 0x682006610064e00648006400063f0061f0061800617006160060d005fb005fa005f9005f8005f7005f6005f5005f4005f3005f2005da005d6005d5005b7005b6005b5005b4005b3005b2005b1005b0005af005ae0059d0059c0059b0059a00599005980059700596005950059400590005840057c0057b0057a005790057800577005760057500574005730057200571005700056c0056600562005600055f else (if page < 8 then 0x7df007dd007dc007db007da007d9007d8007d6007d4007c7007c1007b7007b6007b5007900078b0077700776007750077400773007720074600743007420073c0073a0073900737007330072d0072c0072a007280072600724007230071b0071a0071900718006ec006da006d1006d0006ce006cd006cc006c1006b5006b3006af006ad006aa006a7006a4006a3006a2006a10069d00696006880068400683 else 0x83c0083b0083a008390083800837008360083500834008330083200831008300082f0082e0082d0082c0082b0082a008290082800827008260082500824008230082200821008200081f0081e0081d0081c0081b0081a008190081800817008160081500814008130081200811008100080f0080e0080d0080c0080b0080a00809008080080700806007ec007e9007e8007e6007e5007e3007e2007e1007e0)) else (if page < 10 then 0x8f0008ef008dc008db008da008d6008d3008b9008b8008b6008b4008b1008a7008a6008a10089d0089900898008900088c0087f0087d0087c0087a008720086e0086b00862008600085f0085e0085d0085c0085b0085a008590085800857008560085500854008530085200851008500084f0084e0084d0084c0084b0084a008490084800847008460084500844008430084200841008400083f0083e0083d else (if page < 11 then 0x98d0098c0098b00989009870098600985009840097200971009700096f0096c0096b009650095c0095b00957009560095500951009480094700946009450094400943009320092f00929009250092200921009200091f0091d0091b0091a009180091600915009100090f0090e0090b0090400903009020090100900008fe008fd008fc008fb008fa008f9008f8008f7008f6008f5008f4008f3008f2008f1 else 0xa4700a4300a4200a4100a4000a3f00a3b00a3500a3200a3100a3000a2f00a2d00a2c00a2900a2600a2400a2300a2200a2000a1e00a1d00a1c00a1b00a1a00a0a009fe009fd009fb009f8009f7009f5009f2009f0009ef009ee009eb009e6009e5009e4009e3009ca009c8009c6009c5009c4009be009b3009ad009a00099c0099b0099a0099900998009970099600994009930099200991009900098f0098e)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0xb2c00b2900b2300b1600b1300b1200b1100b1000b0a00b0800afe00afc00af200af100af000aef00aee00aed00ae000ade00add00adc00adb00ad700ad500ad400ace00ac600ac500ac400abb00ab400ab200ab100ab000aaf00aae00aad00aa600aa400aa300aa200aa000a9d00a9800a9700a9600a9500a9400a9300a8b00a8500a8200a7f00a7e00a7d00a7900a7800a7700a6a00a6100a5d00a4b00a48 else (if page < 14 then 0xb8e00b8c00b8b00b8a00b8900b8800b8700b8600b8500b8400b8300b7e00b7b00b7a00b7900b7800b7600b7000b6f00b6c00b6a00b6900b6800b6700b6600b6500b6400b6300b6200b6100b6000b5e00b5d00b5c00b5b00b5a00b5900b5800b5700b5600b5500b5400b5300b5200b5100b5000b4f00b4e00b4d00b4c00b4b00b4a00b4800b4700b4600b4500b4400b4300b4200b4100b4000b3f00b3a00b39 else 0xc1600c1400c1100c1000c0f00c0e00c0700c0400c0300c0000bff00bfe00bfd00bfc00bfb00bfa00bf900bf800bf700bf600bf500bf400bf300bf200bf100bf000bef00bee00bed00bec00beb00bea00be900be800be700be600be500be400be300be200be100be000bde00bdc00bdb00bda00bbb00bb700bb600bb500bb400bb200baf00bae00bad00bac00bab00ba100b9f00b9d00b9c00b9900b9800b93)) else (if page < 16 then 0xd1f00d1d00d1b00d1a00d1900d1600d1500d1300d1200cec00ceb00ce900cd200ccf00cc600cc200cc100cc000cbe00cba00c9800c9400c8800c8500c8400c8200c7900c7800c7700c7600c7500c7300c7200c7100c7000c6f00c4700c4400c4300c4200c4000c3f00c3e00c3d00c3b00c3500c3300c2f00c2e00c2d00c2c00c2600c2500c2200c2100c2000c1f00c1e00c1d00c1c00c1b00c1a00c1900c17 else (if page < 17 then 0xd7300d7200d7100d7000d6f00d6e00d6d00d6c00d6b00d6a00d6900d6800d6700d6600d6500d6400d6300d6200d6100d6000d5f00d5e00d5d00d5c00d5b00d5a00d5900d5800d5700d5600d5500d5300d5000d4f00d4d00d4900d4800d4700d4500d4300d4200d4100d4000d3f00d3c00d3b00d3a00d3900d3600d3400d3300d3200d2b00d2a00d2900d2800d2700d2600d2500d2400d2300d2200d2100d20 else 0xe1600e1300e1200e0f00e0500df200ded00dec00deb00dea00de900de800de700de500de400de300de200de100ddb00dda00dd900dd700dd400dd100dd000dcd00dcb00dc900dc100dc000dba00db900db600db300db000daf00dad00dac00dab00da700d9d00d9c00d9100d9000d8f00d8900d8700d8400d8300d8200d8100d8000d7f00d7e00d7d00d7c00d7b00d7a00d7900d7800d7700d7600d7500d74))) else (if page < 21 then (if page < 19 then 0x10470103901038010190100b010050100400ff500fe300fcf00fcd00fb600faf00fa100f8d00f8b00f6f00f5900f4100f0300f0100ecf00ead00e6a00e6900e6800e6500e6400e6300e6100e5f00e5c00e5b00e5900e5600e5500e5400e5200e5000e4e00e4b00e4900e4600e4000e3d00e3c00e3800e3700e3600e3200e2f00e2e00e2d00e2c00e2b00e2a00e2800e2700e2600e2100e2000e1f00e1c00e1b else (if page < 20 then 0x12270121f012170121301212012100120e0120c011fa011f8011f5011f0011ed011e7011e6011e5011e4011e1011df011da011cf011c3011b7011b6011af011aa011a8011a50119c0119a0118a011850117a01169011670116501163011610114e011460113e0113d0113b0113301128011250111c011190110f0110301101010f2010f0010eb010e6010de010d7010d5010c2010b70109e010940108c01083 else 0x13e2013df013db013d4013c8013b5013b3013b1013ae013a90139e0139401392013850138301379013700136c0136b0136901367013640135a013590135601355013510134e013490134801346013450133d0133a013320132f0132b01326013230131d0131b0131a013160130f0130c0130401303012ed012eb012db012d7012cd01295012910128e012780126d012670126501260012510124b0124601241)) else (if page < 23 then (if page < 22 then 0x15250152301522015210151e0151d0151c015190151301511015100150f0150e0150c0150b01509015070150601503014fd014fb014f9014f1014e6014e2014da014d1014ce014cc014cb014c9014c7014c5014c3014b5014b3014ac014a40149b0149801491014860148401482014740146b014630145a0145701450014450143b014390143701435014250141e014160140d0140b01403013f9013f8013ec else 0x170101700016ff016fe016fd016fc016fa016f9016f5016f4016ee016ed016e5016e4016da016d9016cd016cc016c0016b9016b8016ab016aa0169d0169c0168f0168801687016790166a016690165a0164b0164a0163a0159c0159b015990159701595015930158c0158a01587015850158201581015800157d015770157001567015630154d0154c0154a015480153e0153c015310152c0152b0152a01529) else (if page < 24 then 0x17d6017cf017ce017cd017cc017ca017c4017c3017c1017bb017b9017b2017aa017a60179e01797017930178b017830177e0177d0177c0177a017790177601775017710176e0176d0176b017680176501764017620175e0175a01758017510174f0174801745017420173c01735017310172f0172901727017200171e017180171601713017110170f0170e0170c0170b017090170701706017050170301702 else 0x17f8017f7017f6017f4017f3017ef017ee017e9017e8017e2017e1017d9017d8017d7)))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x194e32946518ca1193e327464d8c99192e324c6488c8f191a322c6448c87190a320c6408c7f18fa31ec63c8c7718ea31cc6388c6d18d631a46338c6518c6318462f8c5d18b6316462b8c5518a631446278c4d189631246238c451886310461f8c3d187630e46178c2d185630a46138c251846308460f8c1d else 0x1a6234bc6968d2b1a52349c6918d211a3e347468d8d191a2e344c6888d0f1a1a342c6848d071a0a340467f8cfd19f633e467b8cf519e633c46778ced19d633a46738ce519c6338466f8cdd19b6336466b8cd519a633446678ccd199633146618cc1197e32f465d8cb9196e32d46598cb1195e32b46558ca9) else (if page < 3 then 0x1b6e36d46d98db11b5e36b46d58da91b4e36846cf8d9d1b3636646cb8d951b2636446c78d8d1b1636246c38d851b0636046bf8d7d1af635e46bb8d751ae635c46b78d6d1ad635a46b38d651ac635846af8d5d1ab635646ab8d551aa6353c6a68d4b1a92351c6a28d431a8234fc69e8d3b1a7234dc69a8d33 else 0x1c8e39147218e411c7e38f471d8e391c6e38d47198e311c5e38b47158e291c4e38947118e211c3e387470d8e191c2e38547098e111c1e38347058e091c0e38147018e011be637b46f58de91bce37946f18de11bbe37746ed8dd91bae37546e98dd11b9e37346e58dc91b8e37146e18dc11b7e36f46dd8db9)) else (if page < 6 then (if page < 5 then 0x1db23b5c76a8ed31da23b3c7668ecb1d923b1c7618ec11d7e3af475d8eb91d6e3ad47598eb11d4e3a947518ea11d3e3a7474d8e991d2e3a547458e891d0e3a147418e811cfe39f473d8e791cee39d47398e711cde39b47358e691cce39947318e611cbe397472d8e591cae39547298e511c9e39347258e49 else 0x1ef23ddc7ba8f731ee23dbc7b68f6b1ed23d9c7ac8f531ea23d3c7a68f4b1e923d1c7a28f431e823cfc79e8f3b1e723cdc79a8f331e623cbc7968f2b1e523c9c7928f231e423c7c78e8f1b1e323c5c78a8f071e023bfc77e8efb1df23bdc77a8ef31de23bbc7768eeb1dd23b9c7728ee31dc23b7c76e8edb) else (if page < 7 then 0x220643f487d90f921ee43c487190db21a6433c86590c7218a430485f90b5213e427484d9097211e422c844908320fa41c4835906320be416c82c905720a2412c80c90112012401c8028ffd1ff23fdc7f68fe51f423e7c7ce8f9b1f323e5c7ca8f931f223e3c7c68f8b1f123e1c7c28f831f023dfc7be8f7b else 0x2422483c902920323f647e48fa91f323e247bc8f691eb23d247948ef91d5239a472c8e391c5238246fc8dd91b5236646c48d791ad2352468c8d0919f233646648cb9195232646348c2918122f245d48b7916b22d2459c8b1915f22ba455c8aa9153229e45348a39145228244e4898912d2242447488a910b))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x26fe4de49bb936d26d24d9c9b2936126be4d549a9934f269a4d0499f933d266a4cc49929323263a4c6c98c931326224c3c98092fd25f24bd497392d725924b1c96292c325824aec95c92b525664aac95392a325424a54944927b24f249dc93a926324b649549289247248a48dc917922d244e488c90d9219 else 0x202e40547fd8ff31f523e9c7d28fa31eca3d8c7b08f5f1eba3d6c7ab8f551e263c447878f0d1e163c247828f031d5e3ab47558ea91d263a447478e8d1bfa37ec6fc8df71bea37c46f78d251a2a5554a529443286250b4a13940d280e4ffc9fc93f527ce4f2c9e393c327824ecc9d793ad274e4e349c39383) else (if page < 11 then 0x28da519ca32945f28b25144a27944b2892511ca22943528064fbc9f293e327be4f549de93b7276a4eac9d493a327424e6c9cb938126fa4cec994930725a24aa49529299252e492c91d92392452482c8fb917f229644f489a911f2226433485e90b921624294849907920ea41b4833906520ba414c80f901b else 0x21be435486890c9216e42cc85690a1212a42448439085210241fc83b906f20c24154809900f1fea3fbc7f58fe727d64fa49ed9359261a42a4827904d200250cc9cf939527124bfc94f923f23b245b488b90dd21ae426484690031fe254cca12938f26de4abc8b99143225e429c83495712ab6545ca5b94ad)) else (if page < 14 then (if page < 13 then 0x264e4c8498f9317262a4bcc96c92d3259e4b3496592bd256e4ab4941927f24e649c4935926724ca497c92e925924ae49349219235246648c490f921d242a484c906920923fe479c8f191d323a2473c8de91b7234e46948ce918f230e45f48b8916122b6452489f913b2222443c88690ef21da43a487390e5 else 0x204a408c810901d1faa3f4c7e88fcf1b463544663954f28aa4cbc93e90a32a7e54dca81949f28c65184a2d9453289a5104a1e942f28425024a0093fd27f64fdc9f993f127da4f849ee93d727a64f449e793cd27924efc9dc93b127224e2c9ba937326e24dac9b1935b26ae4d449a5934726864cdc996932b) else (if page < 15 then 0x28524e949a29285240247f48f091b921ea40347f195412956528ca46948528f251d4a389457287e507ca0e93c527764c2497592e925aa4afc940926924c249048ed9191231646248bb9137224e449487590e121b241cc8249047208a410c820903f207a40ec81c9037206a40cc818902f205a40ac8149027 else 0xabc95772aea55ccab295512a965524aa3950b2a0250eca1b9423261644a4857945d))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2) else (if page < 3 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else (if page < 4 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2))) else (if page < 7 then (if page < 6 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2) else (if page < 8 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else (if page < 9 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2) else (if page < 13 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else (if page < 14 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2))) else (if page < 18 then (if page < 16 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else (if page < 17 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2)) else (if page < 19 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else (if page < 20 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2) else (if page < 24 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else (if page < 25 then 0xb002b00a802900a002700980250f48024008c0220084020007c01e007401c006c01a0064018005c0160054014004c0120044010003c00e003400c002c00a0f483d20f483d20024008001c0060014004000c00200040000f483d20f483d20f483d20f483d20f483d20f483d20f483d2 else 0x1a4068019c0660194064018c0620184060017c05e017405c016c05a0164058015c0560154054014c0520144050013c3d20dd404e013404c012c04a0124048011c0460114044010c042010404000fc03e00f403c00ec03a00e403800dc3d200d803500d003300c803100c002f00b802d))) else (if page < 29 then (if page < 27 then 0x2940a4028c0a202840a0027c09e027409c026c09a0264098025c0960254094024c0920244090023c376023808d023008b02280890220087021808502100830208081020007f01f807d01f007b01e825801e407801dc07601d407401cc25701c807101c006f01b806d01b006b0f4806a else (if page < 28 then 0xf4825f097825d097025b036c25a09640da03640d8035c0d603540d4034c0d203440d0033c0ce03340cc032c0ca03240c8031c0c603140c4030c0c203040c002fc0be02f40bc02ec0ba02e40b802dc3d20ddc0b602d40b402cc0b202c40b002bc0ae02b40ac02ac0aa02a40a8029c0a6 else 0x46c11a0464118045c1160454114044c1120444110043c10e043410c042c10a0424108041c1060414104040c102040410003fc0fe03f40fc03ec0fa03e40f803dc0f603d40f403cc0f203c40f003bc0ee03b40ec03ac0ea03a40e8039c0e603940e4038c0e203840e0037c0de03740dc)) else (if page < 30 then 0x548151054014f053814d053014b05281490520147051814505101430508141050013f04f813d04f013b04e813904e013704d83d204d413404cc13204c413004bc12e04b412c099c266099426404ac12a04a4128049c1260494124048c122098c26209842600484120047c11e047411c else (if page < 31 then 0x608181060017f05f817d05f017b05e817905e017705d827709d827509d027309c817509c427005d017305c817105c016f05b816d05b016b05a816905a0167059816505901630588161058015f057815d057015b05681590560157055815509bc26e09b426c09ac26a055026909a0153 else 0xf4819809f419706582eb09f02cf0ba81950ba43d20ba01940ed43d20f483d20f483d20f4837b0de83790de03d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f4827b09e827909e01930648191064018f063818d063018b0628189062018706181850610183)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0xbc81a70f482880bc42870e481a60bc028606942c50a1428406902ef068c28306881a106802ee0a0819f0b842e006783910e4038f0e3838d0e3038b0e283890e203870e183850e103830e083810e0037f0df837d0a0437c0a0019d09fc27e0bb419c0bb03b60f4819b06681990b402df else 0xf481be06f41bc06ec3b70f481ba0c103030e543020c0430006e43940bfc2d406e03930b4c2fe06dc2fd06d828e06d42fc06d01b30f481b206c428d0f4828c0bec1b00be828b0f042f90f482e20b1828a0dc02f806bc1ae06b42d206b02f70a242f606ac2d106a81a90bd42f406a02f3) else (if page < 35 then 0xa5030e0f481d70e641d60b2430d07542d607501d307483d2074430c07401cf0c2c3d207381cd07303d2072c1ca0a4c30a07241c80b201c70c242920c201c60e602910f481c50b1c1c40f483c20e5c3960f481c30a401c20f483d20b541c10a3c3070c1830507003d20f483d206fc3d2 else (if page < 36 then 0xc6c3ba07ec1fa0a541f907e01f707d81f507d01f30c681f20c643b907c43d20e742d70f481f00c603170c581ef07b83d207b41ec0f481eb07a831507a43b80c501e8079c1e607941e40f481e30c4c31207881e10780311077c1de07741dc076c39c0c401da0e6c39a0c3c1d90f481d8 else 0xcc0371084020f083820d0cbc32e0f483d20cb43a00cb032b083039f0ca8329082c3280c9c20a0f482090f483260a683d208202070c9439e0b603d20a6429808183240c8c32208142040f48297080c3d208083d20c8432008042000f4831f0c781ff07f831d0a5831c0f481fd07f03bb))) else (if page < 40 then (if page < 38 then 0xb682240f482230f482220ce83d20f483d20e943a408843d20f483d20f483d20f4833908803a30ce029f0cdc3360cd421f087821d087021b0e8833408682190ccc218085c3d20b28332085829e085429d08502130b643d20f4829c0a6c2120f483d20f483d20f482110f483bc0cc43a1 else (if page < 39 then 0x8fc2a30f4823e08f434d0d3034b0b2c23c0d2823b08e82390d2423808dc3d20d202e40d1c23608d434608d02330d143d20d103bd0d0c23208c42300a883d20d0822f0f4822e0dc83410d002a10cfc22d08b033e0cf422b08a82290cf033b08a022708982e30f0c3a60a803d20f48225 else 0x9383600d7c24d0d7824c0d7435c0ac835b0b9c2e6092c2b10ac035a0abc3590b943d20d602ae0d5c3560d54354092835309243a809202470d482ad0e9c3510ab02ab091835009142440aa82a9090c3be0aa02a70b743d20a983d20a942dc0f4834f0b302420d382db09043d209002a4)) else (if page < 41 then 0xf483d20f483af0f483ae0f483ad0f482bf0f483d20af82bd0dac36a0af03c00da42bb0eb03730da02ba0ae43670ae02b70ad82b509503660eac3650f183d20f142b40b782530d902520f483bf09442cd0f103630ea83a90f483d20f483d20f483d20f482500f48362093c3d20acc361 else (if page < 42 then 0xf483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20f483d20b043d20f483d20f482c00ecc3d20f482550ec83d20db03d20f483d20f483d20f483d20f483b10f483d20f483b00f483d2 else 0x3d10f403cf0f382c40f483d20f483d20f483cd0f483d20f483d20b0c3d20f482560f483cc0dd03d20f2c3ca0f243d20f483b40dbc3d20f483d20db83d20b383d20f483d20f483d20f483d20f483d20f483d20f483d20b083d20f483d20f483d20f203d20f483d20db43c7))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3a01100680166804401a00bb402200d005f402200d005c2811404a015006801c00c005cb015802c0072c03600b001d601b005800e5803c016003ac01e00b001ec01e00b001cb006802c00758034016003d803401600391044804401324052011004c900c8044013480640220099201100480169008802400b9008802400b24022009003d2011004801f2011004801e3809c00e0038e017003800e700b801c0071c01e007001ce00f003800ee00f003800e3802400e0039c012007001dc012007001c501280140071402a005001ca015002800e2803400a0039401a005001d401a005001c500480140072802400a003a802400a0038b041802c0070e083003800e14106005001c08084022009002800c004001c1808c02600383011802c00706013005800e0c046007001c1804c00e00383005801c00706023002800e0c026005001c1802c00a003830038014007210e2c5a54a0a,0xa9e0a720a440a1709eb09870959092b08fe08d008a308770849081c07f007c1079307650738070a06dd06b106830656062a05fc05ce05a105730546051a04ec04bf049304650437040a03dc03af03830355032802fc02cd029e026f020b01dc01ad017e014f012000f100c2009300640035002d0028002000190011000a00020000) else (if page < 2 then (0x8e84663a111fa05d01e80763809c01e008003a01a00a00323809c02e00f004001d00d00323809c02e00f004001d00a003236103ba05b00e806e3409a02d00e803c01b009002bb00f806c0176c07601d00df601d00d802fb00f80740371802c00e004001900b00500111804c00e004001900b00500111804c016007002000c80500113203900c802664032015004cc80e40320179900c805c0136404201900bd701b807c02f5c06e01900bee01900b801eb807c032017dc03e01900bfc032017003ea01d00c8056980cc026003a601b009800e9805c026003a6015009800ec4122031008c400a0030010004401c00c004488144062011910288084023220310108046440a2011004c880c402200991010804401322051008803644062011006c8808402200d91008803401322051008803e44062011007c8808402200f91008803c013220110078036780bc02200f9e01f008803ef00f804401f3c02200f003de011007801fe011007801e7804401e00bbc02200f005fc02200f005c8823402200d9a02d00880366807402200db403a011006cd008803400b6804401a005,0xcec0cd60cc00c920c2e0bca0b660b500b220abe0a910a630a360a0909a5094108dd08ae087f0850082107f307c50797076a073c070f06e306b60688065a062c05fe05cf056b053c050d04de04af04800451042203f303c4039503660337030802d902aa027c024e022101f301c6019a016c013f011300e400b60088005b002d0000) else (0x7101880b40230406202d008e202d0148047880c405e011820310178047101780a4023880bc05a0119784b65e12997847e5e1119702b807c03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9684a65a11f9684765a1119602b00d803c01800b405400c9602b00d803c01680a804800c9602b00d803c01800b404800c95840e540aa03500e805802b011002b580bc05600bd603b01780afb01780ac017ac05e02d015de02d015802fb01780b40572908eca015003801800a404c0240044a015006801c00c00520260124a015006801c00c00520260046e02f014809e4a1039202900c802c0140094044004ca03501680975016809400b9406a029012ea0290128017501680a404b8c066023001e3015808c0078c04e023001e3012808c00784082021008e1010806402304042019008e101080740230404201d008c201d00c80470808403e0118202100f8046100f80640230807c03a0118f84763e1198f84463e10b8f027807c02000f806802c00e8f02780bc02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00e,0xd6b0d3d0d0f0ce20cb40c860c590c2c0c160c000bea0bd40b700b0c0aa80a920a7c0a660a5009ec09880924090e08aa087c084e082107f307c607990783071f06bb0657062a061405b005820555052704fa04cd049f04710443041503e703b9038b035d032f030202d402a60279024c02360220020a01f40190012c00c800640000))) else (if page < 4 then (0x50010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803001050018008002080f0070030010608204082031fe03f017807ff80fc06e01ffe03f01b80bff01b80bc03ff80ec05e01ffe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80bfe80f406a01dfa04101e8077e810407a02d8203d0168077e810407a0358203d01a8076080f406a02dfa03d01d8076080f40760359d02e80f403e01e00ec06402af603b019806fc8104072019820390148067c80e406a019f204101c80d6080e406a0198203901a80a7c80e406e019f204101c80de080e406e019f203901b80d7901b80d40330407203701acdc25b37094cdc23f3708ccd816c07601f00e006e0320134d816c07601f00e006e02600b4d425b3403a00f007003501900900293405a00f007003501900900293405a01d007803801a80c80293405a01d007803801a8090029d406a02500ada80e406a0259902c80e403a01b00cc044012b301d80dc0676603b01a80cecc06e035019f603701a80cf88104062011e20310148046080c4052011,0xdc70d630cff0c9b0c370bd30ba40b760b480b1a0aed0ac00a920a640a360a0809da09ac097e0950092208f408c60898086a083c080e07e007b20784072006f206c406960668063a060c05de05b005820554052604f904cb04b5049f04890473040f03ab0395033102cd0269020501d701a80144011500e600b7008a005c002e0000) else (if page < 5 then (0x710308144023c40a2049008e10288124023c40a204d008e102881340234409a049008f1028813c023840a204f008d102781240234409e04d008d3819c05e028013c09404600753819c06e028013c09404600753819c06e02f014009e0460075d026812c08b740a204d025d280d405a027013009604200552819406a02d013809804b02152819405a027013009604200552819406a027013009604200552819406a02d013009604200552819406a02d013809604200565813409600bcb03581340979605b026812f2c09e04d025d242834909bd2425b4908ed2423349088d2019006802c014009204600452019006802c014009204400469024811c0139204902381168c06602b0138090047021001a8c0c6033015809c048023810a8c0c602b0138090047021001a8c0c60330138090047021001a8c0c60330158090047021001a8c0c6033015809c047021001b1c09e049023cf024811c00f5c09e049023e48314092045a201900a804c0240114084004a203100c8054026012008a042a203100a804c0240114084004a203100c804c0240114084004a203100c80540240114084004a203100c80540260114084004c5026811400b8a04d02481166812408a005ca04d0248116a8134092045c6053021800e82137a084be8212da0847e8211da0846682111,0xf2b0efd0ecf0ea10e730e450e170de90dbb0d8d0d5f0cfb0c970c330c050bd70b730b0f0aab0a4709e3097f0950092108f208c308ad08970881086b0855083f07db07770749071a06b6065205ee058a052604c2049304650437040803a4034002dc0278021401b001810152012400f600c8009a0084006e00580042002c00160000) else (0xb002000c205e02e01600a0020b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020af03780c005f02d015809c01eaf03780fc06002f81680ac01efe05f027807ff81840be01fc205f027807ff81840be04fae854eb80dc03e01800ba05a02a0133e817409a01dba0550268077e81840ba01dc205d0268077e81840ba04df605b029806ed814c09601bf605b029812ef816c0a601bf605f02d814ef816c0a604bba05b029806fd81740b6053ba05b029812ef81740b6053f20590248067c81840b2019f206102c8127b815c0a6017ae053023805fb815c0a6047be057029805fb817c0ae053be057029811ec815c0a6017ee05902b814ec815c0a6047be05902b814fa81540a6015aa0530228057a81540a6045ba0550298057a81740aa053ba0550298116c81540a6015ea05902a814ec81540a6045ba05902a814ea6147a9840ea407202d01580a8053021004b4c0e6053009e9816c0a6013d3039816c0a7a6057029804f4c0e6057029e9816c0ae053d302a814c027a607302a814f4c0b6055029e9815c0aa053,0xd280cc40c600bfc0b980b340ad00a6c0a3e0a1009e209b4099e093a090c08de08b008820854082607f807ca079c076e0740071206e406b60688065a062c05fe05d005a205740546051804ea04bc048e04600432040403d603a8037a034c031e02f002c2029402660250023a01d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x17007802000e206c03401400616f0b1db81dc07e03801bc0d40660277f037813c05ffc0e206f017ff03881bc09f6c07601f00e006d0350130059c40da04d016fd03881b405bf40e206d026fd03881b40d7ac0c604b015fb035818c057ec0d6063025ef035818c057bc0d6063025fb03781ac0c7b40d6063015ed035818c097ec0da06b031ef03681ac0c76807401e00d20660320120051e40e2069014f903881a40939c0c6047013f7033818c04fdc0ce063023ef033818c04fbc0ce063023f7037819c0c7a40ce063013e9033818c08fdc0d2067031ef034819c0c7940c6045012f5032818c04bd40ca063022ed032818c04bb40ca063022f503681940c7a40ca063012e9032818c08bd40d2065031ed03481940c7630a9d8c24b63081f2838c0ca063b101c80d4066032018c084022e3039818c047c606b031808f8c0e606b031f1819c0c6023e3039819c0c7c606b033818f8c0ca063011f181cc0ca063e303581940c7c6067032818ec214fb084d6c211fb08466c2111,0xbc10b5d0b470ae30ab50a870a5909f509c70999096b093d090f08e108b308850857082907fb07cd079f0771070d06df06b106830655062705f905cb059d056f0541051304e504b70489045b042d03ff03d103a3037503470319030302ed02d702a80244021501e601b701880159012a00fb00cc009d006e00580042002c00160000) else (if page < 8 then (0x8103f81840830207f0388186040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa079bf85e6fe13bbf847efc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa179be8586f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f2f40fa03f01f00f6072035016af40fa03e01ec0e406a02d00eaf40fa03f01ec0e406a02d00ebe81ec0d603bfe07d03d80eff81f40f605bbc85c6f2161bc8526f2141bc84def212fbc84a6f211dbc8466f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e2ee153bb03d80fc07803b81c80cc056f207702b80dfc81dc0ce037fe07903b80dff81e40ee057fe07903b819eea145ba840ee80f403e01e00ea0720320152e80f403e01d40e406402a00d3e81d40aa035f207502a80d7e81e40ea035e606302980cfd81cc0c6053ee073031814fa81cc0c6053b88586e2141b802000e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030,0xe640e350e060dd70da80d790d4a0d1b0cec0cd60cc00caa0c460be20b7e0b680b520aee0a8a0a2609c2095e08fa0896083207ce07a007720744072e0718070206ec06d606c006aa0694067e061a05b6055204ee04d804740446041803ea03bc038e0378036202fe029a026c023e021001e201b4018601580142012c00c800640000) else (0x9d048823410b9a091046822eb412208d045ce824411a08bca055026811c08c045802b2c15608b041e5826c116083ab04d822c1079608f045820eac11e08b041cd823c116083cb046822c1075608d045820e6c11a08b041e402a01300890430210011920a9048822724132091044d48264122089c9048822410b52091044821664122089042e48244112087a9048822410f32091044821f1814c096047022010e006c7053821c1078e097043820e9c12e087041e3823c10e083a7047821c1072e08f043820f1c112087041d3822410e08397044821c107880a404a023011008500262829410a083c504a82141074a095042820f1411a085041d2823410a0839504682141078a089042820e94112085041ca822410a083c20510248114086042020e8c126083001d1822c10600393045820c00746087041800e4c10e083001c5821c106003a3042820c00726085041800e2c10a083001c38214106003c0040010207e03e01c00c0040810388184083020790308106040f2071030c081f40c20418103e81c40c30207d03c8106040fa079030c081f40f2071,0xcb80c890c5a0c2b0bfc0ba60b770b480b190aea0abb0a8c0a5d0a2e09ff09a9097a094b091c08ed08be088f08600831080207ac077d074e071f06f006c1069206630634060505af05800551052204f304c4049504660437040803b203830354032502f602c702980269023a020b01dc01780149011a00eb00bc008d005e002f0000))) else (if page < 10 then (0x1bc0be050027c13408e00f6f02f814009f04b023803db80bc05002741340940465e028013a09a04a0230039b80a004e826812808c00e6e02f014009d04a02300397a09d0468076fc17609f04dde82ec13a09bda04f0270136092045006b6817409c04d824811401adb05d827c137b00b8050026412c0940445c028013209604a0220031b00b8050026412808800c6c82e4132089d904c82540337209904a80676413209700cec826412e089d604f026012e092043005b5816c09804b824810c016d605b027812e092043005b5c16e09f04bcf826412e087d404e026012a09204200535016809c04a8248108014b504e826412ba60b3049820f4c136093041e9825c126083d304a824c107a00b0050024411c08c0446882c4122011d10508244023620a1048804744122089008d88244112011a10488224023a20910468046c412208d008d0824411a011910468224023a20910478046c412208f008d0824411e0119104782240232208f04680473815c09e047822810c00ecf057824411f9e09f048823ebc13e091047e7824411e087af048823c10f3e091047821f3c12208f045d7824411e08b9f048823c117980ac04e02341140840066682b412208dcd04e824411b5a09d04882373412208d042d6824411a085,0xea50e4f0df90da30d4d0cf70ca10c720c430c140bbe0b680b390ae30a8d0a370a0809d909aa097b094c08f608a0084a081b07ec07960740071106e206b30684065505ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e02e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (if page < 11 then (0xc105882bc123620af0548246c415e0ad048df02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177702f815e0aa053023805d780b005682a814808c0167602f01600ad0550290059d80b005682a814808c0167602f01600ad0550230059da0bd0568237b415a0a5046f682b415608dbf05d82bc1577a0bb05682afa815c0ac055828811402aea05d02b01560a204500aba81740ae055828811402abb05782ac117700b005482981480880147402e01600a90530290051d00b005482981480880147402e01520a60520220051d00b805802a414c0880147402e01600a90520220051d20a905380a7a41720a9053f482a414e0a5bf05b82bc14fcc0b605702a014e0a20137302b81500a7051021804dcc0b6054029c1440860137302d815c0a7051021804dce0af053821edc15e0a7043f382a414e087b7054829c10f5e0a9053821edc15e0a9053f202b01500a50510210049c80b405402941440840127202d01580a50510210049ca0b50568296d415a0a9052f182cc146083e3055828c107c60a7051820f8c14a0a3041f08304142091e10508264123820a104c82478414209d048e0828413a091a104e8264123c20a104f82470414209f048d0827c132091a104f8274123fe0df05f827ef814009f04d025811c01ede050027c134096047007b7817c0a004f826812c01e,0x10040fd50fa60f770f210ecb0e750e1f0dc90d730d1d0cc70c710c420c130be40bb50b860b300ada0a840a5509ff09a9095308fd08a70851082207f307c40795073f06e90693063d060e05df05b005810552052304cd0477042103f203c3039403650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000) else (0x3fc1820bf04fe082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760affc06002f41740b405600f3f417a0b504efe830417a09dfd06082f415b820bd0568277f41820bd05ae082f416a0adfd05e82ec13bfa0bd05d82d7f41820bd05de082f41760adc105e82ec16bfe0fb05f82ef0417e0bd05dfd02f81780bb05902a8075f40be05e02ec16409a01d7d02f81780bb0550268075f40bc05d82c815409a01d7d02f81760b205502680757a0bb05982afe41720a904cfc8304172099c105c82a4133720b50548267e41820b905ae082e416a0a9b905b82a4133820b905b8267041720b7054fc82e416e0b5c105c82dc16bec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f81700b7053025806de80bc05c02d41640a404a7a02f01700b50590290069e80b805a82c814809401a7a02f016a0b20520250069e80bc05c02d414809401a5e82d412a035bd05c82d406bea0b50598256fc1760b7059f902d81680b30510248065e40ba05a02cc1440920197902e816c0b30510248065760b705980ceec16a0b3019db82d4166033bb05b82d4167e20c10588247c41620a9048e082c4152091f105882b4123820b10568246c415a0a9048f882c415e091,0xe7e0e4f0e200df10dc20d930d640d0e0cdf0cb00c810c520c230bf40bc50b960b670b380b090ada0aab0a5509ff09a9095308fd08ce089f08700841081207e307b407850756072706f806c90673061d05c70571051b04c5046f041903c3039403650336030702b1025b020501d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x67832c11e04fdf067832c09fbe0cf065831fb01b80d0066832818804cec06e034019a0ca0460133b01b80cd065031011804cec06e034019a0c40460133b419a08d026f6833418a08ddd066831411bda0cd06582377419a0cb046f5036819c0cc0658308115d40da06703301960c20256d03381980cb0610228095d40ce066032c18408a0257503681980cb0610228095d40da067032c18408a02575833419608bdb066832c117d60db066832f3c19a0cb025e7833419608be806c03401920c60620223601a00c90630310110048e8068032418c0c40440123a41b20c9024ec832418a049d90648314113d20d90648317a41b20c9063ec832418e0c5e606b03381900c7061021b981ac0ce064031c184046d6067032018e0c2043011b9819c0c8063830810c046e606b032018e0c2043011b981ac0ce063830810c046e7067831c10fae0cf063821f9c1ae0cf063e4831c10e047e7064831c10fce0d7064831f901a80cc0640314184084e406a03301900c50610113501980c80628308108044e4066032018a0c20420113901a80c80628308108044e406a033018a0c204201135419a0c5022ea832418a045cd064831408baa0cd06483178c1a60c3041c001820be05e02e01600a080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00206082f4172041c105f82e4083820bf05e8106fc1760af04fdf82ec16e0af,0x102f10000fd10fa20f4c0ef60ea00e4a0e1b0dec0dbd0d8e0d5f0d090cb30c5d0c070bb10b5b0b2c0afd0ace0a9f0a700a1a09c4096e093f091008e108b20883085407fe07a8075206fc06a60650062105f205c305940565053604e0048a043403de03880332030302d402a50276024701f00199014200eb00bc008d005e002f0000) else (if page < 14 then (0xe106e836c19bf60db069826f6c1a60cb04dfd836c1a60cbdf06d834c137f60df06d834f7c1b60d3065ee836c1a609bfb06e836c1a7ba0db069832f7c1ba0db069fc03641ac0d406402600b1f20d90648267e41c20d904cf08364192099f90708364193b20d50648267641ae0c904cfc83641ae0c9e106c835c193ee0d7069825f5c1a60c704bfb835c1a60c7df06b834c12fee0df06b834f7c1ae0d3063ec835c1a6097f706c835c1a7b20d7069831f7c1b20d7069f083741b20d5f506a834c12baa0d30628257d41aa0d3062ee83541a6095f506e83541a7ba0d50698317641aa0d304afa83641aa0d3d906a834c18bba0d906a834fc81b40d606a034c184092f3069824c0a7b60d3049814fcc1b60d3029eb834c126053f306b834c0a7b60d7069814f541a6093029f983541a6053db06a834c0a7ae0d5069814fc41c20d1048f88344192091e10688324123e20d10668247841a20cd048e88334192091f1068833c123c20d106782474419e0c9048e8833c19a091ee068033c1940c6047013bb81bc0d0067832811c04e,0xc5c0c2d0bfe0bcf0ba00b710b420b130ae40ab50a860a570a0109d209a309740945091608e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae0458042903fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000) else (0x7c03c01d20e607202a00d1f00e907303901900a80347c83a41920a9f10748324153f20f107482a7e41e20e9064f4839c1920a9f1074839c153e20e907383279c1c60c7053fb839c1c60a7f7073838c18fde0e7071829fbc1ce0e3063fb83bc1ce0e3e9073838c14fd20e7071831fdc1d20e7071f783a41ce0e3f407603a01ca0c40520193941c60c5052fa83941c60a5f5072838c18bda0e50718297b41ca0e3062fa83b41ca0e3e9072838c14bd20e50718317d41d20e5071f683a41ca0e3f207503981c80e3061028bcc1c60a3031f5838c146063f3075838c0c7ce0e3051818fcc1ce0e3031f5839c1c6063e5071828c0c7e60e5071818fac1ca0e3031f383941c60638003841bc0dc06c0340141c20de06e03601a00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500182020ff070837ff81c00df06d033813c05efe070037c1ac0ce04f017bf81be0da06b033813c05eff06f833c13fbe0d7067827f7c1b60cf04fff837c1b60cfff070837c13fc20df067827ffc1c20df067fe03801ba0da06a02700b9f80dd06d035019809c02e7e837419a09dfd06e835413bfa0e106e8277841ba0cd04efe83741b609d,0xde70d910d3b0d0c0cdd0cae0c7f0c500c210bf20bc30b940b650b360b070ad80aa90a7a0a4b0a1c09c6099709680939090a08db08ac087d084e081f07f0079a076b073c070d06de06af06800651062205f305c4056d051704c00469041203e2038c033602e002b102820253022401f501c60197014100eb00bc008d005e002f0000))) else (if page < 16 then (0x2020ff0788386020ff07c8386020ff07e8306020ff07e8386020ff07e83c6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fa000fd07d03d01d80bc03e4001fa0fa07a037017807cfd07d03d01d80dc05e01f3f81f80fb07903a81b407afc07d83c81d40da05d01ebfc1fa0fb05dc001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e2000f907b03a01b00b803c7c83a41b2079fe07c03dc1e40e606b01dbf81ee0f2073035816c076fc07c03d41e40e406a01d3e01ea0f20720350168074fc07a83c81c80d405a01d3f41ea0d505af9838c1a60b3fb079838c1a7ee0f3071834fd41e60e3069c001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3fc1de0e7067ff83bc1d60cff1077833c15ffe0f107782bfc41de0e7057f883bc1ce0cfff07883bc1cfe20ef07582bffc1e20ef075fe03b41d40e406602b00d9fa0ed06682b7c41da0cd056fe83c41da0adfd07883b419be20ed07282b7c41da0eb056f883b41d60cdeb071832c157f60eb07182afec1d60e3065f783ac1c60abef075838c197f60ef075838fb41d60e3055f683ac1c60cbfb07683ac1c7de0ed075838fe01e00e90730390190068,0xfca0f9a0f6a0f3a0f0a0eda0e830e2c0dd50d7e0d270cd00c7a0c240bce0b9f0b480af10a9a0a430a1409be0968091208bc08660837080807d907aa077b072406cd0677062005c905720543051404e504b604870458042903fa03cb03750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000) else (if page < 17 then (0xe7813b9a0cce68133960cae5812b920c8e481238e0c6e3811b8a0c4e28113820c0e081036a0b4da80d3660b2d980cb520a8d480a33a09cce807332098cc806202081fd03efd81efdc0efea075f3039f781bfb40dbd2069df02fee8177640b37e03fbd01edd80eedc06f5e02fad016d580ae9c04f4a0259f00fcd806e5c02f2a0158d006c480261c00f0a0058083c41c20c18083e41c20c18083e41e20c18083e41e20e18083f41c20c18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083fc1c20c18083fc1e20c1,0x69c06860670065a0644062e0618060205ec05d605c005aa0594057e05680552053c0526051004fa04e404ce04b804a2048c04770462044d04380423040e03f903e403cf03ba03a50390037b03660351033c0327031202fd02e802d302be02a90294027f026a02550240021001e001b001800150012000f000c00090006000300000) else (0x3e41c20b303c8184067c20cf059818409e033f906682cc0f204d019fc832416607902480cf841820b303081040678e0b5054811c06a029f107082740e206100ee6832413a04d0248077fc18a09d03f811403b9e0c504e813c08a01dc7062827408e04500efc830413a07902080778418209d030810403b8a0c104e811408201de105a82740c203500ee382d413a04701a80771416a09d02280d403b820b504e810406a01dff07082640fe06100cfc83841320790308067c41c20990388184033c20cf04c818409e019e106682640c204d00cf8832c132071025806784196099030812c033f20c904c81e4092019e106482640c204900ce6832413204d0248067c418a0990388114033c20c504c818408a019f106082640e204100cf0830413206102080672c18209902581040338a0c104c8114082019e105a82640c203500ce582d413204b01a80671c16a09902380d40338a0b504c811406a019c105a826408203500cf082cc1320610198067c415209903880a4033c20a904c8184052019f904e82640f201d00cf8827413207100e80678413a09903080740338a09d04c811403a019b504e826406a01d00cfc03c21c00cc730392198ff073838c1c50e006d0331f80f007103821b40d906638c1c40e006d7f01c00d98663c01ca0e407103801b20d40670333e00e407103801b40d90663fe0feff81fbf20f8fc81e3e20f0f881c3c20e0f081839e0ce,0x1056100d0fc40f7b0f320ee90ea00e570e0e0dc50d7c0d330cea0ca10c580c0f0bc60b7d0b340aeb0aa20a590a1009c7097e093508ec08a3085a081107c8077f073606ed06a4065b061205c90580053704ee04a5045c041303ca0381033802ef02bf029c024501ee01be018e011d00c600b0009a0084006e00580042002c00160000)))) else (if page < 21 then (if page < 19 then (0xf30560260058018f805402600f002800c7982a013002800c60028c13004000c7f027813007e00f00638013c09803000780319c09e04c013803c018f304e0260038018fe07e01f80f8013fe07001f80c0013fc07001f00c0013f8066024c0f004ce00660180098013e00640180090013cc0600130080013c80600120080013f305b00d8027e60b401a004fcc15c02e009e602a0098028009e402a0090028009f9827803c013f304e0070027fe0f107081fc0e2061f907883840f2071030f8838419e071030813fe41c20c903c8184093e20e106481c40c2049e106783240c204f024fc833419207902681278419a0c90308134093fe0f906281fc0f2045ff07883140fe071022ff838418a07f0308117e419e0c503c813c08be20cf06281c409e045e106783140c204f022fc832418a0790248117e418e0c503c811c08bc20c7062818408e045f907883040f2071020fc838418207903081078419e0c1030813c083f20c906081e4092041f906383040f2047020f0831c1820610238107c418a0c10388114083c20c5060818408a041cf062830409e045020f8838416a07103080d7e418e0b503c811c06be20c705a81c408e035e106382d40c204701ae6831c16a04d02380d72c18e0b5025811c06b920c705a812408e035f906282d40f204501af8831416a07102280d78418a0b5030811406bf20c105a81e4082035f106082d40e204101af0830416a06102080d72c1820b5025810406b920c105a8124082035,0x110810cc10831047100b0fc20f790f300ef40eb80e7c0e400e040dc80d8c0d500d140ce50cb60c870c4b0c0f0be00bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 20 then (0x3801500a303000a3001500a302000a2b81500a301700a3f81f809e03f01f003dfc0f804f01f80f001efe07982780fc01efc07982780f801ef807982780f001ef006702780e004e00f7f033013c07e026007bcc19809e026007bf819009e03f012003de60c804f012003dfc0c004f01f808001efc06002780f804000f7c030013c078020007bcc18009e020007b8018009e030010003d980c004f013008001ef305d027807401ef305b027806c01ef305a027806801ef805702780f002e00f7982b813c02e00f6002b813c040017007bf015809e03e00b003de60ac04f00b003dc00ac04f018005801efe05402780fc02800f7c02a013c078014007bf014609e03e007bcc13c02300f60028c13c04000f7f03cc13807e00e7e03cc13807c00e7c03cc13807800e7f03c013807e0380073e01e009c03c01c0039e60cc04e0130039e60c804e0120039f00c004e01e008001cf3060027008001cf006002700e004000e7982e813803a00e7982d813803600e7002d813806001b0073cc16809c01a00738016809c03000d0039e60ae04e00b8039f80ac04e01f005801cf3056027005801cf3054027005001cf005402700e002800e6002a01380400140072b015009c01600a0039e609c01180733014609c02600732014609c0240073cc13c09c00f0072b813c09c0170078039fc0ce04c01f809c018f30660260098018f30640260090018f30600260080018,0x105210160fda0f9e0f550f0c0ed00e940e580e0f0dc60d8a0d410d050cbc0c730c2a0bee0ba50b5c0b200ae40aa80a5f0a2309da09910955090c08c3087a083e080f07d30797075b071f06d6068d0651061505cc05900547050b04cf0486044a040103c5037c0340030402bb0272022901fa01be0182014600fd00b40078003c0000) else (0xfe07e02b00fc07c0167f03cc15807e0167c03cc1580780167f038015807e03000b38019c0ac0300138059f80c005601f008002cf306002b008002cf006002b00e004001666030015804c02000b3cc1740ac01d00b3cc16c0ac01b00b3f01680ac03e00d0059e60b405600d0059e60ae05600b8059e00ae05601c005c02cfe07c02a00fc0780147e03c015007c03800a3f81c00a803f0180051f80e005401f00c0028f307002a00c0028f007002a00e00600147c033815007802700a3c01980a80380130051c00cc0540180098028fc06402a00f80480147c032015007802400a3801900a80300120051fc0c005401f8080028f006002a00e004001470030015006002000a3301800a80260100051900c00540120080028ce05d02a009c03a0146002e815004001d00a33816c0a802700d8051800b6054010006c028f805a02a00f00340146702d015004e01a00a3001680a802000d0051e60ae05400b8051e00ae05401c005c028e005702a00c002e0146002b815004001700a3cc1580a801600a3801580a803000b00515c0ac05400b8058028fe07e028c0fc07cfc070028c0f8060f8070028c0f0060e0067028c0c004efc066028c0f804cce066028c09c04cfe05b028c0fc036f805b028c0f0036f305b00d8047e60b401a008f001680a302000d3f815c0a303f00bbf015c0a303e00bbcc15c02e011db02b81460360177e02b014607c0167982b0058023ce056028c09c02c,0x10a01057101b0fdf0f960f4d0f040ec80e7f0e360dfa0dbe0d750d390cfd0cb40c6b0c220bd90b900b540b0b0ac20a790a3009e7099e0955090c08c3087a083107e8079f0756070d06c4067b063205e905ad0564051b04d20496044d040403c8038c0350031402d8029c0260022401f501c6018a014e011200e300a7006b003c0000))) else (if page < 23 then (if page < 22 then (0x1f00f306001e0081fc0f006001f80e0040fc07803000f80700207c03c01800780380103f81c00c003f0180081f80e006001f00c0040f807003000f00600207803801800700300103c019c0c00380138081fc0cc06001f8098040fc06603000f804c0207c03301800780260103cc1980c00260103c01980c00380130081c00cc0600180098040fe06403000fc0480207c03201800780240103cc1900c00240103801900c00300120081fc0f305d01f8075f80f305d01f0075f00f305d01e0075f80e005d01f00c003ae006702e80c004e01d79833017404c01d79832017404801d79830017404001d70030017406002000eb301800ba0260100075900c005d012008003afe07c02d80fc07801b7f03cc16c07e01b7e03cc16c07c01b7c03cc16c07801b7e033816c07c02700dbcc19c0b602700dbcc1980b602600dbcc1900b602400dbcc1800b602000db801800b6030010006de60ba05b00e806dfc0f305a01f8069f80f305a01f0069f00f305a01e0069f80ce05a01f009c034f306602d0098034f306402d0090034f306002d0080034e006002d00c004001a7982e816803a01a7982d816803601a7f03e015c07e03c00bbf81e60ae03f00bbf01e60ae03e00bbe01e60ae03c00bbcc19c0ae02700bbcc1980ae02600bbcc1900ae02400bbcc1800ae02000bbc01800ae038010005de60ba05700e805df00b605701e006c02ef305b02b806c02ef305a02b806802e,0x1079103d0ff40fab0f620f190ed00e870e3e0df50dac0d630d1a0cde0c950c4c0c030bba0b7e0b350af90abd0a810a3809ef09b30977093b08f208a90860081707db079f0763071a06de06a20666062a05e105a50569052d04f104a8046c043003f403ab036f033302ea02ae0272023601fa01be0182014600fd00c10078003c0000) else (0x103021800d4a840b0202100094568a13fc503450a034009d627ba004ed9d84d713bcec26ccd826189d66c13166212bc4df3109632c093626d96049d938487134c9c244c8823ac7422f897e3a118630112c4bb18089b13086e25989843987042584840f128c24208c101feff83e7123ff83e9fa07abea0efc47fea0f07c01d588f7f81f80f803f01f00f1fc0fc07981f80f9fc0f807981f80f1f80f807981f00f1fc0fc07801f80f8070fc07c03c00f80780387f03f01c007e03e0183f01f00e003e01e00c1f80f307001f00c1f00f307001e00c1f80f007001f00e0060f807803800f00700307983c01c00700307f03e019c07e03c013be01e60ce03c013bf81c00ce03f018009dfc0f306601f8099f00f306601e0099f80f806401f00f0048fe07983200fc048fc07983200f8048f807983200f0048f307003200c0048f007003200e006002479833019004c0247f03f018007e03e0103f81f00c003f01e0081f80f806001f00f0040fe07983000fc040,0xb850b610b490b250b1a0af50add0ab80aa00a7b0a630a3e0a260a0109e909c409ac0987096f09570932091a08f508dd08b808a008880863084b0833080f07f807e107bd07a60782073906fd06c10685063c05f305aa0561052504e904a00457041b03d20396034d031102d5028c0250021401d8019c0153011700ce0085003c0000)) else (if page < 24 then (0x3a11cbe6a07501ab981c6c4cfcb8e32267e5c71be587199981cc066e34705132f18382cc80e4032704378ef036d896e5a06d016b6d1b1f631ac44ab2a03500a9ac0d3ba70d13a20ceb9d8cc2243ce865f121e7232e890f38196c487210308085978c92241cbc64b900180040c9463511de4a31be4831ac740ba01d63631088df1b188f1a18863605b00db11183f1018370717ef0617e6fd179445b7e0bcb1602b0059790ba3740b76223b985b7111c440a20115ba2d3db62d1da62c9da22c7d922bfd8e2bdd7e2b4884ebe159c4275e8acf0902480255a0aab598aa7550a7e20baa420baa453f82811400aa7c207a7c52b,0x786076e074a0725070006e806d006ac0687066f064b0633060e05ea05d205ad0589057105590541051c04f704d204ad04890464044c0428040303eb03d303af038a0372035a0336031e030602ee02d602b102990275025d0238021301ef01d701bf01a7018f0177015f013a011500fd00d900c100a90084006c0054003000180000) else (0x3d4fa83c989ffd41e57ca1dfc4fbe50f03e00ed6279f0076ded8757139f6c3acf583a189c7ac1d17a21cbc4d7d10e63d08e5a26b,0x19e0193016e01560131011900f400dc00b7009f007a0062003d00250000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1550 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6137 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6137 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6137 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6137 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6137 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6137 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6137 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6137 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6137 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6137 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6137 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6137 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6137 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6137 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6137 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6137 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6137 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6137 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6137 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6137 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6137 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6137 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6137 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6137 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 14, refAt (1536+i.val)<6137 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1550) : refAt i<6137 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
        · have h := seedPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6137, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1550) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6137, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1550
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd025e43a1e001e000d025d43a16001e000d025c43a0e001e000d025b43a06001e000d025a439fe001e000d0259439f6001e000d0258439ee001e000d0257439e6001e000d0256439de001e000d0255439d6001e000d0254439ce001e000d0253439c6001e000d0252439be001e000d0251439b6001e000d0250439ae001e049c8734c003c09350e678007812621ccb000f024b4398e001e04948730c003c09250e5f8007812421cbb000f02474396e001e048c872cc003c09110e5780078121a1cab000f02424394e001e04828728c003c09010e4f8007811fa1c9b000f023e4392e001e047a8724c003c08f10e478001811d21c8b000302394390e000604708720c000c08dd0e3f8001811b21c7b00030235438ee00060468871cc000c08cd0e378001811921c6b000f0230438ce001e045e8718c003c08b90e2f80078116a1c5b000f022c438ae001e04568714c003c08a90e2780078114a1c4b000f02284388e0006044c8710c000c08950e1f8001811221c3b000302234386e00060444870cc000c08850e178001811021c2b0003021f4384e0006043c8708c000c08710e0f8001810da1c1b0003021a4382e000604328704c000c08610e078001810ba1c0b000302164380e0006042a8700c000c08510dff80018109a1bfb00030000810921bf7000300008108a1bf300030000810821bef000300008107a1beb00030000810721be7000300008106a1be300030000810621bdf000300008105a1bdb00030000810521bd7000300008104a1bd30009000280e421bcf0009000280e3a1bcb0009000280e321bc70009000280e2a1bc3000901b44377e0012036686eec002406c90ddb800480d8a1bb3000901b04375e0012035e86eac002406b90dd3800480d6a1ba3000901ac4373e0012035686e6c0024069d0dcb800480d321b93000901a54371e0012034886e2c0024068d0dc3800480d121b83000901a1436fe0012034086dec0024067d0dbb800480cf21b730009019d436de0012033886dac0024066d0db3800480cd21b6300090199436be0012033086d6c0024065d0dab800480cb21b53000901954369e0012032886d2c00240016032086d1c00241a06031e86d0c00240016031c86cfc00240016031a86cec00240016031886cdc00240016031686ccc00240016031486cbc00240016031286cac00240016031086c9c00240016030e86c8c00240016030c86c7c00240016030a86c6c001405b50d8b800280b621b130005016b4361e000a02d486c2c001405a50d83800280b421b0300050167435fe000a02cc86bec001405950d7b800280b221af300050160435de000a02be86bac001405790d73800280aea1ae30005015c435be000a02b686b6c001405690d6b800280aca1ad3000501584359e000a02ae86b2c001405590d63800280aaa1ac3000501544357e000a02a686aec001405490d5b800280a8a1ab3000501504355e000a029e86aac001405390d53800280a6a1aa30005068180a521a9f0005000380a4a1a9b0005000380a421a970005000380a3a1a930005000380a321a8f0005000380a2a1a8b0005000380a221a870005000380a1a1a830005000380a121a7f0005000380a0a1a7b0005000380a021a77000d013f434e6001a027c869bc003404f50d358006809e21a67000d013b434c6001a02748697c003404e50d2d8006809c21a57000d0137434a6001a026c8693c340c04c10d2586818097a1a470d03012e434861a06025a868fc340c04b10d1d86818095a1a370d03011c434661a060236868bc340c04690d158681808ca1a270d030118434461a06022e8687c340c04490d0d86818088a1a170d030110434261a06021e8683c340c04390d0586818086a1a070005000480004041d0d0180068061219ff000d00c1433f6001a0180867dc003402fd0cf98006805f219ef000d00bd433d6001a01788679c003402ed0cf18006805d219df000d00b9433b6000200090096433ae000200090095433a60002000900944339e00020009009343396001a01248671c003402450ce180068048219bf000d008f43376001a011c866dc003402350cd980068046219af000d008b43356001a01148669c003402250cd1800080014018d0ccf80008001401890ccd80008001401850ccb80008001401810cc980068003c017d0cc78006802f2198b000d0007802ea1987000d0007802e21983000d0007802da197f000d0007802d2197b000d0007802ca1977000d0007802c21973000d0007802ba196f000d0007802b2196b000d0007802aa1967000d0007802a21963000d00078029a195f000d000780292195b000d00078028a1957000d0007802821953000d00078027a194f000d004e43296001a009a8651c003401310ca180068025a193f000d004a43276001a0092864dc003401210c9980068023a192f000d004643256001a000f00454324e001a00888648c0034010d0c8f800680212191b000d00414322e001a00808644c003400fd0c878006801f2190b000d003d4320e001a00788640c000400e90c7f8000801ca18fb00010038431ee0002006e863cc000400d90c778000801aa18eb00010034431ce000200668638c000400c90c6f80068003c00c50c6d80068018218d7000d002f431a6001a005c8633c003400b50c6580068016218c7000d002b43186001a0054862fc003400a50c5d80068014218b700010027431660002004c862bc000400950c5580008012218a70001002343146000200448627c000400850c4d80008010218970001001f431260002003c8623c000400750c458000800e218870001001b4310600020034861fc000400650c3d8000800c2187700010017430e60002002c861bc00040006002a861ac0004000600288619c0004000600268618c000400490c2f80008000c00450c2d80008000c00410c2b80008000c003d0c2980008000c00390c2780008000c00350c2580008000c00310c2380008000c002d0c2180008000c00290c1f80008000c00250c1d80008000c0021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xec5031c43b561d8a06368769c3b140c690ed187628189a1d9f0ec5031243b361d8a06228765c3b140c410ec987628187a1d8f0ec5030e43b16000e000b00018184a1d87000f02c643b06001e058a875fc003c0b110ebd80078161a1d77000f02c243ae6001e0582875bc003c0b010eb58007815fa1d67000f02be43ac6001e057a8757c000c001605228756c000c001605208755c000c0016051e8754c000c0016051c8753c003c0a350ea58007814621d47000f028b43a86001e0514874fc003c0a250e9d8007814421d37000f028743a66001e050c874bc003c0a150e958007814221d27000300038131a1d2300030003813121d1f000300038130a1d1b00030003813021d17000f025f43a26001e) (ReplayFast.packedGroup 2 0x1def000f034843bd6001e068e8779c003c0d190ef1800781a2a1ddf000f034443bb6001e06868775c003c0d090ee987628199a1dcf0ec5033243b961d8a06628771c3b140cc10ee187628197a1dbf0ec5032e43b761d8a063e876dc3b140c790ed98762818ea1daf))))
def a0 : List (Nat × Nat) := [(1550,0xe005), (1551,0x16005), (1552,0x26005), (1553,0x46005), (1554,0x16007), (1555,0x26007), (1556,0x46007), (1557,0x2600b), (1558,0x4600b), (1559,0x46013), (1560,0x408084022009002800c004), (1561,0x10a005), (1562,0x10e007), (1563,0x11600b), (1564,0x54012005), (1565,0x94012005), (1566,0x114012005), (1567,0x5401a005), (1568,0x9401a005), (1569,0x11401a005), (1570,0x9402a005), (1571,0x11402a005), (1572,0x11404a005), (1573,0x5c012007), (1574,0x9c012007), (1575,0x11c012007), (1576,0x5c01e007), (1577,0x9c01e007), (1578,0x11c01e007), (1579,0x9c02e007), (1580,0x11c02e007), (1581,0x11c04e007), (1582,0x64012007), (1583,0xa4012007), (1584,0x124012007), (1585,0x64012005), (1586,0xa4012005), (1587,0x124012005), (1588,0xa4032009), (1589,0x124032009), (1590,0x124052009), (1591,0x112009), (1592,0x6c01a00b), (1593,0xac01a00b), (1594,0x12c01a00b), (1595,0x6c01e00b), (1596,0xac01e00b), (1597,0x12c01e00b), (1598,0xac03600b), (1599,0x12c03600b), (1600,0x12c05600b), (1601,0x7401a00b), (1602,0xb401a00b), (1603,0x13401a00b), (1604,0x7401a005), (1605,0xb401a005), (1606,0x13401a005), (1607,0xb403a00d), (1608,0x13403a00d), (1609,0x13405a00d), (1610,0x11a00d), (1611,0x7c01e00b), (1612,0xbc01e00b), (1613,0x13c01e00b), (1614,0x7c01e007), (1615,0xbc01e007), (1616,0x13c01e007), (1617,0xbc03e00f), (1618,0x13c03e00f), (1619,0x13c05e00f), (1620,0x1e00d), (1621,0x1e009), (1622,0x4200f), (1623,0x6200f), (1624,0xa200f), (1625,0x1a009), (1626,0x4200d), (1627,0x6200d), (1628,0xa200d), (1629,0x42009), (1630,0x62009), (1631,0xa2009), (1632,0x62021), (1633,0xa2021), (1634,0xa2031), (1635,0x4400a00300100038018008), (1636,0x162031), (1637,0x2a013), (1638,0x2e013), (1639,0x36013), (1640,0x66013), (1641,0x8403e01d), (1642,0x8403e019), (1643,0x10404201f), (1644,0x18404201f), (1645,0x8403a019), (1646,0x10404201d), (1647,0x18404201d), (1648,0x104042019), (1649,0x184042019), (1650,0x184082021), (1651,0x4a023), (1652,0x4e023), (1653,0x56023), (1654,0x66023), (1655,0xc405e02d), (1656,0xc405e029), (1657,0x10406202f), (1658,0x1c406202f), (1659,0xc405a029), (1660,0x10406202d), (1661,0x1c406202d), (1662,0x104062029), (1663,0x1c4062029), (1664,0x1c4082031), (1665,0x43), (1666,0x51018806402a013008a004), (1667,0x51018806402a012008a004), (1668,0x510188064026012008a004), (1669,0x510188054026012008a004), (1670,0x51018806402a0130090045), (1671,0x5100c8054026012008a004), (1672,0x51818c06602b013808e006), (1673,0x51818c06602b012008e006), (1674,0x51818c066027012008e006), (1675,0x51818c056027012008e006), (1676,0x51818c06602b0138090047), (1677,0x5180cc056027012008e006), (1678,0x52819406a02d013809600a), (1679,0x52819406a02d013009600a), (1680,0x52819406a027013009600a), (1681,0x52819405a027013009600a), (1682,0x52819406a02d013809804b), (1683,0x5280d405a027013009600a), (1684,0x14409e04d), (1685,0x14409e049), (1686,0x1840a204f), (1687,0x1c40a204f), (1688,0x14409a049), (1689,0x1840a204d), (1690,0x1c40a204d), (1691,0x1840a2049), (1692,0x1c40a2049), (1693,0x1c40c2051), (1694,0xae055), (1695,0xb6055), (1696,0xe6055), (1697,0xaa013), (1698,0xb6057), (1699,0xe6057), (1700,0xae013), (1701,0xe605b), (1702,0xb6013), (1703,0xe6013), (1704,0x2a407202d01580a8012), (1705,0x1740b2055), (1706,0x1640aa045), (1707,0x1d40b2055), (1708,0x1640aa015), (1709,0x1740aa045), (1710,0x1d40ba055), (1711,0x1740aa015), (1712,0x1d40aa045), (1713,0x15408a015), (1714,0x1d40aa015), (1715,0x17c0b2057), (1716,0x1640ae047), (1717,0x1dc0b2057), (1718,0x1640ae017), (1719,0x17c0ae047), (1720,0x1dc0be057), (1721,0x17c0ae017), (1722,0x1dc0ae047), (1723,0x15c08e017), (1724,0x1dc0ae017), (1725,0x17c0ba05b), (1726,0x1740b604b), (1727,0x1ec0ba05b), (1728,0x1740b601b), (1729,0x17c0b604b), (1730,0x1ec0be05b), (1731,0x17c0b601b), (1732,0x1ec0b604b), (1733,0x16c09601b), (1734,0x1ec0b601b), (1735,0xce065), (1736,0xd6065), (1737,0xe6065), (1738,0xca023), (1739,0xd6067), (1740,0xe6067), (1741,0xce023), (1742,0xe606b), (1743,0xd6023), (1744,0xe6023), (1745,0x2c407203501980c8022), (1746,0x1ca065), (1747,0x1b40d2065), (1748,0x1d40d2065), (1749,0x1a40ca045), (1750,0x1a40ca025), (1751,0x1d40da065), (1752,0x1b40ca045), (1753,0x1b40ca025), (1754,0x1d40ca045), (1755,0x1d40ca025), (1756,0x19408a025), (1757,0x1bc0d2067), (1758,0x1dc0d2067), (1759,0x1a40ce047), (1760,0x1a40ce027), (1761,0x1dc0de067), (1762,0x1bc0ce047), (1763,0x1bc0ce027), (1764,0x1dc0ce047), (1765,0x1dc0ce027), (1766,0x19c08e027), (1767,0x1bc0da06b), (1768,0x1ec0da06b), (1769,0x1b40d604b), (1770,0x1b40d602b), (1771,0x1ec0de06b), (1772,0x1bc0d604b), (1773,0x1bc0d602b), (1774,0x1ec0d604b), (1775,0x1ec0d602b), (1776,0x1ac09602b), (1777,0xea073), (1778,0xee073), (1779,0xf6073), (1780,0xe6033), (1781,0x10e085), (1782,0x116085), (1783,0x126085), (1784,0x146085), (1785,0x116087), (1786,0x126087), (1787,0x146087), (1788,0x12608b), (1789,0x14608b), (1790,0x146093), (1791,0x1840a2049022810c084), (1792,0x254112085), (1793,0x294112085), (1794,0x314112085), (1795,0x25411a085), (1796,0x29411a085), (1797,0x31411a085), (1798,0x29412a085), (1799,0x31412a085), (1800,0x31414a085), (1801,0x25c112087), (1802,0x29c112087), (1803,0x31c112087), (1804,0x25c11e087), (1805,0x29c11e087), (1806,0x31c11e087), (1807,0x29c12e087), (1808,0x31c12e087), (1809,0x31c14e087), (1810,0x264112087), (1811,0x2a4112087), (1812,0x324112087), (1813,0x264112085), (1814,0x2a4112085), (1815,0x324112085), (1816,0x2a4132089), (1817,0x324132089), (1818,0x324152089), (1819,0x26c11a08b), (1820,0x2ac11a08b), (1821,0x32c11a08b), (1822,0x26c11e08b), (1823,0x2ac11e08b), (1824,0x32c11e08b), (1825,0x2ac13608b), (1826,0x32c13608b), (1827,0x32c15608b), (1828,0x27411a08b), (1829,0x2b411a08b), (1830,0x33411a08b), (1831,0x27411a085), (1832,0x2b411a085), (1833,0x33411a085), (1834,0x2b413a08d), (1835,0x33413a08d), (1836,0x33415a08d), (1837,0x27c11e08b), (1838,0x2bc11e08b), (1839,0x33c11e08b), (1840,0x27c11e087), (1841,0x2bc11e087), (1842,0x33c11e087), (1843,0x2bc13e08f), (1844,0x33c13e08f), (1845,0x33c15e08f), (1846,0x11e08d), (1847,0x11e089), (1848,0x14208f), (1849,0x16208f), (1850,0x1a208f), (1851,0x11a089), (1852,0x14208d), (1853,0x16208d), (1854,0x1a208d), (1855,0x142089), (1856,0x162089), (1857,0x1a2089), (1858,0x1620a1), (1859,0x1a20a1), (1860,0x1a20b1), (1861,0x1a00b00500238118088), (1862,0x12a093), (1863,0x12e093), (1864,0x136093), (1865,0x166093), (1866,0x28413e09d), (1867,0x28413e099), (1868,0x30414209f), (1869,0x38414209f), (1870,0x28413a099), (1871,0x30414209d), (1872,0x38414209d), (1873,0x304142099), (1874,0x384142099), (1875,0x3841820a1), (1876,0x14a0a3), (1877,0x14e0a3), (1878,0x1560a3), (1879,0x1660a3), (1880,0x2c415e0ad), (1881,0x2c415e0a9), (1882,0x3041620af), (1883,0x3c41620af), (1884,0x2c415a0a9), (1885,0x3041620ad), (1886,0x3c41620ad), (1887,0x3041620a9), (1888,0x3c41620a9), (1889,0x3c41820b1), (1890,0xc3), (1891,0x1c80d40660314108044), (1892,0x1c80d40640314108044), (1893,0x1c80cc0640314108044), (1894,0x1a80cc0640314108044), (1895,0x1c80d4066032018a044), (1896,0x1c80d4066032018a084), (1897,0x1cc0d6067031c10c046), (1898,0x1cc0d6064031c10c046), (1899,0x1cc0ce064031c10c046), (1900,0x1ac0ce064031c10c046), (1901,0x1cc0d6067032018e046), (1902,0x1cc0d6067032018e086), (1903,0x1d40da067032c11404a), (1904,0x1d40da066032c11404a), (1905,0x1d40ce066032c11404a), (1906,0x1b40ce066032c11404a), (1907,0x1d40da067033019604a), (1908,0x1d40da067033019608a), (1909,0x34419e0cd), (1910,0x34419e0c9), (1911,0x3841a20cf), (1912,0x3c41a20cf), (1913,0x34419a0c9), (1914,0x3841a20cd), (1915,0x3c41a20cd)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86704348237221ff089304328226410de08710470443f6203a0d51014b443ee199e00eb087a83544052d10f984ac8255c20d510f784b08258c0c2d10f58667803a4203910f386f280eaa21e3084901c98169a21df0cc1065d804fc034e03bb00cf80ec401ad10ed80c68165a21d70cfd063483384198d10e984168156221cf03cd00a78071221cb013300988368c203a03228871c217c10c201888870c34040396037100fb80dfc070d10df861a839940c66053502274437610be086102c981654134209a500c44436e10ee0879032a44366190a0c8b080e4435e1d86080103dc81ef41ed607ab03d383d9221ab00c900714434e106a05d28868c37f41d520eaf0859816b2219f0cf3067e828b2219b084f07d183e9c0fd910cb8419816ba21930823026b4431e1cfe0e6f0413813fa218b10c3054282b0c03cd10c380f18077c153110c180e7807340396099c885fc1c34107910bd885d8078c03ce0a06885dc2834142e01de885cc3ab41d520e81073b820bc0ad510b781c980b14214203af01db442d60b4e05a90304442ce104204cc8858c337419c209708857c2764150e01e48856c42ac194510ab866b833cc03fe020701058040c02ce00e700a38266a21530a21050f81012214f10a5059382ca4080910a5820481034166510a381628428405ee03028850c03840589109f80e78072c14fd109d869680bac05f5109b80dd84212213301cf00e582812212f0da503ac4425619c20cd704ba4424e1cfe0e77074683a4409f1109180e280f9c07d9108f873b839bc186e04768846c33e419fa0a268845c2b44163603ca8844c073c038e0ad28843c34b4194a02fb008380c12210b01b700dc825f2210702ef017682c7a21030e2f071a838a41d521073080f841c41c85107f8419816d220fb107b04c3825cc05dd107b817580bb412ed107980ed8077412ed1077842481f4a20eb0fa307d4816b220e708290296441c61d020e770417815a220df02c5007080bf40605106d875683aac1d020e6f0418815e220d7086b04368185a20d301bb00d58285220cf0cf3067e827ea20cb01dd00ec8283220c7083502eb44186109a07e6882fc33f40285105d87b183d541052052c882dc31bc0a5e0537023144166104e08330268816bc09fa0f32882bc395c1dee0e8a882ac06ec039e01f68829c2634131e06168828c337c05c202fa8827c3aac1d52054f071a441361d5a0eab041c807a403ce09c305058399c0ae1104b81628338c05f11049860d83062208f0fd7060a441161fb20c108821c3f6c1819104187ee83022207f0fdf0602440f61fc20bfa881dc2de416ed103987d582dca206f0fad05b7440d61f5e0b6a8819c3ec416cd103187d982d8a205f0fb505af440b61f720b588815c3eec16a9102987de82d42204f0fc105a5440961f8a0b448811c3f24167d102187e582cea203f0ec506ff440761a060c30880dc33fc1a0209fc880cc33fc06a6037f01d880f1a202f0ead07548210c06da036f050c828041cb20ebb02b54405610660eaf0755837f41bee05b102da8208c0bfa04d68809c0dd4079603e68808c33fc06a6037f01d780f1a201f02eb067180b1405f203b501e244036113608928805c16f40b6e085504328224c113510098435821b40c3110078769808b2200b06150779838cc0dbe06508801c214c10aa08c88800c34bc1a760a1c87ffc0e941fd203b087fec1e0410810ffb875583aa40aa20e3087fcc34bc06ea038087fbc21ac10da061a87fac340419ca036d016e80e0c05f6038887f9c100407ee0a2287f8c3aac1d520ebf02dd8154a1fdf07d7042543fb610d6086d010b43fae078a03c7017b80dfc19810fe980d7806cc036a086304338214c1fc50fe7869d80b0c06a202f901c080e221fcb0cf501bb80e0a1fc70893044e43f861fbe0c0287efc3f74180d0fdd87ed8302a1fb70fd9060743f661fae0c1287ebc306c182d0fd587e682f621fa70fcd05eb43f461f9a0bd487e7c3f3417a50fcd868183b1417a10fcb87e482cf21f930fc705a043f1e1f8a0b4287e2c3f0c168d0fc387e082d221f830fbf05a643efe1f7a0b4e87dec3eec16a50fbb87dc82d5a1f730fb705ad43ede1f6a0b5c87dac3ecc16c10fb387d882d921f630faf05b443ebe1f5a0b6c87d6c3eac16e10fab85bc82dd21f53000b000381f2a1f4f000b000381f221f4b000b000381f1a1f47000b000381f121f43000b03ca43e7e0016079287cec002c0f210f9b800581e3a1f33000b03c643e5e0016078a87cac002c0f110f93800581e1a1f23000b03c243e3e0016078287c6c002c0ed90f8b800581daa1f13000b03b443e1e0016076687c2c002c0ec90f83800581d8a1f03000b03b043dfe0016075e87bec002c0eb90f7b800581d6a1ef3000b03ab43dde0016075487bac002c0ea50f73800581d421ee3000b03a743dbe0016074c87b6c002c0e950f6b800581d221ed3000b03a343d9e0016074487b2c002c1d8a074287b1c002c0012074087b0c002c0012073e87afc002c0012073c87aec002c0012073a87adc002c0012073887acc002c0012073687abc002c0012073487aac002c0012073287a9c002c0012073087a8c002c0012072e87a7c001c0df90f4d800381bea1e970007037c43d26000e06f687a3c001c0de90f45800381bca1e870007037843d06000e06ee879fc001c0dd90f3d800381baa1e770007036b43ce6000e06d4879bc001c0da50f35800381b421e670007036743cc6000e06cc8797c001c0d950f2d800381b221e570007036343ca6000e06c48793c001c0d810f25800381afa1e470007035e43c86000e06ba878fc001c0d710f1d800381ada1e370007035a43c66000e06b2878bc001c0d610f15800381aba1e270007076281ab21e230007000281aaa1e1f0007000281aa21e1b0007000281a9a1e170007000281a921e130007000281a8a1e0f0007000281a821e0b0007000281a7a1e070007000281a721e030007000281a6a1dff0007000281a621dfb000f034b43bee001e0694877cc003c0d25) (ReplayFast.packedGroup 3 0xd45042680f4a2267110508838220a2263083f017a444be197e0cab048f809a2225b0ef9037081c922257087f0440824ea2253087f0440823b2224f0867043482392224b086f0438823aa224708870444823ca224309db057681fd40fe60506888fc277415ee07f503f98141a223b111b040b8203c102a0b2e888dc4464101a080905914446616560b2504094445e115603ae888ac213c07ad1113874e839540bd60ebb027d8182c09b9111182e383afc0c15110f8538829bc14ea0ef703ce8395c0ce5110d888483b040ad2079f03d082baa22170a6f053a81c2222130a71057282bec1d72056903d14441e11461101042a44416114608e3042a822142201110384b28259c0c2d1101846f821b421fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa5d052b8296c14b209ff03ce83bdc21ad1141837181b941499113f84088202c1605113d842180dca227705c7075f815522273083f0179444de11320893044a444d61a8e) (ReplayFast.packedGroup 0 0x114b843b821e4117111498414804e2228f019700cc836da228b085102084450e14a2))))
def a1 : List (Nat × Nat) := [(1916,0x3841a20c9), (1917,0x3c41a20c9), (1918,0x3c41c20d1), (1919,0x1ae0d5), (1920,0x1b60d5), (1921,0x1e60d5), (1922,0x1aa093), (1923,0x1b60d7), (1924,0x1e60d7), (1925,0x1ae093), (1926,0x1e60db), (1927,0x1b6093), (1928,0x1e6093), (1929,0xf206d03581a8092), (1930,0x3741b20d5), (1931,0x3641aa0c5), (1932,0x3d41b20d5), (1933,0x3641aa095), (1934,0x3741aa0c5), (1935,0x3d41ba0d5), (1936,0x3741aa095), (1937,0x3d41aa0c5), (1938,0x35418a095), (1939,0x3d41aa095), (1940,0x37c1b20d7), (1941,0x3641ae0c7), (1942,0x3dc1b20d7), (1943,0x3641ae097), (1944,0x37c1ae0c7), (1945,0x3dc1be0d7), (1946,0x37c1ae097), (1947,0x3dc1ae0c7), (1948,0x35c18e097), (1949,0x3dc1ae097), (1950,0x37c1ba0db), (1951,0x3741b60cb), (1952,0x3ec1ba0db), (1953,0x3741b609b), (1954,0x37c1b60cb), (1955,0x3ec1be0db), (1956,0x37c1b609b), (1957,0x3ec1b60cb), (1958,0x36c19609b), (1959,0x3ec1b609b), (1960,0x1ce0e5), (1961,0x1d60e5), (1962,0x1e60e5), (1963,0x1ca0a3), (1964,0x1d60e7), (1965,0x1e60e7), (1966,0x1ce0a3), (1967,0x1e60eb), (1968,0x1d60a3), (1969,0x1e60a3), (1970,0xf207503981c80a2), (1971,0x3b41d20e5), (1972,0x3d41d20e5), (1973,0x3a41ca0c5), (1974,0x3a41ca0a5), (1975,0x3d41da0e5), (1976,0x3b41ca0c5), (1977,0x3b41ca0a5), (1978,0x3d41ca0c5), (1979,0x3d41ca0a5), (1980,0x39418a0a5), (1981,0x3bc1d20e7), (1982,0x3dc1d20e7), (1983,0x3a41ce0c7), (1984,0x3a41ce0a7), (1985,0x3dc1de0e7), (1986,0x3bc1ce0c7), (1987,0x3bc1ce0a7), (1988,0x3dc1ce0c7), (1989,0x3dc1ce0a7), (1990,0x39c18e0a7), (1991,0x3bc1da0eb), (1992,0x3ec1da0eb), (1993,0x3b41d60cb), (1994,0x3b41d60ab), (1995,0x3ec1de0eb), (1996,0x3bc1d60cb), (1997,0x3bc1d60ab), (1998,0x3ec1d60cb), (1999,0x3ec1d60ab), (2000,0x3ac1960ab), (2001,0x1ea0f3), (2002,0x1ee0f3), (2003,0x1f60f3), (2004,0x1e60b3), (2023,0xce065b), (2024,0xce465d), (2025,0xce865f), (2026,0xcec661), (2033,0x1fe0f007383901c60e006d0364198), (2034,0xb803c010007f03881b00a002f), (2035,0x3c01c008003c81c40dc06102f0124060020), (2036,0x1fe0f007383901c60d901e4072037), (2037,0x5e41e00e004001c40d806803081700b0050), (2038,0x71409a049), (2039,0x1fc0f807b83c81cc0d6), (2040,0x1d00c105b82a4146028), (2041,0x1fc0fc05182040f2071), (2042,0x3c01c008003e81c40dc06102f014009a041), (2043,0x7141aa0cd), (2044,0xb803c010007f03881a009e030), (2045,0x1d00b0054828c132028), (2046,0x1f00f007483981c80c8), (2047,0x3fc1e00e7072038c1b20bc03e010007f03c81a00b0037), (2048,0xe0067028c0e2051), (2049,0x199066832409a049), (2050,0x1d00d5066832418c099), (2051,0x3981ac0ce063821809e049), (2052,0x7141aa0c9), (2053,0xfc07803901c40d903041720b7), (2054,0x7e03c01c80e206d0364198), (2055,0x7c038010007f03c81d80e8061028013c070019), (2056,0x3e01e008003c81d00e206c02c0140070029), (2057,0x2fc0fe04001fc0fa07102f013c07c03b), (2058,0x3d81ac0c105c02dc146098), (2059,0x3381820a303e81c40da04e), (2060,0x3e01e008003c81d80e206c02c0140070029), (2061,0xc0054028c0e2031), (2062,0x204022009002800c004), (2063,0xa2049022810c084), (2064,0x75623d), (2065,0x77e23f), (2066,0x7ce247), (2067,0x81e251), (2068,0x86e259), (2069,0x89625d), (2070,0x8be25f), (2071,0x90e269), (2072,0x93626d), (2073,0x95e26f), (2074,0x986275), (2075,0x9ae277), (2076,0x9d627b), (2077,0x9fe281), (2078,0xe36267), (2079,0xe5e26b), (2080,0xe86271), (2081,0xeae273), (2082,0xed6279), (2083,0xefe27d), (2084,0xf2627f), (2085,0xb0038010007903081780a0019), (2086,0x3f01dc0a303f81f008203f), (2087,0x1d00c905c02a4146028), (2088,0xb0038010007d03081780a001d), (2089,0x31414609c026012008a01c), (2090,0x14006002000fa07902080d4060020), (2091,0x3c419a0b0050027411c088), (2092,0x6b82f81700b7053028013e08e), (2093,0x32016e0af0538260112084), (2094,0xf305602a014a084), (2095,0x9402a00820380148098048008), (2096,0x1fc0fc07d83c81d40da), (2097,0x1f40be05e02ec1640aa), (2098,0x1fc0ae051810407e03b), (2099,0xae054028c082031), (2100,0x1f00b60518104072035), (2101,0x71419a0c9), (2102,0x5f02bc146089), (2103,0x70026010007903081780b80380100064028008), (2104,0xec05e02b4154089), (2105,0x1c80ac0540294144084), (2106,0x1e60bc05c02d4148094), (2107,0x1f80f807a83c81c80d4), (2108,0x3f813c09802080fc076018), (2110,0x3f819c09e04c01840be018), (2111,0x1ec0be05c02dc1640a6), (2112,0x7603901920bc052826c124089), (2113,0x3f81f00ce03c01840be01f), (2114,0x3e015009803c0104072035), (2115,0x38013c08003081780b804f010007c034016), (2116,0x3f01c00ba030010407a035), (2117,0x7f038019c0ba03e81ec0c004e), (2118,0x1c00ac0540180082031), (2119,0xca0550268116089), (2120,0x7f02e810007f03d01b80bc03e01e00ec06402a), (2121,0xbc04e824c11201c), (2122,0x1c009e04c0180082021), (2123,0x1e80ec07403941880a4), (2124,0x1f80ac051810407a035), (2125,0x1f00a804c0104072035), (2126,0xb0038010007f030817009e020), (2127,0x3f81f80ac03f010407a035), (2128,0x11804c01e40c20380100064028008), (2129,0x70026010007903081700a00380100064028008), (2130,0x1f80f807982040c2041), (2131,0x1f80f80798380102041), (2132,0x3f01f00e005182040c0041), (2134,0x3cc15c0ac04f027010006e02f010407c03c01d80e005e01f), (2135,0x3cc1740ae04f010407e03a), (2136,0xf304e0260082021), (2137,0x1a809c04c0254124084), (2138,0x7a030416a0b20520250082034), (2139,0xf804c02000fa07903401840700350100064028008), (2140,0x7602b4146089), (2142,0x1fc0b6057028c08203f), (2143,0x1f80e006e83681a809c), (2144,0x1f80ac04e010407a035), (2146,0x3f81f00b605701e008203f), (2147,0xde05f027c134089), (2148,0x1ac09e04c025c124086), (2149,0x1ec0be05c02dc14c096), (2150,0x10007e83cc1d80bc), (2151,0x1c00ae0540180082031), (2152,0xf406a02f01700b50518270130084), (2153,0x1f40be05e02ec15409a), (2154,0x11804c00e006a02000e806402c008), (2155,0xff07903c41d80d00628304144070), (2156,0x20402d011004801a006), (2157,0x72c19e0cd), (2158,0x3660e005d82700c001c), (2159,0x1ce0cf0548258110087), (2160,0x780300100071034014009a04101c00d405a020), (2161,0x6cc06e035), (2162,0xe406a03300d40520250110048014006), (2163,0x13a05d01f40d603e01e00ec06402f), (2164,0x1d40ba05702ac14408a), (2165,0x4400a0041014806401c00c), (2166,0x7902e816c0b30510248076037), (2167,0x1f00b605402000f207603400f80700370148098042019), (2168,0x5e02d41640a404a01f40f2075), (2169,0x5d81ec07e03c01dc0cc056), (2170,0x40807602200e806c00c004), (2171,0x31418004c0240114080013), (2172,0x38a0a80260120050013), (2173,0x7202b015007602200e806c00c004), (2174,0x7202d01580a8022009002800c004), (2175,0x1e00e407103801b20cc027406a01d), (2177,0x38018a060026012008a013), (2181,0x6e830015809d03e013008002c), (2182,0x3001780ad05502a411807c038013008002c), (2183,0x1b80c406002b013a07c038013008002c), (2184,0x4001820bc0548280132040), (2185,0x10006e030415a09d04d0264080019), (2186,0x5f00fa07a03a01b00b803c), (2187,0x5e013a09904001e40e806802c00e003a019), (2190,0x2020c103e01e00e0060), (2191,0x2000fa07b03b81c00c003f018008001e), (2192,0x2000fa07b03b81980c003f013008001e), (2193,0x1f107082740c201d), (2194,0x1c7062827408a01d), (2195,0x1c1062827408a01d), (2196,0x1cf062827408a01d), (2197,0x1cf07c83140f2045), (2198,0x4001f20e106e0324140060), (2199,0x29c0c506081b809e04a0230114082009), (2200,0x5780c005f02d015809c01e), (2201,0xe406c816a09d02280d403a019), (2202,0x2f407e03e01ec0d4057), (2203,0x1e00e5072038c1c40e006c835019c), (2204,0x5780fc06002f81680ac01e), (2205,0x3041520a60520264110028), (2206,0x5b00f807003681a809802c), (2207,0x4041e20e106001f00f0040), (2208,0x3841b20a804c81e0090028), (2209,0x1c00c506082a00fc07c0380180098028), (2210,0x60010207e03e01c00c0040), (2211,0x9a02d00ca03c01c00d4064014), (2212,0x4900c802c0140094044004), (2213,0x1cb05a826406a019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86100c544b561f4e0f4f078944b4e0dca0807039644b460e0e0701078944b3e1c320e5d080f44b3610620e6f0712838ac0aea101f02ab44b2e0aea0573071c8387c203d12c9842f821840b2512c7874e8132409c512c586538209c19a602f100f98040a25870e7b073c817d40bc2060e8960c21dc10f2024e895fc21d4113e06e3042a44af61056053c895dc32541bd60df3024544ae60452022b087e44ade246a083103de815dc0f32079b07c083d92256b0cc90428807d40c1512b384308217c25620a3b09318491c147e0a3500c544ac610c2085f087180634146a0a3f02c944abe125a0867095684a7c10be0861047f44ab610a60855046c44aae18b20d77068844aa61bd20ced06688078c03ba018e8953c3de41c220eca8952c21a410ce0863043282422254708690433821bc10e209268950c21a410ce08830442824b2253f129d0441822141142088704448253a253b1289094d846041126086f04388218c10ca091a894dc4a2410d6086d089584a5c25320fe3044782244128112998436821ac10de0871049944a5e10da086b043182194121d1295894484a2c251e1291094984a3410d6086d049a44a4e10be0861047c44a4610ce0869049444a3e1106088504a544a36230208930437821c410c60865048844a2e10a60855046644a2610e6087509438227c10a60855046644a1e10ea0873043d821f41289128589008227a25070e61071f8407a25030bff05fa82fe418020bf305fe8365a24ff082f072c815ac0cea0fa0893ec2fdc17de0bf105fc82fb417e60d8e893dc3a74099204e6893cc493c24a60a9e893bc085c1d9d127587108388c21951273870e8397c203d12718775849bc0c66063107b283c4c0cae07b5038a81a0224df0eeb080f8194c24da0f85031781a041e2607148936c3d941daa07b5079881a0224d708630432848aa24d30873044f821ec10fa08f08933c38241c92101e8932c39040cfe049e8931c217c10c205948930c365c1b220bf705f782fc417f20bed05f983d4224bf016700b5805b4198e010906384497610520528892dc21cc10ea0226892cc3d0c1e8205d502e78157a24af0c970076807ac00ee0109008544956106a05d08929c217c10c21249087182b24156205948928c21ac10da02188927c217c10c2124902c982b22249b07cd02f881c1c0fd1124b838b81c641e251249842f82184031a018b055882a7c248d1247842f821840b211245877d81dbc0f7d12438835849022483123d044582234247e089308c08218c10ca117e891fc217c10c208fa891ec225c201a118104318219410de0871048a448ee1c520e2f080f448e61c4e0e2d080f448de10de08710116448d60f7607b903d783e3c0f360f648919c2214114208870444824722463084906f1835841a1e039b01cf448be10620cbd0655837541b9e01668916c32f4197601ff0204448ae226611870435448a613920a79053b839a40e3606808913c32ec19560827006680422244b00f1090380b9c05d11223891083b022443077702a64487e1d86054d03bc448760bc607e303f54486e1d72052502aa448661dee079707cc819e2242f11510435821b41169121581d58212a2427036b01b78368c229203248908c3bbc1dfa0aee8907c1b940dc60ade8906c395c1dea06768905c2c5c12d20f128904c3b0c0f8112078667803c41aa1120584278375c1b9e03d88901c213c1bbe0dd501ec44806201a08a088ffc474c2292013b0192840741b46015088fec46442316100c88fdc21241bc60d5d017080e6a23f3014b0418832f41956020901058455402ce0dce88fbc298414aa09c5038d847a223eb117b088e847cc227e0807057d447ce15e20af50402447c6109e03db01cb447be109e039301ea447b618fe0d8b08df447ae1ce60e7503de447a60bfe07ee88f3c1ca40a060e7488f2c3bbc1dfa09ee88f1c3a9c0bfe07130280447862322089308068219c10d2088d04744477e23ba08030407825ba23bb096b04b681fea23b70893044a4476623ae0b21058583d940ee511d783bc81dc4161a0f6488eac205c1002080d05964474e0296014906d184074064511d188db831f2239f0d51087e80c9c02a20da288e6c21ac10da08bc88e5c4724100e07fd058344726160a0b0303fc4471e108a0da301bd80df2238b11c3038181c1415d511c3857182bd40e1111c1865e832cc105e015688dfc2094199e101d0077803ca237b0ea7076183bf40f76072503ec446ee1b260d91042680f3a2373087f068d8227410dd11b7880e8469c01e511b588d9829d415d607a088d9c1e7c0f3a0a6e88d8c364c1b22084d01e8446be22ca11ac88d6c46ac0ff207ff057d446ae15fa0b070405446a6148a0a41052483a94234a06e3077c81c8c0e5511a78412803c401dd11a5837183be40e4911a380808209a23430adb057081ff2233f05cb03bd81b9c0fb5119d84258354421e603ac88cdc17dc0bf209e888ccc17dc0bf209c688cbc2b7c15d2106a88cac2b14158e106a88c9c29041486106a88c8c21b410d608a508928449c22520855044e8223c112208ee88c7c20b4203a015300aa446360bee05f904fb4462e110a112304508219c10d208e688c4c210406a9118788c1845641105118586d9836bc033511838471845641109118184498226222ff086f04388246a22fb0ec1075c829c222f7111d058182bcc15f2080a88bcc347c1225117787d283e241e6e07d488bac296c149e06e088b9c2944144e0e5902f383aec0add117180a7805341b46101d0191445be1b5a0da900cd445b61a3e090288b5c32fc197a038301c08369a22d30b05057c82bcc0ffd1167837281b9c14951165857882bd415ee07f688b1c297c149e077488b0c3aec0bda056f02b6839640f3e0a5288afc2c54165e077888aec17240fb9115b82f681faa22b310ff0433821a411b91157875f817040aa91155865e832cc105e015a88a9c32ec195608270084445461146085908a584534229e11370441822141175114f8437821c4116d114d8433821a41165) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x85504298217c10c208b0897ec215410a6086704348230225f712eb09788219c10d212f3097b84be4201a085f0430823da25f3086904338218c10ca0904897bc222c111a12ae897ac21a410ce086f04388249225e708690433821ac10da09208978c4bac25d212dd0435821b425da12ef07f1821bc10e209308977c21b410d6086304328242a25db086d04358223c1122093c8975c21cc10ea089f043d821f4128512e9842f82184112e088b0446823fa25cf12db096f84b8425c612e5045084b7410be0861047e44b96110e088904a644b8e10e6087504a344b8610a60855046a44b7e10ce0869049544b761126118104318219410de0871048b44b6e10d6086d049b44b660c0604e9027f44b5e10be) (ReplayFast.packedGroup 2 0x986c215410a6086b043682312261712fb04298215425fa12ff098184c14260e1309044a821ac10da08c48984c215410a60873043a8232a260f08550429821dc10f208ce8982c215410a6085b042e822b22607085504298215c10b208a68980c3be4047606e307198193a25ff))))
def a2 : List (Nat × Nat) := [(2214,0x1c105a826406a019), (2215,0x1c705a826406a019), (2217,0x23c03e00f806802c009), (2218,0x25806c01e00b4054009), (2219,0x30416a0a90530290110028), (2221,0x8003f41f40f406e030415a07c), (2222,0x8003e41ec0f406c0304132078), (2223,0x7e03e01d20a903e01e00e0048), (2224,0x1fa0c105682a81500a40380130058028), (2225,0x7e03e41d20a803e01c0090028), (2227,0x3e41b20a804c8180090028), (2228,0x8083e018007e03c01c00c0040), (2229,0x5c01e008003881b80ca009), (2230,0x2940c105a81a80b404c025810406a00a), (2231,0x9a01a40ca03c01c00d4064014), (2232,0xe406603200ec05e02b011004800c004), (2233,0x1c00c105a82a81500a40300130058028), (2234,0x7e03e41b20a803e0180090028), (2235,0xfe07b831c16c076), (2236,0x2940c705a81a80b404c025811c06a00a), (2238,0x1800b105481c008002c), (2239,0x1c707c82d40f2035), (2240,0x7803901c60e20700364198), (2242,0x9a01b40ca03c01c00d4064014), (2243,0xe4071036419805a827406a01d), (2244,0x5a00f00690330190090028), (2245,0x1e10cc02740c201d), (2246,0x3e01820bf05d81f80f001e), (2247,0x6a01d00b0056022009002800c004), (2248,0x1c50da027403a019), (2249,0x7141800a80260120080028), (2250,0x7141800ba026012008003a), (2251,0x7141f00c003c0130090040), (2252,0x30417e0bb05401f805001e), (2253,0x3201820bf05d81f809001e), (2254,0x7e03c01dc0e406602d01580a8012), (2255,0x4001f20f606482a4132078), (2256,0x8083e41900c003f0180090040), (2257,0x4780bc03e010007c02c00e), (2258,0x4001c20dc0648280132060), (2259,0x8d017407401e00e806c02400a), (2260,0xdc06002a013207e0300120080028), (2262,0x4041c20c003f01f00e0040), (2263,0x40418007e03e01c00c0040), (2264,0x2f407c03d81940b403a), (2265,0x3f41e20ed060013008002c), (2266,0x3c41da0c003e013008002c), (2267,0xba03a011007803a01b009002800c004), (2268,0x7f838a1c00da066028c06602b0138090006), (2269,0x2f407e03d81940b403a), (2270,0x2000f907883b81c20dc06081e40e0060), (2271,0x2d00e804401e00d802800c004), (2272,0x25806c01e00b4048009), (2274,0x37418009d03e0180098040), (2275,0x7e03901c00de06a033019009c022), (2277,0x4041c20c003f01f00f0040), (2278,0x1c50608264082019), (2279,0x3901980c805a02b015005e02b011004800c004), (2280,0xba03a015808803c01d00d804800c004), (2281,0xe406603200bc05a02b011004800c004), (2282,0x2020f106081f80f8060), (2284,0xea07483901c00a905101c00c0048), (2285,0x1e00e507203881c00da06c835019c), (2287,0x2020c103f01f00c0013), (2288,0x1e00e406d036419804e81e403a019), (2289,0x3fc1c20c104f826812c01e), (2290,0x1c20d104f01c009c01e), (2291,0x2000e106f037014009f04d02580c001e), (2292,0x8003fc1ec0ee06f030413e07e), (2293,0x2000f107703b011e070), (2294,0x12c07402200f006c00c004), (2295,0xbe02000fa0790360170078035), (2296,0xbe02000fa07a02e0154078035), (2297,0x8083e41c00c003e01c00c0040), (2298,0x20207c03c01c00c0040), (2299,0x4001f00f6077030415007e03c013805001e), (2300,0x5040d603e01e00bc05a009), (2301,0x5d00f007503201840ba01d), (2302,0x1f80e406d036419804e818403a019), (2303,0x1c80cc06401780ac050025011004800c004), (2304,0xfc07c03901c40e006d0364198), (2305,0x5f010007d035817007802b), (2306,0x5f010007d03781ac0b803c), (2308,0x4001e20ee07603a0182070), (2309,0x3e01b40d606a03300f004c), (2310,0x3b01c20dc066832813a04c), (2311,0x3841b20c004c81e0090040), (2312,0x1c20d106001c009c040), (2313,0xfa07203881b40cc0640140094044004), (2314,0x5d80fc07803b81c80cc056), (2315,0xe406c83500b504c80d403a019), (2316,0x3c41de0eb06e033418804c), (2317,0x2e016a0ad0548298110028), (2318,0x8003fc1fa0f406e02ec16a07c), (2319,0x7883241820b80548298110028), (2321,0x3e41e20b80548298110028), (2322,0x1b807c03901800ba05602a013003a01b), (2323,0x47807c03700f8068032009), (2324,0x1dc0e0068032815807e030013805801e), (2326,0xa001f40c204101f00f0070009), (2327,0x25c06d03580f805e009), (2328,0x3e01e00ea064026012008a004), (2329,0x3c21c00cc02d40c2035), (2330,0x2000f207883a01a00b005782b4144070), (2331,0x71c09e049), (2332,0xa90510248114089), (2333,0xc90510248114089), (2335,0x1b307c83340f204d), (2336,0x7803901c40e0066019a04d), (2337,0x7803901c00cc033419204d), (2338,0x3c41dc0ec0738324160070), (2339,0x6cc16e0b5), (2341,0x1e40df06a033c13e092), (2342,0x3f41f40ec06a82d413a07c), (2344,0x71409a005), (2346,0x1f40bc05d82c815409a), (2347,0x27811404a01d80bc05402000f805801800b), (2348,0x3741b60be05d82c815a03a), (2349,0x72418a045), (2350,0x1c80b40560294144084), (2351,0x15c09e037014007c03001780a804001f00b0038016008), (2352,0x1cb8e0a06b), (2353,0x6cc1760b7), (2354,0x32c15c09e047821809e00e), (2355,0x14a0a204e824811a086), (2356,0x1c90cc032413a01d), (2357,0x72036a1b20cc027403a019), (2360,0x1fe0f2072035019e0cd064031c144092047021009c046), (2361,0x19e0c7051024811e084), (2362,0x1ec0c705f02e016e087), (2363,0x3901a80cc064031409a049), (2364,0x1b307003000c0040), (2365,0x3601700b504e826412c088), (2366,0x3971c141cc0e4), (2367,0xec075837019a0c405802b414804c), (2368,0x3a11c641d40e6), (2369,0x1560a204f824811e084), (2370,0xfc07c03981c40e006d0364198), (2372,0x7241f2079), (2374,0xf007203881c00d90660192049), (2378,0x7c83240f2049), (2379,0xe286d41f2079), (2380,0xe387141f2079), (2383,0x1c00d906601f2079), (2384,0xf087041f2079), (2385,0xe387041f2079), (2386,0xe086d41f2079), (2387,0xcc064031414a044), (2388,0x2640b203f810407e033), (2389,0x28c0c6033013808e017), (2390,0x19907c83840f2061), (2391,0xf907083040f2061), (2393,0x1b306702a009c028), (2394,0x1820bc05c0280102031), (2395,0x8003c81e20ee06802c015e0ad055028811c070), (2396,0xe405a02a013c0920470110048014004), (2397,0xcc056027011a087), (2398,0x1cc0b6054029c144086), (2399,0xe607241c20d9), (2400,0x72c09e04d), (2401,0x4001fa0c105d82bc11a040), (2402,0x4780fe04f017807c03a01a), (2403,0x3601700b504e8264110018), (2404,0x6cc1760b5), (2405,0x3b817c0b0057828812e092047023410802e), (2406,0xee05f02ec1600af0510264124089), (2407,0x15e0a204b824811e084), (2408,0x1fa0f206e835813a092), (2409,0x7e83e41c20de06e0340140099), (2410,0xfb06b0350136092), (2411,0x6cc076035), (2412,0x6f036c1760af050027c11c01e), (2419,0x70833c0c204f), (2420,0x1c00d986601c2061), (2421,0xe486601c2061), (2422,0xff87141c2061), (2423,0xe286d41c2061), (2425,0xe287041c2061), (2426,0xe387041c2061), (2428,0xe086d41c2061), (2430,0xe086641c2061), (2431,0xd986641c2061), (2432,0x3841920c6062026408e045), (2435,0xe586641c2061), (2436,0xe486641c2061), (2437,0xf007381c2061), (2438,0xe286641c2061)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe230a1084edc27aa0711038781e94109e07eb02f8820dc0b4605e902f181394104604d3029785204135a098b04cf8335c28f914818a3d8337428fe09d1054982994152e0a8700dd833e407f601e90073807ec020a02068a3fc33cc28fa09f104e58276413ea01bb00ec8051c07f601fb00ad8082228fb0cf30651807942346020700b0807f403760191053d8055a28f709df0580829cc15960a8b06518334c19de014709ce8056c02c114798a37851d410b608af042984034230208630432821bc10e208f48a3bc223410ea0fa904308217428da07bb0a37851d228eb147304498460410c608650437821c4123114738429851c4112a0879043b8234228e30859042b822a228df086904338230c10a6100d043182194120d146d87ad83d541082077c8a35c223410560f6307ad83c0c1eaa1469029f837ac1c4a0ed10745819bc0f86084103be451a610ea0fa9043083d8c1e220f0307aa838c41d160e0b076883b2420ae13d503378387c1c4607c303de821c40a8e08c7042981394104204cb04868218c201a143b04348219c1245146787b183d6c1e120f5503d984e9228cb0f630788839741cc6101e8a31c3c0c1eaa0ed1033645186058e0ce101d8807fc0781145f87d483e940b76052f02fd841fa28bb072709854516e1cce04fc8a2cc260c130a0fec8a2bc3d8c1e220e8b09ea8206c089d145584158150228a701ef009e80594027e016e8a28c2a84141e0f648a27c260412f20f648a26c208c1f520f09083f8135228970a31054082994025d14498a23828c414ca0cf68a23c33c419de0a288a22c07c403e60a828a21c39fc1cde0827027e45106105a055c8a1fc177c275a10e88a1ec20a40a55143b8436821ac2872089d04488223c127d14398436821ac10fe0881049c450de0eea064703f0450d6103a0df106fb8118a28670e7f07408184410251431873783a041062052f02bc450be03c200cd08d1450b60fe207f30799450ae10660cbb06558468c033e01a48a14c335c194a0cc68a13c209c0a091425855d82a9c21c514238434817340bba086104328226a28430edd07114507e28260b948a0ec506c174d141b8a0c82e822833141705ce4505e282a0b988a0ac504c172514138a0882e32282313d906f68503c184a0b8905c24503e27b20deb05c382e0c16fd140d842f8218428160a3908718063414660a3d09644502e24c61247051e828cc25ad140980f680354234514078a0283bda280b067703dc839ea280707b703da83d92280312ed09778227410fe0881097344ffe1d2e134c89fec374c1bba03d9088a82144109207de89fdc1b0c0dfe0f1289fcc34dc05fe0301018480e24198e026701c2808f227ef134d026744fd61efe0f8503e144fce05de0ca306638043402d613e089f8c3d4c1eb2077c89f7c3e641eca0edf03d644fb610620e63029c84e2a27d7106b09f444fa6251a0883044282284110e088904a444f9e10de0871031644f960f5e07a907b244f8e0f5607a707b244f86186a01f309ce805941046082b022744f7e1cc20e5b080f44f7612a201f301f28040c07d513db827a813dc0be604ee89ecc2e1c17120b8105c182df416f60c1d060f82dfc170a0df289ebc0bdc07aa03e089eac39341ca6101e89e9c1b740db606d9042a82234110a1181044b44f460c560629080f83c4c0cb113cf81ee80f7c01f513cd863484f2a27970353067f804fa2793071f039083c1a278f080107618183a278b03c5018380654075e082904208152a27870eab071183e34257913c1842083e040efd13bf8619810ea277b0ea907558155227770f7302b28382420e513b98758814940a62056f09db44ede1c960e51080f44ed60f36079907b244ece0c02058f083144ec61d6207af03d483d940f36052702b644ebe079603c908df44eb6105e056a89d5c0b7c05c20a1a89d4c0bb405d609f489d3c3c1c1dfe083d03cf81e840e1513a5841f81ec40f52071d07b283c3227470eab075684d92274309df04df83d92273f083700ea807440ad20a7e89cec07cc2345139b89cc833fc19f60a2489ccc298c145e0cf689cbc4cec1a01139589c9833d419fe0a2a89c9c291c15120cf089c8c101c08160b0289c7c1fd40fde084d02ed81f92271b01d100ea827322717136502b9820b40ac2055a89c4c3dfc1f260f6709a484c7c2651138789c28340419fa099689c2c265413560cfe89c1c103c07fe09b689c0c37d41e160ed289bfc4d3426f60e9089bec33cc19e2099489bdc209c264d137986528329c13111377867f833ec13251375865280bb426451373879883d141da60edf06f944dc610aa0853040b8235c1d8607bc89b7c3adc26ca1369071184af226db01bf00e0806e4146d136b83828202c0e591369841883adc26ca057502a144d9e1caa0ebd074544d961062057689b1c33bc19ee0a2a89b0c3294194e09ce89afc4d74081a040901ff82ce226bb135b058182c1407e5135b820180fe4160d135984f08278c13ca03f089abc3294194e135504e78103226ab0ca506538274a26a7131b09a282bec15fa03f289a8c21240f9d134f84f6827e406d9134d84138140a269701e700fc44d261dce0ee30783837cc1da51347842a8214c11a6067289a2c4c6c080e03fd058344d0e266601ba89a0c4cd4135609b5020644cfe1d720e55074544cf61e9a0e45077244cee26720cf3067c8298a26730a710544833ba266f05c5093d44cd6081e040b04d744cce20aa039301e080eba266301d100ea8073414d1132f842a8214c11b607f48996c0ffc263607f48995c37ec1ec213288994c3b7c1e0e0f0d076983d941bed1327827e8140c104a0f4d0722813c409d51325817680bac13c913238696809ac05fe03088990c3e9c1f3a0f65076f837ea263f0df306fd8196c1da60f65078444c761e7e0e3b033483b92263703ff0207810241661131987d483abc1d26059b02cc8432c0b39131787d4821240b3e07d0898ac07e401ea02048989c3ea41d5e0e9302df817140b351311871d839041d15130f879c838841da5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14910535829ec14fa00cd01d28067a2923148f01048522c02b60a9300a34523e15aa0a6d0a454523603b610ae8a45c06e419c208910103808240782015b00ab804d4026e1489056082a5c285e0ca28a44c33ac1f520861042380fec07620fff01d08257c15060aaf08b84521e19c2066b04218207c108e0fa707b183d7c1e220fa307aa84edc203e07a5040c8393c109e07eb04a9826c41372099104c58266c136609bd041b831ac19f20d3101288095407f601e900fd851840402024d01d18331c047e0c9d0108843f2290b0fa9043083e8c0b52121708a58453c10ae11368a41c210c103e0e310446821d4107e0fa9043083e9c1ec60f5f07ad83c241e220fa307aa84034230208630432821c4229e) (ReplayFast.packedGroup 2 0xa4dc19ac10860875041583e9c1ebe0fa307aa83384037214870299814c4293207a5042781fac106e149704f38274413e209f504eb833cc03be03fb01d2851822933136703cf826e4137a099f04dd80fec19e613428a4bc206c1086081f07af83d54106e056703d284aec0bca148d0a4a4525629260cf9067982992292701b90670807f4041a))))
def a3 : List (Nat × Nat) := [(2439,0xe6067031c12e046), (2440,0x1a00cb0580280116088), (2441,0xb905982a4132032), (2442,0x60027010005c02080f8078030010007402800c), (2443,0x1f00f50720350166095), (2444,0x3d81700b4059829812c032), (2445,0x1fc0fc07802040c2041), (2446,0xdd067032c11a04a), (2447,0x73039019c0cd065831c116046), (2448,0x3ec1cc0e406d033819604a), (2449,0x33810006102f01700b004f025011804000e), (2450,0x3f818009e030817c09e040), (2451,0xde065828013e09c04b024811c01e), (2452,0xea073039019c0cb0638228094046), (2453,0x73039019c0cb063828c094046), (2454,0x2000fc07d03d81e00ee06f02040c2041), (2455,0x19908003fc1f40f607703841bc061), (2456,0x1f80b4056010407a01d), (2458,0x3e018009c04081c40c201c), (2459,0x36016a0a904e826412c088), (2461,0x1e00c005702b00e0031), (2462,0xce066032c13604a), (2463,0x34015a0a9050027411c088), (2464,0x3e01e00c004e02040c201c), (2465,0x3e018008003e81e40d005802080d4060020), (2466,0x3f81f80f006002040e2061), (2467,0x19907603841b80d00668310118061), (2469,0x14006002000fe04101e00c005e020), (2470,0x1bc0a004f826812c08e), (2471,0x7f03f019809e03f01c40da01e), (2472,0x1f80f507903901a80b4), (2473,0x1fc0fc0780300102061), (2474,0x1f00ae04f01e009e00f), (2475,0x7c030015c09e040818409e00f), (2476,0x7f03f01f00c004f020408001e), (2477,0x3f81f80c004081e40c2040), (2479,0x1fc0fc07c0300102061), (2480,0x1800ae04f013c08000f), (2481,0x1800ae054010006202d), (2482,0x1dc0b005782a814c08e), (2483,0x3c41a00ad050027411c088), (2484,0x1e20ee05b82bc15408e), (2485,0x7e83c41c20de06c034014009d), (2486,0x1f00b40540104072019), (2487,0xf1077039818e0af05502a014408e), (2488,0xcc83c41dc0ec0708340182061), (2489,0x7503981be0ce065831c094046), (2490,0x19c08003081700b004f025011804001f), (2491,0x1580a804e01c406201c), (2492,0x15c09e04e013c03800f), (2494,0x1800a804e00c405e01c), (2495,0x3781960a004f827012c08e), (2496,0xe6067031c126046), (2497,0x3f81e009c040818408201c), (2499,0x1e00c0054027006201c), (2500,0x3b41d20ce065831c094046), (2501,0x1dc0ea05802bc1580a6051023811402e), (2502,0x3f015809e02080f403c01d), (2503,0x2000ff07e03d81e40ee07503781b407e), (2504,0x3f01f00c004081c40c2040), (2506,0x1e00c005702a0080031), (2507,0x1e00c005702b0082031), (2509,0x1e00ae05602a006202e), (2511,0x1fc0fc07602c015408c03f010407a01d), (2512,0x3a81cc0e4060027808001e), (2513,0xee05802bc14608e), (2514,0x1e20ef07303901be0d606702bc14409e), (2515,0x1e20ed06e835c15a09c), (2516,0x1fc0f304f01840be04f), (2517,0x1f80cc05181840ba01d), (2518,0x1d80b005682a814808c), (2519,0x7f03e81ec04401e00d802800c004), (2520,0x1e40f107782f016a0af05682a814402c), (2521,0x3e81780bb05b82d415e0aa), (2522,0x1e40f1076839815a0a2), (2523,0xad051024811a086), (2524,0x1780b505782b41540a9053828812402c), (2525,0xed054029414408d), (2526,0x1700b0054828c110028), (2527,0x1880a404a0230110085), (2528,0x1f00f007483901500a7), (2529,0x6382d81500a7), (2530,0xb083e01700b405802a411008003c81d00b003c01c00d4050014), (2531,0x3fc1e20c105f02f0140040), (2532,0x1fc0e006f833813c05e), (2533,0x9402a00f207101c00a404c008), (2534,0x9402a00f207101c00a404c019), (2535,0xbe03f010007d03d01d00d801d), (2536,0x1e40e706a03341960c90638288124084), (2537,0x72038c1c40e003641ae0c9), (2538,0xcd051024811a086), (2539,0x7e038010007d03a01b00c205c02c0140078020), (2541,0x3f01b80c005a02b014009d04a023007801c), (2542,0x3c41c209e04001fc0ec07103701840bc02f010007c03400e), (2543,0xa204f824811e084), (2544,0x4b823c0c6057023811008703f81b80bc030017808003e00e), (2545,0x1fe0f207883bc1c80a2), (2546,0x1e40f1077839015e0a2), (2547,0x71c192087), (2548,0x7203881c00d90660192049), (2549,0x7203801b20cc0334192049), (2550,0xee075039c1600af0560288114087), (2551,0xf207883bc1c80da065828811404a), (2552,0x1f00eb0748320150068), (2553,0x31815c08e044021c0fe06e030814006002f010007c018008), (2554,0x4001e20ec073834018e0b0), (2555,0x37814009f04d026411c087), (2556,0x33810007103701b00c205e02e016009e049018008001c00c), (2557,0x3c81c20dd06c835819a092), (2558,0xbe03f01f20f607402e00fa078035817009603c), (2559,0x1bc09f04d026412c08e), (2560,0x38c1c50e006601c2061), (2561,0x1fe0f2077839019e0a2), (2563,0x10007883b01d00dc06683280e004c), (2564,0x8f01780ae037017808003e00e), (2566,0x1b306002a0080028), (2574,0xb98223), (2575,0xaf8213), (2576,0x1cc0d6067032018e0a7), (2577,0xfc07803881c10cc02f41760ab), (2578,0x6cc1f80ce05b02d00f804e), (2579,0x17c0a004f826812c08e), (2580,0x88014009e041018007c018008), (2581,0x7602f00f8070037013007c02c009), (2582,0x4001fe0fa077035c17c07e), (2583,0x8f0178082037010007c03200e), (2584,0x17c0b705782a8152089), (2585,0x3e41e20c105f02f0170089), (2586,0xc8054028c130089), (2587,0x10007c83d81e80f10648314112078), (2589,0x71838a1c00da06601e2071), (2590,0x1c80b40540294144084), (2591,0x3b01d40c105e82c015c0ad052028811808a), (2592,0x1d40ae05602ac14408a), (2593,0xde05f027c12c089), (2594,0x1e60b605701fc07e01f), (2595,0xf305602a006202f), (2596,0xf305702b0150031), (2597,0x3cc1680ae05602a005c025), (2598,0xf607982f81700a604c025c124086), (2599,0x3a81cc0e40600260080018), (2600,0x3a81cc0e406002d0080034), (2601,0x5702a00fe06e03400e006e03001780a401c008), (2602,0x1cc0b605702a014e0a2), (2603,0x1e60d006683181600a6050025811c088), (2604,0x38a0f30660320130018), (2605,0x37817c0af050027c12c01e), (2606,0xf007382000e106f03601a00a0), (2607,0xf306082dc15e0a9), (2608,0x7c02000f2076034012408203e01e00e0060019), (2609,0x1e60dd064031411a084), (2610,0x7982bc11e084), (2611,0x1e60f1077837c15e09e), (2612,0x7e03c010007983c41dc0d006403141600a9053828013208e), (2613,0x7802000f807983c41dc0d006403141600ae053828013208e), (2614,0xf807983a41900a8), (2616,0x19d07882640e2019), (2618,0x1e00e407103801b20d403c4132071), (2619,0xf007102000f807983c41dc0d006402c0150099), (2620,0x1f80f007203881b207882a4132071), (2625,0x3c01c40e006602000f807983b41c20df06e03201700a9053828013208d), (2626,0xf007203881c00d403cc1700b50520264128019), (2630,0x3cc1740ae04f010407e01f), (2637,0x3c01ce0e304001fc0f807983c41da0dc068032c1900c0054829c14009e047023411408803401780b004b02080d4038019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7250372846941076072904238542c03fe150701e08279c0762071301d282c4a2a17040501fd854242576079d04f982cdc0e25150982b381e7c0c2209f3059b8141a2a0f0c6b00ef833cc01920cdd0a30807fc074e03a901008080c040a024d01e08039401f200f501d7833341b02039501c983544244a029906988331c04820ca706884541613aa0a9b054082aa41546071306798077c155a03a501fd851822a070fa907d1806e4036205a9054d454061f4e0fa3041b80754039a05a50a5282aaa29ff0fa907d1853dc29f605a88a7ec210c1f4e0f6307af83c441f520fa307d283d541066053302d984edc27aa060503d28529229f70cdd0a7c8207c29ee0aa9055182a6c18d601e105408328c19e6142f01038043403fe0cc70202834c415560aa503ce453e61ec60f110298853d427a914f7866e820ac1ec60f5f07ad83c34019214f10a7a814ec29e60df30711853a41dc208be8a7ac210c1f4e0f6307af83c441f460f550418814c4276e07a50a52818140bc205750416838e40ab514f3841583d8c1eb6053b0a7784aec0f3d14f187b183c4427aa066b03ce8388c0a6214e90a77453be29da0abd058780334285e0c6b00728043a29db14eb055f82a0c07260405067980794075e01ff01e0453ae019a01e108d18081c021e00e5065e831ac03fe0b110202453a6194a0ca3034182a4229cf0843077e838c41d16081f08d2821d40e4a06e5041d81ca4107e082b044183ea410c20fa707b183d7c1e120f1107d183c0c1e1a0f550a418214c09be04db0a428528c19b614a7042c8225410f208770988819ac1dd2070f033e819ec10fe087103888533c0a5e053109db8407c0f4a08190a52820dc29a214e5058482a9424160ab7058c831ac019201bd0066807c4074a00e500cf8068a29cb084f07b183c44203e081904488336c10ea0fa904308211c1ebe0f5b07d183c341eaa0251012a8094c17ce0b8505fe840fc24fa0beb05f482f9429c60a1104ae82aa415460aad054d831ac1a6201f101d2803341fd2019f012580efc034a023f01d98468c0426021101cc83274073a101c8a71c5384037a01ad055e4538601920837066d8211c29ae14dd007f8537c18d614cd00728333229bf0ab5058982c3c019a01f101d280394285514dd841b8336c1e0600f9007a8333c01ce02e301328098c17c20be305ef82f7417b60fd30a698536c29b20b0f0635808fc01ca02448a6dc3174193a00e501228043c047e11a3055a82c4c03e114d9878882e4416fe14d505c182e8c17160b9f05c782e6c172d14d786758339c19da0a0300ac80664033914d585e682f1c177e0bb905da820dc108e0f6305d2843f417520bab05d782ec417660bad05db82ef417820bc505e482eec179e0bc301d48178417960cf900f0807f4033e020c8a69c211c019a00cf00658284c21f914d1866d8211c1382095504f3827c413aa09eb04eb831ac1a6201bd00648094404aa14cd007a80b8c04ca023f01228039401a600d1087e4533e0cd60cdb04218207c108e0fa707d1853241382095504f38274413e209d504f5827d418d60d3100de8032404a202550a65827cc0f3e14a502458272c106e081906778533401f200f50132808fc0486024501248331c01ca015b06288051c23a114cd8698831ac048e00ff011f8090401ca021106bb8316421f914cb80eb80e4c07e202e501d7803d4077114c983358336c103e0fa707d18209c295a14c3054082a4c152e0a8f0064806f404a202550a6385294152a01d701c980fc405ca03af007a80ee2298f0a9300de80324151e0a8d0698831ac12b60a09066d8210c103e082b042383d8c1ebe0f5b07d483e941eaa083702b381e942576048b05328213c0a7608190419816cc107214c502f082a1c01ce00f90123803fc047e02410072808441aee0c59087e45316152601bd006482a3c152e0a8d04ad8282419b60847054580fec19f21461098a85304074602e3064e843f229870cdb04218207c10ea082b044183d8c1ebe0f5b07d483e941eaa0ca30a58820dc0ace07a5095d8213c0a76083302d9820e4296614b502f0852dc297614c1055482a8c154a145106988070403fa0cc701004530619b60847078483c0c1e1a00c90a5f82c2424160ae7058c806f407f6146100fe84c540746020501e0803e4075e122501ca452fe19b614bd06988098c15ba0b13058780fec262914bd866d852ec29720cc70132803f401e914bb806c8037c18d611a3056e8081c03f914b98663808040486010d011f8468c15ba00db00fe452de19e60cef0539452d619b60a6d056682b3c153a0cef0635834c401920cc70121803f4047e00f50132452ce19460827066d8039c02060111007c8037401920aa305528299c1a62149e8a58c328c104e0cdb04218207c10560fa707b183d7c1e220fa907d183d54294a07a502b184edc0a6612550a5782b5c157e0b33055582cdc01ce01eb0066806b4074a010300cf80692295f14a900e4852aa295b0f1107868209409d914ab86518209c19b600e700f58040c022200f7007c80b9401920aa48a54c22441f520861056a82abc153a0ad900de80fc4019a01f101d283ffc033e03be8a53c210c1d160fa707af83e8c1eaa133f082b813cc0f4a14a48a52c1fac109d14a3877e838c41d16148304298210c103e0875041f83ea410c20fa707b183d7c1e220fa3078683d5410ae0895043c821dc2622066b077481c440e1e067d033d821fc10e214a104ea82a8c13460aa5066a831ac267e0e4f069881e9414ce101f0427814c40fd60a81041b81794293e0a9c8a50c38c41d16066b09888210c103e082b07af83d54293a08bf030684444107205d9041b8159c0f4a05ef04d8826e41316099b04d9826f413520c6b00de833541a62149f04cf8517c134e00cd01d28067c035201a301df8069401ca03b308d18064c195e01568a4fc328c19de014706638056c02b9149d841583d8c1e22149b04ef82bfc160209ad066a806f41c9e101f0299814c415661445054580334074a0ca308d18067c0349) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7bd03dd821040a8a054702a48216c29ce0867066e838c4294e0e8b0434853e4103e083b0394820fc10560f6307ad83e8c09be04db0a7e814ec1c4615010a81853fc2a26151102d4854122a2709d7055a82a0c0e2207130635833cc15720ac106958329c06f201e706638059402d515118064821c419ba081f08d2821d41dfa07250372820ec0e52083f044183ea410c20fa70a8782744151a0a93038881c4c2a160881044882a5c074a01e307ff8518407de03b901df833e407d200f900d0829940386082502b18159c150e05d08a87c3374103e0efd039281b94234a072906798077c2a1a09f1058781c440e260c6b058e82cd41a560ca701bc8331c02ca016a8a86c077c19e6081b066e8207c1dfa) (ReplayFast.packedGroup 2 0x2a3b0cf30a8d827c413e6150b01c9807fc075e03c08a8dc33cc0e220713044885464166a0b370a8580e4c03fe03af01e04546611020cf307d4821842a2e01ff010580f041ffe0b1d065380de402c9151781fd80fd416651515844183bf4234a07250372851dc1f520861043a8223428f2))))
def a4 : List (Nat × Nat) := [(2639,0x2b00d805001e00ec05e02d010007c018008), (2641,0xf007103801a808003e01e60f107683841be0dc06402e01680b0054829c14009904701a00b001c), (2642,0x2000fd07d03d01b80bc), (2643,0x10007983c41da0dc06802c01520a004e823811001d), (2645,0xf306602d013807d02f00f007602f00f807403200c), (2646,0xf304f027013608a), (2651,0xf306002b006202f), (2675,0x7103801a808003cc1e20ed07083701700b0054829c1480a004c82380d0060), (2684,0x10007983b81da0dc06082c015e0a9053823811a041), (2686,0x8003cc1da0dc06082e016e0a9053825811a041), (2688,0x10007983701700a404a010407a01d), (2689,0x7982e016c0a404a0104072019), (2693,0x10007983c41da0e106f83041700b0050027011a08704081e408201e), (2698,0x7102000f307883b81c20dc058029c140099047018003a019), (2699,0x1f80f807982040fe041), (2702,0x7803901c608003f01f00f307883b41c20df06082e01600ae050027011a087034016008203e01e00e006e035017809804001e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x87d044f8403410ca155103de81eec0c86087108c0821a410ce155706f5854cc294a05e88aabc3d8c1f520861042a821f4113e100d0aa881ef427760865073b83d6c1f4a154d070f8550c2aa615550a2a820cc201605b28aaac20c40ae91553842183e9c1ebe0f1107d183c0c1eaa060703028529420ea07a5085984d9a2aa3086504318553c2302086f0438824622a9f08650431821a410ce09068aa6c20ac1ec60f5b029f855122a970fa9043083c0c1eaa064903228382c0c82087303dd81f0c10e2066f07638551c2a9211810a1d4552610c6086504864551e10d208670491455161ec60f5b078884af4203e1369071c4550e1be6084307d383d8c1ebe0fa307aa820b40ac6055b03d284aec294a05e48aa0c3bf40e4a0883078183d54234a06e50446854f410da14690a35851b40f86153f07458382c0cde0ed08a9fc3d8c1eb60fa907d28389409c204d9095e820cc0a8605b28a9ec3bf40e4a06e504468469410ea083b04158220c1f52086107d1851dc1c620e8b040f851e40f7a07bb0420815240a8a0547042d8539c10d208670a7c854bc2a621533040d837cc0a66153909b38159c1cb209b904cf826ec134e061104d9806cc03be153b00e78268c0b55153b84d8834c41372040504cf833cc13220953043a8211c1f520fa30a9a816ac072603af01e080f0c077a01ff065d832b419ae0241011f805a402ca098b010a8084c1b8a05f708b8826a22a73084307d383d8c1ebe0fa907aa81e942882105704dc8267c1376099b04d3833cc080a01d300d98077c2a6a153700a3826a40bba12550831813c42959153786798056c0412017100ff805a41959153584dc81014111a0fa90430821941346100d01c98214c075e0ce101e0807fa2a67084307b183d7c1e220f5509db84f540f491531841583ea410c20fa707b183d6c1f46079f03ce852940bde12bb02f4814ec10ca14fd08068136c10a5152f844183bf4234a07250372851dc1c620e8b07d48218410ea088d0a3c81ef40f76084102a28151c0a92085b0a73821a410ce14f90421820ec0e520fa707b183d7c1e220fa307aa8529c2a2a085308068218c10ca152d09db84f540f4a05e90a52454b6039a0cdd04218207c1c62083f041583e9c1f460df302998387c1c4604e50438820840b4614a50308820e42a4615210413852b42a4e15290a9582a54072603af01e080f8c03fe03d5067c80b9414ca0a8f072c454ae039a0cdd07d383ea419460cf300ff80814041603c1007c805a4075e00e7041680e4c15ae05d08a94c209c10720cdd01fd81014166e0a9502fc8328c15ae00e7007c8040c022115278413820e419ba0a9305998328c19e6152500ff80fd4166a05f9056a8039c01f2010300884549615260ca307d383ea4040a020b007c805a401ce082d056a817422a4701bb00d582af22a4308390a8f82af415060abf0a85833cc072601ff01d780f022a3f08390a8e8274415260a950389817dc2a160393054b82a1c075e03a500c380efc0341) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x729044183ea410c20fa30ab3844b410ea156f0ab8821b42ae608690433855a41116100d0aab821942aa20deb07048381c0b8607bd0a99816b40bd11573843a8215410560fa9043083d8c1eb60f09078883e94253e088b08c08403410e208650711850842786053f0388820cc0a8605b90864816ca2ae30f0307aa8382c1da1156f844183bf40e4a15410ab3844b410ea0e77042a83ea410c20f63078883c0c20ae0e5309ea842cc1c4608710ab68460410d6086d033781ef42a92143a8ab6c3d8c1e2213d5070f8394c1eaa0e590839839341dfa088307d4821842ad2088b0ab58403410d6086d03378551c0f79156b8433821a410c608650aae8170c20e915698433821a4237a092e8ab3c39dc10aa083b07d4821841ec60f09078883c0c111a06e90aa5821b42ab2105709ea84f9c2aca100d08c0821a410ce156304324559610e6089f0325821ec0f8606708ab1c3d8c1e2213d507118387c1ca60f55072c841cc1e0610b30726839dc103e082b07d383d6c1f520fa30858842d41202109b0483819340f7a0841042181e742182155d083a816dc0c0e14550aaa820b42ab6083502ea820942ac2097b04cc828a401920cf900ad803e402bd15618858833f42abe013f00a0831a4025e097e8aafc051402c6015b04cd825fc019200f88aaec3d8c1eb60fa907d2816840c0a05dd0aad8555428aa083302d94556e1ec60f5f04168156a2ab308550781820ec1e1206e90aa5821b4111a0fa9043083e9c1f46) (ReplayFast.packedGroup 1 0x1579877e83ea410c20f0307aa81ddc225a07bb03e1821d42aee086d0705819bc1da11577844185544201a08930445855a22aeb1541042a83bf40e4a))))
def a5 : List (Nat × Nat) := [(2713,0xfc07983b411a086), (2715,0xae05602000d804101f00f007002f01680a804c00c), (2719,0x3cc1b20af054029c132089), (2720,0x8003cc1e20ee07083701600a7050026411c060), (2723,0x1c107883140e2045), (2724,0x1b507883140e2045), (2725,0xf006602000f307883b81b20d0064831416008d), (2727,0xe086d41e2071), (2728,0xf007203881b50d906601e2071), (2730,0x1dc0be05802bc15408e), (2733,0xf305d02b015608a), (2738,0x72433010007883b81b20d0066832416008d), (2744,0xf3066032018a08d), (2745,0x7803881c007c83cc1c20df06402a014e098), (2746,0x10007983c41dc0e106e02c01500a7050023811a060), (2747,0xe4071036419808003e41e20ee07083700e2060), (2748,0x19808003e41e60f107703841b80b0054828011a060)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)/2<2749 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)/2<2749 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)/2<2749 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)/2<2749 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)/2<2749 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)/2<2749 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)/2<2749 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)/2<2749 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)/2<2749 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)/2<2749 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)/2<2749 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)/2<2749 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)/2<2749 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)/2<2749 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)/2<2749 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 18, outRef (960+i.val)/2<2749 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<978) : outRef i/2<2749 ∧ newAt (outRef i/2)=i := by
  by_cases he0_8 : i<512
  · by_cases he0_4 : i<256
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
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
      · by_cases he10_11 : i<704
        · have h := routePg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := routePg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := routePg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := routePg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
      · by_cases he14_15 : i<960
        · have h := routePg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := routePg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<978 → wantedMask (newAt (0+i.val))=get4 s6 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<978 → wantedMask (newAt (64+i.val))=get4 s6 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<978 → wantedMask (newAt (128+i.val))=get4 s6 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<978 → wantedMask (newAt (192+i.val))=get4 s6 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<978 → wantedMask (newAt (256+i.val))=get4 s6 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<978 → wantedMask (newAt (320+i.val))=get4 s6 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<978 → wantedMask (newAt (384+i.val))=get4 s6 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<978 → wantedMask (newAt (448+i.val))=get4 s6 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<978 → wantedMask (newAt (512+i.val))=get4 s6 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<978 → wantedMask (newAt (576+i.val))=get4 s6 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<978 → wantedMask (newAt (640+i.val))=get4 s6 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<978 → wantedMask (newAt (704+i.val))=get4 s6 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<978 → wantedMask (newAt (768+i.val))=get4 s6 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<978 → wantedMask (newAt (832+i.val))=get4 s6 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<978 → wantedMask (newAt (896+i.val))=get4 s6 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<978 → wantedMask (newAt (960+i.val))=get4 s6 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<978 → wantedMask (newAt (1024+i.val))=get4 s6 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<978 → wantedMask (newAt (1088+i.val))=get4 s6 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<978 → wantedMask (newAt (1152+i.val))=get4 s6 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<978 → wantedMask (newAt (1216+i.val))=get4 s6 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<978 → wantedMask (newAt (1280+i.val))=get4 s6 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<978 → wantedMask (newAt (1344+i.val))=get4 s6 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<978 → wantedMask (newAt (1408+i.val))=get4 s6 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<978 → wantedMask (newAt (1472+i.val))=get4 s6 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<978 → wantedMask (newAt (1536+i.val))=get4 s6 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<978 → wantedMask (newAt (1600+i.val))=get4 s6 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<978 → wantedMask (newAt (1664+i.val))=get4 s6 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<978 → wantedMask (newAt (1728+i.val))=get4 s6 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<978 → wantedMask (newAt (1792+i.val))=get4 s6 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<978 → wantedMask (newAt (1856+i.val))=get4 s6 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<978 → wantedMask (newAt (1920+i.val))=get4 s6 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<978 → wantedMask (newAt (1984+i.val))=get4 s6 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<978 → wantedMask (newAt (2048+i.val))=get4 s6 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<978 → wantedMask (newAt (2112+i.val))=get4 s6 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<978 → wantedMask (newAt (2176+i.val))=get4 s6 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<978 → wantedMask (newAt (2240+i.val))=get4 s6 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<978 → wantedMask (newAt (2304+i.val))=get4 s6 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<978 → wantedMask (newAt (2368+i.val))=get4 s6 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<978 → wantedMask (newAt (2432+i.val))=get4 s6 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<978 → wantedMask (newAt (2496+i.val))=get4 s6 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val)<978 → wantedMask (newAt (2560+i.val))=get4 s6 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val)<978 → wantedMask (newAt (2624+i.val))=get4 s6 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 61, newAt (2688+i.val)<978 → wantedMask (newAt (2688+i.val))=get4 s6 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2749) : newAt i<978 → wantedMask (newAt i)=get4 s6 i := by
  by_cases he0_21 : i<1344
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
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
          · by_cases he3_4 : i<256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases he10_15 : i<960
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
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
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases he19_20 : i<1280
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := newPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
  · by_cases he21_32 : i<2048
    · by_cases he21_26 : i<1664
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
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
      · by_cases he26_29 : i<1856
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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
    · by_cases he32_37 : i<2368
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
      · by_cases he37_40 : i<2560
        · by_cases he37_38 : i<2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
        · by_cases he40_41 : i<2624
          · have h := newPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := newPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
