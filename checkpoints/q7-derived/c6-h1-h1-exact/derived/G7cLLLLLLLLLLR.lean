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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1d8001d7001c5001c2001c1001bc001bb001b9001b7001b100191001900018e0018d0018b0018a00183001810017f0017e0016500164001500014f0014e0014d0014c00149001410013b00137001320013100130001160011300101000fa000f6000f5000de000da000d2000ce000cb000c6000c4000bf000be000bc000ba000b9000a80009e0008b0008900088000870008600082000800007a0007100029 else 0x2db002da002d8002d7002d6002d5002d4002c1002bd002bb002ba002b9002b5002b2002b0002ae002ad002ac002ab002aa002a7002a00029f0029e0029d0029c0029900290002760027400271002700026f0026e0026a00269002670026600265002640025400253002510024f0024a00249002360022d0022c0022900226002230021000200001f9001f3001e5001e4001e3001e2001e1001e0001db001da) else (if page < 3 then 0x4ee004ed004d0004c0004ba004b9004b8004b7004b6004b3004b0004ad00467004420043c00439004340042f0042e00426004220041b0040d00407003fa003f8003bb003b1003b0003aa003a70039d0039c0035700356003550034600339003370033400333003310032d0032c0032b0032900328003270032600325003240032300321003200031e0031c0031b00316002ee002e5002e2002e0002de002dc else 0x6ac006a7006a6006a50069d00699006960069500692006910068e0068800684006820066c00668006610064900648006470064400641006400063f0063a0061c0061a0061700616006120061100600005fc005d8005d7005d6005d5005d3005d1005cf005ce005cd005cb005c90059100584005800057c005690055b005570055600555005220051b00519005130050300500004fc004f6004f4004f1004f0)) else (if page < 6 then (if page < 5 then 0x878008730087100867008620082e007e9007e8007e7007e5007e4007e2007e0007dc007d9007d8007d6007d5007d4007c8007c7007c6007c4007bf007ba007b8007b7007b6007b50079000784007830077b007760077400772007680073e0073d0073c0073a007390072c0072b007290072800727007230071c0071b0071900718007100070a00700006f0006d6006d1006d0006ce006cd006cc006b5006b0 else 0x9e5009e4009e2009ca009c8009c7009c6009c50098a009890098600985009810097c009720096d0096c0096b00958009560094e0094c0094800946009440094300940009310092e0092800925009210091f0091b00918009160090e008f3008e9008e8008e7008e6008e4008da008d8008d3008cd008ca008c8008c1008bf008bd008b9008b4008b3008af008aa008a9008a6008a5008a00089e008820087d) else (if page < 7 then 0xaf900ad800ad200ad100acf00acd00ac500ac400ab600a9c00a8e00a8800a8100a7d00a7900a7800a7400a6f00a6a00a6900a6300a6100a5d00a5600a5400a5100a4700a4600a4500a4300a3e00a3800a3500a3300a3200a3100a3000a2f00a2e00a2d00a2900a2800a2600a2500a2300a2000a1d00a1a00a0d00a00009fd009fc009fb009fa009f9009f8009f7009f5009f1009ef009ee009ed009ec009eb else (if page < 8 then 0xd2300d2200d2100d2000d1e00d1a00d1700d1600d1500d1400d1100d0e00d0d00ced00ce900cc200cc100cc000cbc00cba00cb900cb800c7200c7100c7000c6f00c5200c4e00c4b00c4300c4200c4100c3a00c3900c3700c3500c2e00c2d00c1500c1000c0f00c0e00bde00bdc00bda00bad00bac00ba200b9d00b9900b9800b8100b7e00b7a00b7800b3e00b3400b2d00b2700b1800b1700b1500b1100b0a else 0xd7a00d7900d7800d7700d7600d7500d7400d7300d7200d7100d6f00d6e00d6d00d6c00d6b00d6a00d6900d6800d6700d6600d6500d6400d6200d5f00d5e00d5d00d5c00d5b00d5700d5600d5500d5300d5000d4f00d4d00d4900d4800d4700d4600d4500d4300d4200d4100d4000d3f00d3d00d3c00d3b00d3a00d3900d3700d3600d3500d3400d3300d3200d3000d2e00d2d00d2b00d2a00d2900d2800d27)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x11cf011c3011b6011a801199011690116701165011460113d01133011280111c0110f01101010f2010c2010af010ad010ab010a10109b010940108c010790106e01062010550104701038010240100800ff500fdd00f8300f2700f0b00e8900e6700e6000e5a00e4f00e4b00e4a00e4500e4300e4100e3e00e3900e2100e1900df700de800dc900dbb00d8a00d8400d8300d8200d8100d7e00d7d00d7c00d7b else 0x14fb014f9014f4014ef014e9014e2014da014c7014c5014b30149b01491014860148401482014720146b014630145001445014390143701435014300142b014250141601403013f8013ec013df013dd013db013d6013d1013cb013bc013b3013a90139e01392013850137701375013730136e013630135c013540134b01341013360132a0131d0130f012fc012a2012460122a012100120e01202011ed011da) else (if page < 12 then 0x175801757017510174f0174d0174701745017440173f0173e0173d0173c0173b017390173701735017330172f0172b017290172801722017200171f0171b01719017180171701715017130170e0170c0170901708017050170401703017020170101700016ff0159b01599015920158e0158901585015800157b0157901577015720156d01567015650154c0154a015480154301531015290150e01506014fd else 0x181c0181b01819018180181601815018110180f0180a0180901806017f5017f1017ec017e6017df017d7017cf017cd017cb017c4017c3017c2017c0017bb017b9017b7017b5017b2017b1017b0017af017ae017ad017aa017a9017a7017a5017a3017a00179e0179c0179a01798017970179301791017900178b01789017880178301781017800177501773017720176d0176b017690176401762017600175a)) else (if page < 15 then (if page < 14 then 0x18ba018b8018b6018b301b700189f0189d0189b0189501893018900188f0188e018890188801b6f0187d0187c0187b0187a018790187801877018760187501874018630186201861018600185f0185e0185d0185c0185a0185801855018540185301851018500184e0184d01b6e0184501843018420183f0183e0183b018390183801837018360183501832018300182f0182e0182d0182b01829018280181d else 0x194a0194901948019470194601944019430193b01934019300192e0192d0192b0192a019290192801927019250192401921019200191f0191c0191b0191a019160191501914019100190c0190a01909019080190701904019030190101900018ff018fc018f9018f7018f6018f3018ef018ee018eb018e9018e7018e6018e4018e2018df018d9018d7018d6018d5018d4018d3018d2018ca018c2018c0018bc) else (if page < 16 then 0x1bb3019ef01bb201b11019e6019e401bb1019db01b9501b94019d101b06019c6019bd01bbb01b8f019b701b8e01b8c01af701a8701af5019ab019a901af301a8401bba01af201af1019a701aeb01a8001b8b0199e0199d0199c0199b0199901b8a01b8501b8401a7a01b750199501baf019900198e0198d01bae01b7301b7201b7101a7401a7301a7201a7101a6f01a6d01a6b01a6901a6701a6501a6301a61 else (if page < 17 then 0x1bc201bad01ac701bc101b6601bc001ab901bac01a4e01baa01ab701ab601b6301ab501b6201ab401b6c01ab201ab101ab001b5f01bbf01bbe01b5d01bb801a4a01bbd01b5c01ba301a4801ae001adf01a4401aa801aa701b4e01b4d01ba001aa501a3d01aa201b4701a3401a3301a2c01b3c01a2a01a2701bbc01a1a01b2d01a1301ad201bb501b9a01b9901a0301a0201a9201a91019ff019fb01b1a01bb4 else 0x1bca01bc901bc801bc701bc601abc01bc501bc401bc3)))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x129223a45cb8b4d15f22bdc5798ad115922af45558aa915462a8454f8a97152a2a445478a8b15122a0453f8a7d14e6299c5318a55149e29345258a45148628f45198a3113ce26ac4d489a7134225f44a9893b122623545dc8baf17522d945758ae115722adc5578a7b14ca295c52089a5133625ac48e88c9 else (if page < 2 then 0x15be2b6c5608abb15662a745428a7114da29a451f899912be256c4a5889b17362cd458d8b0315e22b7456c8ad3159e2b345638ac515862afc5568aa5151a29e453a8a6f14d6298452e8a5b14b2294c5288a49148e26744cb8991123222b444e8ad515322a4c4c68a9b14ee2efc565898b15ae259c4b28957 else 0x5e58bc717662dcc5b58b69165e2c645868b0715fa2ad45588a8314be268c4a788a3173a2d5459e8aef15da2ba45738ae5))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else (if page < 2 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a)) else (if page < 4 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else (if page < 5 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a))) else (if page < 9 then (if page < 7 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else (if page < 8 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a)) else (if page < 10 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else (if page < 11 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else (if page < 14 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a)) else (if page < 16 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else (if page < 17 then 0x26809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a else 0x26809a026809a026809a026809a026809a026803e026809a026809a026809a026809a0268012026809a026809a0268000026809a026809a026809a026809a026809a026809a026804e026809a026809a022009a026804d01c009a026809a026809a026809a026809a026809a026809a))) else (if page < 21 then (if page < 19 then 0x268016026809a026809a026809a026809a000809a0108041026809a01cc09a01c809a010009a005409a022409a01c403f026809a026809a026809a005009a026809a026809a026809a026809a026809a026809a0268001026804f026809a004c09a026809a026809a026809a026809a else (if page < 20 then 0x26809a026809a026809a026809a026809a026809a006c09a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a0068019006000402280170268052000c074014409a02680500268049011009a026809a026809a else 0xa4028002005e011c05d009c0780170077016c0760098007009405a022c059016005700180240158055008c0220084054014c020007c00501d401e026809a026809a007401c026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a026809a)) else (if page < 22 then 0x26808f026803b00e809a00e406b021008300340820204080026800c01fc06a01f8069010c04c01a0038019c06601140370194064018c07d018803601f000b002808e01ec08d002406100d4034026806000cc03200c407a012004b00c002f012802e00b405f00b002b0268079023002a else (if page < 23 then 0x26809a026809a026809a025809a026809a0254094026800e026809a026809a026809a0268086026809a026803c026809a026809a026809a0268085026809a026806e026809a024c09a026809a026809a026809a026809a01b4092026809a026809a0268091026809a024009a01b009a else 0x26409a026009a026809a011809a0268011026809a025c09a004009a026800f026809a026809a026808701bc09a00f409a026809a026809a026809a026809a026809a)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b42532d08ccb42232c05600f006002d01500900192c05601b007803001680a80492c05601b007803001680a80192c05601b00780300168090019b406202d012eb01d80b4057d80b405600bbc05a02b005f602f01680ae5211d948466500a801c00c00520260120022500a803400c00520260120022500a803400e00600290130022500a803400e00600290120023480a404e025a404e025004e701b80bc04fb80bc04e007ce029013801f380dc052027dc052027003ee02f014809e4a1039202900c80340140094044004ca0350168097280b4052025b4052025002ea02d01480963c09e01f008003e01a00b003a3c09e02f00f804001f00d003a3a1198e027007802000e806802800c8e02700b803c00e806802800c8e02700b803c010007402800ce806c02a00d8d84563409a02d007803801b009002ad80ec03600bec03e01b005f601f00e806e321118c016007002000c80580280088c026007002000c80580280088c02600b0038010006402c0148c02600b0038010006402c0088c02600b003801000640280089902c806402f6403201700ad701b806402fb806402e007ae01f00c805f700f806402ff00c805c00f15081d902a806402b1404a015006801c00a8048009a807403201583021808c02600b0038010007,0xf8f0f2b0ec70eb10e9b0e850e210dbd0d590cf50cc70c990c6c0c3f0c120bfc0be60b820b1e0aba0a560a2809fb09cd09a009720944091708ea08d408700842081407e707ba075606f206dc0678061405b00584056e050a04dc04af0482046c040803a4034002dc02780249021b01ed01c0019201650139012300f5009100640000) else (0x10407e02f00fff02080fc06f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bfd01e80d403bf408203d016fd02080f406b0407a03500ec101e80d405bf407a03b01afd02080f40770407a03b016cec26f3b09acec25f3b096cec2533b08cce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4e817407a01f00f007602a00d4e817407a01e00ec06402a00d7b01d80cc037ec07a03b00df902080e40330407202900cf20350148067c81040720358203901a8066080e406a029f204101c80de080e406e019f203901b80d7901b80d4033c80dc06a0298203901b80d66c0b603b00f8070037019009a6c0b603b00f8070037019005a6c0b603b00f8070037013005bb80dc04e017ee037019809f7019809c02f3508ccd016807401e00e006a0320124d016807401e00e006a03200a4d016807401e00e006a02400a5a80d404a015b501e80d402bd406a033012ccc22b3205901c806c0340198088025d80dc06a0339784b65e12997847e5e11d9784665e1119702b807c03001780a804c00e9702b80dc03e01800bc054026,0xd210cf30cc50c970c690c3b0c0d0bdf0bb10b830b550b270af90acb0a9d0a6f0a590a430a2d0a170a0109eb0987092308bf085b07f707c9079b076d073f071206e406b60688065a062c05fe05d105a40576051204ae044a041c03ee03c103ab034702e3027f0250022101f301dd0179014c01360120010a00f400de00c800640000)) else (if page < 3 then (0x7d03081740b7840ba05b026d6428f5806c01e00c005902b0150091e40b204900cf90308164033840b204900cf90308164093e40b205500ce102c8154033e40b205700ce102c815c0335308ad3c2834f094d3c233fc0de05f027d3819c06e02f014009e04a00753819c06e02f014009e0460076f027811c01f9e04f025803e7812c08e00fa685069a129a603300d805c028013409400ca603300d805c028013408800cd605b027812ed813c09a04ba4850692129a48466900c803401600a00490230022900c803401600a004902200227812408e007ce04f024811eb813c092047cd062813408b8a0650268117140aa04d022e2812408a005c5032812408b8a05502481166812408a005ca04d0248116a8134092045a084ee82137a084d68212fa084b682129a0847e82119a0844682107a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101e00e00600208103f810407ffc07e037017ff01f80ec05ffc07e03b01bfe03b01b80bff810407e02f,0xbc30b950b670b510aed0abf0a910a630a350a0709d909ab097d09670951093b092508f70893082f080107d207a4078e0778071406b006820654063e0628061205ae054a051c04ee04c0049104620433040403d503a60378034a031c030602f002da02c402ae02980282026c0256024001dc0178011400e500b70089005b002e0000) else (0x3e81d40ca035fa07903a80d7e81e40ea055fa07903a8196e2161b8853ee2141b884eee212fb884b6e211db802000e206e03601a00a0030b803c010007103701b00a0030b803c010007103601a00a0030f103881bc0d3e207103781b6de163b703b80fc06f035019809c02efe06f02780bf7819c09e02fde06b02780bf881bc09e02ffe07103780bff81c40de04fe206f035813fe81b409a02dfa06d03280b7e81c40da02dfa0710368137681ac09a02dfa06d03580b6d6119b503a80f406e03601ac09402af206902480a7881a4092029f207103480a7c81c40d2049f206903280a7881a40ca029f207103481974819c092029f206903380a7881a40ce029f2071034819ec6159b18496c6115b1840ec2141b002000c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020fe05f027807ff81840be01ffe06102f813f0817c0b604fae840eb80dc03001740b40540260073e817409a01dfa06102e8137e81840ba055ba05b0268077e81740b604d,0xc360c080bda0bac0b7e0b680b520b3c0b260b100afa0ae40a800a1c09b80989095a094408e008b208840856082807fa07cc079e07700742071406e606b8068a0674061005e205b405860558052a04fc04ce04a0047204440416040003ea03d403be03a8034402e0027c021801ea01bc018e0160014a00e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0xb704f825c10f6e09f04c825ef416a09d04ada827412a085b504e826412b900a804c022410c0840044081c40c20418103c8184083020790388106040fa061020c081f40e20418103e81e40830207d03c81c6040fe079020c081fc0fa0418103f81f40c30207f03e81e6fe17dbf85e6fe141bf84eefe137bf84befe119bf02000fe07a03b01b80bc03ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85e6fa141be84eefa119be03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803c8103e81d40dbfc0f606b02dfd03d816c077f40f606b01dff03e81ec077fc0fa07b02dde42837909dde426b79097de425b7908cde01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7c82040f2069f903c81d40d3f207903b81a6ee163bb03d80fc07703901980ac036f207702b80dfc81dc0ce037fe07903b80dff81e40ee057fe07903b819eea103ba03d00f007503901900a8034,0xce80cb90c8a0c5b0c2c0bfd0ba70b780b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a2098c09760960094a0934091e090808a4084007dc0778071406fe06e806d206bc065805f4059005610533050504d704a9047b0465044f04390423040d03f70393032f02cb02670238020901da01c401600132010400d600a8007a00640000) else (0x3d817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b7059029812c036f405e02e016a0b20520253d01780b805a82c8148034f405e02e016a0b204a00d3d01700b50590290128034f405e02d41640a404a00d3fc1de0bf057df02c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805dde0bf057829fbc15e0ab053de02c015a0aa0520230059d80bc05802b414808c0167682f415a08ded056829411bd40ba05702b01560a20157502e81580ab0510228055760ad055822ebc15a0ab045dc02c01520a60520220051d00b005482981480880147402e01600a90530220051d00b805802a41480880145c82a4112029e9054829c113720a90538226a414e0a5044df82dc15e0a7e605702a014e0a2043009b9816c0ae053828810c026b7057829c10f6e0a9053821ebc1520a7043f202d01580a505102100497c0a004f826812c08e00f6f82fc13e09bdf04f826c11f7e09f04d823f7c13e09b04bcf826c12e08fdc05002741340940460073701780a004e826811801cbd04e823403bba09d04a8236f414209d00eee828413a095bd04e826c11bba09d04d825674136095046df82ec13e09bda05d0270136092045006b6817409e04d824811401abb04f826c1177609f04e826e7c13a09b045dc028013209604a0220031b00a004c825812808800c6c82e4132019b904c82240337e0b704f825f5816c09804b824810c016,0x10520ffc0fa60f500efa0ea40e4e0df80da20d730d1d0cc70c710c420c130bbd0b670b380b090ab30a5d0a2e09ff09a9095308fd08a708780849081a07eb07bc0766071006e106b20683062d05d705a80579054a051b04ec04960440041103e203b303840355032602f702c80272021c01ed01be018f013900e300b4008500560000)) else (if page < 7 then (0x66832c18a08df90748364193d00d8068032418c0880247403601a00c90620220091b20c90448127a41b20c9044ec832418a089e906c832418b920c706282273c1920c7023e6831410a045c9062821408b9a0c90628216000c105f02f01700b00504001820be05e02c014004080030417c0b805802800810106082e40830106082f4083820bd05c8106020c105e82e70417e0b1020e082fc172041c105f82f4083fc0c005f82e816c0ae01f7f030017e0ba057027807dfe0bf057827ffc1820bf04fff830417e0afc105f82bc13f820bf05b827f0417e0bb05bfe02f41740b40560270079fa0bd05a8276f416a0ad04efe830417a09dfd06082f415b820bd0568277f41820bd05ae082f416a09dc105e82d415bfa0bd05d82d6f41760b504efe830417a0bbc105e82ec13b820bd05d82d70417e0bd05dfd02f81780bb0590268075f40be05d82c815409a01d5e82ec15609bf806002e416c0a804c00e3e41820b904cfc83041720a9c105c82a4133f20b905a8267e41720b5054dc82d4152099f906082e416b820b905a82a7e41820b905be082e416e0a9f905c82dc16b720b705a8266e416e0b5054e082e416e0b5,0xd730d440d150cbf0c690c3a0c0b0bdc0bad0b7e0b4f0b200af10ac20a6b0a1409bd098d095d092e08fe08cf08a00871081b07c5079607670738070906da06ab0655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3036d031702e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x8083f41f20e18083f41f20f18083fc1c20c18083fc1e20c18083fc1f20c18083fc1fa0e18003fc1f40f6077037817d0007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07eff07d03d81dc0de05f01fbfc1de0df03fff83bc1be0bf8003f41f40f407603700f9fa0fa07a03b01b80bc03e4001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e3e41b20b903cfc83a41b2079f907483641730107c82e40f3e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41de0ed074f803bc1d40e606702b80ddfc0ef075039819c0ae0377883bc19e0afff07883bc15ffe0f1077833e020fd07883b7f01e00ed075039019806cf007683a81c80cc05601b3f01da0ea072033015806cfd07883b415bfa0f10768337c01d20e60720320150068f10748324153f20f107482a7e41e20e9064f083781b80d806802800c10007083781b80d00500182000e106e03601a00a00307f83841be09fe106f833c13fc00dd06d035019809c02e7e837419a09dfd070837413bc20dd0668277e01c00d906b0350190058f806c83581a80c804c0163e41c20d904cfc83841b20c9ff077837c19fde0df067813fbc1be0cf063f7837c19e0cbfd076837419bd80dc06803341940c40466e034019a0ca0620230099d80dc068033418808c02676833418a08d,0x104010100fe00fb00f800f500f200ec90e720e1b0dc40d6e0d3f0d100cb90c630c0c0bb50b5e0b2f0b000ad10aa10a4b09f4099d0946091708c1086b083c080d07de07ae0758070206ac067d064e05f805c9059a056b051504be04670438040903b303840355032602d0027a024b021c01ed01be018f0160013100db0085002f0000) else (0xfc83e3f2078f883c3e2070f08383c2060e7833b9e04ee683339a04ce5812b920c8e481238e0c6e3811b8a0c4e28113820c0e081036a0b4da80d3660b2d482a33a01ccc826332018808207f40fbe6073ef037f681b7a40d3be05fdd02eec8166fc07f7a03dbb01ddc80e6dc06f5e02fad016d580ae9c04f4a025a1010cf807e6c0372e0179500ac7803e3401b1600b89004c3801e1400b0107f03f01f00f00600202020fe07e03c01c00c00404041fc0f807803801800808083c41c20c18083e41c20c18083e41e20c18083e41e20e18083f41c20c1,0x6a80692067c06660650063a0624060e05f805e205cc05b605a0058a0574055e05480532051c050604f004da04c404ae04980482046c04560441042c0417040203ed03d803c303ae03990384036f035a03450330031b030602f102dc02c702b2029d02880273025e02490234021f020a01f5019e014700f000c00090006000300000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x1e60b604f00d803de60b404f00d003de60ae04f00b803de60ac04f00b003de60a804f00a003dfc0f304e01f8039f80f304e01f0039f00f304e01e0039e60c804e0120039e60c004e0100039e60ba04e00e8039e60b604e00d8039e60b404e00d0039e60ae04e00b8039e60ac04e00b0039e60a804e00a0039e609e04e0078039fc0f304c01f8031f80f304c01f0031f00f304c01e0031e60e004c0180031e60ce04c0138031e60cc04c0130031e60c804c0120031e60ba04c00e8031e60b604c00d8031e60b404c00d0031e60ae04c00b8031e60ac04c00b0031e60a804c00a0031e60980118063cc13c09800f0063cc13809800e0063f81e607e009f982e8074013f305600b0027e60a8014004fcc130018009f8838419a0710308137c419a0c90388134093f20f106281e40e2045f106383140e2047022fc83c41820790388107fc1c20c103f8184083f20cd06081e409a041f906583040f204b020e6832c18204d0258107341920c10268124083f20c506081e408a041f906082d40f204101ae2830416a04502080d7e41820a903c8104053f20c104e81e408201dcd064826409a04900cfc830413207902080671c13a0990238074033f00f08700331cc0e48663fc1ce0e307143801b40cc7e03c01c40e086d0364198f007283901c40e006c835019c0ccf803901c40e006d0364198ff83fbfe07e,0xfb10f750f390efd0ec10e850e490e0d0dd10d950d590d1d0ce10ca50c690c2d0bf10bb50b790b3d0b010ac50a890a4d0a1109d50999095d092108e508a9087a083e080207d307a407750746071706ce0685063c05f305aa0561051804cf0486043d03f403ab0362031902d00287023e01f501c501a2014b00f40083002c00160000) else (0xfc07982e80f803af807982e80f003af307802e80e003af307002e80c003af306702e809c03af306602e809803af306402e809003afe07982d80fc036fc07982d80f8036f306702d809c036f306002d8080036f305d02d8074036fe07982d00fc034fc07982d00f8034f807982d00f0034f306702d009c034f306602d0098034f306402d0090034f305d02d0074034f305b02d006c034fe07982b80fc02efc07982b80f802ef807982b80f002ef307802b80e002ef307002b80c002ef306702b809c02ef306402b809002ef305d02b807402ef305b02b806c02ef305a02b806802efe07982b00fc02cfc07982b00f802cf807982b00f002cf307802b00e002cf307002b00c002cf306702b009c02cf306402b009002cf306002b008002cf305d02b007402cf305b02b006c02cf305a02b006802cf305702b005c02cfe07982a00fc028fc07982a00f8028f807982a00f0028f307802a00e0028f306702a009c028f306602a0098028f306402a0090028f306002a0080028f305d02a0074028f305b02a006c028f305a02a0068028f305702a005c028f305602a0058028fe07981f8047e60ba01d008fcc15802c011f982a0050023fe07982780fc01efc07982780f801ef307002780c001ef3064027809001ef305d027807401e,0xecc0e900e540e180ddc0da00d640d280cec0cb00c740c380bfc0bc00b840b480b0c0ad00a940a580a1c09e009a40968092c08f008b40878083c080007c40788074c071006d40698065c062005e405a8056c053004f404b8047c0440040403c8038c0350031402d8029c0260022401e801b9018a015b012c00f000b40078003c0000)) else (if page < 12 then (0x31018370f182f0717ef0617e70517defd179efc1796fb178ef31744453798ba7790b9e229bc85d1bc45cf8a0150028ba45bd111dd02dd888ee716e44471102880456f0b536e8b4f6e0b4b6a0b2b698b27690b23650afe219b2457d10cd922bfd902bec3009800c57e2b4884e12049004ab41556aa14fc417550a83050228015500a56207a7c207a7c52b81810c006a54205810108004fe07e03cc0fc07cfe07c03cc0fc078fe07983c00fc070f807983c00f0070fe07983800fc060f807983800f0060f307803800e0060fe07983380fc04efc07983380f804ef807983380f004ef307803380e004ef307003380c004efe07983300fc04cfc07983300f804cfe07983200fc048fc07983200f8048f807983200f0048f307803200e0048f30660320098048fe07983000fc040f30660300098040f30640300090040fe07982e80fc03a,0xa1209fa09e209ca09b2099a0982096a0952092d091508f008d808c0089c08770852082d080907f107d907c107a9079107790754072f071706ff06db06b60692067a0655063d061905f405dc05c405a005880564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x4900c8026900c8026900480172009002d2009003e40120078e00f003dc01e0078a015002ca015002d401a0059f81fc07ef2477fefc76bed4757eac743e8472d135cd40ea03572e38c899f961c5c4cf3303980cdc68e0a265e30703132f163808996640720193821bc7811bbf801bb7781b6c4b7bc0dbbbb8db225bddc6dbdd86d712deec36ccb40da02d6dc363895f6d1b144afb60d86257dac6c112bcac0d602b6c63588957621abc4abb08d5a255d806ad9501a8054d6069dd5c69bd58699d38689d34687d30685d10675d0c673d08671cbc64bcb8649cb4647c94637c90635c8c633c6c623c68621c6461fc4460f,0x77b075a073a071a06fb06db06bc069b067c065b063b061c05f805e005c805b005980573054f052a050504e104bc04970472044e0436041e040603e103c903a4038c0367034f032b030602e102bc02970273024e0229020401ec01c801b0019801800168015001380120010800f000d800c000a80090007800600048003000180000))) else (if page < 15 then (if page < 14 then (0x3781a40cfd40ca025da065012e90328096c407203501980c8022ba05b00ddd02d812fb815c02f640ae017b2057023d50228057a815408b740aa015b2055022dd02c8156a407202d01580a8012e2061028f1028812708144093c40a204dc2051026d102681278814409f840a204fa204f024d1027813788104063c406202982031014f101880b6080c405b880b4053c406202f82031017e202f016d6023c2041010e10108066080840330404201d8403a0198202100fc201f00cc400a00300100038018008c4043880261004c200dd004c200ff006cf017803e7807c01f7807c01f3c01e0079e00f005fc01e00b9a02d006cd00e8036d00e8036d0068016680340176803401724052009,0x84a0829080807e707c6077c075b073a071906f806d706b6069506740653063205e805c705a60585056405430522050104e004bf049e047d045c043b041a03f903d903b803970377036403430322030102e002c0029f027f02280215020201ef01dc01cb01b801a70186016501450124010300e400c300a200820062004100210000) else (0xf10708347c41a20c9e10688327c41a20cde10688337c41a20cfe1068833fa81b40ce0658228095c80d4066032018a084e406a032018a084022788304163e20b1054f882c415b820b1056d882b4153e20b1057e082c415f620af056f08304143c20a104ee0828413b4209d04cd0827c1334209f04ee802c014008e04602234411362089a1044c682263c1139e0af047e7827c11f5e09f047e7823c10f9e08f045d7823c1179a0ad046e6827411b5a09d046ce823410b3a08d045e5826c1175609b045cd823c117920a9044e4826411352089042e4822410f32089043e3829c10f4e097043d3823c10f4e089043d2823410b8a089042d2822410b2a089042c5821e2c10b0e085de06b015f7033809f7819c04fa40ce047,0x8b0088e086c084a0828080607e407c20779073006e706c506a30681065f063d061b05f905d705b505930571054f052d050b04c204ad04980483046e04590437041503f303d103af038d036b03490327030502e302c1029f027d025b0239021701f501d301b1018f016d014b0129010700e500c300ae009900840063004200210000)) else (if page < 16 then (0xfc07203681b20cc02740c201d00cdf010007d03c81b00b803c01af803901b40d9066013a07900e8067901980c802f01680ac0440120030013f01c80e006f03501980c804e0114b00d803c0168090013fe0e287003681980a301980ac04e024001a3c05e01f008003e01600771436809d00e8067c219804e818403be00e407183881c00d90663901980c803b01780ac04401200300125806c01e00b40540098003e41c20dc06482800c1cf062827408a01de3831413a04500ef202d01580a8022009002800c00488014008202900c803801902016808802400d00346013003801a808003a01900b0022000fd07983b0179ac09e04c025c124086fc056027008203d01afa030416a0b20520250082034d404e026012a092042798270130041010f982e815c09e02080fc075e60ae0560278138080037017808203e01e00ec07002f00fc6013007903080e004001900a0022c00e004001fc0c205c0278083d817c0b805b82c814de60bc05c02d4148094e405602a014a0a204271419a0c9fa05f02f01760b20554a015004101c00a404c0240046402dc15e0a704c0224109e20cd058028013a08e04479313ff2f135f1b133d102481140860424080440120050018009f00f004001e40e807103601600a0038014fe03c01c80e206d0364198b803c010007f03881a009e030e281340937007802000fe071036014005ffe0f007383901c60e006d0364198ce865fce465dce065bf3059fd83cfdc1e7ea0f3f3051f983afcc1cfe60e5f3049f9836fcc1afe60d5,0x118c111b10b710460fca0f5b0f110e860e2f0df20db50d5e0ce20c980c410c040bc70b580b010ab70a460a0909c00977091408cb088f0839077b070a06a6065d061405cb05a8055f04fb04a5044f0437041f040703cb038102f702a0023c021901b50144012c011400fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 17 then (0x7041e20c50388116000f307883b81c20dc058029c1400990470183f01e60ed046821a000f307883b41c20df06082e01600a004e023410e08103c810403de60b805b029012804101c8066000f306e02e014809402080f403be609e04e026c115e60cc05a02700fa05e01e00ec05e01f00e80640190007e83e81e80dc05e7982e815c09e02080fc03fe60f1077837c15e09ef3057823c109f008003c81d80d004902080f80780380180067cc1820b705782a77817c0af050027c12c01ee283cc1980c804c00639816c0ae054029c145d40e6072030013004000c7982d015c0ac05400b804be60ae05602a0063d40ae05602ac14408ae307143801b40cc03c40e30007c83d81e80f106483141120788f0178082037010007c03200e88014009e041018007c018008be050027c1340960477e03c01c40e0866017a0bb055f3035819c0c8063829ebe084e000f107603a01b80cd06501c0099c80e006c83300cd0648127901c40e006c83300c9024f1c192087a204f824811e084cd051024811a086be03f010007d03d01d00d801d9402a00f207101c00a404c019ed054029414408dad051024811a086ec05802b41540a40467f03cc13c06102f813fb81d40b005782b014c0a2047022805de20ee05b82bc15408ef106802b414009d04702237814009f04d025811df00c004001f40f206802c010406a0300106802b41520a004e8238111f80b4056010407a01df007381c2061e1067818409fcc0b6054029c144086cc056027011a087e006c83300f903cfe03e01cc0e207003681b20cc74238c83a81cdc90cc032413a01dfa05e02ec1640aa04d71409a005c90510248114089a90510248114089e3813c093f20f105c02a414c0880147883241820b80548298110028fc07c03901c40e006d0364198,0x14731436139e13621289122611b5117910d5108b10350fec0fbd0f260eea0e940e4a0e010dab0d550d190cd00c790c080ba40b400af70a930a4a0a3209c1096a091308f008b40878081407b00774073806ef06a6062905e0058a054104b70461041803e803b90370033402f702930261022401db01b8017c0140011d00c700640000) else (0x19808003e41e60f107703841b80b0054828011a060e4071036419808003e41e20ee07083700e20608003cc1e20ee07083701600a8053828011c08d0307803881c007c83cc1c20df06402a014e098e486602000f107703641a00cd06482c011be60ba05602ac115e00e4071036a1b20cc03c40e3e00cc04001e60f107703641a00c906282c011bb507883140e2045,0x46d03c80330028b02000175013900d5003d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1097 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7115 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7115 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7115 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7115 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7115 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7115 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7115 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7115 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7115 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7115 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7115 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7115 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7115 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7115 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7115 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7115 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7115 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 9, refAt (1088+i.val)<7115 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1097) : refAt i<7115 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7115, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1097) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7115, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1097
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62d031b8191c0c76014900ae81a6c029e0183025f80aa211fb078f03c581e0c0f0e078103c281e240d66001b008b8050c04a20161047d822ec117a02650285812dc0a3e05e50291823e40bba05c3036a8081c040a0847009f805040c62065702e4804a4024e013d03d7817440c9e062702d9819540bae05b703268177c0c8a05eb031c817cc0c5e05f90312817fc0c3e0605030c8182c0f3a0611030981e6c0c1a06170303818740c02062302fd818b40bea063702f78191c0bc2063b02ec805240ba6015d02e581a440b8a05bb02e0816fa11f7079503cb8085c042608f90363806f402220591007c815cc064108f983ca81e5c0a560247007c8146c064108f782908134c0b1208bd00de423d608ba030b01e28116c0f1e078d03c381e440f260785041d81d3c0f6e070b0389823cc079603df025380e14094a07708479c116c08ba078d03c280e0c070e04a303b8423c6113e046501ca8113c114608a1021d81dfc08520797022a81e3c0f1a078b03c381e440f260789022f81184113a08d3040b8122c08ae0459047280f7c11c6044101d7823bc058202e701b08160c10ba07a3033f8161406d6083b013a81d3a11df044503bf810a40f1e078d03c581e1c0f2e079103c081e4c0f120709038b81c6c0ede074f03da810640e6e07cf03df80be4086e08e7021880af405fe0859021c80f9c078e03a3047681324098204d102628131c0d2a0681001e801f400ba008c8476c10e4086e08d504758145409ee04e1028e81aac0d2a00030192801f40a3600890012800d211d700c3002d80184011a08e90357822b211d304e5026f801f40d2908e7821481e3c0f1a078b03c48217c10d602e7042680d84084204ed02b58160c0a6a051d042e81abc000600b5033f81b0400b600350031423960f1e078b03c081e2407ae0307018980f3410360709038b81dbc0e9e03808471c10a40f1e078b03cb81e440f2603df022080ebc11c203c301f380b0410be071b021880bfa11c3045f02308126c088a077f021481e540f1e078d03c581e5c0f02079303c482374078e02c1042f80e8c0e12070d038b81c6c0862076f03a781ed405fe073703e6821cc0872034f042b82164101e0437046f802fc11aa010f008b8046c115a005b02704237e099204c10268813140d2a0681005e801f400b6008c846ec118408be0445021f810a40f1e078d03c581e0c0f0e078103c281e2410d603c501738236c096a04c302688131409aa05c704308170c0bba012d0097804c40d8e0681005e81b3c06d6084703138193c00b605af02e68051402c605b102e9805040b6a05d9009e804e4027605e103188195c0bd207af02f9819540bf2064d02ff819140c0a06390305818bc0c22062503cd8187c0c2e0619030e81e740c4606130316818340c6e060703208191c0c02064b031d817ec0ca605f5032d817b40f6205e3032e8176c029605d500ae8173c0d2205c502e0816f40b7e05b902dd816cc0e1908db822f811840936042903c781e1c0d6600bf046a823640d8e08bd002d8107c02360061042680064115a009900878043402160591027a81e8c051a059501b581ed40f5a0716846cc235408c2045f03c781e1c0a3e07a3029080dac11ae083b013a81d3a11af00bf035981c5c0e36074f03da82134083204e10210803ac000608ad001a800da11ab067f033e8147a11a70461022f80e540876077f03c881e4c08ba045b024f822dc1172086b01e180b9405ce08d101d780c6407bd08d182278227408c2045f021d810a40f2a078f03c581e1c0f2e078103c281e241186081b038481c340e2e071b03b781d3c0f6a084d009b80dfc0702073703e781f340842084503df80a54088203d703dd80c9c065604370462821dc119e067f033e8147a119f07cd0466814ac0a3204e102898145c01fa06c30456822a2119b07cd03638016c0236006104638232c119204e902ac822b2119704f502b3822b2119300fd013180442118f04f302b2822b2118b04d102628133409ba04cb026d81b1c01660681007e8098c00b60111008d4230e08c2045f024f810a40f1e078703cb81e440f260431015e80c2c05fe03df020f81104118204d10262821840d02083b01b581d3c04e908c1845f819fc0cfa051e845fc118408be078f03c3822f40a3e07a30290820ec06d6074f013a422f60d6606c700628016c00360060845dc13740a560591033f81acc0d8e00c5002d8006c00c108b98222810a40f1e078d03c581e5c0f22079301e38229407ce03df01d780b0410be071b021880bfa116f0445021f81dfc0852078f03c581e1c0f2e079103c081e4c0f1203c501e080e8c114a03df022080ebc079602c1042f81c240e2e071b021881dbc0e9e02ff03da81cdc0872034301a981f3c0f7e085903eb81f04116a04dd02b3814ac0a12055702c8819fc017e005b034a801f4011908b58453822cc11620681033f81312116704cb028b8139c0a8a0565027e8156c018a0821013181f22116308af005e802fc098908af83e9821640f9a08a90455822b4099204c1026d8133c04c607c88456c0064000508ab8272813cc09d604df013181f221153011700308044400b6026302944229e09a2054b0281813bc0ae6058f02ae802fc01e207c90131422960f1e078b018c80c2c10bd08a38238811cc071d08a182418120407d1089f83c581e0c071a0848844ec118408be0881043f8215408c6046502564226e0efe03a7023a81e440f26087d044a81d3c082a0717044b81f941132045f023081c4c04ea02c9016380f3c07be04ae844cc11d40efe03a7043e822540e9e089703f2811a40e2e0415022780ea408520797022a81e3c0f1a078b044780f3c075e03d901eb809d4103602c10445811f40e1602c30415811740912036502158212c08b20331016c4225e089e043b03cb811540f060781023f80e5c06e6037501bb81184079e046704494225610fa044f03bf80e9c0876047503cb811540f06078104468224408fe039701d88220c079e04610449812341112046e8449c22140f4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3208481c1e4c0f1e042903c580b0405ce081b018581e5c086202ff020f80d94086e02e501e180f1408d2044f0222810ec08aa041503a381edc0e1607110387823fc088203cb01ec822ec1062047d03d38116406660335019381f34120204c502898146c017e001b0361803e4115109018363822f4017a005b02698131c09b6007b0346800f4039a006e847fc0d94086e078f03c581e0c0f0e079103c081e4c0f0a078901ef812ac018203cd0221823dc11fa04b5026181344098a04d502e38170c0bba06d50363806f4108e005b02e68051402a2016302e9804fc028205d900948049c0272013b02f08193c0c4e0631032b817a40f5e05f3032a817e40c9a05ff03028182c0c22079b030b818740c46) (ReplayFast.packedGroup 2 0x484c1e540f2208bb048281b1c017a090702688131c0d02003d04808016c0892007b01f2801bc08850907846a822f2120b044703ca81e340f2e050b025b813140a3e052302908144c0d6600bf046a8006c0d9a06c300a18008c038206a9009f805040ce601550348804a4024e012b009c804ec0f5607df00d081bdc046a01c500df801ac0a36))))
def a0 : List (Nat × Nat) := [(1097,0xfc07803901c40d906601e2071), (1101,0x4001e60f107703841b80b0053828011c060), (1102,0xe286601e2071), (1103,0x1e60ef06f832018e0a7), (1105,0x73c1de0df), (1110,0x11804c01600700350100074032008), (1123,0x8c03f01e60b404e02600f805801c0080032008), (1124,0x14003f81f408203c01c00dc060020), (1125,0x8c03f81e60b404e02600fc05801c0080032008), (1127,0xfe07e03cc16c0b405602a0138098034016008203c01c0098032008), (1130,0xf306402a0032009), (1135,0x1e60c805702a013c09803701a008203e01a80c004c018), (1140,0x25c0f3057027813806e01f00c004c01c), (1141,0x7982b815009e04e02600dc06802c00f806a0300148098032008), (1144,0x7142000f907983c41de0e106f83701b20c8058029c14008e), (1146,0x38210007c83cc1e20ef06e034019a0c805b82c015e0a7050026011c086), (1148,0x17e07f03cc17c0aa05402681000760370178082028), (1153,0xf007102000f907983c41de0dc06c83401980c806082c01500a705002681300890430178082035), (1155,0x3cc1900a804c01a00b00410148098032016), (1156,0x2000fe079837019c0cc06402f81580aa054026813006e034016008203c01a809802c00c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f502ca8031c000608ad0345800dc0069098b8079803e40ae1098984bc810dc130a098684c3c260c01e600f902b8426160f9a04eb0267815fc0aea055b00018031c0312068b000c800cc006d098384a981f3412f209810060825fc09b6056f02d68231c0412025101234260612a6097902b38159412d6097684bfc030412a607cd04bc810dc12ee01fd04b5825ec0ae2009084bec1e0c0f0e041f0140425ee0ace04dd027a8232c000600a3004f425e60f0e079703c881e04093a07d1019981f3a12ef078703cb81e440f02025504ba8133409ba00bb0104802bc012204cb03e880ccc0f9d0975812e8094412a60437022181e340f1206b300638006c083e084d014681cb412ce03b901988232c045e023d011d807f40abe04e700c4425ce08860445021f810a40f2a078f03c681e2c0f06078703cb81e440f26078904a480afc0faa0431017f810e407ce035301a180f1c10de038b04a98259c0772042d0171810ac0e5609710264815540a920557027d81acc018e00e50117825ac04a20257012e80064019e023d020e8009403fa02a903e88139a12e3095303cb81e440d7a0081008f80214010e008b0129825a412de04cf02bf815cc0a0206b3006381b540d2a0039000c804440d52041d0017803b4055207d10273425be0d7a095304b68136c0b5a050703598031c04920695001c804440191096d8072825ac09ba06b300638044212d7022f0124425a60b2a059302ba808bc04910967825380e1212cb078103c481db4093d0963824c80c64075e0445021f81dfc0852078f03c381e5c0f22078103c481d1c123202cd03e68109c0e2a02dd015b81f3c093a093b017a821ec086e0327015d80ae41292096102608136c099204cf0266803fc04d200bb03e44258612ae0949043d8106408860445021f8031c12aa039104ac801bc023a008f003b825740a9a04fb04af8152a12bf067f03678213a12bb095b0088801f410f2069484adc1f2c01e9095982a0814b40a6604f90298809a40f9200f284abc1af40d86052c84aac254c129a095103614254e04ca026902d642546129e094d0088801bc0239094f843681f2c09f605090083425360a86052d0299813e4020207c884a5c046c00f6006f02a1815040a6208c884a4c11140f1a078b01d180e94078d094783cb81154072a044f0234823c4113e046503f58117408b609150222810ec0efe042903ca81e3c0f1a078b03c381e440f02093d022b81e9c08fa03db01ec80f340886093f03e6825040e9e0419041a8250c128a07090386824740f9e07d102658145c09ce055d02b282354018a06c7043a806f404d2005b008d801ec0222043901b280b7c0a5e03410038810d408560321043980e8c074a03c7046780af2128b042903c781e2c0f2e079301608206c05ce0431017f4250e0852041f038d821ec127604cb028b81574120e01bc84a0c10a40f1e078b03cb81e440f260415038b809d40582081b038881c3c05ce043103e880bfc0996051702ae8107c037a0906849fc10a40f1e078b03cb81e4c092e0919020a81d1c0e2e027501608206c0e1e086b0173810c4055202ff0156424f60f2e045501ca8113c08d208f1044f811940fd6045d022d82454088a043b021f81dfc0852078f03c581e24121a0709038681c5c0e36074f0492824bc079a03d901eb811f40f4e0459049d824e40f6a0829019981efc06ca07c1021c80b9c083a085f042c80d1411be06b3005f8235400320061002d8147c0a420911036a424ee0f2a0791043780cd21273078103c381f3c0f9a041903c781e24126e04c50270814a4017e08d500758000c115a0037001a800c408420189029081cdc0f7e07c101a980c9c109a051b027b80092126f07cd021481b1c017a09330268812fc09b6068100758016c0236007b049a810e407ce0111026e8098a126b078703c280d940662032702638133c007a007500328132410d6084d021080a52126700bd036381f340852078703c2823541252005b02798018400f600ed000c8026c12620365019880c9c09c6007502758019409ca086b042681084052909318222810a40f1e078b021c80b9c11d6085f01a2424be124a071703a78106408d2044f0222810ec0852078f03c58110c07960919048b8247407b6049d049681cdc05be0365021c80b9c10be034301a28247c0d8e08df046a823aa125b00c103e6810640fa609270363824ac11aa0929002d8138c00f6003d0037424ae09a204c70340800f400b6006f003d424a611aa08ad002d80182124f00c103e681064098a04e1029482354000608ad0134807f4022e0079011f8028c006e07fd004f800d412350925838b81d3c08320797022a8113c08d20915021d81104079a0443048b80f6c093a00c1010b808541232091d03e6824840e6e07d304918131409c20529046a8000c115a0117003c808fc0146003703fe8027c006a091a8491c06f409a20537027782354007a0003045680274014509218221810640f1e078d03c581e24077202df01b280b9c10be034301a28247c037a04d102a58140c09de058f02b9803ac10e1091f8262813840a520515028d813dc01d60870848ec0edc076a0818848dc10840832079503cb814a40312083902908032c0e6e051b028981b0c02220071021c810ac06410919822181e340f1207b504148244c0771091783cb811540f220793023e80f7c0f4e030f022c42456112604ab023e4244e0f2a0791043780cea12230023008b810640e36045b022e811140f2a078d03c581e44103205130361803a40d52090f01d180e94078e052b015e81464119203470426814a4053a086e8487c21ac09ee0515034a42436089e0797022a811a4113e046503f58116c08ba0445021d810fc0852078f03c581e1c0f22079301608206c10d603c501e180b9405ce0431018580d9405fe0437020f80ab411ea090303a78106410660909022080f7c095600c1010b8084c079a087b019d81f34121604c5047c82354003602508485c03040d8e01bd0268814dc11aa001b001e8018400bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x99f82308227406e203cc84cec1b0c007a07b90037801ea133706c7002d4266608ce048d0236811bc09410997844d811140efe03a7021d80ea4087e0429023a81e5c08aa078f03c380e540fca044f02348227c08ca08f103f58117408b6091504a380ebc0632091701e68258c0e9e0415038b81c8c101202c504b2825cc10d603c301738219406ca043704bc825f4109a0421014681cb40f9a0967014882624076e098d04ca8133c0ad204eb02ad8031c01fa08ad04c74265604ca07cd04c58264c0ab2052f005d808240d8602470088809621327098b013281f340182098f04c88133409d208ac84c8c082401220247005780952131f0265008b80944022202470361808240a61098d83e6813740ace) (ReplayFast.packedGroup 2 0x9ad83ca81e4c0a2e051b02898148c0a32051500818024400ca00d5006e801fc088a01db01f9814aa1357042103c781e1c0f0a083d039480a4a1353079703c9810c405fd09a783c581e440f26078901ef80f740882037d01d9426960eae030f019980d921347046104cf80dcc123109a1828d8133c0cf9))))
def a1 : List (Nat × Nat) := [(1161,0x2000fd079837018209d), (1164,0x8003cc1e20ed06e03401820b0050027411c088), (1166,0x1fa0f1076827011a087), (1181,0x2000fd07983701820b5), (1188,0x1e60ef070837c15c09f), (1189,0x2520fe07e03cc16c0ac0360104078038018009004000c), (1191,0x3f81e60ba057027808203f), (1193,0x1fc0fc07982040f2041), (1195,0xf305702b0082031), (1197,0x3cc1740ae04f010407e02f), (1199,0x88013c092041018007c03200c), (1202,0x7c83cc1900c506082100f2041), (1203,0x1f20dc06803341940c406082300f2041), (1205,0x17e07f02000fe07d037017807c03b), (1214,0xf305b026012e086), (1221,0x1fc0f305b010407e03b), (1222,0xfe079833016809c04c01f80f205802080f0034008), (1224,0xfe05b02000fe079037017807c03b01c00dc06a026), (1227,0x4001f20f307883841b80b0053828011c060), (1228,0x1c90cc0324182041), (1229,0x9402a00d004101c00a404c008), (1230,0x5602a00d804101e00e006a02d0148098018008), (1232,0x1e60ba0540260074009), (1233,0x38a19808003cc1e20dc06c83401920c1058028013a08e), (1234,0x4001f20c105f02d416009d), (1235,0x4001f20f307802e0150078), (1236,0xf305f02e016e096), (1237,0xf305d026c11e084), (1238,0x8003cc1bc0ce05f02e816c0b405702b015003c01800a003400e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa458138809940b490a4383c781e1c0e76073d03d64290608be046101b5428fe0eae074f020d81c2c0822033b019b80ca40666043703c381e1405520421014980abc0e82073f015580ac413ae0a2f051d828f40aae0543035d428f60f2a079301f682772147708590518828cc146e055502a4814b40a8a022f00828272c0d8a009101208037c0aa20a3901b08112c07f2040504fb828121473054502aa810cc06320553012f807f40142023d0036428de14660859035f81aec0212053d02a0814bc0a6609e70048808bc01a200df011480384146a0361021980c5c063204c7029f8097c03fa0209004f80874015a0014851ac112c07f204050506428ce0a620547035d428c60f2e0793021880c2405fd0a2f82088275c0e12033b019b80ca406660757021b81e3c0f16079703c98277c143603610516810c4061202fb021480b02145b079503c9828741452055502a4815340a5a022f00828272c139200d9012b8035c04c2019105158093c0496044501f9428ae0866079103c9808240aa6031b018c81324135a085b033e81ad400b2005f0220802a407c2001b021d428a6143a01090513827c413fd0a27850e80424086604470512812e40a1a052f0299814e413ce00910117826ec01a200dd01208037c00fa00530024801440a2607e9018c807fc0a7e00a1012f81bec04790a25850e804240866044704e480984143e04bb02878156c13ca0a23003f801f400a6004900288146c0ff20317018c807fc008601cb0267815f4144206b500ba8088c044e022103fa80284003600a48511c156c0866008d0112828840636031904d0826b40092003d002f4288604c2057d00fe80824043a043b00ba80a24099d0a1f8084808bc00ca09cb05038037404820561003f8020c088a01d30024816640a4603d1018c8110c0b36023d00fe428760a62056d02b78151c0ad201070032826ea1437033b019b80ca406660757021b80d6413520a18850cc285c0a62056d02b78151c0ad201070032826ea142f044b050780fe407ee03fb050a428561426055502a4814b40a8a055302a8808bc020a09cb00fe807240482023c8509c27e413ea010904ff828440a5e0533029f814ec0122022f01048064401a2024f012b42846021209f504fd8281c0af50a0f8225827dc14060a050084827fc141a0a0b02cd815dc0412022f04e58093404ad0a0d8297814cc0a7e009101178082401a2024d012b4282e021204470503812ec0a1e055b02be827ac03fa02090504801fc00fa006702148014c0092005103d58146c0ff2018d01678010c03960441010f8096c04460245011380934048e006f03fe80274045a0191034681b9c03150a0982be8089404a6021d0123810ec032203ab02bc4281e00ca09ba8502c15540a92052d02a9808bc020a09cb01048095c04990a03822581014080e09f90500815540a92052d02a7808bc020a09cb00c88092404ad0a0184fc8042413fe09fd02bd814f400ca09ba84ffc15940afe054100488019401aa007f006e427f6021209fb0297814cc0a76009101178064401a2096b012b427ee0da6010902238072403ce01ef00f6807c403ea01f7003f801f4139606b900338014c00a204bb02ad815e40ff2019100218056c00de09cd0350427e60b32059702a6816740aee0539036f80724020e09cb03d0807c213ef044b04f3827c413e6040504fa816640a9a01d284fac076c03a2055084f9c27a413d609ee84f8c16740aaa01da84f7c27b4041209e504f480244020a022f04e58095c01be00e100fe80284015e024b001e8278c02be052284f6c166c0aa601da84f5c02d4016e028b026c427a60ac2054500ed4279e0a72052d00ed427960aee054900ed4278e045e09cb00488095c01be09e102a68154c02be0209012542786085201db00248166c05a601fd02138028213bf033b019b80ca406660757021b8276c0896035904d4827740aae058102b38150c0b5a059f02b8801940206009104d7803540a5600dd0114801fc010601d50214816a4059e0805040181024088205ab02c88169403fa00b7010c805c213bb079503c681e2c0f2603f901f581114079109db83ca81e3c0f16079703c980d8407da05ad04ec815c4061202fb021480b0213b309b704e081e4c0f2a03ed02ab801940b3e04bd02888159c0866044702188040c012209af006a826b401ba00db006f80c6400fe008302d58111403aa01d900eb8014403fa05a9005080f4400860443037b801c4034207da84ebc0cec066e0329019981d5c086e079503c980d6c06ba095704d48270c138a09bd04e38274413aa03ed04db8262c0aae056702d680194012209b1006a826bc084e00dd01698020c085109d5807e8274c0b3a056502bf8155403b6009100328035400fe00dc84e9c03f4139209ce84e8c02e40162028b02654273e04c600fd022382324023e0121009280594033e025904e5812ec0a1e057702ad8152403b606d100c8801fc00fa015b0033810a400920053002880b4c139a07f90213812a403fe024700508029a139b0191036881f140332018500bf81bb40fbd09cb811780344019e0091003281512139303a902a7815e40b2e006504dd4271e0d6e06b301d480a2c09ad09c582a0814bc0a66053104e0803cc012200b1011780344024a08c9035b814ec075109c384ab826b4137e05410297814cc0a72052d0298803cc0122004904e0808bc03b600d1003e803721383079503c980fb40a8509bf83ca81e4c137a09b902b0815140ab60565007a801941376056701f6426f60f2a079302b6815bc0a8e0569007a80194137603ed02b8426ee045e01db0067801fc01b909b9801e802f4136a057f02bb8152401f6004904db8076c00fa011f0046823240f7206a284dbc1e540f2603ed02c0426d6007a00bd03ca81e4c01e6009104d781554136600d1011780fb40aad09b383c881e4c01b200df0050807f40aa609a701ef81104075a005902a581a02136300d500928036c01be0073003a802840d4202370088426be00ca0049006a8020c01b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3dc8537c064c14d50a6d82d28167c14d6082e8535c05cc03310a6983598003410a2003b0012816040af201928533c1e0c0f02043b01cc429960d5e067d006181f6400b200608531c1e540f1a079103c481f5c10de038901dd42986089200e7011e80334012d0a5f8449811a408ce048d0236811bc09610a5d833e8030c007a005e852dc1e5c0f26027f015e80bea14b3041d03cb81e4405e20099004d801d214af0753013e8213214ab079503cb810d406450a5380e48079214a3079703c8802ec01820559017a4293e0f2a079103c081e1410de07d7021e80e2407410a4d835b81ab40a090a4b84d4809f21493079503c681e2c0f26076b01ab81d7c07da03ef01c88111407910a47819c80edc0fad) (ReplayFast.packedGroup 2 0x2a0e0d1601c700c4829ec006201ea8540c05d402e6058c853fc14a40aaa0048853ec1e3c0f16079703c9810c4135202fd0161810a405810a7b83658079214f3067f0010805ca14ef05a502cb8065214eb042301a38218a14e7078103c2810f407410a7183c881e4c0926))))
def a2 : List (Nat × Nat) := [(1267,0x3cc19c0ae05601fc0de02c), (1304,0x1e60c105f02dc152096), (1305,0x1e60b605702b006c031), (1310,0x7f83cc1bc0ce06082f815c07e), (1311,0x7983701a00c105e82c013a094046022010a01c), (1312,0x71419a085), (1313,0x79833c11e084), (1314,0x1fc0f307002040f2041), (1315,0x2000fd07983c41820ad), (1316,0x4001fe0f306082c40fc041), (1317,0x1e60be05c02dc13e099), (1318,0xf30700278082021), (1319,0x2000fd079838017809c), (1320,0x7982f01700b604a01e4082039), (1321,0x17007802000fa071034014006002d), (1322,0xf305f02f017609a), (1323,0x17c0b704f826813208e), (1324,0x4b01e60bc05a82b014803001680a802a00c), (1325,0x3cc17c0b7057827c10e036), (1326,0x9402a006a03001680a404c019), (1327,0x7e03c01c40d906601e2071), (1328,0xbe04e817408003e81e80d803b01a80a804a01a), (1329,0x4001fa0f307802f015806c), (1330,0x15009803400d40600290120074032016), (1331,0xf807983801b20c8), (1332,0x11e07f03cc1c00ba04f010407c03700f807403200e), (1333,0x16007002000c205e0280124040019), (1334,0xb003f81e60e0067027810007e0280124040019), (1335,0x2c00e004001fc0c2050024808003e019), (1336,0x10007c83cc1b00c105c0264082019), (1337,0xf3070037419809c), (1338,0x1bc0c1057828013e096), (1339,0x3f81e60e006701800be01f), (1340,0x8c0184092038010006402c014), (1341,0xb803c010007103601a00a0041), (1342,0x1e60b805b82a012c086), (1343,0x3f01e60ae05401f006e027), (1344,0x1f00f306401840b2019), (1345,0xf004e02000fa071034014009a04101e008003a014)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65e8597c150c08ae0147008e8045c097a051103cb8115416320177000c8006c00220b2d022f81e9c10020475023c81b7c036e013e8596c2c0c0cde000903d581f6c00d200708595c1e5c08aa045702c3816040ae20b17023f811740a8606c304c58254c164e0b0d0359816b40ace0125008b812f40a22044700e68072408da0595023c82054160e045f023081ef40b22012d033f804c416520311057d8006c000a001300088002402ce06e103d5800a404660069006742ca608fe058704a9815c40b02098b02a181b0c0b5a045d008e814ac063a0b1f059042c9e08fe057102a1816040b5a0567022b80474023604bd0288812040f2e04550223813740eaa0311029582c8415e20b25058f8016400b60689001f8013400960b1b0038807340392046d023c8205408be046103f081f8c09150b25826e811fc0ae20543025e814440f2e0455022381a040b220b2300e68072408da0595023c820540f790b23833d819dc0d3e041501158048c023a006f03f3801541636020b010d802ac0876041f014442c860eaa0543025e814440f2e0455022381e3c0f0e01ad00dc806f4036a047902d4816441002077d03928117c08c207bd01b481654039a068d0406801c400ca0b1b02ab8104c0ec2086903d681d3c0e5d0b1f829581d540a86058102d68046c097a051103cb81154088e078f03c382bc400b2005b001f80124009a004b02ab82c6c163a01c300e6807240dee046d02ca811e40b5201a1039a820540ec2077903d582904082e086903d681d3c0e3d0b1d812180494023a0071020c81f6c034206f70118808ec019e043d021080aa21637006b003481bdc0f5601a0858cc1e5c08aa08430420816540f450b1784a98150c0d8605ad02b380474023604bd02888111c08d2046702468204408da046f00e681a3400de00710035801a4162a04dd0188814ac0d0201bd0020800fc00b6004d002581bdc0f5601a0858ac1b5404860117008a81acc0cfe0177024a81aa40032001b033882bfc0cda07ab0002800221627056703c881e5c05e2033d02a180ccc0b0e06c3019681604067e05ad022e810dc15f2022b008d8045c097a0511021882bcc060603070227813740a5605ab0359819f412a60b1102348119c1022017700de8006400b6021b057e81c1415c50b1182d58254c0a5604dd033e81acc08fe044f02a1816040b5a045701218045c0f1e051102ee81e1c097a05c30423817240ba205d702ef8179c0be205f702fe8180c0c12060f03cc818540c36062103c581e340cd207b30333819940cc60661040981e5c08aa078303c081e140f120b0d0587800640f8e0afb00b7805ac08ea05950313818c4090a01cd0315818d408be0461009a8193c0ca6064b0321818ec03020233011d42c3e0b5609530295813740cfa05430361816040b5a011d008d812f40a220447057e82c2c039a068d0580801bc00e201a3000480104007e0069037b81eac035a004f002d42c360ffe07fb023a42c2e08ae044f026e816ac0b2a0b0702368254c0a56067d0359811fc0a8606c302c0816b4045601f3008d8045c097a051103cb8115415fa0b0500d182c240f4e0801023a811e40dbe01b900e4820dc15c601e9038142c260b56052b01158046c0a220447022f811840f7a05910097806f40dee005b010d81c12160f0797022a805d402ee047502c8812140f790b05822b82c0403920479040a8117c16050b03857a819ba16030243008e82bfc000a003f0335801ba15ff06e700fd808e215fb06c3012180494023a044703cb8070c00d602310038808ec0d0e0683037380014005a009500498034c019a00f7021081bd400550afb826e8113c0f2e0455000c81f1c02ee047502c8812140f790af983cb81e4405ee02f3013d42bde0f2e0791019980c0405ed0af5820e800140dd50af383cb81e44060a0277017942bc603960041056242bbe0d5a0447040e81b4404da082f023981fc4103e048f02268002c001e001703ee806740d0e068300c2805fc0fbd0aed828481ab40f1e051102ee81e1c097a05c30423817240ba205d702ef8179c0be205f702fe8180c0c12060f03cc818540c36062103c181e040f0a05a50368809b4105e019900cd81fc40dc6017f03778189c0c76063103158190c0c690aeb83b380edc07a10ae9822481e540f2206890346813d40b2a039d01da80f9215cf054303ca81e5c00e2006f021580194007a058102b380a5c065e080e8572c1e5c0f260059002d800f40852004902b3815c4060a0283017e42b8e088e0793010d80864003601f9037881bdc041e02108570c10ec02ea03a6856fc1acc104a07fd021d805d4087a03a6856ec1fe400810adb834f81a841336010f008d42b660d6201890088808ec04850ad782d68155403b50ad582a4814b401c50ad3803282adc00e2008e8568c1e540f22086f01ce42b3e0f1a0789019880cd407710acd801e82b121597032b019d82aaa1593078f03c581e5c0f2607c304d4810a40582071a8563c0994041208c9010f808aa158b011b008e801640fe90ac38359819f402220059008d42b060812076b03ad81e340f12091903da80e7407710abf839f80ba2157b042b03c781e3410ae02db03958295215770557039f80baa1573044100dc80f3a156f06c70217803ec0d320049004142ad60aae02e88559c1e3c0f1a0557041642ac60f2e079102b381f42155f044502218078407a10aad838681c6c110e084d018f42aae0f0e0785021080a5215530aa701a380d2c0aad0aa78284813ec06910aa581358071c03cd0aa3827b813fc00910aa18270813a400910a9f83ca81e340f16079301f680fc4088a02ef01e442a76088a079503c9805640d2e014102818163c0b22054b01a680fbc07e90a9b82b1813c400050a99828b8138401d50a97836581b1c0a490a958274813d401f90a9382748139401f50a9185478168c0b4e02728547c09bc04e205a08546c07f4038e07a88545c2a240b1a052702d3806ea15130a8700de806dc0a490a8782c58147c03710a8583d2807540aad) (ReplayFast.packedGroup 3 0x5f102fb817f40c060609030781e640c2a061b031081e2c0f1a066903d98199c0cca066303308204c0f06078103c281e24165e059105998117c08c207bd02ca804cc026a06270327818ac0ca6064b059a818ec0c8606350318805ac0026001a859ac06040466023a8599c1e5c08aa047f05868090c022e078f02ee81e1c0b86084702e4817440bae05df02f3817c40bee05fd0301818240c1e0799030a8186c0c42044703c681e2c0f06078103c481e9c10020477023a811e40eb207c700ba82bfc003606270009800440c560631031a818f40c920b3100d4806c40cae0b1d0327801ac0ca2065d032c8197a1663022b022381e340f160789010c8086c03f2020b03278195c163a06510035819640cba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c302d681174086e0af9022b812f40a220455022382c5c164e06b3058682cac16720b29059b80c42167302430115804740cfa0675033c81f9c0fea006903d58011c008a06f9037e8087c047a02190106808cc02de07de859bc1e5c08aa0457023f82c340a86058102d68090c022e078f0288817740f0e04bd02e18211c0b9205d102eb8177c0bce) (ReplayFast.packedGroup 1 0x1677047f02b381e440f2e02f101998161c067e09530589815c4065a058104c580cf40a86))))
def a3 : List (Nat × Nat) := [(1346,0x5c01fc0f307802b810007103781a009e030), (1348,0x1e60f006402a00f2069), (1349,0x1f00f30780320150069), (1350,0x7c03c010007d03c81c40b005002680e006a029), (1351,0x1e60f007002040f2041), (1352,0x1f00f30780380102041), (1353,0x3cc16c0ae04e010407e01c), (1354,0x3f81e60b604e010407e01c), (1355,0xf307802a0082031), (1356,0x3cc1680a804e010407a028), (1357,0x3e01e60b404e01e0032015), (1358,0x2900f307083200fc07c03781a00b005002780b801e008), (1359,0x4001fe0f3078037819c07e), (1360,0x3cc16c0a804e00bc04e01c), (1361,0x3cc16c0a804f00bc04e01e), (1362,0x17007801f40e206e0280134082030), (1364,0x1e60c105f81f805c01e), (1365,0xf305d027013608a), (1366,0x1e60be05e82b01560a7050027c11c087), (1367,0x2000f106802c00de06d), (1368,0x7f03cc1820a404a01f8082034), (1369,0x1fc0f307702c01580a604702280fc02e), (1370,0xfe07983b817c0b005302380fc02e), (1371,0x4b809e04101b80bc054029), (1372,0x8003c41dc0d005801e40d2029), (1373,0xfe07983b817c0b0055027c0fc02e), (1374,0x1e60be05e02b81580ab), (1375,0x3b817c0b0057829813e02e), (1376,0x3cc1e20ed07083401820ac04e823811006c), (1377,0x2a010006802080f807803801800a4048019), (1378,0x2820a803601a007803801800b4052024), (1379,0x7c01fc0fa07903a01a008203c01c00dc060020), (1380,0x1e60be05c02dc15c0a8), (1381,0x1fa0f306082f413608a), (1382,0x2820a803601a007803801a80c005a029), (1383,0x3cc1da0cc06082f416a06c), (1384,0x2000fd079838417809d), (1385,0x5601b009e04101e00ec06e03001780b405200c), (1386,0x3cc1740ae056010407a02e), (1387,0x3f81f80f305701f00de04f), (1388,0x7e02000fa07a036013408203e01e00e006001d), (1389,0x30015006802080f807803801800a404c00d), (1390,0x1c80cc02f01680ac052025011004800c004), (1391,0x17c08003e01c20d0060028010007d03c81b00d004101e00d4060019), (1392,0x8003841b80d005001e40b2019), (1394,0x4a01fc0f305f82a013e09903f01a007003001780b4052008), (1395,0x2580fe07e83cc17e0ac04f81f80d803c01800bc05200c), (1396,0x10007f03f41e60f107081f805a00d), (1397,0x4001fa0f1077034015a070), (1398,0x6ee0b004781fc0f307002780fc07d027810407c00e), (1399,0x1f00e0058023c11007f03cc1c209e04c81f40c204f02080f805a029011007c02400e), (1400,0x2820a803e81a00ca03c01c00c005a029), (1401,0x3cc16e0b50520274132034), (1403,0x3cc1820b705a829013a034), (1404,0x1e60b805a829013a034), (1405,0x3901c00da04601fc0f306682600fc07901c0080028008), (1406,0x5041f80f305d02b012808003e81ac08203c01d80d806802d011007002a012), (1409,0x22804501a007002a012), (1411,0x7203801b40cc03f81e60cd03f01e40b2019), (1414,0x1f80e406d036419804e81e403a019), (1417,0x2820fe07982dc14809d04a01f8070034), (1420,0xe407003300fe07983240fc049), (1421,0xe406603200ec05a02b011004800c004), (1422,0x5041f80ba056028013a09404001f40e406c033019007c03c01d80c005a02a0110070024006), (1431,0x7e03901c00cc05041fc0f305602600fc079036012407803b01c00dc0680300100070032008), (1434,0x17c07e02000fa06c02d813407803b), (1436,0x5041f80f805202000fa07903901b007803b01c00dc06802d0110064024009), (1437,0xcc05041fc0f8079829013a09403f01e4070034)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68d059a801c40b02042b01478203a170f05a503bf81d6404ee04dd013c81e3c0f0e076b0180810240ae203a7000680a8c0a12074f041e42e160ace0b79013b81374083a0af9008b81d340e8a074905c1814ac1702045d022d80c0406be0355018781acc0ae205ab000c8007c0f8e043b020f800340b4a03a7028480ad405350b83826e80c340626072702c3816ac0b2206b300bb800621703074903a681d2c0ace0b79013b8137404f60af9008f8046c05960b7f035381a740d6606ab035a8161c0a1205a5018080c3c0812036301a3815c40b56043905548012400fa005b022282ae216ff074903a28159c16f20277026e8113c04f2027b020e8115c022e078b03c6819a40f66066703328198c0cc2081303c3812f40b86078f02888177409020797022a81e0c0f020789000c8007c083e06ef031882df40f8e016f00bb811d40b4a0627023381644090a0afb040581c8408be046102ca80dbc101a01350232816bc0c9e048b02d88194c08e6064b0320818dc0c5a0623030e8185c0f3606110305818140bfe05f902f9817a40bc205d902e98172c0b8a05c102de816e40b66000b028480a340746082685bec107c0e92074503a381d2c0ace0af9022b8067c0f1e078702d580c3c060e058702b881b1c001a050905bd8164416de080b02a180b8c051a02d5016b80ad40872035085bdc16ac0876074903a681e5c08aa078103c482dc402e60469023a81694090a0403023080e9c0ede039a85bcc159c15f2045700cf812f40a220797022a81e4405e20437019980cfc065a033d022e8161c0b5a058102a181b0c1626098b02b882d4408fa05ab018a80c4c089e04dd029581acc0cfa0b6705a9810bc0ec20b6905b582d8c0e8e074505b782dc408d20b73020182ddc08ea0485023081e8c0fde071302ca809d40736070d038b80aa407520887055980bb410d602b285bbc11a40cfa044f022b8051c024a011703cb81154088e07ff036d805cc0032001b00098004416ea06eb0581819bc0012016703d581b8400d2023300148033a16eb0469022f804fc100201bb023c42dce09ba06b302278115c033e0117025e81e5c08aa0447023b81694090a026d03ff81b6c02e6045f02308006400360197009682c0c0026017f00b381b8216e305ab03c881e4c163203ad01bb8123407c2046d02258100c0daa05a500b98061c032d0b6f82d5811f40f2e045503c881e4c08ce059101d682db40f4e0477020180e4c07c10b6d82d58054c022a048103c881e4c08c207bd042980dbc0b2a04030232807340d1a05a5024581b5c030e0471023981aa4029e015685b5c159c06660587026e81acc089e033d02a180cb40b02033f02d681174086e045701218045c097a0797022a8111c0eb202a103a8811dc0b4a05090136800340036001f0003805cc02d2046702c88121408be07bd05818165402ce01cd059a81b8216d3048103cb811540efe077503be811dc08e6059f0234816440f3e080685b3c150c0d8601f3008e80454097a051103cb81154088e047b02d48072404d60b650233816441002045f023081ef40b2a068d036c82034026a0071035482a9414a6006b022281bfc163606f703498077c03ba006485b2c06ec0dba0a7a85b1c14ac08fa05430361816040b5a0457025e814440f2e045503c381e1416a6076105af809ac113a0a5f023b811d40fda0b6102ca81cd40f6a039b039f81ce405520421014942d860dbe01c901218054c023a0115022381e3c0f0e07910346812cc030e0071003781aa40472014d003480104007e041b037481d3c0402072f03988080c0f5a07ab020942d7e0a56054302d68047408f20b5705ac8073400e2006f001f82d7400810b5d82958150c02360115025e81444088e0b5b002d8013400960b1a85adc11e4091e0543025e8144409020797022a8111c08820b5502398167c0d9a06a9034982c6c035e070102338118c0f3d0b5983cb8115408da0595040a81cd414820b4c85abc1e5c08aa0419034682d3408da059505208205216ab076103c681e24078a074301e981ed4088603b885a9c14ac0a8606c3008f804740236051102238155c00920065055b80204133607b9004181bfc03c60041034d81fdc00e201c285a8c159c0f220797017880ccc08ba0af9022a82d3c102e0315022742d3e0ace079103cb80bc406660587019f8254c162605710196816041316033d02a181b0c0b5a0437057c8047c0a220447059d81134089e0755018880a1c050a052b059e82d24038601cd00e4816540b52073503bc82d2c088201ad00de8164406f2036705a68155c00920065055b802040fed0b4d83b0821a40e9d0b4b8295819f40d6606c3008d80464097a0511022382b0c00b6003f00248013400960557037b81d840342074f03d58106c0e7e050900138003400750b49821b816b40a8605870361814ac167a044d033e8114c089e075504a9815c40b02098b008d812f40a22044705a382d0c08ce01bd043382b0c00b6020b001f8012c163a0b1a85a3c14ac0cfa0543021b8047402360113025e81444088e02a50344801bc00e2003f05a28016c009a004b058d42d1600ca0557001f819f40eaa04bd02888111c088201ad00dc806f400ae0b1b02d4816440826001103be81d8406f6074f02488106c00010b4383c581e340cd207b30333819940cc60661040981e240c9e065303258113c0eaa044d02c38254c0ae2058104c58150c0d8605ad0121808ac0f1e051102ee81e1c097a05c30423817240ba205d702ef8179c0be205f702fe8180c0c12060f03cc818540c36062103148111c0f06078103c281144167e063b032182d040c620633031a818fc0c56064903138194402de01fb011e80864046201ad032e8195c0cbe065885a0c08ac0246011d00b5808340026021b0055806b400ae004b058e801bc16360686859fc113c0eaa058102d6811740486012503cb8115404660b35011d81654087a017f037981bd408ea05a502358033c090e077701d3801941482040f02ab821a40ec207b4859ec06d415e1) (ReplayFast.packedGroup 3 0x177023a816940c4e046702c881d640efe0b87022e8161c12a6048505c5814ac0606076901d880b4406f60429038e81eb4057e072f05a642e2e0d8e078f0288817740f0e04bd02e18211c0b9205d102eb8177c0bce05f102fb817f40c060609030781e640c2a061b0310818ac0c6a011503c581e340cd207b30333819940cc606610409812040f0a0789022f811840f7a05950406804d40b5e064f02d88194c0b6a064b03208190c0c6e063b03168188c0c3a061703cd818440c16060502ff817e40be605e902f0817640ba605cb02e2817040b7a05bf02dc82e240a12000b02d981c34107e05bb024581a140d1e047103ee81b32171304490121804740f2a078f03c381e5c107a082902a1803bc039a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x571029582da4001a06c7028481d44171e047702d2809b402e6016d0233816440c4e07a705c542e3e0a5605ab021d81e440f26040301f081104075a005b02c88012402e6055701d382d3405450b8d83c18045c0ace0b79013b81374083a0019000f81bbc0c62043b05c281124089e0279013d82be408ae0797022a81e3c0f16078703c081f1c02de) (ReplayFast.packedGroup 1 0x2e46170a056705bc809dc09ba044f013c809ec083a0af9022b8046c022e0797022a81e0c0f020019000f81bbc0c620b8d023e816ac061e03070189811740b0e))))
def a4 : List (Nat × Nat) := [(1438,0x2820a803e81e40ca03c01c00c005a029), (1446,0x7983c41a00af0500230110084), (1450,0x7e03cc1e20e8068033c15e0ac0500274110070), (1458,0xb803c01000710360124082029), (1460,0xe006d03300fe07983c41a207e), (1461,0xa083f81e60bd050827413007e01c00dc068008), (1465,0x1f80e407002820fe079838013a09803f01f409204101c00dc068008), (1468,0x14107f03cc14809d04a01f8070034), (1474,0xa083f81e60f1052027411207e03e80e0068008), (1480,0xa083f81e60f105202740fc07d01c00d0040008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x45037b806921773042d039981d8c05c10bb782d48099c09ba01f3008b81b74036e0baf035381acc14a6058702a181d940e6602e085dac16a40b5a0267026e8113c03e6011703c681e24088603bd05d981b74036e0baf00f281a9a17670797022a8119c0b2207a703de42ec6174205a9023d8159c16f20277026e8113c04f2027b020e82be408ae01f3008b812040f2e045503ca81e4408920ba3043780f8c08960ba501ea811fc174e0401022e8161c091e06b305d582eb40b3e0baf0233816440f3e0463023280db2175f067f00bb80062175b05a9036581d6408860797022a81e340f1206d3053d8079c037201b700ea814ac08ce059102ab81e9c0e4e077b03de821a4104603ba85d5c1d64088605a903cb811540f1a07890238811cc0da60a4303b9829ec037201b702958119c0b2207a7039381ef4104603ba85d4c207c08e20473040e42e9e07aa044b026e81694081606b503e380c340cfa052a85d2c159c16f2027b03c881e5408920af905d0816a4174603e30221821bc08960277026e8113c04f2041d022b807cc033e011703c7814440bba0787025e8170c108e05c902e88175c0bbe05e702f8817dc0bfa060303048183c0f320615030d818840f16078d033481ecc0cce06650331819841026048103cb811540f06078103c281e2408fa05ab01ff80c3c060e0313023b8169408ba058702b8814ac0d6a06df033e82d9414f60019000f8119c0b2201b300b6805a4001a07a703ff8193c0c4e0631028481ef40ca6062b031a81d440b2a03bb03258190c0e66063b0153805f4051a019b03d68063c107e047103cf42e8e04ee04dd013c81074033e011703c781e1c087a039d014d80a7c0b4a06b5036f82e7c0b56030f018380c4c0b0e05710295809cc0cfa019b000f810fc083e000d0284820f4104d0ba182b382de404ee04dd0227809e404f6041d057c8115c033e011703cb811540f22078103c981e24173205ad05cd810f4073a039f023b8169408de0595035a812340dae0b9d05cf811f40b5607a70189811840a56076f033e80eb4003203e1021d42e7e09ba05a5035a8067c022e07c700ba819f4032e052b052280c340b0d0b9d82d281ad4089603fd00cb816ac02e90b9b83ca81e4410de03e301df42e660ace0b79013b8137404f2041d057c8045c172604150351819f40cfe052b02c880c4c0606076901d8816ac0ae202d105cb82e540eb2075102d28142402ea000d000e42e5e0852078f03c5821a40e3202be85cac159c15f20b79013b813741726067d029580c4c0b56044901868161c12a6030302b8819fc0b22077d03b481a940d3e0415013d80474097a0511022381e540f2e082903da81d3c0a860595014c803bc039a0b390038816040856080e85c9c159c16f20277026e8113c04f20af9022b81e5c08aa078f03c181e1c0f020b8505c8810940d6606ab035a8116c0b0e0509023a8169416d2076b018781024107a07b503a7811fc0b56046f015181234074e0ae103d38268c072d) (ReplayFast.packedGroup 3 0x4902ab42f1e0db206dd02ca82eca178b05a90135829ec14a6044302a181ccc0eba02e085e1c10ec0b5a05a902c3809ac08f6045d0247816ac08fa079103c981b7c17520173020682ecc07c2059502208071c14f50bc185d0811ec0ace0b79013b81374089e041d057c8045c0f2e045505df811fc177a0475024781ad40f8e045d033e80c340a550bbf840b80c3c08b90bbd85d0816a4176205ad01338159c16f202770227809ec083a0af9022b807cc0f2e045505da82edc08ce0bb303d38165408be0461036c8071c101a013505dd829ec03ca0587036480c340a550bbb82d48071c0db20567057c807cc023a05110223806e40352052b01868161c0d960aa505dc8150c0d1a00ef0038801bc0e0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f3008b8144409020797022a8111c15f20b79020e809dc04f6044f026e82e8408f605a905d8816b41782047d02d580c3c060e0313022e8161c0ae2052b054b8123c0d66067d000c8007c087606ef000882f0c178e0bc900dd806cc0356046705d981e9c0b2a045f055281b9402f201a700bd81bdc0fe601ce85e4c2a5c0a5601f3008d8016c178a) (ReplayFast.packedGroup 0 0x5e5c159c08ae))))
def a5 : List (Nat × Nat) := [(1483,0xf305b029c11e084), (1485,0x1fa0f3078837017807c), (1486,0x5802020fe07e83cc1e20e003f01700a0019), (1492,0x7801c2061), (1495,0x8c02600f204901c0080032014), (1497,0x1f80f006d03300fe07983340fc048), (1500,0x1d80bc05682a414809d), (1503,0x36419807c82e416a079), (1507,0x1f80f006d03300fe07981f80e2051), (1509,0xa083f81e60a404e81f8070034)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)/2<1510 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)/2<1510 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 26, outRef (128+i.val)/2<1510 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<154) : outRef i/2<1510 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<154 → wantedMask (newAt (0+i.val))=get4 s6 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<154 → wantedMask (newAt (64+i.val))=get4 s6 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<154 → wantedMask (newAt (128+i.val))=get4 s6 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<154 → wantedMask (newAt (192+i.val))=get4 s6 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<154 → wantedMask (newAt (256+i.val))=get4 s6 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<154 → wantedMask (newAt (320+i.val))=get4 s6 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<154 → wantedMask (newAt (384+i.val))=get4 s6 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<154 → wantedMask (newAt (448+i.val))=get4 s6 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<154 → wantedMask (newAt (512+i.val))=get4 s6 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<154 → wantedMask (newAt (576+i.val))=get4 s6 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<154 → wantedMask (newAt (640+i.val))=get4 s6 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<154 → wantedMask (newAt (704+i.val))=get4 s6 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<154 → wantedMask (newAt (768+i.val))=get4 s6 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<154 → wantedMask (newAt (832+i.val))=get4 s6 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<154 → wantedMask (newAt (896+i.val))=get4 s6 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<154 → wantedMask (newAt (960+i.val))=get4 s6 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<154 → wantedMask (newAt (1024+i.val))=get4 s6 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<154 → wantedMask (newAt (1088+i.val))=get4 s6 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<154 → wantedMask (newAt (1152+i.val))=get4 s6 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<154 → wantedMask (newAt (1216+i.val))=get4 s6 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<154 → wantedMask (newAt (1280+i.val))=get4 s6 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<154 → wantedMask (newAt (1344+i.val))=get4 s6 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<154 → wantedMask (newAt (1408+i.val))=get4 s6 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 38, newAt (1472+i.val)<154 → wantedMask (newAt (1472+i.val))=get4 s6 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1510) : newAt i<154 → wantedMask (newAt i)=get4 s6 i := by
  by_cases he0_12 : i<768
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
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
      · by_cases he21_22 : i<1408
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
