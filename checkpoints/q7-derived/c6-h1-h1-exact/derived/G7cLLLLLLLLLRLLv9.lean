import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0x5800056900557005550051600513004f6004f4004ed004c2004c0004ba004b9004b8004b0003ef003c0003b8003b00039d0038f003710036400361003370033300326003250032400321003200031f002db002bd002b2002770027600275002740026b0024f001d8001bc001bb001ba001b70019c00195001900018d0018300182001800017e0015e001530014c00149000be000ba000b9000870008200040 else 0x9160091500914009130090a0090700904008f3008e4008db008da008d6008d5008cd008c8008bf008bd008ba008a9008a5008a0008900087c00871008670086200838007e7007e5007e400784007770073b0072c0071900715007080069600688006840068200675006730061c0061800617006160061100610005eb005e2005de005dd005d8005d7005d6005d5005d3005d1005cf005cd005cc005cb005c9) else (if page < 3 then 0xbd600bd400bcd00ba300b9d00b9900b9800b8200b8000b7f00b7e00b7b00b7a00b7900b7800b2700b1100b0e00af400ad400ad200ad100ac500ac200ac100ab600ab400ab300a9b00a8800a7c00a7700a6100a6000a5500a5300a4300a4200a3f00a3e00a3500a2e00a2800a0500a00009fa009f7009f6009ee009ed009eb009c7009b4009b000989009870096f009620094c0094b0094400928009250091f else 0xd4900d4800d4600d4500d4400d4300d4200d4100d4000d3f00d3d00d3b00d3a00d3900d3700d3600d3500d3400d3300d3200d2f00d2e00d2d00d2b00d2a00d2900d2800d2700d2600d2500d2400d2300d2200cec00ce900cc300cc200cc100cc000cbf00cb600c7200c7000c6f00c5d00c5a00c5500c5300c4b00c4300c3a00c3700c3500c2f00c2e00c2d00c1800c1100c1000c0f00c0e00bdb00bda00bd8)) else (if page < 6 then (if page < 5 then 0x159901592015890157b015670154c01529014fd014c70148601439013df01377012fc01210010af00fdd00e5d00e4b00e4800dfe00dd200dc400d8400d8300d8200d8100d7d00d7b00d7a00d7900d7800d7700d7600d7500d7400d7300d7200d7100d7000d6f00d6e00d6d00d6c00d6b00d6a00d6900d6800d6700d6500d6400d6200d5f00d5e00d5d00d5c00d5b00d5700d5600d5500d5300d4f00d4d00d4a else 0x185b0185501854018530184e0184d01847018450184401843018410183f0183e01832018310182f0182d0182b01829018280181d0181c0181b018190181601812017f5017f1017ec017e6017df017d7017cf017cb017c4017c2017c0017bb017b7017b5017b0017ad017aa017a5017a00179a01797017900178801780017720176901760017570174d017440173b017330172f017280171f017170170e0159b) else (if page < 7 then 0x1a7901a7701a7501a73019490194701945019420194101935019340192e0192d0192c0192b01928019260192501921019200191f0191b0191a0191901918019100190c0190b019060190401900018ff018f9018f4018f3018ef018ee018ed018e9018e6018e5018e3018dd018d6018d2018c1018bd018b201be0018a001895018920187d0187c0187b0187a0187901875018630186201861018600185f0185e else (if page < 8 then 0x1a4f01a4e01aca01ac901ac801ac701c4101c1301a4401aba01c1001ab401a3301a3201c0e01b7a01b1601a0a01c3d01c0a01c0901b7201a0301a0201aa401b6701c3c01c3b01c3a01c0601b5e019e401c3901c0501c0401b53019bd019b701bfe019b101a9901b3e019a401bfb0199f0199e0199d0199c0199901bfa01a8c01be501c370198e01c3601be101a8601a8501a8401a8301a8101a7f01a7d01a7b else 0x1c5301c5201b1e01c5101a6001a5f01c3501bd801c5001c4f01c4e01afa01bd701c4d01bd601c4c01c4b01c4a01bd501c4901af901af601bcd01a5a01c4801c2901a5901af201bc901ae601a5801c2501bc401ae301c4501ae201bbf01ade01add01a5501ad801ad601c4401c2201ad301c4301ad201bb801ad001c4201bb6))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := 0x2c2857b0aee15bc2a484a50abe15742ac854d0a96150429e852f0a0a134c24e847108ce136c25684e90a4a14742798563
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 6 then (if page < 3 then (if page < 1 then 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else (if page < 2 then 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a)) else (if page < 4 then 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else (if page < 5 then 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a))) else (if page < 9 then (if page < 7 then 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else (if page < 8 then 0x6801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a else 0x6801a006801a006801a0068008006801a006801a001c01a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a006801a)) else (if page < 10 then 0x6801a006801a006801a000401a006801a0068004006801a006801a006801a001801a006801a002801a006801a006801a006801a006801a006801a006801a006801a006801a0068005006801a0068014006801a0068009006801a006801a006801a006801a006801a006801a006801a else (if page < 11 then 0x6801a006001a005c01a006801a005801a006801a006801a000001a004c0120068011006801a006801a0068010003c015006801a006800e006800d006801a006801a006801a003001a006801a0068003006801a0068002006801a006801a006801a006801a006801a006800b006801a else 0x19006801a))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 4 then (if page < 2 then (if page < 1 then (0x2c6115b08506c00e004001840bc05c0280082c00e004001840b805802800830817c0ae04fc205f02d813fe81840ba04dfa06102e8157081740b604dac840eb00d803c01800b205602a0123c8164092019f206102c806708164092019f205902b8066e813408a00dcb027812c017ac09a04b005d242834806401a00b00500248118011a40b2049022d1c2078e04f023801f1c0ae04f023e2815409a045c5032812408b41097d0425b41094d0423341088d042170407e02f00ffd02080f405bf408203d01df901c80a4033e408203900cf902080e40530407202900cf20370148067b80dc04e0179702b80dc03e01800bc05400e9602b007803001680a804800c9602b00d803c01800b40540249602b00d803001680a804800c9602b00d803c01800b404800cf407602d015eb01780ac017d80b405600bec05e02d015ca015003801800a404c0240044a015006801c00c00520260124a015006801c00a404c0240044a015006801c00c005202400449c22b26053019806c02e013808800db80a404e007dc05e029013c60130038010006402c01400446013005801c008003201600446013005801c00800320140046e01f00c805e2a10385022809402a00d003801800b,0xe120dfc0de60d820d1e0cf00cc20c940c660c380c220bbe0b900b620b340b060ad80aa90a7b0a650a0109d309bd098e095f0930090108eb08d508bf08a90893087d084f082107f307c507970769073b070e06e0067c061805b4055004ec04bf04910464043703d3036f030b02a70291022d020001d3016f010b00a7007a00640000) else (0x2bc1520a7043db82bc1520a7bd05a82b414b720b50548296d415a0a5042da82a414a085b505682a414b7c0a004f826812c08e00f4f826c12e08fbc050027413409404600737014009d04d025011801cdc05e028013a09404600737417a09d00eee827412a08ddd050827412bba09d04d825674136095046d082741360959f04e826c117b00a004c825812808800c6c82e4132019d904c825c033ac0b604f025c12408600b5e82d413a095b504e825410b6a09d04c82572815409a047023011600a8103c81c40830207d0308106040fa071020df42837c07e02000fa07a03a01b00b9f40f606b02dde42837807c02000f20760340160071f20790348167c81d40d2059b88506e008003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40d806802800c3c40e206d034f103681a40a3f40da04d016f1036813405bf40e206d016fd03881b409bf40da06b016fd03681ac09b690a3da422b0207903881a6d00e803c01c00d20660320123c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029e206903280a7c81c40d2065f206903380a7c81a40ce049e206903380a7c81c40d2067,0xd7e0d4f0d200cf10cc20c930c640c350bdf0bb00b5a0b040aae0a7f0a500a2109f209c309940965090f08e008b1085b082c07fd07ce07780749071a06eb06d506710643062d05c9059a056c055604f2048e042a03fb03cd039f03710343031502e702b902a3028d025e01fa01cc019e01700142011400e600b8008a005c002e0000)) else (if page < 3 then (0x2020e106c8187841b20d1030f083741b2061fc07003741b40d40660173f41ba0cd04efe83841ba09de106e833413b0107c83841b3c00d906b035019009802c7c03801b20d606a02600b1f00d906b035019009802c7c8364192099f90708364133c20d90648267e41c20d9064f7837c19e0cbec06e034019a0c40460133b41ba0cd026ee834419a0cbe8068032418c0c40440123a01b00d00648318110048e806c03401920c40440123641920c5044f483441920c5d9068832418b920c70628227641920c7062e8832418e0c5cf064831c10f920c504281170417c0bc05c02c01400408003041780b80580280081820bf05c8106020c105f82e7f81800bf05d02d813c03efe06002fc16c0ae04f00fb0417e0b704fe082fc16e0afc105f82ec15f820bf05d82dff417a0b504ee082f416a09dbd05d82d413b0107c8304173f00c005c82d815009801c7c82e416a099f906082e416b820b905a8267e41720b705adc82dc16a099c105c82dc16be80bc05c02d416409401a5c82d414a095bd05c82d414b7c0b005782a814c08e0177702c015e0aa053023805dd80bc05802b415408c0167682b41560a5af05682ac117760af05682afa01700b00548298110028a905382941137e0b7057829f9816c0ae053828810c026,0xeaa0e7a0e4b0e1c0dc60d970d680d390d090cb30c5d0c070bd80ba90b7a0b4b0b1c0ac60a970a680a1209bc09660937090808d908aa087b084c081d07ee07980741071206e2068c0636060705d805a9057a054b051c04ed04bd04670438040903da03ab037c034d02f702c80299024301ed019701680139010a00b4008500560000) else (0x2fc07f7a03db901cdb80dec40635e02fad016d580ae9c04f4a025a1010cd806e5c02f2a0158f007c680362c0171200987003c28016020fe07e03e01c00c00404041fc0fc07803801800808083f81f00f007003001010107883841830107c83841830107c83c41830107c83c41c30107e83841830107e83c41830107e83c41c30107e83e41830107e83e41c30107e83e41e30007e83e81e80ec05e01f3f41f40f4076037017807c8003e41ec0f407403601710007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2020f906c82e7c41dc0ec07403401600708003c41dc0e806802c00e10007883b01d00d005801c2020f107781c7c41de0e9038f883bc1da0b18083c41de0edfe07783a81cc0ce05701bbc41de0cf057c041fa0f1076f803b41d40e406602b00d9f80ed07503901980ac0367883b419a0adfd07883b415bfa0f10768336020f907883a7e41d20c9054f883a41920a9f907883a4153f20f10748326000e106f03601a00a00304001c20dc06c03401400608083841a2061,0xc920c7d0c680c530c3e0c290c140bff0bea0bd50bc00bab0b960b810b6c0b570b420b2d0b180b030aee0a970a4009e909b909890959092908f908c9089908690839080907b2075c070506ae0657060005aa057a052404cd04760446041703e803b803620333030302ad0257022801f901ca019a016b013c010d00de008700300000))) else (if page < 6 then (if page < 5 then (0xfe07c03cc0fc078fe07983c00fc070fe07983800fc060fe07983380fc04efe07983300fc04cfe07983200fc048fe07983000fc040fe07982e80fc03afe07982d80fc036fe07982d00fc034fe07982b80fc02efe07982b00fc02cfe07982a00fc028fe07981f8047fc0f304f01f803dfc0f304c01f8031fc0f303f004fc41c20c7038818408ff20f106081e40e2041f107083040e2061020f8838415207103080a7e419609903c812c033960c704c812c08e019f80784380198e60724331fe0e7071838a1c00da0663f01e00e207043681b20cc7803901c40e006d0364198ff81fbf20f8fc81e3e20f0f881c3c20e0f081839e0cee7813b9a0cce68133960cae5812b920c8e481238e0c6e3811b8a0c4e28113820c0e081036a034d982cb520a8ce807332098cc806202081fd03ef981cfbc0dfda06de9034ee8177640b3a2051,0xa0009c40988094c091008d40898085c082007e407a8076c073006f406c50689064d061e05d5058c054304fa04b104680438041503be0367031002fa02e402ce02b802a2028c02760260024a0234021e020801f201dc01c601b0019a0184016e01580142012c0116010000ea00d400be00a80093007e00690054003f002a00150000) else (0x6202f014e1020808708084033040420198202100fc201f00cd1018e2021a2009c40134401b0803740133c01e00bbc01e00b9a02d006da01d006da00d002cd006802ed006802e480a401324032009a4032009a4012005a40120079c02e0079f81fc07ef2477fefc76bed4757eac743e8472d135cd40ea03572c38b899e66073019b8c1c0c4cbc58e022659901c8064e046efe006edddc6d912deec36ccb40da02d6d8361895e5606b015b611ab44ab2a03500a9ab0d33a60d0ba10ce3968c8f918c678c8c3f878c17828bef7d8bc7788b9f738b72223888144022b705a5b48591b2057d848124012fe07e03cc0fc07c,0x77707570736071506f406d306b3069f068c067806650651063e062d060c05ec05cb05ab058b056a054a0529050804e804c804a804880464044c0434041c040403df03bb03960372034d0328030402ec02d402af02970273024e022a020501e101c901b1019901810169015101390121010900f100cc00a8009000780060003c0000)) else (if page < 7 then (0xf3049f9836fcc1afe60d5f10688327c41a20cdd106683274419e0c9d10678337981ac0ce063821808dc80d4066032018a084f106082c7c41620a9c105882a7c41620adf105882bec415e0a9b105782b78414209dc105082768413a099a104f8277401600a00470230111a20b1d1050c682263c1131e08daf047821f3c11e08bcd04e8236b413a08d9d046822eac11e08b9b047822f24152089c904c8226a4132089c9044821f1c14e087c704b821f1c11e087c505282169411208587042f7033811f4819c04fa40ca045b101c80d4066032008af816c097640ae017be05902bf1030814788144093840a2049e2051026e102881368813c093c4082031e2031014c101880a7880c405b0406202dc405a029,0x8880873085e08490834081207f007ce07ac078a074106f806d606b406920670064e062c060a05e805c605a4058205390524050f04fa04e504d004ae048c046a04480426040403e203c0039e037c035a0338031602f402d202b0029b027a0259023801ee01cd01ac018b016a01490128010700e600c500a400830062004100200000) else (if page < 8 then (0x3b817c0b005782a811d0007e83e81e80dc05e7c03cc1d20c80547983c41de0df057827bcc15e08f04279830416e0af054f8039c10007083781b00d005057c109f1c192087a204f824811e084ed054029414408dfe07982780c205f027f8834015a0a004e8238111dc0b005782a814c08ee486601c2061e605b02a014e0a204370036419807c81e7920f903cfe03e01cc0e207003681b20cc74238c83a81cdc90cc032413a01da5051027412408d0437d02f01760b2055026b8a04d002e4828812408a044f883241820b80548298110028fc07c03901c40e006d0364198fc07203681b20cc02740c201d00cf803901b40d9066013a07900e8067c01ca0e407103801b40d906a0339c80cc06401780b405602200900180092c03600f005a024004ff838a1c00da066028c06602b0138090006e286d013a01d00cf8433009d0308077901980c803b01780ac0440120030012000f907083701920a00307202d01580a8022009002800c00488014008202900c8038019cb0678336000fd07983b01791804c01e40c20380100064028008ca0550268116089e405602a014a0a20427602f015a0aa044f1419a0c9fa05f02f01760b20554a015004101c00a404c0240047883341600a004e8238111e4c4ff4409204502181090201100480140060027e03c01c80e206d0364198e28134093fe0f007383901c60e006d0364198ce065bf3059fd83cfdc1e7ea0f3f3051f983afcc1cfe60e5,0x109e1055100b0fcf0f860f570f1b0eb70e9f0e7c0e400e040dbb0d650d1c0cec0ca30c660c430bdf0bad0b700b270ade0abb0a7f0a1c09b8094708d6086507e9079f071406d7069a061e05c70558050104de04a1043003f403ab036f034c0303029f0249023101f501ab0154013100c000a80093007e00690054003f002a00150000) else (0x5041fc0f305202740fc03801a7e03c01b40cc03f81e607e03881476419807c82e416a079fc078036819807f03cc19a07e02446013007902480e004001900a7801c2061b004041fc0fd07983c41c007e02e0140033fa0f3078837017807cfc072038014107f03cc1c009d04c01f80fa04902080e006e0340045041fc0f305e828413a09803f00e006e03400470036819807f03cc1e20d103f7983c41a00af0500230110084be03f010007d036016c09a03c01dfe03901c00cc05041fc0f305602600fc079036012407803b01c00dc0680300100070032008e406603200ec05a02b011004800c004e407003300fe07983240fc049fc07203681b20cc02740f201d00cf203801b40cc03f81e60cd03f01e40b20198a011406801c00a804a820fc07982e815809404001f40d604101e00ec06c03401680880380150097982e016a0a404e80d2000fd079838417809da082a00d806801e00e006002d01480925c04f02080dc05e02a014ff03cc1dc0be058029811c07e0177f03cc1dc0b0056029811c08a03f00ba000f106802c00de06df306082fc0fc02e00f5c01e007d03881b80a004d02080c3cc1700b7054025810d7007802000e206c03401400836007f03cc1c00ce04f02000fc05002480800336007002000c205e02801240400198003f41e60f005e02b00d9f80f0071036419807881c7cc17c0bc05d826ae00f004001f40e206802800c005bfc0f307002040f2041f3067823c109c50668217cc17409b0478212000f907983c01700a803c71433010007983c41b80d906803241820b0050027411dc90cc0324182041fe07e03cc102079020ff03cc1740ae04f010407f0007e83cc1b80c105ac001e60f107683701a00c1058028013a08e044798320150019004f3c1de0dfe286601e2071,0x146b14071396134c12db1277125411c9118010a7100f0fab0f480ed70db00d340cd00c5f0bd40b8a0a970a4e0a040986092f08bf084207f807af073e06f5069105f90588053104da049e042d03e403b50392035602ff024d021001c701710127008f005300300000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<563 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6Left) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedAll : ∀ j : Fin 563, refAt j.val<7252 ∧ rawSeed j.val=rootMask (refAt j.val) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<563) : refAt i<7252 ∧ rawSeed i=rootMask (refAt i) := by
  exact seedAll ⟨i,hi⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (h : ∀ j<7252, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<563) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7252, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<563
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b781c78086c044202730124800f4047a028100e2412d60802038f010d812cc044202730124800f4047a0281021d412ce0802038f010d80d640282003d012d80a04048a043b0210808f2096302690130808540092004501c78086c004a03c1017480b84000e03ad013b802e40886023b01228092a095f04a70232807b404da004900fe804b401f6012f009580344022a02690140809c4014a002501e0800a403c202e9016e80b7c05c202d900f88007404ee026b01ba80d84095202070255803d408f201a7025680244011e0275019c8113c020e03570229803f404dd04ad81c480e2c04fe01b48255c081c008e0045012f80994041a038901c58099c0122009300458020c0036027f00d8809d40892020300b480b3404c200088254c04ac04e200fb0134807b4009201fd009780a04014a0029000e809ac004a02e1013b807c405b202df00f0804b404e600c5024b80344016a00b30105811e404ce04388253c119404da00b5013e81254093204a50251804b401f6012f0139809a4050200c5020e41296061203050133809a401e504a3824c8125404fa046500f6809b4016a004701c680e3c0712049b01308127401f200f3008c809a4093e04a1010480294050201bb00bb4128604fa00af01088108c050200c5013980d6406ca0140824fc09a404fa00b5002480e34070a038f01c0809dc014e02e1005780664004a00270108807c4004603af0140809c4018a03d301398037406ca0140824ec099c002a02d2824dc1264092a027d01208119403da026d010e802d4008e038d01c780e24019a0119007c80494024202670122809fc04420273000a80324085202d3016b8082404260251022f809dc0146028100dd806f402ea01d2824cc125404fa046500f6809b4043a0049002380e3c071202ef017980c5c0622027b013b80d6c02e60493010a80334092e0119007c8099c00290497817980bac03da01fd007d804bc04d20281005280092092b027d0232807b404da021d00248124405d602f3018b80c440156027b013b80d6c02e60493010a811d403fa00fb0012809a209270315013a80c4404ee03a5011580c5c04f6023b01c78086c08c60249012280884039e03b68248c081c04fa02410232809b4043a007d002480114071e021b01c480e2c091a021f0139804b406b20475010a8098404a2048f01ef8048c048601b500d880464042201cf00e18080c03ca027b014080bec000e0079016a801cc08be02768247c09cc043e020700f6809b4043a025f013280e3c0436020d01c380e0c048a027f00488023c010200890133808ac04ea045f007c803cc06ca0249019c809dc02860269008380f44014e02e10182807bc004a00270011809c402620133013580404078601da8246c09f408ca026d010e801f408f602810097811d4042a0261017c8120c01e604870122809fc011e00990245809ec091200668245c0a040482038d01c280e240702043b00ba80724037602210104809440332045e8244c09a40502027d01c680e1407120381011e809ec00f2045f0102809dc037600a700cc4121e071e026d023d80a04025e038902328120c01f2011900f2803cc04fa0475013080be4042a0207010e801f404360485004c80f7c0172022100e18102408760205013d801e2090b0261010a80a0400fa004501c680e140712038b01c08090c036a01b10108807040406023d013d801e4000e0205016a806ec08be020900cc4120e08ca027d0136811ec0502012f023a8098405f2030b01038090403da0047002280e3c0712038b0133802440126008301698006c04fe0481008c806c403ca020300034120604ea022b013f8090c04c202d3017c8085404da021d00218097c04ca024701c78086c070e037f00918047c0442026f012880924001e045f011180894077a027700a2811f40766047f00ef80b940736023701f780e4a08ff03d1011180894009e0215010e801f4008a020d01c480e2c07320003002a801b40882000700058080c063601b701da801ac077e021100e0801bc00ea007a823ec0f4404460225002780854043a007d0022808340712038b003080b6c07320003002a801b40882000700058080c063601b701da801ac077e021100e0801d400f5047b813e80c2c040e046500f6809b4016a004901078031408ee01fd0096803ec025600d1008a809a404e200a5001480074003e00b10012807c404d6020b00f080b7c05c20277023c8099c0122027f0233411e6070e037f007a80d7c07ee03ff0088807fc02060105007f804ec07360355006d8032c06a600eb00ad411de04fa046500f6809b40092004501c78086c07120475010a8098408e602f901218091401220461005c8099c023200f300f2809a4000e00a5001e80f0208eb026d01c780e24019a0119007c8049404ce027f0048411ce040e027d01208119403da026d002480114071e038901c5811bc047a023b012880bf4044204710133803e401e60119013480794019a00a5001e809840782000701d68080c04fe01b08238c081c0712038b00488024c04fe02750091806c402c5046f8103809f404da004501c780e240716046b02368099c01220093013f809d4024601b1008c8080c02d201e5013080be405a600068236c0c2c08ca01ed0136808740092004501c78086c071200f900798046404d201e5006680294007a0261001280f0405f202e10003808cc04ee024f022f80e5c00ae02228235c09f4061602410232807b404da021d002480114071e021b01c48088408d200f900798046404d201e5006680294007a0261001280f0405f202e10003808cc04ee03db022f8088c00ad04698110809f4018a020f01858081c08ca01ed013680874016a0047012380e3c0436038701bf80e0404ce00910049809fc04560275022f80e5c04ee02230112810b4028a020b01d480d0408ce011f0092809bc04c202d3000d807bc001a026b01fb80d740222043500858042403fe03cf01cd804ec07de035501c980d4c047203708233c0e240716041300d88075402e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d702008108404d60275011e808ec0776036100b280364098601a5026280d24067e034102194131603ce037b01bf80d4c01da034700778034a0987038701bf8055c02aa032f019580f54089d04c1813680e3c0712027f025f80334024a0118825fc09fc048601ed01c78086c042a0261020081084093a023d007c80624039604ac825ec12bc094e046501c78086c0712038b0103811d4042a0401025d8099c012200930121809fc04ea0421011e8072c02c601b6825dc129c08ca04af023a808540802020700f6809b4043a038f010d80e2401f200f301b38046403ca04b90121809fc095a042100e5808f209730269010a81004015a038f010d8023c045604b1025a812dc03a201cd011e809140841) (ReplayFast.packedGroup 2 0x4c981b3808540802026101c78086c070e038301bd80dfc08a203df012281084047a023b01ad8095c05f603ad022e8077404ea018b00ab8041c0662025d01cd80f5406da034501a94131e03da026d010e80e3c0436038901ab80334023200f9009280484023a0267024e809140442026f000c80054042604510006807bc03ba))))
def a0 : List (Nat × Nat) := [(563,0x3f81f80f907983c01d00c005c02a0100078), (568,0xfe07983841820b503f01c40d2029), (590,0x2500fe07982a00fc06801c00c0048019), (591,0xa083f81e60f006602f01700ac054827412a07e0340140060024), (594,0x3f81e60b505281f80e2031), (595,0xa083f81e60f004e81f8070034), (598,0x4001fc0f307402e00fc078), (599,0x2820fe07982f413a07e03880e0068030), (602,0xe406d033010007f03cc1e20bc05c02c013a07e03c81c407a02d), (606,0x2820fe07982740fc07103480e0068030), (608,0x2500fe07983c41780a504e81f80f007103400e0068030), (611,0x2500fe07983c41780a504e82640fc07103400e0068030), (612,0x3801b408c03f81e60f106c02e01520a504e826010807e03c81c4070014)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef013780f94001a026a8293c084406b600e300eb8083c08ad052581c480e2c04fe01b08291c098405f20215002580114048e038f010d80e1c06fe0381022380924044a052100ee80f3c0666033900a68002c04ce03a901148079c074e03930215807c4021602370137809ac086d052181c78086c070e037f01a98055c07aa03ef00a380e4c0471051f80f28098405f20215011f8094406ee007d002280e24071601b902568091408ba045f013b8146c035601a90279814620a3b038701c080d8c06ce03a8828dc0be4071a038901ad8038c04f6041b01fe8019c061e0281003c801ca0a3301a3013b8011403ca0261017c8117404560377010a801f4048e038d01c48145c04f6041b003380c3c09da007901fe801cc05010517810480e3c04360249011280ddc070a0381021d8116c032e018501f38100c029a0393011441456008e046500f68129c04c204d301bb813e4042a04cd011f809b4043a038f01c480da4025a035902808046403ca00cf02848142c081e050d00d5806a40a2505138288813ca0a23004500f28098406b205090023807b409a604ad022e808240416038b01c4806e4048a036901bb80854070e038501c180dfc0702050700cf8143c0476027b00c18117c030a043b00708039402c2019701a980434079e03aa8287c079406b20369003380eb409da01dd02034143604c20215003e80114071e021b01088073403a201c70122809fc047a027b014080e5c00ce03ad01d280bbc04ee007900394142e04c2050901b48085400fa0045010f8050404a2021100e680744038e0245013f809ec0502045d003380eb408be02ef013b801e400e5050981b480be405f60141013d807420a0f01e501ac80da406ee0261002280e1c06fe038100fa8140c06a603e701ea8037c075200ff01fa80f3404de02d302828002c05f202f500a1810ba0a0b01e700028098c085e00f08281c07d406b203690130807b4008e004501c380dfc070201dd01a680f3c0672026701d48006c03e6010b00f78043c0222011300d0810bc026a0141017b809bc001604fe8280c0d6404da012d025380ddc09f20261010a8133408ca01ed010e8011c008a038f010d80e1c06fe0117007c8048c02360267024e8091404fe026f01698006c012a000d0115809ac088a04fb027e808f404f60397017d8088c044a0145027380fdc079e04ff00338002209ff035900f38001404c6042f00788036a09fb00f90133807b405a6001b008d809bc001a026b00f78045c06b2012d01b48134c06ee023f01c380e1406fe038100e8806ac0352043b00ce8082407d6023900cb803b401ee010d027380fdc079e0113006d804fc07f2021f01f98094209f70343022f803a4047a0172827cc0984042a04cd02538119403da026d00248011c008a037b01c780e2406f20203027280884043e0369009680d6405f204e9027b80ddc09a6040f0278813d4035601a901a4813cc0412019500c88033c04d20281008c800f40246002500b680b7c02e600e8827bc080c04c2026d01bd80e3c07120379013a805ac05aa012300038046403c904f5810a808d4049e04a702728088409d2026d009680da40406026102668119403da004701c280dec071e038901bc80e0406ee04d300d5806a4041204f10279803dc019e0197008c810ec0246016c8279c082c070a038301fb81064033d04f182538133406ee00470232807b404c204d302728088406d204e900d48087c05f203590136804b404060215010e80114071e021b01c4813ac09de040700ee80d34000e01e5008c803a402460245013f8111209df021f017c8088406b2012d010180854043a038f010d80dec071203790276804640246024500b68092c02f6023a8276c079401ca000701a98077209d70377027480d6404da012d01b480984042a038f01c48088c044a041100a28054c09ce0353008c8039209d3020301bd80de4039a01d100b64139e06b201ed01c380e0401f2011b013380ea404de02d3000d80d04001a044f01354139604060261010a81334047e04a70232807b404da021d00238011404be024701c78086c070e037b01bc80e0408a20251026f80454022e00f901338127405a6001b010380c8c09c60235013b8093c04920223011280e54077a03210195809d40752015300a580d8c0682022901c9808e40832035300f580d6c000e016d022080f7c013600968271c081c04c202d3010a808fc04a2021d02288080c04da038f010d80d0c09c202490116808ac049e03d7004a808cc04fe0123008f806bc04e6026f017c800340012026b000280d8404c601a901aa8057401d104e181a18080c06f6037901d280ef402de035b00b9803a209bf02150266808fc04a2020302538119403da026d010e80124008e038f010d80dec06f204d900fe803ec025e026901408136c04660277012781374049204d101d2805ba09bb0203010a80e3c0436037b01bc8091402d603db01d24136e05c200a9001241366042a04cd011f80944043a04a702288080c04c2046500f6809b400920047002280dec071e038901bc8046403ca00cf0267809ec09a20245013f805ac09a604d700e28074405020273017c8001c08ba02e701698117c04ce02770079809a4007a00a900124135e06b6026101c380e04087604d5013380ea405a60363000380be404e60140826ac0e1407060381007980d9c067201ab00d48082c0412019701a180e7c089e041900cf4134e040e018b024e4134604c2021501c78086c07be01cb02568081c0312049c8267c080c04c20215003e80114071e021b01bd80e2406f2038b022d80bec02de016d00038061c07be01b5017780b540486021100df801e408be02810039809da099b04a70232807b404da021d00248011c008a038f010d80dec071203790257812f4098204c7010a809840802049d007c803cc01ea0367008c809a403ca04cb01ef81324048a02030210805b4047603e300bf80bec075a043b025a80b9c0502002500524132e08020221010f8096c048a0421011e808ec04b1) (ReplayFast.packedGroup 3 0x21d002480e3c0436052501ef809140a5601fd007d804bc04d20281026d808cc04ee03db01d2414ae042a0515011080e3c043604f900238119403da04a701308134c0a4a03df0122809cc05f204cd011f8094406ee026d010e8030c008a025f013280834071a038701c180dec06fe0389008c80794019e051d028f8084408ba022b022f8092404ee0223011280f44009e0527029480d2c09e6041900ab806b404f2032d01048066c0736036d01408077c0676033d00298014407a603b501388113400750529810a80e3c0436004700f68098409a6052501ef80914008a02f9022e8117c0456051d01bb8091c070a0381029181484041201a100cd807740666033900cb8002c04ce010d00f38006c0856))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2810206814bc06b600ed0074807a4040a05310031802dc054e02a9015680abc056202ab015b80af4058202bf004f802fc0181053180f78011400820007000481104059a007f00018004c07320011018f8077c05b60021002e80b8c0001052f813d8019c061e0073003c414b60a2a022100238119403da04a701308134c09f202150266808fc04da) (ReplayFast.packedGroup 1 0xa67038301c280b2c073a02c9016380b14058603d901c080ad4057202b3019180aec04c202f90061801f404be0265010680dec06fa))))
def a1 : List (Nat × Nat) := [(614,0x14107f03cc13a07e03880e0068030), (617,0x4a01fc0f307883a419207e01c00c0048019), (621,0x9602b00fa04d01e00c005a024), (628,0x2020f30788364182098), (633,0xfe07983bc11e084), (636,0x2820fe079836413a09803f00e0068030), (639,0x3f81e60c104e823811607e01b80b8032017), (642,0x3f81e60c1050026811c07e01b80b8032017), (645,0x7c036814107f03cc1e20c105e02e014009803f0100070014), (650,0x5041fc0f3064830413a09803f00e0068030), (651,0x7f83c01c80e006d033010007983c41de0ed07083601980c905e028013a08e), (654,0xf307882c414a084), (658,0x3f81e60e806c02e00fc078), (662,0x5041fc0f306482e013a09803f00e0068030), (663,0x5801fc0f307002000fc07d03c8134040019), (665,0x36185041fc0fc07982f013a09804a02300fc079034819009a04502080e006c0340138070010004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3f021b804e403e203a282acc07b404da021d00248011c064e0329007b8105c0656026902a5800f4046604da82abc09b40a8e00cd0266808fc094e046500f6808740092004701c380e3c0712038b01c08046403fa012d007d804bc04420273013480a0409b60233013b80dd40a9203a900ec80c9c06520417019581554042e054b02a980844081a00c700d9809ec02cd055581a1807f405be00e700128057c04110553813380dd4008e054b02a88081c030e0015013a80b5a0aa3038901c58153c02ce01cb00dc4153e04ce0219003e8011c04be026501c78086c041a023d013d80bf40a9a0243029280f6c040601690109808b404ea0405006a80f140626001b0215808c4045e03b10212801e404de0279003b80c7400e2000f002f80ed20a9b03dd01ef80f14042602310117809520a97021901c78086c0706037b0122809fc07b60213024e81504040e022b013a8055402b20165011e80f140462022f01d88094c06d905498024807b401f6026900fe804bc050204db013b80dd40686012b0138804b404e600cd01ab8012c070e037f007a80d9c066a035302278078c09e603ed020a809ac0816001d0014800ac005a0209016f810c4035a00eb01088063c02e601d682a3c1334047e046500f6809b4043a00bd002d8011c008a025f01328091c071e021b010680e24042a0261029c808b404ea02d5029f801a40a8200f900798150c05f2045d00f28046403fa012d0097804ac0442040d01288092407be03c70111808940882004d003f81514063e0085005d80c94044e005901c980c34046d0545810a80e3c043603df0122809c4081a028100228098405f2045d00f2809a405aa025f013280284087e044a82a1c129c04da021d01c780e2404e6012d01ac8142c023201e482a0c099c093a0094829fc14e404ea022d027c80984094e046500f68011c0712038b013f814f4036e0525029d804a404e5053d8103806240939053b813f8090c04c202d50253809b40712038b00db81494025201bf00e58047c044202810137811520a7304f9013080854099a023f02538119403da026d010e801f4008e038f010d80e24071604d3028a8088404e602f9029680454022e00f901338127405a6001b0191814d407be011f0121806dc04de021100df8072c001e05370119809dc07b603a4829bc09ec05020243010a808fc04a20261012380e3c0436038701bc80df40702030f0039801ec00f203190032808ac08be024901e4805e40446022500a280c840752009701a08027401d203bf01aa80fa20a6b026101368119401f2026701698045c022a0215011f8088404a20273025380ddc043a007d01c3809940516037f012f80a0c07e20285014380a24051a028f014880a4c052a0297014c80a6c0722029d014f80a84071e021b01c680e2406f203810122809fc024e008d004a807e40456045f01248111404ee0223011280f44028a004f028e80ea4054603410152814cc041e019300dd806a4040a0175022c809ec061d) (ReplayFast.packedGroup 4 0x273013480ea405020307001a800cc065604db01218084c044a0233022880f6c0481056f813680874071e03890253815940ada026702b580c1c043e02730228804b4042a00cd0090804620adb026d023281594094a023f01c780e2401f200f3013480c0c04e605430096803340231056b8136811940aca04a5011f80e3c071202670183809cc025a056902a180464019905698136811940aca02670180809a401ee04a70183809cc06b202ff013580d04089e03f700968087c094a023f017880bb403ee01ed010e802f4008e004501c78086c06f2038100908048c023602150130809fc04de025102b3808b404ea03fb0124801a4012a022500048005c06d6002f00ca802ec0352021082b3c09bc04c20215013480d0406b2026b012380e1c0706037f01e780ccc09fe010b01f080024021e011301f28080c00ce006900ca804f404f6022b028b41596094e046500f6809b4043a004b00238097c04ca020d01c380dfc070204cd011f8151c06ae0557008a803e4024a0121008e8099c048a027f0110809cc04de055d02af8158c04ea0561019580ea40682055b01f38113c07da041901358098c04f2003f0006810dc027203a1000c8107c059e02d100438023404e203b882b1c0b5c012a001482b0c0894071e021b011580f2c042600d70269805520abf03770228809d40426054082aec099c03ba0337000a809d40129055b81a0809bc04e6038d01c380dfc071e03e7022780fb40832041501358098c04f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x21f0096800dc023202610066415fe046a024f01c78086c0712038b0121809fc0afa022501cb808f40476017d00c0806ca0afb027f01bc80e0406d6018d00a7814920af7027f02bc812b4040e0189024f415e604fe0277003e80844039a01c300e78127c0502027b010380bec00e60525003c8080a0aef034f01a8815bc03f6026d010e801f40092038f010d80e2406f203810133815c4023200cd00678085404c200330018800e4043e027300a0809bc0486027f02288050c042201cf0120804dc0ae6022502ba80dac02a2014f0292415d604f602fb011e8080406de045f0213415ce079603db0116808d406e505718133809b403f6043d00f680874071e021b01c380e0403fa012d007d804bc0442) (ReplayFast.packedGroup 2 0x5858136807ec087a00f30134807b4071e0389013b8160c042a00cd008c807f4025a012f013980a04060604da82c1c09b403f6043d007a80874048e038f010d80de40702057f02c08114407be02410122815cc044a036b01b8805240472022901264160603f6026d01c780e240442))))
def a2 : List (Nat × Nat) := [(670,0x4a01fc0f907983c41d207e01c00c0048019), (672,0x4a01fc0f305401f80f204901c00c0048019), (676,0x14107f03cc1e20bd05a82a414a09d04c81f80e0030), (677,0x1f00e607103801b40ce04a01fc0f8079834019a0c4054026411008603f00e0060024), (678,0x3c01c40e006d03641a80ce03e4132079), (684,0x7c038019c0a083f81f00f306803341500a504c82140fc07d02080e0068030), (686,0x4a01fc0f3054026411207e03c80e0060024), (687,0x1c00da04a01fc0f3078834415007e03c80e0060024), (689,0x9402a00f204901c00c0052024), (695,0x5041fc0f304e81f8070034), (699,0xa083f81e60d105402740fc034), (701,0x14107f03cc1980c105e02e01580a904e82540fc07802800c0048019), (706,0x2580fe07983441980a904e81f8072034)]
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
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6Fresh]
  decide +kernel

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have ne : wantedMask i=get4 s3 (outRef i/2) := newAll ⟨i,hi⟩
  rw [ne]
  exact good _
