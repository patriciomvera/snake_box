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
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0x300002d6002bd002b7002b00029a0029700294002770027600275002740026d0026b00269002550025300251001f8001db001bc001bb001ba001b9001b8001b70019700191001900018d001810014d0014b001450013b0013200114000fa000f7000f6000f5000cf000ca000c8000c6000bd000ba000b1000b0000ae000ad0009f000950008b0008a000890008800086000820007b00072000700003500029 else 0x5c3005b80058400580005690055b005570055500535005230050300501004fc004fa004f7004f6004f5004f1004b8004b0004af004ad004ac004a70049b0046b00467004200041e0041b0040d003fb003fa003f8003f6003f2003f0003ee003ec003ea003e9003df003b0003a20039d00393003650035f0035c003590033700328003260032500324003230032200321003200031e00313003120031000309) else (if page < 3 then 0x904008f3008f0008cd008bf008a5008a1008a000899008960088f008870088200873008670086400862007f1007f0007ef007e9007e8007e7007e5007e40078400774007720075900755007500074f0074d0074c0074a00748007420072c0071e0071b0071900718006d5006d1006d0006cf006b7006b5006af00696006820061c0061b00618006170061600612005d7005d6005ce005cd005cc005ca005c9 else 0xc7000c6f00c4300c3700c1100c1000c0e00bdc00bdb00bda00bcd00bac00b9f00b8200b8000b7a00b7900b7800b1500adb00ac600ab400a8800a7c00a7800a7700a6600a5400a4e00a4300a4200a3e00a3900a3500a2f00a2e00a2900a2800a2300a1a009fa009f9009f8009f5009ee009ed009ec009e5009e4009cb009c7009c6009b00094400943009390093400929009280092600918009150091400907)) else (if page < 6 then (if page < 5 then 0xd7800d7700d7600d7500d7400d7300d7200d7100d6f00d6e00d6d00d6c00d6b00d6a00d6900d6800d6700d6500d6400d6100d6000d5e00d5d00d5c00d5b00d5700d5500d5300d5000d4f00d4d00d4a00d4900d4800d4700d4600d4500d4400d4100d4000d3f00d3d00d3c00d3b00d3a00d3900d3700d3300d2e00d2b00d2a00d2900d2600d2500d2400d2300d2200ced00cec00ce900cc200cc100cc000c71 else 0x17900178901788017810178001773017720176b01769017620176001758017570174f0174d01745017440173c0173b01735017330172f0172901728017200171f0171801717017130170e0170c01709017080170501704017020170101700016ff0159b0159901592015890157b015670154c01529014fd014c70148601439013df01377012fc0121001169010af00fdd00d8400d8300d7d00d7b00d7a00d79) else (if page < 7 then 0x18900188c01bdf018820187e0187b0187a01879018780187501874018610185f0185e0185b0185a01854018530185201851018500184d01bde018450183601835018330182f0182d018240181c0181b01816018150180b01809017f5017f1017ec017e6017df017d7017cf017cb017c4017c2017c0017bb017b7017b5017b0017af017ae017ad017aa017a7017a5017a4017a2017a00179c0179a0179701791 else (if page < 8 then 0x1bfa01a8c01be501c370198e01c3601be201be101a8601a8501a8401a8301a8101a7f01a7d01a7b01a7901a7701a7501a730194a0194801947019460194501941019340192d0192c0192a01928019260192301921019200191f0191e0191d0191c0191b0191a01914019080190201900018f4018f3018ee018ed018e8018e1018d6018d4018b9018b8018b301be0018a5018a4018a00189b0189a0189201891 else 0x1c6d01c6c01c6b01c6a01c6901c6001c5701c5a01c5901c6801c5201c5101a5f01bd801bd601af901af401af201aea01a5801ae501c2501bbf01ade01a5501ada01ad701a5301b1c01ad301aca01ac901ac801ac701c4101a4a01c1301aba01a2c01c3e01a1701a1401c0b01c3d01c0a01a0301a0201b6b01c07019ff019fb019f501c0601b58019c501c3801b4201b4001a9601b3801bfb0199e0199d))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := 0x52b0a52148c290850f097a12e428b850909ea13bc27284bf096e1464289849d
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0x440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011 else 0x440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011) else (if page < 3 then 0x440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011 else (if page < 4 then 0x440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011 else 0x440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011))) else (if page < 8 then (if page < 6 then 0x440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011 else (if page < 7 then 0x440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011 else 0x440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011)) else (if page < 9 then 0x440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011004401100440110044011 else (if page < 10 then 0x44011004401100440070044011001801100440110044005004401100440110044011004401100440110044011004401100440110044011001000b004400a000c0110044011004401100440110044011004401100440000044011004401100440110044011004401100440110044011 else 0x4000f0044011003800d00440110044002002401100040110030011004400800440110044011))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 4 then (if page < 2 then (if page < 1 then (0x60810407e0398203f01d807fe810407a02dfa03d01d80b6080f407602df603b015806fb01980ac037f80ec05601bf20390148067c8104072019f204101c80a6080e4052019f203901b8067901b80a40330407203700ccd816c03e01c00dc06402600b4d816c07601f00e006e03200b4d816c07601f00e006e02600b4c816407201d00d00660220094b815c03e01800bc0540260074b015803c01800b40540240064b015806c01e00c005a02a0124b015806c01800b40540240064b015806c01e00c005a02a0064b015806c01e00b40540240064b015806c01e00c005a0240064a815406a01d00b80560220056b01d80b4057d80b405600bec05e02d015ca015006801800a404c0240046701b80a404f9c05e029013c9422b24052019006802801280880099405a029012c7813c05e01f008003e01a00b47013803c010007403401400647013805c01e008003a01a00647013805c01e007403401400647013805c01e008003a01400646813405a01d00780360120055b01d8074037d807403600bec03e01d00dc60130058010006402c01400446013005801c00800320160044c81640320159901c806402b3201900a8026c806402a0099900c805c02bc80dc032017ae03700c805eb806402e007dc032017003d700f806402ff00c805c00f15081c5012805401a006002a0120025500e806402bd00c805400bc80a403200983021808c02600b0038010007,0x105710280ffa0fcc0f9e0f700f420f150ee80eba0e8c0e5e0e300e020dd50da70d430cdf0c7b0c170bb30b4f0aeb0a870a2309bf095b08f708c9089c086f080b07dd07af07990735070706a3063f05db0577051304af04810454042703c3035f0330030102d202a402750248021a01ec01bf01910165014f00eb00bd009100640000) else (0x2ce141b303980ec06e034019c08c026b18496c6115b08506c008003081780b80580280082c00e004001840bc05c0280082c00e004001840b80580280082be153af03780fc05f02d015809c01eae840eb80dc03e01800ba05a02a0133e817409a01dba05502680770817409a01dfa06102e8137081740aa01dba05b026807708164092019f205902b8066c815c092019c205902b8067c81840b2057ab8506ac0d603b01780b0057023005aa6125a984577813c09600fbe04f025803e7812c08e00fa68506980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d0220033340ba04d006e681b409a045cd02e813408bb40ba04d022e681740a204dda0510268116e814409a045ba04d025811692141a401a00b00500248118088008a403200d0058028012408c008c9034812408b9c0ae047003e702b813c08f9c092047003e702b812408f8a055026811682137a084be8212da084a68211fa0847682119a0844682107c104081040738204101c808704082039018e0810407a039,0xc320c1c0bb80ba20b8c0b760b120aae0a4a0a3409d009ba0956092808fa08cc089e08700842081407e607b8078a075c074606e206cc06b60688065a062c061605b2054e04ea04bb048c045d042f040003d203a40376036002fc02980269023b020d01df01b10182016c01560140012a011400fe00e800d200bc008d005e002f0000)) else (if page < 3 then (0x2d415a0a9052df028013e09a04b023803dbc0be050027c13408e00f6e827412a08ddd04e826c12bb00a004c825812808800c6c02e014009904a0220031b20b904c80676413209500ccc8254112019b904c825c0333209704a8066fc16e09f04bdb827c132097b504e825410b6a09904a8216d413a09904ae0422b81081e0020008103f01f00f00700304081c40c20418103c8184083020790388106040fa061020c081f40e2041be8506f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f2f6163bd854ef6133bd84aef6125bd846ef6115bd840ef40fa03f01ec0e406a02d00eaf2141bc02000f207603a01a00b0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038ee06702b80dfc81dc0ae037f207703380dfc81dc0ce057ba8456ea103ba03d00f807503901900a8034b88506e00f004001c40d806802800c3e81b409a02dda06502680b7881b409a02dfa07103680b7e81c40da04dda06b02680b7881a4092029f207103480a74819c092029f206903380a7c81a40ce049e20690338127c81c40d2067,0xce60cb70c610c0b0bdc0bad0b570b010ad20aa30a740a450a1609e709b80989095a092b091508ff089b086c083d080e07df07b0079a073606d206bc06a60690067a0664064e0638062205be05a8054404e0047c041803ea03bc038e0360034a033402d002ba0256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x8003c41dc0e806802c00e10007883b01d00d005801c3c41de0cf057f803b41d40e406602b00d9f20e906482a7c41d20c9054fc83c41d20c98003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00307083741b2061e106f833c13ff80dd06d035019809c02e4041f20e106cf003641ac0d406402600b1f20e106c8267841b20c904cfc83841b20c9dc06803341940c404601333c19a0cb045ec832418a049d9064831c18b920c504281170417c0bc05c02c014004080030417c0b805802800810006082f01700b00500102020c105f8107f81800bf05d02b813c03ebf05b82bc13f820bf05b827f0417e0b7057e082fc1760b7fc06002f41740ac04e00f3f417a0b504efe830417a0b5c105e82d413bfa0bd05d82d6f41760b504ee082f41760b5fa05f02ec1640aa04d00ebe41720b504cfc82e416a0a9b905a82a4133820b905a82a7e41720b705adc82dc16a099b905b82d4153ec0be05c02dc16409601b7b02e016e0b2053025806d820bd05c82d7d01780b805a82c8128034f405c02d41640a404a00d2f41720b5052f402e01600a90530220051d00b805802a41480880147482a414a089e905882a414bd20a90538296a414e0a5044d882a414e0a5b7054829c10f6e0af054829ef416a0ad052da82a414a085,0xefc0ea50e4e0e1f0dc90d9a0d6b0d3c0ce50c8e0c370c080bd90b830b530afd0ace0a9f0a700a1a09eb09bc098d095e090808b1085a082a07d407a507760747071806c2069306640635060605d705a80552052304f404c5049604670438040903b3035d032e02d80282025301fd01a701780149011a00eb00bc008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x7c41e1f10387841c1e103073c19dcf027734199cd02672c095c9064724091c706371c08dc5062714089c1060704081b501a6cc165a90146741399904c66403101040fe81f7cc0e7da06de9034ef817f740bbb2059d1028df80fef407b7603bb901cdb80dec40635602ba7013d28096840433e01f9b00dcb805e5402b1e00f87003c041fc0fc07803801800808083c41c20c18083e41c20c18083e41e20c18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18003f41f40f407603700f90007e83e81e80ec05e01f3f41f40f4076037017807c8003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03d01b00b803c4001e20ee0760340160070,0x83f0829081307fd07e707d107bb07a5078f07790763074d07370721070b06f506df06c906b3069d06870671065b0645062f061a060505f005db05c605b1059c05870572055d05480533051e050904f404df04ca04b504a0048b04760461044c043703e003b003800350032002f002c002900260020901b2015c010500ae00570000) else (0x6ac34ce9a343e98342e86339e84338e5c324e5a323e4831ae46319e34310e3230fe20306e1e305e0c2fce0a2fbdf82f2df62f1de42e8de22e7dd02dd888ee716e44471102880456e8b4f6e0b4b698b27690b23648aff640afb5f8ad2213848124012ad0555aa853f105d542a0c1408a005540295881e9f14ae06043001a950816040420013f81f80f303f01f3f81f00f303f01e3f81e60f003f01c3f81e60e003f0183f81e60ce03f013bf81e60cc03f0133f81e60c803f0123f81e60c003f0103f81e60ba03f00ebf81e60b603f00dbf81e60b403f00d3f81e60ae03f00bbf81e60ac03f00b3f81e60a803f00a3f81e607e011ff03cc13c07e00f7f03cc13807e00e7f03cc13007e00c7f03cc0fc013f80784380198e60724331e00e407103801b40d90663fe07efc83e3f2078,0x96b0953093b0923090b08f308db08c308ab0893087b0863084b0833081b080307eb07d307bb07a3077e07590735071d070506ed06d506bd06a50680065c0644061f060705e305be05a60582056a0546050a04ce04920456041a03de03a20366032a02ee02b20276023a01fe01cf01930157011b00ec00bc00990042002c00160000)) else (if page < 7 then (0x2a811402b740aa045a901c80b405602a004ad815eb815708144093c40a204dc2051026d102681268813c0934409e04d82031014c101880b7101680a7101780a7101780b70808403304042019c202100ec10108076100e8066100f806620050018008001c00c00462021bc03e00f9e00f003fc01e0079a02d006da01d006d601b005c900c8026900c80269004801f2009003c50128016500a80167e07f01fbc91dffbf1dafb51d5fab1d0fa11cb44d73503a80d5cb0e2e2679981cc066e30703132f163808996640720193811bbf801bb7771b644b7bb8db7bb0dae25bdd86d99681b405adb46c512bed8361895f6c1b176b1b0e5606b015b621abc4abb08d5a2559501a8054d5c69b,0x8420821080007b607a2078e076d074c072b070a06e906c806a70686066606460626060505e405c305a205820562050b04f804d804b70498047704570437041603f603d603b7039603760352033a0322030a02f202cd02a902840260023b021601f201da01c2019d018501600148012400ff00da00c200aa00860061003c00180000) else (if page < 8 then (0x79313fd102481140860424080440120050018009f80f007203881b40d906638a04d024ff83c01ce0e407183801b40d9066339197738196fcc167f60f3f7079fa83cfcc147e60ebf3073f98397cc127e60dbf306bf98357c41c20d1e10688327c41a20cde106883374419a0c9d10678337901a80cc0640314109e20b1054e082c4153820b1056f882c415f620af054f08284133c20a104ee0828413b4209d04cf0828413f820a104fd0827c1334209f04ee802c014008e0460222841135e09f047cf823c1179a09d046d5823c1173608f045e4826411352099044d4822410f2e08f043d2822410b16087ca045012f503280974819404b6203901a80cc0640117b02d806ed812c0377c0b604bee05700bd7023805ef81640afd40aa015,0x8df08c7088b084107ea07c70756073e0726071106fc06e706d206bd06a80693067e06690654063f062a060805e605c405a20580055e051504f304d104af048d046b04490427040503e303c1039f037d035b031202fd02db02b90297027502530231020f01ed01cb01a9019401730152013100e700c600a500840063004200210000) else (0x12c07f03cc1a20cc05482740fc03901a5041fc0f306603041780b805602a413a09503f01e00a00300120066820fe079834415009d03f00d2820fe07982740fc03801a5041fc0f307882f416a0a9052827413207e03800c2c00fe079838010007e03e81e409a02000cff03cc1d00d805c01f80f12c05601f409a03c01800b40490007f03cc1d00b803f01e3f81e60b505281f80e2031fc078036819807f03cc0fc071028fe03c01b40cc03f81e60cd03f0123c00e1030fe83cc1e20dc05e01f3901980c803b01680ac0440120030013cc1700b50520274069e60be05e02b81580abf306082fc0fc02e00f7c03cc1e00c805401a6e00f004001c40d80680280107cc1c00dd0660272c00fe079838019c09e04001f80a00490100066e00f004001f40e206802800c005bfc0f307002040f2041e2833410be60c105f02dc152096f305f02e016e0969402a00d004101c00a404c008fe07982d808203f01dff03f01e608103c8107e01e60e906402a3cc1e20ef06f82bc13de60af0478213cc1820b705782a7c01ce08003841bc0d80680282f814009f04d025811d5f04274409f049023c109bc0a004f826812c08efe07e03c01800810388187601700b504e8264110018e5813c09bcc0e483841b3f80f807303881c00da06c8331d08e320ea0737d02f01760b2055026b8a04d002f803901c00cc033419204df007203881c00cc033409bc70278127e41e20b80548298110028be02000fa06b02e00f0057e00e507203881c00da06c835019c8003841b80c905002640c11e01f007c034016004c0807602200e806c00c004d604f026012e0920436a02701300950490213cc1380980208087d817c0b805b82c814dc80ac0540294144084e28334193f40be05e02ec1640aa,0x1415139712be125a1203115e10d3107d10190fc20f6c0efb0e8a0e670e1e0da20d590d100cc70c7e0c1a0bde0b460ad50a8c0a690a2009e40980093708ee08b20869083a07fe079a0751073906fd06b4065e060805e505b50551051f04d604b3045c040503e2038c033502c4026d022301cc0183013a00fe00b5006c00490000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<575 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6Right) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6Tail) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedAll : ∀ j : Fin 575, refAt j.val<7278 ∧ rawSeed j.val=rootMask (refAt j.val) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<575) : refAt i<7278 ∧ rawSeed i=rootMask (refAt i) := by
  exact seedAll ⟨i,hi⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (h : ∀ j<7278, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<575) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7278, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<575
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fb017f80f6c07b2028f01a08001c06060305018580c3c062e0309018e80c8c0652032702618069c038e02af022780364076e002300be8089a0987029f000a804ac00bd04c18153809cc096e0291014c80d1c047a029d012e80254011e03ef012d80fa407d6024f008c8039c097204bb00cc812f4033a0297013080a8c037e036501ac808ec08de00510019800bc06720039025f80944029e044300a8809f4055a0281015780aac035e0255021380fdc054a01f300ee8081a097f022901a2808cc049e014d004480a34052a024d01f68052c0292041701c680e04026e0147009c804ec027a014100a280e3c07f6000900168012c06f6003f011080cfc0696000d00008028a097b0239025c812dc052200e7014c80464049e0347011e80a74029a0099004a8023c051a0295012680fb407de01a900d5806b4034602a300df80a3c081202af014f80d9c0476003300178110c08de005101148001402960149020b808cc068a038d01c9806c4026e023f00a3804e4027e014100a180e3c07f6003b00258016c007e00110030412ee07ba024f01ec812dc052202a700738079c05320119013980d1c047a029d012e80534012a008f01f78096c07c202250018800bc06a2022d01ab80d6c06b20051012980a3c04f202ab012f80a8c051201610143806cc04ca02a101e5801d40826014b0128412e6096e0291007380a640232024f01a3808f4053a014d004a8023c045e019702378013c046a035101b380d84006602a300d980a84004e007501498116c029603b500e780942096f029d004a811dc0472045f01178128c054e04a700bf80a64096a023d00dc806f4054602b101b3811ba096b029d023b808e408be04a700bf80a64094602a70240808bc012a03ef01f48066c02be028f025780a8c06ce006d0157812cc00f6046e8259c0a6406ce02a701a480fb407ca03ef01f480f84056204b100268014c00ee023301508108c02ee02090231807e2096302b101f680fa404960115010580ab4041d04af80af80a9c02fe029901a4808bc012e009501f680fa4077604ad00408020c090e046f0026805e4056202090125412b6078e03bb00af80a3c02fe02a70117808e401ee01cd0128812ac06a2046b015680864043a02170157811cc056104ab81dd80f1c047201d100e680a3c054e029901a48025c012a03ed01f4812a400ce029f021d812240382029b00bc80a84008a00570029801e4049602b10104412a6054e02af023d8086406e602ac8253c128c054e029d023b808e408be025d008e803dc012a03e701f780fa407c2029702528066c02be0163012a80a3c080a0069003780a8c050202af01dd80f14039a0251010c8084c043602ad0158809ec0556046b02348044401c2035f008d803c404920243023841296045e023d00dc8060c037a02a3014c80ac406d2046e8251c1204053a0477011c8117c07de03e901d38128404a6025500af8066c0372049f015180a5c00d104a181d381204053a0477011c8117c045e025d004a80fbc04b603e701f480f840936015f00cd808f40372018300de80a8c053202b101b3811bc04e20289024f80a5c080a0069003580e64089a042d014080abc07f201e1013d4127e037202a300c180a6406ce01b50150806f40562023d01dc808bc012a018101cf8127405360045002a8044c055a0474824ec0f04087a03ae824dc0e9c0902029d023b808e408be03e701ed80f7c07de03eb01478123405460069003180a5c053e0181024c8101c0342018900c58061c07fa040d01d880ea4075d0499824680a8c053a0477011c8117c051e0069014b805fc05320367003180a7c00da02af014080d7404c2025d007b8022c07de025b01ed80f6407d6049701e480f040312018f013f80ab40536019f0236811c40516046900b380944048601e500f18119c052602ab020180d0c069e00f1021380d4c01760270824bc12340546029d023b808e408be028f003480a5c02fe029901b38060400c6029f003680abc0502035d01d38120404ba008d01ed80fbc07d203d901f58124c075a03bd01d8809ec05560467006d80d0c092a019f00ca81064044e01f701568009403c6015701128080c043e019b00de41256051e034301558036c06ea0293007b8022c07ce03db01ef80f64031a018500c3811b408e2029b01fe8094403c6034f0229803c403ae035300ec80914017601da8249c08fc030203e701ef80fbc07d6049100cf8062c030a048f01d7806d4086601c88248c0f6c07be0167020680e74073603ae8247c08fc07da03e701ef80fbc0316018500c380ebc07fa043301d180e94039204228246c0a3c074e0481014e811dc0472045f011780974012e0093004680f9c07de03e901f580f84037203bb00cd8089402c60487024580a5c080a00030032801bc078a029f014080abc039a01d100e1807140432021b014d80a4c055a027b015580d8c06aa0467006d80434004a00430113808c4033d048b804b80a7408ee0239022f81204074e01b901dd8121c07de03e900cd80894051e025d0046805fc078e029900e6807440912029f00338005c050202af010d809ec0556046701af8036c068600248244c08fc078e03db01ef80fbc07d60237021d807140382029b014980a8406c2034f0022801640462019f020680e74073603ae8243c0a3c047203ed01f780fac0106007f0036801a400c60297014f805fc078e043b014c80a6c09060485022e81004080e02a101188062c008a03af002c8088a090b03c701ed80f7c039601c50236810340322039b01d74120e053e03ef01f581124033e01cb00c6811b20903029d023b808e408be025d008e803dc012a008d014280fbc04b603e90120811e402fe0299023e80f4c07a203cd01e7809ec055602770154809b4054a041b023f80fd404c2025f00dc80214010e019b01128057c051e00db01a18018c08a60025014f80714044e044a823fc0a740472045f0156811ac055603ef01f48094c04aa015f00cd806e4037a02a3021780ac4043e006d0228811b40491) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x199011c80a4c0672033701ff80cd406660331019780f940656032d025b80a4404ba009901f380a5405aa03df014680b14086a02c9016680b4405ae02db016f80b8c05ce02eb017780bcc07e202f7017d80bfc07c60425012d8093407c20039019080c94063e031b026280ecc035e01a5014180abc053e01530227809f4098e025302138098c07ee037f015280024074201df007c805d4071e022700938017a098f03db01ec8001c00320303002f80c140252030f01844131607c603e5019b80ffc066a0333019880cbc084a0325018f80c6c0472029301d5812dc05220359014e80264011a03e7014a80b5407be028d0162810d4059202cd016880b5c05b602df017180b9c05d602ef017980fc405ee) (ReplayFast.packedGroup 2 0x265c0114053600490117812dc0522035901a380a7404ba0099004780a34052a03ef012d8093407d203dd0019800bc045200270038801cc00560225019c80c4c03320239026480a5c035601ad00d180954051e028301578001c02a6027d02138098c072a003b007d80334071e037b026141326053a022f01f480fbc044a))))
def a0 : List (Nat × Nat) := [(590,0x79834015e0a90500230110084), (603,0x2820fe07982740fc034), (604,0x2820fe07982f41580a503f01f409a034), (606,0x5041fc0f305e82e41580a903f01f409a034), (607,0x2820fe079825010007e03e81b00c805c01e00e806802b014806c02a004), (608,0x14107f03cc1980bd05601f80fa034), (609,0x4d81fc0f305b01f80ce05701f00e0064019), (610,0x1cb04ca25b0a083f81e60b9057826813008103f010407c03401900a403c015), (611,0xdb06ad09b03cc16c09903c80f80700370190074032015), (613,0xe607002820fe07982040fc05c026810407803b01a00b4056025)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12c8279c12dc05220359014c80d9c056202a7013980d1c053a0135004a8023c07ce0295016a80f7c051a02c5021a80b24059a02d1016b80b6c05be02e3017380bac05de02f301f880bdc05f602ff019b80ffc066a0333019880cbc07ca03e301f780fa407b203dd01f08013400a2022f0024801140656029b01968134c09ba04df013c80aac09c604e902758037401ca0313018180c1406160317018e813c4006a022500108007c033201af00d580694055e0297014f800e406420323019480c9c024e01070097413c606160317018e8098c077e033701ff80cd406660331019780f940092032b0196801140536022f025b80a4406b20367015380d1c04ae029d012e80474013203ef012d80fa407c202290013801c400e6029301d5813b40332016d00b4810c4086e01e900e380aa4053e036b02158018c09de0321001c80e4404b20297020a80f040326026d00fa80ab408ad04ef818580c5c063a03e301f280cdc07fe0335019980cc4065e042501ed80c940646031f019480c6c064e030f026180c2209db03bf0153803fc0186008b01f180f84035e01ab00d2805ac055e0297014f810c40072034100f480c840552032301b580ca406a600c10193803140192010700208049c01f904eb81df80a9c096e0291014e8030c011e03ef01f4800cc005e00bd0013808940482037301b580a4c033202ad013a80aa402e20215021c807a209d3022f025b80a4406b2029d004c8023c07ce0295016a80f7c051a02c5021a80b24059a02d1016b80b6c05be02e3017380bac05de02f301f880bdc05f602ff01f180f94066e03ff019a80ccc0662032f021280fbc07d203dd01f080e5406420325018f8139c0066002f0038801cc00560225000f80c4c0332031b00d780694055e029f02634139e07c603e5019b80ffc066a0333019880cbc084a0325018f80aac077e0279025b80a4404ae025d008e802ac07ce0295016a80f7c051a02c5021a80b24059a02d1016b80b6c05be02e3017380bac05de02f301f880bdc05f602ff01f78096c07b603d901ee8091401ba00e50057802b406260303013780c6c060a030f018580c24062e031d019180ca4064e04e50209809b4054a034301fb8035c013a0415005380964021104e5810880854055e02ad022b8040209c702ab01df809e4066e03ff019a80ccc0662032f01f280cac065a04b7014880d6404ba011d01f380a5405aa03df014680b14086a02c9016680b4405ae02db016f80b8c05ce02eb017780bcc07e202f7017d80bfc07de025b01f180f6407ba03e1012980a24050e0263013280fdc08420395004d80a940642030301d08077c060a030b02708091401ba0413018980844042a0317015780ab4063a03230194802bc08ae0327008041386045e04b7014880a740132008f014680a54049a03ef01f4800cc005e00710039808940012019900ba803e4007a023900d28089c071e003b014f80184008104df811780a9c096e0291014e804d401860099004780f9c052a02d501ef80a34058a0435016480b3405a202d7016d80b7c05c602e7017580bbc05e603f1017b80bec05fe03e301f280cdc07fe0335019980cc4065e0425012680f6c07de03e901ec80f7407c203710071802f40066002f019d80e5400e2007300158089406fe032101898066406060325011c806bc034a0305018f80abc053e031b01878131c061200090069804a402460131008f41376096e029101ac80a9c04e6025d007b8030c011e008b014680fbc04b6024d012a80a3c051204db013d80aac050e037100718098c04ca00f30019800bc01e200bf004d8091c07120027000d8035406a6037b0063803bc01d904db8139809540512028f019b80ffc066a0333019880cbc07ca032b0196808bc096e029101ac80a9c04ba011d014a80fbc04b6024d026c809e409ae028701088085404c60421014180abc055a039502348115c02160101001d80e3c01f504d9811780a9c096e0291014e803dc01860099004780f9c052a02d501ef80a34058a0435016480b3405a202d7016d80b7c05c602e7017580bbc05e603f1017b80bec05fe03e301f280cdc07fe0335019980cc4065e042501ed80fbc07d203d901ee80f8406e200e3005e802fc0066002f01ca80e2c045200270038801cc044a0007019080c4c05260199018180c94075603b7011c80c14063e030b018d80c5c061e031d018480c8c01aa0329007a80c9c048e04c300bd8071a09af0255014480a3c045e04b7014880d64053a025d004c8023c011a03e7014a80b5407be028d0162810d4059202cd016880b5c05b602df017180b9c05d602ef017980fc405ee02fb017f80f8c07ca033701ff80cd40666033101978109407de025b01ed80fa407b203dd01f0809e4050e0263013280fdc072a009b015280c84060603d500e980c94060a040b021e80c7c06160199011c81354045603b7026780914006602290038801cc00560313018d80c5c061e031d018480c8c0652032702618068c034e01c7014b80abc02fa0341006c8089c004504d5814780a4406b2009100478023407b603dd0149801f4004e0033006e80c4c0636030f01848003c08220037001180e0a09a70299025b80a44068e009501b380144008a029b0026808bc06b202b10153809cc053a025d00488023c011a03e7014a80b5407be028d0162810d4059202cd016880b5c05b602df017180b9c05d602ef017980fc405ee02fb017f80f8c07ca033701ff80cd40666033101978109407de025b01f680f6c07d203d901ee80f8404a204cb01228037401c600e5010680c4c04f202ab0181807e4060a03d7026780a4c00fa0027001a8089403320239026880954051e028901438098c072a0321019280c7c0636030f01848003c08220037001180e0a09a303c3015580f5c04a201af00d580efc082602af00f88110402a6043f00ff4133e05560279014e8097407de03e901db807b403e2042900f4809dc099a0253012a805c402de01988266c0a1407de025b014380fd404ca03f7013480a9403a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x277013380fd209f303e301f280cdc07fe0335019980cc4065e042501f080c84064a031f01ee812dc0522029901a38023c06b202b101f680fa4055a02150106809140066002b018980c6c005e0225001480d9c053a0095004980f9c052a02d501ef80a34058a0435016480b3405a202d7016d80b7c05c602e7017580bbc05e603f1017b80bec05fe03db01f780f64000a0021000e8001c003e0303018280c2c061e0317018480c74064603290193813dc05360045002b808bc033201af00d580abc052e003f00838111a09ef02ad01588085407ae029d009a8022c051a0295012680fa407d603c300fe80804049201fb015480dac06a6034d01fd80484023e04f500d780784040601250099413d6055e) (ReplayFast.packedGroup 2 0x4fb819b80ffc066a0333019880cbc07ca032b019680ab4096e029101ac80ac405320347012e8023c051a0295014280fbc04b6024d01f680fa404f202ab01df80f5c042a020d0122800cc005e0027001580894052604f9012980a24050e026301fb8108406fe02a500048077c01f2000b0065807bc071e040f01bd807a40146))))
def a1 : List (Nat × Nat) := [(626,0xb804041fc0fd079838410007e036019c0a0041), (631,0x72c36189944b613607f03cc16c07e01f00e0064019), (633,0x1c00a083f81e60cc05601f80f806c02080f0076034), (634,0x2f00fe07c03cc10007e03a01a00b0038), (636,0x1cb02820fe07983b01c20ac04c82000fc07c038019009a04101e00ec068019), (637,0xe607002820fe07983b015809904001f80f807003501900c004d02080f0076034)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x35700728001c005d051181ee812dc0522002b0189809ac06de028f01a180d5c05320347014e802ac011e03e7014a80b5407be028d0162810d4059202cd016880b5c05b602df017180b9c05d602ef017980fc405ee02fb017f80f8c07b20377006b80c0c060a030b018b80c74064603290193802740a1e00a9005b81434005d050f81f480fac04920109008280a5c055e01ad0107808120a1b022501f380a5405aa03df014680b14086a02c9016680b4405ae02db016f80b8c05ce02eb017780bcc07e202f7017d80bfc07b20377018180c14051e026b006b80f74096e0291001580c4c004e022901a1809b40532036701ab80d1c053a0135004c80254011a03ef01f4802e4014a004d0028808bc008a0071003980664053602390011813bc070e01a300d380a5c055e012f02624142e07de025b01438107c07ee02a48284c12dc0522029901a3808f4053a025d00478022c07ce0295016a80f7c051a02c5021a80b24059a02d1016b80b6c05be02e3017380bac05de02f301f880bdc05f602ff01f180f94066e03ff019a80ccc0662032f021280a1407de025b01ed80f6407ba03e1013980a9c098202b100dd806dc04c202a3015080d9c06b204f3008a8045c021e027d019080cac064a032d018f8141c04aa028f014480a2c050e0263013280fdc084200b1005a8026c054a003301818074c0052002b018280acc0626030b015a80c6c062e02b9018680c3c063a0307018480c8c06020329017e80c9c05f203f3017a80bc405da02e9017280b8405ba02d9016980b3c059602c7016180afc058202bb015e80e5c056e033d005180d4c04ce034d01fa809d20a0f033701ff80cd406660331019780f94053202a702798043c0656032d01f08045c064201150125812dc0522035901b380ac404e60347014e809740132008f014680a5407de025b012680fb407d203dd027f80944041a0245022a800cc005e03bf0013800a400560225014980c4c0a02027902828094c05120287013180fdc0842037f015280024074201df007c8032c02ba017500b980e3c06f60159011380594047201ab009280a7c088a0297002e801020a0b03e301f280cdc07fe0335019980cc4065e0425019280c7c063602ad01eb80efc04a200ab01f380a5405aa03df014680b14086a02c9016680b4405ae02db016f80b8c05ce02eb017780bcc07e202f7017d80bfc07b603d90002800640042001d000380c0c060a030b018780c5c0612031d019180ca4064e050300f78078403be02af015280dbc013a010500534140e04a200d1004580a34052a03db0123807a40552036b005080d4c019e034d009280fec02b2015a8280c094407d203eb00aa807ac055e01af0101413fe066e03ff019a80ccc0662032f01f280cac065a027d025b80a4406b2029901a3803dc011e028d027d80dc401c600330017800ac09fa0021027c803c209fb022501b88097407de025b01268094c0512028b01438119404c604210079803c406fe0383000480dec0195) (ReplayFast.packedGroup 4 0x2cd016880b5c05b602df017180b9c05d602ef017980fc405ee02fb017f80cdc07fe0335019980cc4065e03e501ec8144c06060305028c80cac065a051d028f8013400a2022f00228146c0535051f825b80a4405320347004780a3c06ae00ab012e80a7407ce0295016a80f7c051a02c5021a80b24059a02d1016b80b6c05be02e3017380bac05de02f301f880bdc05f602ff01ec8144c06060305019b80ffc066a0333019880cbc07ca009501b3814640656032d028e800cc04aa0115005c809f4055a02630145814540839051d818580f8c07ca033701ff80cd406660331019781094064a031f01478095407b603dd00598037401c600b70189809e406360317028580c3c063a026b018480c8c068600d7019480c9c013a00a900818143c0559051b818580f8c07ca033701ff80cd406660331019781094064a031f025b80a44051e0357014e804d40132008f01ed80fbc07d203dd0019800bc045200270015801c400e6022501898066406360317011c80c3c063a04ef018480c8c034601a7019480a5c055e032702628049401b20107009741466021e004900284145e056203ed01f48091401c6020d0155808520a2b03e7014a80b5407be028d0162810d4059202cd016880b5c05b602df017180b9c05d602ef017980fc405ee02fb017f80f64011e04b7014880a64068e028f028980c0c060a03e301f280cdc07fe0335019980cc4065e0425019280c7c07b603dd00158144406260309018d80c3a0a27))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x435016480b3405a202d7016d80b7c05c602e7017580bbc05e603f1017b80bec05fe030501f78096c07c60311018780c1c062a0301018e80bf4064602f9019480fcc064e02f5017880bb405d202e5017080b7405b202d3016780b2c058e02c3015f80b04057602bd01cb80adc013e026701fa809d4069a036d01a94149e0686024501bc8035c01d2002300758004c07f50525806f80df404f2026301434148e096e0291014780d5c011e03e7014a80b5407be028d0162810d4059202cd016880b5c05b602df017180b9c05d602ef017980fc405ee02fb017f80f64005e051b000380c1406050521814c80d9c051e04b7014880d1c053a025d005580254011e03e7014a80b5407be028d0162810d40592) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47011780ac407c603e5019b80ffc066a0333019880cbc084a03e1019080c94063e0319014780d5c068e029d005580234011603df014680b1407ce0295016a80a14049a03db01f480a1c04c6044d020180cec081602b3015280664056a0343011c814a4061200d702938008c06ea0013000a80e1408c2029f00538068c034e04590287414a60572) (ReplayFast.packedGroup 0 0x52b81ec80fbc04b6025d025b80a4404aa02710144814940606))))))
def a2 : List (Nat × Nat) := [(644,0xa083f81e60cc05e82b00fc034), (647,0xfe07e83cc1e20b503f01a40ce049), (649,0x8e02700aa04d01e007403200c), (651,0xfe07983c41d807e03e017409a01d), (652,0x12c05601ac09a03c01d80c005a00c), (656,0x99438014107f03f41e60cd05602600fc04d02080f0076034), (657,0x39609942820fe07982bc14809803f017008203c01d80d005600c), (660,0xe586da29589944ae255111884c3fc1e00e4070036819808803cc0920300100030014008), (661,0x1cb03c01c00a083f81e60cd04c01f80f806402e813007603401800b4056025)]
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
theorem newAll : ∀ j : Fin 17, wantedMask j.val=get4 s3 (outRef j.val/2) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Fresh]
  decide +kernel

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have ne : wantedMask i=get4 s3 (outRef i/2) := newAll ⟨i,hi⟩
  rw [ne]
  exact good _
