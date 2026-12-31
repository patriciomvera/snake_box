import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x86021b4fc9fb681d606d818e0588116029807200645b6028806c94780687011d08d931ce91661cfce60397ce64398cf650e7430d0c30d413ae4eb43abe024805ce6f056cd8d0564d85055cd82805a00009d894209cc93d09c42030804735054072a05387270c140c1030020902d812d else 0x559166f413d05c41755375995680828e0523e314c43e554c93e514c859f8e873a04e83820a04880b601f556555a55715b62f155272f1952856955cb2a414c15644a8f52fd5c9827e09423b88f3563944f23d5451824e08951354ba51115190dec3af0e9c3aa51bc3180c4546b7f6944b) else (if page < 3 then 0x6d0586661ad996600d8c1661d983660993b5e6192f64a99285e4d8b662c587861cd8725e2d7895e217875fdd7f4835e0d683520ca82c208681f207481aa0608132031808e00d83560d383260aa821607b81ce069817e04b80c202280315db49c9187463118d820d0b255850b355890b8 else (if page < 4 then 0x53e94fb5401eba7b7dede6095eb07abde987a5d3704d85c3f7659bc549d527749d9b374659199464d19c4655a3274a9a3068f1d6f68eda2c746da4068fda2d68e9d687525d4f636dd4a751982173bd9fd67f1a0b6829b7b67d9a136849b8c67e9bef681dbd46f3d8cd6f2db4e604180e else 0x59dd66a58e15f657855d257055ad5669568532947b50050c13e58ec63a20d9a3534bc82a4895323f47481b7c0010c6828f088016403bde877dc5f4f779dded7e5dda57c61d7d7609d847c15f8c74ddd3d7b6ded774f1eda713df0f704dbb66ef5bbc6945a4e6935a50693da496931ef3))) else (if page < 8 then (if page < 6 then 0x10c042d10ac421108041b1030412102c40a1024408101c406101440110003fe0fe43f10fc03ef0fb83ed0fb03eb0fa43e80f9c3e60f943dc0f6c3da0f643d80f5c3d60f543d30f483d10f3c3cd0f084a512204760ef440f0fd43b70f7c3b645c173c5ca970c5bbd6ea5b3969f5a49684 else (if page < 7 then 0x20a481e207481a20508131f847d01ee07921e4478d1e247841e0c7821dc07661d6c7561d453103340b4928a4a1e21cc4ac12a84a712584951250493123048b121048011cc47911c847111c046f11b846d1154453114444e111c44c11184451110443110844010f843710ec43610cc432 else 0x3c10eff382cdf53708dc13698ccd3328c9d3254c8f2d3cb2c2c40b172c38b0d2c30b0a2c20ad92b18ac32ac8aae28b0a23285ca0e2834a0c2810a0327a49f127a09e627949e4278c9e126dc9b3269c99d2624986261497d25e0967259896525909632588961258095a25649572100820)) else (if page < 9 then 0x5690657565559056300a049051672388e7245946de352c6d447146d8350c0e034fc0df34f4c943218c851b480d21b340d11b2c5d617142850974251093c14104b012803840c202e00af0554132037a120846149a4c853174c553134c253024bed2f44bc52ea3f58fbf3ef8fbd3cb0f16 else (if page < 10 then 0x7ce1f7f7afdd04725df957e1df7e7d61b2b6a49f436bedf377025d72787dddf7779b0f6cb1b2273617ba5ee5cd26c7d7a36c6d7a26c658055fe17995e358c960297a1565d6565ba16d35b48ec43b0d47859f4d964ffcd9733e5682599d664595095125415c81d153fb1b6d3d3573d5aa else 0x5448a49221d64459294b30ed45c35b0967c013c0ff51017055b416d17875232776d15c847a115843e10e843610b842a1098422107841a105840e1024af068050fddff491928f24050455fa9a9524799756a81ce35dadc8e5d50ff31bc4c2869f4d5e4b14c084b113286cc92545d417eb)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x79810d52e7117d590c70c22458ec63b569a1c1c19a22e12c71c2989a64086eb68be1114d81c873c5cd523d9dc8c2421c826394eba30bdc9576e176c01197b367c05a831e8c7831d85bf16f85bd16e45b416c05af16b85ad16b002600800161acc6ae4094f5c39313732a5cc83320962d else (if page < 13 then 0x66d4a5b48f5294347dccb458d3525d45b0601b57781a552ae4af44027754b710d49a7e5da976f4da5cc5590a1134f997d65f5ca48292c8892a648e948cc71165e4c3068ace9049bc04e458123b04d00387e9d90573910a248e80fe2499deb45dc8ca2435fa8691d9122df116948f1fa6 else 0x60b59710b81c66617586060fd84760b18ea7191c687805841657996a73099176455dea645882141a99d33059a1730b0a6023501b645ecd064910b772dcc96b4d5ca4f6ad48d94d093536c1570b3e4a119462904168a5e8d4e7903c49204cf68e4d2340a14242e08d534a356ff4928948)) else (if page < 15 then 0x9ad8613e357ed0ae000403cc0f411f11ad506c8304b212c64a3804530a4c240714d0e34842d70b582db0ba842c0ce03430d695520b3819519ec1921a41a4365e9df604358596131b0a63f590063ede7079bdf7066e9785615991c08bc115616c116647de097811e0078095d360f5961 else (if page < 16 then 0x1bdcf7f3da89023554d56495933c072191a4d10f564cf4d0b2230d7b24d472124d06c524a06944960c202eb069c4945c69716d265631cf6d328d26863c99184d0534670118c52fec1a268119f3089c22b7474a2270159e25f9598b41c0be6240c99a45e0bca654088f30146781a28a7f else 0xd342d4498c6e422886f422c5dfc49752644d75b874d412c360b99f422cc1af0cfd57255e0bcc7cb0a4a2220f5d39350264dd1441544d4b452d4f5e39395144dd5027510877c36d4db6521c8e34da908e06dd23906b426e24308b055c0a5d1b8ca5a2935a9f5e757a64ec1b313464682))) else (if page < 20 then (if page < 18 then 0x3471235492d53220949ed2c51a5969b1bee3d8dd2d3ddcbfc395cf5f2ff9a693f18c1273b5b0b5f2dc0f35806728469c997669a8839752bb3dc9c073461c9355b5a8745ad4f755b1d221b4cb8958ed5713dbd5053fbd57c2dd4bfa2de5df548d8bdd49642e56fe9cbe4d3133f4d0c8ab else (if page < 19 then 0x22b46fa22b9a6d59188a03e45ba2766dba46c10da022152966e08bec2fe0b8a55d9a5c25b926245a9df75aed9671e80a932a50b056981a57597124f23492b555b8d092fe4cea228da715f6d2435318db129dcd46495cc2777e89ef69d19b059217b76430c0270e4a6b290d2be6a148c5 else 0x6ad6c74d919c56719d261de1a896c4da6269ccc0142018173988d6430b5bf16709b8f1e65a7a0ad4bcd6e0d1913d908c83a25a556cc1a5630b8b872e00a6229e4bc917dd62b1e60b26422d174300ce7629451906999a83392173d6061d79777196c231c8b255ed5017108c1f228434f)) else (if page < 21 then 0x423c08b279c9e20d986d563c4e541d547740fd83c90ff41cd1c88d9549c0d941b999ef491c6d94d2126e2070c11675d8f524f8c0d6750b0668058096841a8f29a44041330ec15ca534011dc4d230aca6d3041a09303854229848cc205c95d23955d423ad25b66bcf033738a165a301d2 else (if page < 22 then 0x29707633024bd61d5c75834595ec22bceca257895823dcdbe0888899227089d26119d525cc7b62e207b71ed12692c2c97227b079d3a0133e30a8768540da2830556e43050c133b54b2a676c7d355f4426128172729059d61e1da53345130f10403fc22904ce0f81a1e67647b34160764 else 0x2121230cbd530754c03029669226879e67e4f7e67618f468209b01f6d9dc5b8cc0b)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x84061018404be4840610175659a08406101840521d8406101840506a8404a4466ecaf01f6c80e2bb8b6a38dd1642f8cf532ba4ed412c83e868a49c92578bec4a9501b22d0ada84048154a4422a48c925b2bacc0463409d02ea49cd4880e5845f59b7301cbe525749cf30180001d78c02 else 0x8406101840610184061014c8610184061018406101840610184058c8840610184061018406101840610184061018406101840610184061014c8a1018406101840610184061018406101311e101134610184061018404221840610166d5e528405613840610184059a184061018406101) else (if page < 3 then 0x840610184061018406101840610184061018406101840610184061018404a5e840610184061012fe61012fae1018406101840610184061018406101840610184061018406101840610184059d784061013d62101840610184061018406101840610184061010df610184061018406101 else (if page < 4 then 0x8406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840532384061018406101840610184061018406101840610166ce10184061018406101840610184061018406101840610184061018406101 else 0x8406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061013bde101840610184061018406101840610184061012fa61018406101840610184061018406101840610184061018406101840610184061018406101))) else (if page < 8 then (if page < 6 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101 else (if page < 7 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101 else 0x840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061011ca210184061018406101840610184061013ab2101)) else (if page < 9 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610121021018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101 else (if page < 10 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101 else 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840437e84061018406101840610184047cc8406101840610184061018406101840610184061018406101840610184061018406101 else (if page < 13 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101 else 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101)) else (if page < 15 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061013dc2101 else (if page < 16 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101 else 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101))) else (if page < 20 then (if page < 18 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101 else (if page < 19 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101 else 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101)) else (if page < 21 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101 else (if page < 22 then 0x84061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101840610184061018406101 else 0x21018406101840610184061018406101840610184061018406101840610184061018406101)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x144092045004d1024811c0139c0ae049023d142134109dd0426f41097d0425b41094d0423f4108ed04233fc07e03b01bcec23f3b08edd80ec05601b9b84766c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f6e07701c80dedc07203700bf101880b40530406202d014f101880bc0530406202f014c101880bc05b880bc05600fda0310168037680b405600dda02d0158097580ec05e02bd603b01680afb01780b40572908fca423bc40d2031014e701b809c00f9c06e02f013ee02f013801f380dc052027dc052027003ee02f014809e3e11d8f8466d80ec03600bb603b00f806fb00f806c0176c07601d00df601d00d802ec806402a009c805c02a009ae03700f805f700f805c00f5c06e01900bee01900b801f700f806402f3405a01d006cd00e803400b6807401a0059202900c8026900c802400b48064012007,0xa2d09ff09d109a3098d09770961094b0935091f090908f308dd08af089908830854083e07da07ab077c074d071e06ef06c1069306650637060905dc05ae05800552052404f604c904b3049d046f0441041303e603b8038b035e03480332030402d602a9027b024e022001f401c60199016b013e011100e300b50088005a002d0000) else (0x3881bc0da051e206f03681a7f81bc09e02ffe06f03580bff81c40de02ffe071037813ff81c40de067fe07103781aeda14bb684afe81b409a02dfa06d0328137e81c40da02dfa0710368137e81b40d602dfa06d0358137e81c40da06bf207103480a7881a40ca029e206903380a6c2141b084a6c211fb08477081740b2051c205f02c81470817c0ba051c205f02e8167f817c0b601ffe05f02d813ff81840be01ffe06102f813ff81840be057fe06102f816fe81840ba01dfa06102e8137e81840ba055fa05d02d8077e81740b604dfa06102e816eb214bac851f08164092019c205902a8067c81840b2055c205902a8127081640ae019c205902b8126a2147a88517881840a2049e206102881370814409a049e2061028813e9c0ce03701780a004f023003b7814409e00fa204f023803e8813c09600fde051027812f6814409a00da204d02280376814409a04ba5843f081640a2049,0xaae0a800a520a2409f609c8099a096c093e0928091208e408b60888085a082c07fe07d007a2077407460730071a070406ee06c0069206640636060805da05ac057e0550052204f404c60498046a043c040e03f803e203b403860358032a02fc02ce02b802a202740246021801ea01860158012a00fc00ce00a000720044002e0000)) else (if page < 3 then (0x2dc13e09904bd0824411a089b1048823c1139e0af04f823f3c13e08f043e7827c11e08bcf057824411f9e09f048823ebc13e091047e682b413a08dcd04e823410b9a0ad04882373413a091046d6827412208d9d048823410b9a09d046822e7412208d045e482a4122089c904c8244113520990488226a4132089042e48244112085a9048822410b32091044821724132089043e48244112087bf85f6fe179bf85c6fe161bf853efe141bf84eefe137bf84befe12dbf84a6fe11fbf8476fe119be85e6fa171be8586fa14dbe8506fa13bbe84defa12fbe84b6fa129be847efa11dbe8467e81d40da05dfe07d03d80eff81dc0ae037fe07703380dff81e40ee037b88507881b40a2031e206d0348147881bc0a2031e206f0348147881bc0da031,0x8fa08cb089c086d083e080f07e007b107820753072406f506c6069706680639060a05db05ac057d054e051f04f004c1049204630434041e040803f203dc03c603b0039a0384036e03580342032c0316030002ea02d402be02a80292027c02660250023a0224020e01f801e201b401860158012a00fc00e600b8008a005c002e0000) else (if page < 4 then (0x6f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809dde0df067831fac19e0cd065ed833c19a0cbcf064831c10fce0cf064831f5c19e0c9063f283341920c5d5066832418b0006082f81780b80580102000c105f02f01700a00205f82ec16e09fbf05d82dc15ff40be05e02ec1640aa04d5d82ac13603bbf05d826c0777a0bb04d80efd817c0b805b82c814c096f705b825c06fee0b705380dedc14e09701bfb82fc16e037bf05b825c06fe20b10548247c41820b1054e082c4152091f105882b4123e20c105882b7041620ad048d882b4152091c105882b4153e20b10578247041620af048d882bc152091b105782b4123820b105782b7b41620ad055f582ec15e0abbb05782ac117d60bb05682aeec15e0ad055db82bc14e087b705782a414fc20a104c824704142099048f0828413a091c10508274123820a104e82668413a099048f0828413e091c1050827c123820a104f82668413e099048e0828413e09da104f8274123b60bb04f826f6c17609d04ddd827413608bbb04f8274137ae0b704f825edc13e097043db826412e087,0xcd30c7d0c270bd10ba20b730b440b150ae60ab70a880a590a0209ab097c094d08f708c80899086a081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3a40d3ce067e1030ef817f740bbb605bd902ceb815f540aba2051cd026e5812f1c08f62031ad016d580aea40534e027a5012cf807e7403b3601b9900ccb805e5402b1e00f8d006c5802e240130e00785002c041f20f1060c041f20f1070fc83dc1ea0d9f907b835c16ff20f707382de020f107783b7c41de0cf057f883bc1ce0cff1076833415be20ed07282b7c41da0eb056f883b41d60cd8083e41e20e9f90748324153f20f107482a7e41e20e9064fc83a41ca0c9f9074839c153f20e90738327841be0cf04ff0837c1ae0cfe106e833413bf20d90648267e41c20d904cfc83641ae099f10708344123e20d10668247841a20cd048f8834419e091e1068833c123a20cf06482474419e0cd048f8834419e0cd,0x89e08890874085f084a08350820080b07f607e107cc07b707a2078d07780763074e07390724070f06fa06e506d006bb06a60691067c06670652063d0628061305e305b305840555052604f604c704980469043a040b03dc03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x1800a80480100050010ae054024005c0280085602a012002c0140043e01200780118043c01200700118043001200400118043e013c09003c0078021e609e04800780213c0900398078021e009e04801c003c010e004f02400c001e00867027812004e00f00433013c09002600780219009e048012003c010c004f024008001e00857027812002e00f0042b013c09001600780215009e04800a003c010f304e02400380109c04801cc038010f004e02400e001c00870027012006000e00433813809002700700219809c0480130038010c804e024009001c00860027012004000e0042b813809001700700215809c04800b0038010a804e024005001c0084e024004601c0084f027012001e00e0043e013009003c0060021300900398060021e009804801c0030010e004c02400c001800867026012004e00c0043301300900260060021900980480120030010c004c024008001800857026012002e00c0042b013009001600600215009804800a00300109e04c024003c0180084e026012001c00c0043c012007000980438012609003000432012609002400430012609002000430012004000980427812609000f00427012609000e00427012001c00980426012609000c00426012001800980433c1760b702780ec06ffe07ffd03efc81e7dc0efea075f1038f781bfb40dbd606b,0xf750f2c0ee30e9a0e5e0e220de60d9d0d610d250cdc0c930c4a0c010bb80b6f0b260add0a940a580a1c09d3098a094108f808af0866081d07d4078b074f070606bd0681063805ef05a6055d051404cb0482043903f003a7035e032202e602aa026e023201f601ba017e0142010600bd00a80093007e00690054003f002a00150000) else (if page < 7 then (0x3cc1800980200063001300730200063c01800980380100031c00c004c0180080018ce060026009c04000c66030013004c02000630015c09802000b8031800ac04c0100058018ae054026005c02800c7c027813007800f00627813007300f00633813c09802700780318009e04c010003c018ae04f026005c01e00c56027813002c00f0062a013c0980140078031f009c04c01e0038018c004e026008001c00c57027013002e00e0062a013809801400700313c09c04c0078038018e0060024c0c0040c00498100047c009e049818003de009c04981c0039c009c0498180039f009804981e0031f00f004801e00e0010f004801cc0e0010f307002400c0010ce04801cc09c010f006702400e004e0087003381200600270043cc1980900260043c01980900380130021c00cc0480180098010c804801cc090010ce064024009c0480087c03001200780200043cc1800900200043001200730200043c01800900380100021c00c00480180080010ce060024009c04000866030012004c02000432018009002401000215c09003980b8021e00ae04801c005c010ce057024009c02e0086002b81200400170043e015809003c00b0021e60ac04800b00215809003980b0021e00ac04801c0058010e005602400c002c0086702b012004e01600433015809002600b0021800ac0480100058010ae056024005c02c0087c02a01200780140043cc1500900140042a012007301400433815009002700a0021980a80480130050010,0x112210e610aa106110180fcf0f860f3d0ef40eab0e620e260ddd0d940d4b0d020cb90c700c270bde0b950b4c0b100ae10aa50a690a2d09f109a8096c093008f408ab0862082607dd07940758070f06c6068a064e060505bc0573052a04e104a5045c041303ca03810345030902c00277022e01e5019c0153010a00ce009200490000) else (0x3e01800ac03c0100059c00c0056018008002ce006602a00c004c0147c030015007802000a33015c0a802600b8051900ae054012005c028cc05602a009802c0147c03000f0040011e7030009c040011f802b00e002c011d702b005c02c011f802a00e0028011f802780e607000f6602780e604c00f7c030013c078020007bcc18009e020007bc018009e038010003dc00c004f018008001ece060027809c04000f66030013c04c020007b2018009e024010003d800ae04f010005c01ec0056027808002c00f5702b013c02e016007b0015009e02000a003d5c0a804f00b805001ef804e01e00e601cf004e01cc0e001cf007002700e006000e6702700e604e00e78033813807002700738019c09c03001380399809c0398130039e00cc04e01c009801cf806002700f004000e79830013804000e6002700e604000e78030013807002000738018009c03001000399c0c004e013808001ccc060027009804000e64030013804802000738015c09c03000b8039800ae04e010005c01cf805602700f002c00e6002b013804001600730015009c02000a00395c0a804e00b805001cac054027005802800e7802700e002300e60027008002300e7c027813807800f00727813807300f0073c013c09c0380078039c009e04e018003c01cce04f027009c01e00e66027813804c00f00732013c09c02400780398009e04e010003c01cae04f027005c01e00e56027813802c00f0072a013c09c0140078039980980398130031f00c004c01e0080018,0x1156110d10c4107b10320fe90fa00f570f1b0edf0ea30e670e2b0def0db30d6a0d2e0ce50c9c0c530c0a0bc10b780b2f0ae60a9d0a540a1809dc09930957090e08c50889084007f707bb077f073606ed06a4065b061205c90580053704ee04a5045c041303d7039b0352031602cd0284023b01f201a90160011700ce008500490000))) else (if page < 9 then (0xb6057aa013e6055b6055ae055a203100c804c0240114009f407a03bf203901bf203700cf2037014c101c80dfa8057a8096500af501cf2015ca02d012da025002e5014809690128016d0148096b011ce023940475403a015e805400b54032015c805400bd00c80576013b804e580ac0175803c0172c01a00bac01a00b8e00f003dc012007f004801e2809400b2803400b2802400ba009002c6007b003c6005ed4757e2c703f006601cc0e004cf806001e00e6040f807803000f00700207803000e60700207983801800600207803801800700300103cc19c0c002701038019c0c00300138081f00cc06001e0098040e006603000c004c0207c03201800780240103801980ae030013005de00c005701c008002ee006002b80c004001767030015c04e02000bbc01c00ac0380180059c00cc056018009802c,0x9bc09a809940980096c0958090108e008bf089f087f085e084a08360823080f07fc07db07bb079a077a075a074707340721070006e106c006a106820670065e063d061d05fc05dc05bb059c057e055d053d051d04ff04ec04db04c804b00498045c042003d7039b035f031602da0291024801ff01b6016d012400db009200490000) else (if page < 10 then (0x1f20f506afc83d41cbde0e7063f4839c14fe40ea0730390145e60ebf3073f98397ec1be0dbdd06a8257c81b40d606a024bcc1afaa093f306ade82ec13b7a0bb056e082f4177f20b905be082e416fe80bc05c02c8148094f504ad282579415a0a5ad0528216a414a085ad05482975413a0959d04a8217541320959904a821674132095a7047821e9c112087a504682169411208593045c9821e4c10bf40ea055fa075032fd03c81d7b81cfa81cf781ac057b40d602bda06b025ef03681af3811c04fbc0ce047d2067013f3011f3035f3033eb033f3032df02d806ee816c0377c0ba05bb205700bd902b811ea811402b640aa045e605be6057,0x7bd079b07790757073506f906e406cf06ba06980676063a0625061005fb05d905b7059505730551050804f304de04bc049a047804560434041203f003ce03ac038a036803460324030f02fa02e502c402a30282026e025a0239021801f701d601b501940173015f014b01370123010f00ee00cd00ac008b006a0049002800140000) else (0x1ac0d0e0ce0275a82bf82700396a0afe09800c72e38183981c806603272c38183900c9ac0d0e0cc0265802aa824812001200857e2aa8248025d58e820f003872f07501aaaa022810800a0025540450218014006d1065d0640123b583e00f1da8e820f203975707901cb880bae200eb880b6e200dbab1cbf811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d41606d315fefc08003f81e80ec04f01f46013006102480e006e02000f8064029e60c80247c83cc1d00d805c5f810007f03e81b80bc03e01ddf00fe07d03d01e40b803cbe04700fe07d03080ec04001d00d5f80fe07d03d01c40bc03e017f303581900c70437c83c81c20da06c824a7407a01f00f007602a00d7702f81600af053023b601820a004c824fd41d00b0054829abc144092048823c109e40ef072033c15e0a2bb051027c1360860424041820ae03c01c00c002e8f017807c02000f806802d6004001840bc05c0280083c81be0d4067827c1252e03700f806002f015009afc07f03d01d80e206e03080fa000fe07a03b01840bc05802800f80417e04001fc0f407602f00fbe018008a04302100f0040de05f028013e09a04b6082ec08203ba2049022810c084e606b033818e086,0xe4d0e1b0de90db70d6b0d390d070cbb0c890c570c320bf30bb40b820b5d0b2b0b060af00ada0ac40aae0a960a7e0a660a4e0a360a1e0a0609ee09d609be09a6098e0976095e090708890867082b07c7077006ff069b065f061605bf0576053a04fe04b5046c042303cc0375031e02d5027e021a019d014600f000a70078003c0000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x7101820bfe200cf880e005702000e206001800bc03f7e04001fc0f407103380f806fd58e0606a03301926c06f03380f8070037019005b8811e02f010403e01a00cde027413409904882337017809d04c8244119d58e2e0e503f81c40df0007f03d01b80ce03e01b80c8052016bf826010007d03d01b0078038010006402c008e204d80fe067017807c0337e04001fc0e606e01f71026c07f03380f807002f00b7283341920b8054828813a0920456082741340990464601f20f607402e013007803a80e004001900b7283241700b00548247761abfc41820be05e02e0140040f2073039019a0c105d82b41520a2b601c00da06a03201300595008003e81e80e206501e00e00600290135f025808003e81e80e203c01d80bc05be40ed073033415a0a2fe04f02000fe07602780f805e02000f806bc81de0e707202e01600ab0548290145a00cd05482881400920488238119d58e5a0cd05e02b414808c01d80bc057c00d006002c013c09c0488238118020f207883bc1c80cf0517c83c41dc0ec06802c33c144092048823c1090c02600b002000d00500137019a0bc04e826810b9e0be04f8268132096048f203501980c805a02b0150044012ac81c80d4066032008a9607203501980c8022a281c80d4066032008ade07202d01580a8012b681c80b405602a004ad207202d01580a8012a881c80b405602a004a6207202d01580a80128d81c80b405602a004a2e07202d01580a80128781c80b405602a004a1a07202d01580a80128481c80b405602a004ad2022009002800c004a3808802400a003001212022009002800c004be81d007803801900900294103a00f007003201200531b17e415c02ebf45d105600b2fd1744150028cbc6350600102e9169c14409e011007ae916a4144022ba05a7051008b811bb41c0060,0x14bf149c1486141513b11372130e12b7126e122511d9115c10c4106d10230fbf0f4f0f130e7b0e320e1a0dc40d540cfd0c730bf50bac0b220aa50a3509b5093808ef08a6085d080607bd076706f806ae0664061a05d00586053c04f204a8045e041403ca0380033602ec02a20258020101aa01780146011400e20096006400320000) else (if page < 13 then (0x3880ae050027c126090be04701f80bb04e02000fa05c01e00ec04a02000edf01f808003f81f40e806c01e00ef971c0c2f80f207803981c808003e81e80cc03c96013407803001680a8049e20eb05d82c015a0a4bc02000fe07903a01a0070037c105f02e016009f04e8102bf02481140860426c02e014009904b0252aa00bc03e00f00279035019e0be051028013e09d04902123809c03e813407802d01000740290007f03e81b80d805e02d813407d0007f03d01c40dc06c03401780a003ec105882a413c02e00f0043880b3f206a033c17c0a004f826812408e00f60010407c03c01c00c005e02a013008001de40e106f835013e092a204f824812208f04267828813e09204782138810007883041700ad0207883a016e0af0548293a01bb40d4066032702358f1018a045ec05d82c015a0a2049023010d5a0a2049024411a086ba00f304e0072d30270039698130018ba00a204f008803dc00c004001840bc05c028010407c03c00cc001fc0fa076036017009e03e01e00ef8817e09b03f810007f03d019c082016ee05f02c015e0aa0477003781800be04f827013409804b00833c17c0b705782a8152091be04b010007d03d01c408203c01680ab8185f01fc0f304001f40e206f01df202d015006e02200c805c014004bc03e010007d03c81840ae03801bdf01f808003e81d00c205b01e00ee5c03e01b80c005e02a007001eaa002800c004d620f3dc05e028013a09a0466782f81600af055029bcc1e00bb04f01000637c07e02000fa06c030816c07803baa8085005001bf81b408003f81d80bc05c02d813c09a03e01d806a000f9079836016f0007f03e81e80f205c02780f8078037e004001f40f406102a814007802000cc001fc0f405701f00dc04001f00d75638183cfcc182091bc05802b41540a40465d0079827803dc0c23a0fc07982000fe07d038817007803b01bf030be03f01e608003f81f40e206602e00f0077c08d5e0f3,0x163a15f0154b14da144013e913a0133c12e612a7125e121f11a2113110c110440fee0fd80f5b0ed10e880e3f0df60d9f0d560d170cff0cdc0c790c300bfe0bd90bb40b750aeb0a6e09f009a7092a08d4085607e3077407030692062e05fc05e4059b055205090498046603c203850308028b021b01f601d4018b015900bf00250000) else (0x6802c012208e0460222f81600af055029811d2c03600c005a02a0064001c20dc06c0340141d00d80680324188088e806c03401920c60446c02e013209604a0223601700a004c8258111a00a00488238118088d0058028012208e0467083781b80d80680282000e106f03601a00a08003e41e80e806c02e3601700a004c82501117c0a004f826812c08ede05f028013e09a0477402e01600a90530293b01780b005682a8119d80bc05802b414808cf907983c41b00b7ec06082b415208cb905b81e0080018cbc6350a0030010003e01e00e0061e40d4067830417c09f04b0248123c404001fc0f406e02f01040410007883841b80d80500247880c004981f40bc0208f827010007d02d80ec04001de2024c0400198c01840ae03701000640117e04001fc0f406102b80f806fc0c1e4023bf02000fe076030816c07c03bb4e09e049807b880fe070030413e093048807b880fe060824c12201e00e7c83841820be05e02e013e0408003e81e80aa03b010007c03bc404e824ff010007d03d01b00aa03c01c00c8048019c105f02f01700af04e8244081f20e106082f81760b804e810358824f8809303cf5638181f40da066016f40381de010007903a01c40ce037bf03f810007f03e81d80d603e01d80bfc419e0be0578298123d00d8068032418c0c4e2024c0837e07f02000fe07a03380f806e02fbf03f810007f03b01b40d603e01ddd00498240021c4078833c15e0aa048cb00e206b01e00ec06002d0127f02dc10007f035810407c03b01b80c005f6803c01c00d20660320123880ae04001fc0fa04f01800bc04001fbe04a015008003e81e80ca03c01c00c0052026be02000fa07302e00f3a083e0126078bf03f810007f03e81d80dc03e01ddf02580bb04001f40e203c01d80c005a01b,0x1463141a13d11387133d12f412ab1262121911d01187113e10f410aa106110180fcf0f860f3d0ef40eb80e7c0e400dcd0d5d0cf90ca20c580bf40bc40b6d0b090ae40a800a4e09ea0993093008cd08aa082007bd075a0742071f06d306bb066405e6059d0554053104c0044f041d03d3036f02e5028e02100178012e00fc008b0000))) else (if page < 15 then (0x8e017007802000e8050017f20e706c034019e0c90445f00fa07a03a01c40c202dcf064829812c08e044021e3807d030808003a014006420090028008002400c00487013803c010007802800d0e02700b802000f005001aa007002881380980480085e010007903b01d00b0038ac01e00c005902b01500915803c01640ac0540240062fc08003f81e80ec06e01f5f810007f03d01a40ce03ebe02000fa07a03a01700790c026007002000d0050012c008003081780b805801058010006102e01600a00209401a007002901300900112803400e006002901300925806c01e00c005a02a0124b00d803c01680a804800c9600f006002d01500900192c03600f006002d01200329806c02e014009a0440064c00e004001880b80500108f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260075c010007103701b00d00508e017007802000e80680191802c00e004001900a00223005801c008003201600a46007002000c80580280088e017007802000e80680290007883b019e0af048f703041760af056823be41ec0e506c03241711602b00780300170037883241700ad0548223601820b704f8264111b80bc0500274134094dc05e02741340940466e02f014009d04a0232f014009d04d02501190107f03f01f00e00604041fc0fc07803801810107f03f01f00f007070030014209e04c024310148094046022010bd00b805802a4148088ec06803341940c40465280d404e026012c0154602b01380900470037403401920c606202228c066027012008e006ec06e034019a0ca0464001f20f607a03a01710007c83d81e80d805c7c83d81e80e806c02e2000f907b03a01b00b8be02000fa07a0360172e014009904b0250111bc0be04f826812c08e,0x143413dd1387133012da1283122c11d5117e112710d0107910220fcb0f740f1d0ec60e6f0e180dc10d6a0d130cbc0c650c0e0bb70b600b090ab20a5b0a0409ad095608ff08a80851080707be0775072b06e206990650060705be0575052b04e10497044e040503bc0373032902df0296024c020301b9016f012600dc009200490000) else (if page < 16 then (0x8f01fc0b603b010007c02d7c04001f40f406501e00b78812e038819c07c02f016c700fa05501e008003a01a9401a00ca03801800a404d280388194070030014809af808003e81b00b604d01de082f81760a904c82440812801b80c005a0290130023ac19a0bc05d82c015a08cc105f02ec1520a00488103341780ad05502a412202cc105f02f015a09904881025004901c00c005202601247013805c0208074034019bf81d80dc068033811804d7f03d01780b805b025006afe07602f01600ae04600b5f40f405e02e016c09401abe81d00b805802a81100291d03d01780b805b025006a3805c01d808003e01d00a5f00fe07d03c81c409a03bb001fc0e206102c013c0417e03f81f40e204f01d807e3807d02d80ec04001d00a5f80fe07d03b017808203bf907083781b80d00507102000c105e02e01417c03f81f40f205c01ddd82c015a0a4048822f8807f03e81c405e02d9601b0078030016808ef807f03e81c40ca03bec05e02b41520910467283341780ad05502330417c0a904e8244081c408003041700910207603341820ad0548276ec14009d04a02441174005d820008203b0104600b004100e8064011c20cd05e0274134091e106482e0132096048c680b401e00e006c0152a03500b805802b00578839c16e0ad054dd007002700c001cf106682b415209df90708264126091e605702a014e086df04c025c11ff808003e81d00e206e0308134078030c004001840bc05c028010407c0300105841f808003e81e80b803c0100074035d80dc05d82c015a09d04600ec05801ca081fc0fa07a03c818407c03c01be001b008203b01c00bc05a0240106803341600a905102801240910474780bc03e01b808003e01a00cfd03d01c40c205e02680f00411802480e004001900b00523006102b80dc04001900a5f010007d03a016c07601d,0x150c14b5145e140713b01359130212ab125511fe11a8115210fc10a6104f0ff80fa10f4a0ef30e9c0e450dee0d970d400ce90c920c3b0be40b9b0b510b070abe0a740a2a09e00997094e090508bb0872082907df0795074c070306b9066f063305f405b8057c05400511049404170399031c02ab023b01cb0167010500ae00570000) else (0x11e030816c07c03b010007c01dc40a082000fa06101000740197c04001f40e206b02e00ef811abc23006102d00dc04001d00c805a3809c030816c07602000e8066000fa06102d814007c03b010007c02d18030815406e02000f8067e41ec0f407883841b00b8e046af0be03f010007f03e81d00c205601ddf010007f03e81b00b803be203041700b00500103881000608274133c407c83841820990205f810007f039817807dc20b00488238118088e106782f813e096048f1023c07f02d808003e019e202a00fe07d038819406002901000640111e04f01fc0c204101b807c03200edd805a02b015358835c0b4054c680c005702b00d804101d80e0048020dd80da06b0352c08270039604130018ba60ac0165d305400a2fd82b805d8dc180040cbe0c8024689067013b448330099ab819804cbf00ac0165f805400a357033809d970180040c680ae0176860640122bf827013001c00c5d105602a0058028bf40ac05400b0051a1c19c0cc0270132000fe07a030815c08c03e01b8067e41e20c105f02f01700af0206340e202b815808003f81f40e2030e046af08c01840b403701000640117c04001fc0fa06102a80f0077c409404600b00300148080032008e200c005e029010007c03200b8f01840ae03e01b808003e01a8c01600aa037010007c033c08d5e05a02b0153800fe07d03d01840b005701f00dc04001d8c016006e02000e806402dfc07f03e81d80c203b00f8077f816e09e03f81f40c203b01b808003e01dc90608280132093bb04f8274122085c505c0280132096042f10182041f906482e01520a604c825a5007103380dc0600290124600b0037010007c032014,0x131512b1124d11f6117611121095103e0fe80f5b0f040eba0e7d0e330de90da00d570d000c750c040bd20ba00b200aee0ac90aa40a7f0a5a0a350a1009eb09c609a1097c09570932090d08e808c3089e085f082007e107a2073206cf065c05e90585051404b0044c03f503b6032c02d5027201e801ac01700127010400ae00570000)))) else (if page < 20 then (if page < 18 then (0x38817e06002a00fe07d03381040600290126870be03f019808003f81f40e805f02b015007803bbf04001fc0f907903c41de0cf05c028810007f03e80f8077d00dda07f037819009f5541800a204c0248080018aaa0c0051027012404000e555060028813c092020007b880f907903a019a0a004e8264125c4079033415e0a2050027c13a092d506682ec14009f04ef101fc08003f81e80ce03001780b7e41dc0e8073833c1920b7054f5635887102f80fc04001fc0fa066030815006002d8003f81f40c20550280124076020eac7030e203f815c08003f81f406002f01680a78816e04001fc0fa07003301940bc04e01700b6000fe07d03081780aa05001d8083e41e40da06c826412569c1800ae051010005dc407e030013c09302000839818e0ae054029f341760a004f8274129e80dc06c035419a085f906a833419209d97013c07c03b01800bc05a026e046af009f6a381fc83c81e20ea074828be41e20e7067832416e0aff207883341760b705782b4144092eac7030e2050410007f03e80f807803801800b40537e04001fc0e604f01f756381871028208003e8198078030016f603841a00cd06502b413b2803400e006e03001780a40490007c83c41d00d8067833416e0a2d5e0d404981680ac0548083c81e20e806682f81760b705782b4144092e065f90bf033815c08003f81f40d4064030815009c03e01d80dfc81dc0d4068033c19a0c904f824811c04eed407203501980c805a02b0153e41e20ee06802dc15e0a9b002000c205e02a808002bc40bf047810007f030816c07c02000ff6a35781c80d40660326b102d01580a97c09602000fa06b01e00ec06002dee06f03701a00cf06682f81760a204f827412404eae051027812407f030817c0a802ed6207f030817c0a974014409e049007b811abc2fc17c0b003f01f20e805c02000fe07d03081580a803e01d8083ab974014409e00f7c83d81d00d506482e3ab1abc2f80fc07883b419a08003e81e80d406102b015007803beae6af0bf01fc0f406e03081580a804101f00f00700300105f01f808003f81f40e804d01ddfa2e884b01580a803e81340780300067f03f01e00e106f033c19a0c00500277880a3e204001820910207101820b004c8244081c406082c013a0910207102f811c04e02000fa06c030810403a019,0x1a6219d719301871182517cc1773171a16a9163815ef157e151b14741404136a12d21262121911cd1176113a10f110a8106c10080fe30fcb0f820f2c0ebc0e150dcb0d4b0cf50c910c200bd40b3c0a6e09e4097e092808d10853080707d5076406c00650061105d204ea04ab0462039402d3026f01ef0172015c011f00d5008b0000) else (if page < 19 then (0x35787102300fe079026010007f03e808c04001f00cff02000fe07a02b80f8070037019009803e016e201fc0f405b01e00a804001f00cf101e40e1066828813e09d04975638181fc0e206f03275638182700fe07d038816c0760370100074033d00dda07d036819805bc407c835c17c0a604cfc839c19e0c905b82bf880f906482bc152099e046af049e362e883b017602e01600a2e80288130018be02000fa07303600f3880f906482a413a099e046af0bf05f02c010007e03e41c00b804001fc0fa03e01e00ec06e020e046af0bf05f02c010007e03e41c00b804001fc0fa05601f00f0076020e205f823c08003f816c07c02000feb107901a80cc06402d0153880f9079038414409d04c824ae9028813c09c00f0073ab1a1c2f80cc04001fc0fa0710330170077abc2fc0f203f81f40e206402f01680a804101f00ec06f0007c83941b00c905c6af0780350126070de05d82dc13e09a04c823b880fe07e03e41e40f0066030014407f03e81c00980410100062fc17c0b004001f80f907903c01c00b8051027812408003f81f40e003e01e00ec06e02000f5f82f816008003f01f20f207803801700a204f024810007f03e81c00ac03e01e00ec04001ee0417c078038014409e04902000fe07d038017c0ac03c01d807be41e40e105d82dc14409f04c824be41e40bb05b827c13a09904976a35781f40e206d03374035785f80fe07d032015009e04101df02357858010007f03e81840bc0500100066fc08003f81f40dc05b02780fbb5169c14405a02b0153a01bb40477e0be05802000fc07c82e010007f03e81840b603e01e00ec041da80b405602a008e3807d02d80ec04001d00cfe03e41e40f1070833c1980a004e824bf01f20e006602ec1700b2056828814009d04a024810dd58e0617e07f02000fe07d032017809e03e01df5638181f40da066026df80e203e41e40f1066028812402c0146af0e203c80fe07d03081680ac0380118076f80bc05682a811807d03d0170078025be01fc0fa06c0308134077ac43880fc03f81f40c205e02e01400410007c83d81c20d505c7101800930200073880f907903c415e0ad0510274125c407903c41d00b805782a414409204872e38187102000f907a03c40fe0770327101f20f207882bc15a0a2042f101e40f105782b414408cbf21c40bf05f02c00fc07c83c81d00cc05702000fe07d03080f8078020e203b819e0b005782a813f6004001fc0c205b02c008003b74014409c04900735887102fc17c07e02000fe07d03081580a803ee203e41e40f106602b41520a20494601f20e805b82600ee07501c00dc040019,0x1dba1d131c7c1c0b1ba71b5b1ac11a751a2b19e219981973191a18e8189e1854176c1684161315ba1556150a147d13c9137f134012ea121e10f70fd00f020e920e2f0de30d630cd60c720c260c010b350af60a9f0a22097108d7088b080b077e070006a9062905df05a2053104b3043303cf03780290023901d5019600fc008b0000) else (0x7102fe09804001fc0fa06c01c00c005202000c8023ab1c0c3880f803f81f40e3fc0fc07c03c01820be05e02e015a0a90207101fc0fc07c03c81e00c105c027c13a090e203c81c209f04e8243880fe07e03e01e00c105782a6e9028813809800e0063880f9079033c1820af054824b8810107c83a41820b10548253880f9079033c1820a204f8264125e40cf05f02f01760b705802bc15a0a204e824b581a1c1980be057828013e09a03f81f40e206101d80838187101e407f03e81c40c806102a8140061c407c830413a099043f030e203c80fe07d03881900c205501800bc053ac43880c104f826410007f03e81b80c205f01800bc04d7403880fe051027813809203f81f40c2020e203c819e0c1056828813e09de203e41e40cd06082a013a0990487101fc0f9079030415e0a204f8266e9028813c09800f0063f81e40f006682f81780bb05b82c015e0ad051027c125f808003e81e80aa03c010007402800ce201fc0fa06102f01540780380120083880db06082a813a0998083e41e40cf05f02f01760b805b82c81620a9051028013e09d04900dfa01bb43880fe07e02000fe07d01800bc05bc08d5e0e005f028013e09a03f81f40c205a02b00ec07002000cf400bf838010007d033018007603001680abe41e40cf05f02ec1700a2050027c1320960497c83541700a004c825b880fc07c83c01920c105682a414409f04e0260125d00d5e5550e203f814409e04e01fc0fa0610107101fc0be05802bc15409e04001fc0f405e02b80e004001fe201fc0fa06102d80a804001fe046af07002f814009f04b01fc0fa06102f80ec04001dfc04001f40f405501e00e006402400edd22bf87101fc0a204f02700fe07d0308088041abc1e407d03d019807c03b01800b4054024009eb10700182aa828813c09800f0062d3832014409e024007b8187102f817007f03f01f20f307803000fe07d0388198061abc2e20fe07e03cc0fe07d03880ec06f0007d03601840aa05002480f0041fc0fa071036019408803b014f0235787102fc11e04001fc0fa056010007c03bf20f2067832417c0b705802bc1540a204c824806fc407c83c819a0c905802b414409904979033c17c0bb05802bc15a0a5051024b880f906482b41520990147f03e41e00e707003601920c005c02dc101b00c905c02dc140099043fc839419a0c9056fc83d01ce0d806482e016fdc0bb05802bc15a09f0476b107002000fe07a02d01500a003e01b8080033d00d5e1c404001fc0fa05602a013404001f00cf0235781fc0c205f02a7102000fe07c83c81e00e006783341920c0051027c13a098049024009df20de06b833c1920b704ff101fc0e003f81f40e206102e014009e020e003f81f40f406102b80f806e02000e806758871023c0fe04f02000fe07a02a008003e00e,0x1fd31f2e1ed51e4b1dc01d761d121cc61c621bfe1b8d1af61a4219b5196b18d1181d1790172c16bb164a15fe154d14d0145214081322129511c7113a10a3105a0fb50f1b0e5c0df80d440cc70c2d0b930b6e0b220ad60a150995092508c3082907850707068a063305a90553051704c1046b03d1033702eb020501af0124009a0000))) else (if page < 21 then (0xeac6362e887101e00ae05602000fe07d0185540e204d825c11e03f80bc04001f00c8013ab07102fc17c07c83c81c20c004f024812208003f81f40e80710200073880fe07e03c81e00e106e035018009f049024409804000e7102fc12e04001fc0fa07101780a801d97cbf45d109403601700a004c82440e20380130056ec15e0ad05202441192e03881b807c03701780a8053c4079030017009c048813008002c01400700317483880f9079038413e092048807003174814409c0480070021c40bf82b815009e04e02400fe05701c008002c010ae054027812003701380780217e8ba212805602a006e0300130022e8871026c0f807903c015c0a803f81f40ae016c680ae05400dc04fd58e0617c07801fc0fa06f01de362e882b8150037013eb032e87102f811808003e41e20cf04001fc0fa02000e806402dc20cd05e028013a094048f030bf05f01e408003f81f40e205e01f00ef581a1c2f80bc050027412208003f81f4076015e203e41c20c10488103ab1c0c2f807f03e81c40de03bf0066030013007d0368100031c406002601260400107101e40e104f8274124091f206e03581760a004e8248119a2438817f070830014009e04e824410007f03e81c408001e00df4135815f838817f07c83c81c209904882000fe07d0200083880f206b03501820b104f8264124091bf84041c00c105702b013c08003e81e80f006001d807b880fe07c83d01e40f10708358132091d805b8280132091043ff03e41e20e106c035819c0a004f0247c81c20dd06b0334125c40bf827010007d038813404001de203e41e40e104c824008001e0085d00510248120010c680ae05600ec057d58e061c407c03c00fe07de203f81f80f8070030413209102065e060028812004000857e0480043880f304001fc0fa05a0105d00e205f02380cf04c824812207f03e818404001ddb41c407982000fe07d0200083880f9079838413e09d048f1023c0f9079838418009904001fc0fa0400107100fe07d0100046f811c04001f40b603b01000778817e07983c018208003f81f40c005b0200080033c40bf05f01e60f006082000fe07d030016c080018e205fc1e60f006082000fe07d030016c08001e00e5e00fe07d03c818406e019ed46ed0e205f82f80f207802000fe07d02e7102fa07403281840b805501e0066f80f207802b013807f03e81d00e006a03301840b405601df101e40f106082b41520a10490243880f807903c41800b005481e008002cc681c407883b815402e01479038013809203501980c806000e78033015807d03981c00db0007f03d01c40ce03e01b80c0052008,0x1dc81d3b1cae1bc61b071a8919e219991935189d181d17d1172c16c9165615bc157d151714cb13fd13a7131a1280123611d0116d112310cc10690f9b0eda0e5c0daa0d2c0ce30c660c1d0bac0b3b0afc0abd0a6409f309a70982092b0884081e07c7072f06f2068e05e90544049f044803bb034a028b021a019c014300d3007d0000) else (if page < 22 then (0x38817f04001fc0fa06102b809804001deac6360e203c018209c049024410007f03e8100038018e041c4060024410007f03e81c40d805a02a01000417e03880c105c027012409103f81f40c20400160082fd030417c0bc051027012409102000b0038018ba41c4049824408002c00e0063ab1c0c38817f038819005a0290126b034397403880be04e824812207f030817ee011e08c02000fe07d03d01e00ea07103701b00cc06102e81680a803e01b808003e019d601c4077030012204e02000b8059d58c6c1c4078030417009c049024410007f03e810003c01cd601c40790300124091027010005801e00e71010007f03d01b80ce06102b8067880ee06002440e604e02000b805118032013006e02c012808804001900a004802000d00571010007f03e81c40ca05a02a01000580220100074033d58e061c404001fc0fa07103201780b4054016008003a019eac7030e202000fe07d03a01c40c805a02a00b004001d00cf5638187102fe0f9079030013809904902440e206402000b805a02400e7101f20f205782a4132092048e880e203e41e40c004c82440fe07d03881b80c20400160080039c407f03f01f20f407903c01c00c004c024812204001700a0031c405f02c015e0ad04f02000fe07a02f015c07002000ff101f20f20730300130092048810005c02800c7101e40e60668300130091046010005802800c75638185f010007f03e81d00e206601deb00e20378180099049024409c04000f6b00e2037013c09904902440fe07d038818409804001600800399783880dc06682b41320920488100039d58cbc1c407802e013009104001fc0fa0610200088040018e205fc10007f03d01c40dc06702b80a7880c10568264122040e202000fe07d0300168041ab83880dc049024409801c00c7101e20de06b033c1900af048813bc41dc0cf05d82bc14c091eac7030e202000fe07d03681900bc04101075638187102820f004001fc0fa074e203e01e008003f81f40bc05a02a0104041c407c02000fe07d03901b40c805e02d0150082020c6c5d1076033417609101700b31b07101e009e04902440fe07d03981bc0da04c00f7c83c81e20e106e027c124091e203c013009103f81cc0de04e0160063811a1c19c07f02f8153ab071025c0f2078038013e09d04802000fe07d030010004a010e204b81e40e006082c415a09f04e82400fe0710300043ab18d8ba21c4078030416209104001fc0fbc407883b01b80ad04e824411801ce203c81a809f04e8248123c4078038018209e04881fc0fa0600200078031f20f206d035016e0a004c8250125d58e0608003f81f40e8071033011007602d0148093880fe07e03e41e40e0060027c1320910300102e9028813c09000f0042b01500a204f024004a01e0087101f20c004802000fe07d02a810004001d00cf101f00930480042e9028813009000c0043e41e40f1070833415e0a2048fc83c81e20e106f028013a092048dd10e203e41e40f106002601240650200094031d58e061c40bf04001f20f407882000fe07d03200bf841800a10488100038018,0x2306228821d4212d20861fec1f861f131e861d6c1cf91c381bab1b3a1ac91a17196518a417e316fb169715c914fd144b13b3131b129b121b114d10cd100c0f8e0f440eed0e870e160dc00d330cc00c350b900b2a0a830a2009a20956088807d6074906d8068105e9057904d2043a03ee038b02f302b6026a0207019700fd00560000) else (0x31a15f838817c09b04b02300f106802f013a09a049024411808003f81f40b405401e00e005a02a011008003e01900b004801e00ae202000fe07d030815c05a02000cf101f20c004882000fe07d02d015008002c01058010007f03e818409e04d0107030e205f01e40bc05802b411808003f81f40b804de203e418009c04882000fe07d02d0150080020c681c40bf03e41e20ec068024410007f03e819ebf07102fe08003f81f40b405602a00b404402000e8067880f9060024410007f03e81680a80400100063880f9079033413a099048df00fe07d030813407602df206b03341760a004e8248123e40d606682ec14009d0490233880f2066827c13a091e203c41800b104e024410007f03d019c08002d00e5f80e203f01f20f2078838013a0910160063880f907903c419a0ad04902474487102f80f907903c415a09204882000fe07d03a7101f20f004882000fe07d02d0150080020,0xab6091808a7080f07ab0704066c05d2051e0486042f03d80375031202c8022301960132008b0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1427 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8481 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank) i else 0x100000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000001000000000000000004010000100000000020000000100001000000024061001a0000000041000001100240582448400
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8482 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8482 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8482 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8482 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8482 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8482 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8482 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8482 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8482 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8482 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8482 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8482 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8482 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8482 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8482 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8482 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8482 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8482 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8482 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8482 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8482 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8482 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 19, refAt (1408+i.val)<8482 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1427) : refAt i<8482 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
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
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8482, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1427) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8482, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1427
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x190085c1ebc021701410085c1b0c021708a50085c154c0217054f0085c152c021705470085c049c021700d70085c01ac0217069b0085c156c021704dd0085c289c021702910085c11cc0217010b02d4c16940b53054102d4c16340b53024302d4c15140b5301c702d4c02e40b530b1f02d4c247c0b53054902d4c1a1c0b53028302d4c15340b53056102d4c15440b53057f02d4c205c0b53020902d4c249c0b5305bf02d4c043c0b530285034141696052205a58444816960abe05a582ae816960ab605a584b381696120e05a584ef81696032605a582978169603ca05a580bf8169604aa05a58371816960cae05a580a881696098a07028121c154c0487054f0121c152c048705470121c15040487058d0121c151404870b050121c15240487057502a64042e0aba010b80898042e0ab2010b80338042e157e010b82af8042e0032010b83d78042e0282010b83618042e10b2010b80938042e01ae010b834d8042e04f6010b85138042e0522010b82398042e1112010b80858090e01720243858f8090e123e024383438090e01d2024380728090e01c2024382b08090e0ade024383528090e0c9e0243840b8090e021e0243834c8090e0aa20243841c8090e0f96024383418090e0a9a024380618090e050a024382a48090e128a024382a28090e106a0243841e8090e036e024380d58242a0217055d0085c044c021705590085c019c02170abf0085c157c021700190085c1ebc021701410085c1b0c021708a50085c154c0217054f0085c152c021701270085c1a6c02170a270085c11cc021708890085c090c021702770085c02ec021709070085c2af4021705410085c205c021705450085c15240217054d0085c15d4021700cb0085c1584021705e50085c0f24021709650085c03dc0217028305574032e0d4a00cb81488032e04f600cb82ae8032e0abe00cb82828032e051e00cb83918032e0f5e00cb80a08032e024e00cb80858032e0ab600cb826e8032e022600cb82ac8032e00ce00cb855a8032e14be00cb82b78032e051200cb808a8032e0d9e00cb82878032e019605a58145816960e8a05a5813f81c320487055d0121c044c048705590121c019c04870abf0121c157c048707af0121c0504048706c30121c049c0487006b0121c1a6c04870a270121c2874048702910121c11cc048708890121c156c048707630121c1a1c048704690121c1584048701230121c259c048709070121c277c0487087d0121c14bc0487077f0121c0794048701930121c05fc048702550121c1114048706e30121c1674048706570121c090c0b75012382ae8048e10da012381418048e08e6012380898048e0ec6012382588048e114a012382a98048e0a9e012382a58048e0ab2012380338048e0522012382af8048e0a82012382a28048e0a92012382a68048e0aa2012382ba8048e102e012385578048e0d4a0123834c8048e0ade0123843d817da00330b01000cc00640247024104434006616020019855f80066144e001982ae800660226001982ac8006600ce001982ad80066106e001982a6800660aa20019858a800660d8e0019858d8006616420019859180066114a0019840b800660aa600198360800660a9e001982c4800660a8a001982a080066164a00198055800660a160019802d8006610ca00188055c22240157055f0055c156c015700c30055c2bc4015701e5031f40066157e001985138006616020019841b800660a9a0019858a800660d8e0019858d8006616420019859180066114a001982a880066102e001982a9800660a9e001982c480066164a00198292800660256001982a2800660a820019808b8006602360019859380066163e0019805c8006602460019809080066023e0019808e800660d8200198444800660b060019829e800660ab2001982378006604a600198143800660ab60019826e80066051a001982ae800660226001980338006608e6001982fe800660a6600198285800660ebe001982fa8006605160019802c800660156001982b38006604460019844a8006612020019854e800661136001983c4800660e960019822280066003e001982b8800660b5a001982d2800660b520019800c819de0e7a067782c9819de086a0677822e818920033055d000cc157c00330559000cc019c00330789000cc01840033046f000cc287400330473000cc119400330449000cc00640cef067703a6c29f40e9b074d0470c23841653068d03ad42c9e114a0b2782a982c9e0abe0b27827182c9e0ab20b27823782c9e0d8e0b27812982c9e0a9a0b27814382c9e0ab60b27826e82c9e157e0b27851382c9e143a0b2782ae82c9e02260b27803382c9e11120b2782ba82c9e02ce0b27858582c9e11360b27806182c9e001a0b2783c482c9e0e960b27829982c9e0a160b27843282c9e04aa0b27822282c9e05160b2782d382c9e0b720b27813b82c9e0e560b27812782c9e09ae0b27829c82c9e10020b2782b382c9e04e60b27811181c220b73075f02dcc14540b7300ab02dcc02440edd05258360814961112052582a2814960a82052582c1814960a7a052582af8149609c6052582ae814960226052582ac8149600ce052581488149608e6052582ad814960ffa05258588814960aea0525858581496113605258061814960a66052582858149610ca0525814281496021e052582b0814960d4e052582fb814961252052583828149601f2052582bf8149604ee0525841a8149603c6052580de8149602e605258349814960a4a05b980ef816e6035e05b980d4816e60b72066e8592c289c164b05510592c2afc164b0b230592c205c164b06c10592c2224164b05450592c1504164b05830592c14f4164b08a50592c157c164b04e30592c1564164b046f0592c1b1c164b055d0592c019c164b04730592c04c4164b01350592c04e4164b013d0592c052c164b0b110592c15d4164b01670592c0834164b0b0b0592c226c164b00c30592c0034164b07890592c1d2c164b02550592c1114164b00610592c007c1649) (ReplayFast.packedGroup 3 0x1130091c1564024700670091c2afc0247055f0091c0064024707af0091c0504024706c30091c1a6c02470a270091c156c0247012302d4c09dc0b530abd02d4c205c0b5300cb02d4c15840b5305e502d4c23040b53086502d4c2aa40b5300c302d4c25040b530b1301f24048e0216012382ae8048e0226012382ac8048e00ce0123855f8048e0abe0123800c8048e0f5e012380a08048e0d86012380938048e0d36012382828048e144e012381488048e08e6012381478048e1112012382ad8048e0ec6012383438048e0962012382b08048e024605a984b3816a6128205a98589816a6113605a984a5816a6107e05a980618254a0217055d0085c044c021705590085c019c02170abf0085c157c0217))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x123834d8048e04f6012385138048e0522012382398048e1112012382ad8048e024605a9805c816a6123e05a98343816a601d205a98072816a601c205a982b0816a60ade05a98352816a60c9e05a98087816a60c7205a983e5816a604a205a9813c816a6018605a984a2816a603ca05a980c7816a6030e05068091c042c024702570091c15740247) (ReplayFast.packedGroup 1 0x12380858048e0aba012380898048e0ab2012380338048e157e012382af8048e0032012383d78048e0282012383618048e10b2012380938048e00ea))))
def a0 : List (Nat × Nat) := [(12,0x3880f904882000fe07d02d0150080020), (85,0x1ac0d0e5d00e2027412409103f81840be022), (101,0x3ab1c0c3880f907802000fe07d0308174082020), (133,0xe203e413809104001fc0fa05a02a00b0040018), (145,0xe203e41e009104001fc0fa05a02a00b0040018), (289,0xd605d10e203e41e40f1049024409802c), (658,0x7033581a1cc681c40bf05f01e40f104e824812208003f81f40c202d), (722,0x5d00e205f02380b804e024812207f03e8184040018), (732,0x1600a802000e006f03081780b804c010006402000f), (1426,0x1a1cc681c40bf83c413a09104001fc0fa05a02a00b4040019), (1427,0x32e974038817e0b004782300f9078827412208003f81f40b405602a0130040019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b80938042e00de010b80348042e00d6010b834d8042e08d6010b82ad8042e09ba010b85138042e143a010b82398042e1112010b82b08042e0196010b840b8042e0aa2010b841f8042e0a9a010b82a48042e0a8a010b82a08042e107a010b84838042e09c2010b80b48042e0176010b84408042e088e010b843e8042e0a5e010b833e8042e0efe010b83b18042e0506010b82228042e0512010b83dd8042e0b3a010b841d8042e0b76010b82168042e0f5a010b839e8042e04e6010b802b8042e0dce010b813f81d6a0197055d0065c157c019707af0065c0504019701270065c044c019705590065c019c019706a50065c032c02170ab50085c15bc021704b10085c17e40217087b02fb401060aba004182af801060032004183d780106028200418093801060d360041855f80106144e004182ac8010600ce004182ad8010602160041858880106072e0041802080dae10ca036b806180dae06d6038381c180f16128203e481b5c2c2c06d70b1301b5401060aba00418089801060ab20041803380106157e004182af801060032004183d78010602820041836180106144e004180938010602160041858880106072e0041821b80106102e004181e28010609c60041813180106114a004182a9801060a9e004182a58010600e20041834d8010608d6004182828010608e600418147801061112004182b0801060e1a0041813b80106008203e7833d80f9e08ce03e783c680f9e07ce042982ba810a60a9a042982a4810a60a8a0429842a810a60a82042984b3810a60bde0429856c810a604960429841d810a6009e075081f3c151c07cf054301f3c157407cf055f01f3c1ebc07cf014101f3c2afc07cf0a2701f3c044c07cf047301f3c222407cf055b01f3c156407cf0b0b01f3c2c4c07cf020d01f3c259c07cf09d701f3c150407cf00c301f3c163c07cf07cb01f3c1b3c07cf010f01f3c0a1407cf08bf01f3c22b407cf004f02c540106144e004182b08010604ae004182ae80106157e004182af801060f5e0041809380106162200418239801060226004183fe801060ab200418033801060282004183618010600ee0041803a8010605220041807180106156e004183538010607ce00418061801060c7200418020810a6088604298293810a60b42042982d1810a60f4e0429821481cca0e1b055d0386c2afc0e1b055f0386c1ebc0e1b01270386c2c440e1b04730386c044c0e1b07fd0386c1d8c0e1b086d0386c119c0e1b00e301f3410de1112043782a8810de107e043782a6810de1626043782a4810de12ce043782a28150207cf0a2701f3c158407cf025701f3c157407cf011301f3c156407cf006701f3c2afc07cf055f01f3c1ebc07cf014101f3c1b0c07cf08a501f3c01dc07cf007501f3c01bc07cf069b01f3c11ac07cf029101f3c11cc07cf088901f3c156c07cf0ab701f3c17dc07cf00c101f3c030c07cf010f01f3c18e407cf069901f3c1d9407cf068301f3c110c07cf005701f3c0a1407cf05a101f3c168c07cf073301f3c10a407cf043701f3c1e9c07cf075b01f3c149c07cf026101f3c281c07cf054901f3c153407cf057501f3c15fc07cf0b0b01f3c1a4c113d03c581cb80f1604ae03c582ae80f16157e03c582af80f16003203c583d780f16024e03c5808580f16162203c5813180f16022603c582ac80f1600ce03c580a080f160d8603c5842c80f160d3603c5851380f1608e603c581e280f9e04ee03e7855e80f9e102e03e7806580f9e0ac203e7825580f9e10ca03e784b280f9e0ef603e7806180f9e140603e7858580f9a078b029101e2c2afc078b027b01e2c1574078b055f01e2c1414078b028f01e2c1c8c078b07af01e2c049c078b0b1101e2c044c078b055901e2c019c078b014101e2c1b0c078b00d701e2c1a6c078b055b01e2c1374078b0a2701e2c11cc078b088901e2c21b4078b012301e2c039c078b097301e2c252c078b010f01e2c2c2c078b07cb01e2c030c128d039782ae80e5e157e039782af80e5e0032039783d780e5e024e0397808580e5e16220397808980e5e0ab20397803380e5e02820397836180e5e114a039782a980e5e0a9e039782a580e5e0a8e039782a180e5e00d60397834d80e5e0ab60397826e80e5e144e0397844480e5e0b4a039782a080e5e0a8a039782a480e5e0a9a039782a880e5e0aea0397840b80e5e0b5a0397810680e5e0cee0397805d80e5e13e60397838680e5e0ac20397846080e5e10ca039781e280e5e0186039781cb81d3603ca074d80bf81d36032609c48386c15040e1b05470386c15740e1b055f0386c1ebc0e1b01410386c049c0e1b069b0386c15640e1b046b0386c14140e1b00670386c11cc0e1b028f0386c1c0c0e1b067b0386c119c0e1b078d0386c163c0e1b0ad90386c162c0e1b004f046141c0e0aba0703808981c0e0ab20703803381c0e05220703814181c0e0d4e0703808781c0e0d320703834181c0e0b1e0703814281c0e037a05be833bc15740cef0473033bc044c0cef07fd033bc15640cef0067033bc0a440cef086d033bc1a1c0cef0283033bc038c0cef0561033bc17dc0cef010f033bc1a640cef0683033bc163c0cef0285033bc06f40b7d05ad8352816b60aba05ad82af816b60f5e05ad8093816b6157e05ad8513816b6022605ad8091816b6017605ad8065816b60ac205ad8255816b60ef603c88091c11cc0247086d0091c1a1c024700e70091c15840add010b82ae8042e0226010b82ac8042e00ce010b855f8042e0abe010b800c8042e0f5e010b80a08042e0d86010b84528042e0aa6010b82a78042e0a96010b82a38042e024e010b834d8042e04f6010b85138042e0522010b82398042e051e010b84448042e021601238091816b6160e05ad82a2816b60a9205ad82a6816b60aa205ad840b816b60d8205ad82d4816b6017205ad848f816b60d0e05ad8074816b601c205ad82b0816b60bee05ad855b816b60d3205ad8055816b60b1e05ad848b816320b53088902d4c090c0b53057502d4c2c4c12cd) (ReplayFast.packedGroup 3 0x36b82b780dae102e036b832780dae0aa2036b841c80dae021e036b831c80dae0d32036b82a680dae0d06036b800680dae0a92036b814280dae1292036b82a280dae106a036b80b880dae107a036b80db826420217055d0085c044c021705590085c019c02170abf0085c157c021700190085c1ebc021701410085c1b0c021708a50085c154c0217054f0085c152c021701270085c1a6c021704730085c22240217010b01b5c179406d7096501b5c1a1c06d7028301b5c02ec06d7090701b5c0f2406d703bf01b5c03dc155d010b81488042e157e010b813d8042e0aba010b82af8042e0032010b82828042e051e010b83918042e0082010b80898042e0ab2010b80338042e0f5e010b80a08042e0d86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10b80338042e157e010b82af8042e0032010b83d78042e0282010b83618042e10b2010b80938042e01ae010b803a8042e0d36010b82828042e0ab6010b826e8042e04f6010b85138042e0522010b82398042e051e010b84448042e0e46010b808580dae0172036b858f80dae123e036b834380dae01d2036b807280dae01c2036b82b080dae0196) (ReplayFast.packedGroup 0 0x10b80208042e0aba010b80898042e0ab2))))
def a1 : List (Nat × Nat) := [(32,0x3880f904882000fe07d02d0150040018), (101,0x1d58e061c407c83c010007f03e8184082020), (133,0xe203e41e009c04882000fe07d02d0150058020), (145,0xe8217c07903c010007f03e817007602d), (539,0x35707101f20f204e8244098018), (724,0x3581a1c3880f907903c413a0920488130058018), (726,0x38187101f20f004e02000fe07d02d010405a020), (827,0x38198d8bf21c40bf05f01f20f2078834012208003f81f40b802d), (897,0x1d58e066362fc87102fc0f9078834012208003f81f40da02d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bf844780efe107203bf814180efe01d203bf807280efe01c203bf823380efe0f7603bf82b780efe107603bf832780efe0d3203bf847f80efe106a03bf813280efe03c609ea81b5c154406d7054d01b5c152406d7054501b5c150406d7004301b5c010406d7055d01b5c044c06d7055901b5c019c06d70abf01b5c157c06d7001901b5c1ebc06d7014101b5c1b0c06d7012701b5c01b406d7006901b5c1a6c06d7046b01b5c156c06d704dd01b5c289c06d7047301b5c0a3c06d7088901b5c20fc06d70b0b01b5c226c06d700c301b5c216c06d7000d01b5c17cc06d707cb01b5c111406d7028b01b5c169c06d705ab01b5c0dac077f067b01dfc11a4077f028901dfc1cfc077f0273038540dae0ab6036b82ac80dae0aba036b82af80dae0f5e036b80a080dae0f96036b802c80dae0226036b836780dae0a8a036b841e80dae02ca036b827180dae04ae036b809380dae01ae036b803780dae08d6036b828280dae143a036b803380dae08e6036b814180dae0946036b83dd80dae1076036b808580dae04ee036b83c880dae04ca036b80db80dae0d12036b841a80dae01ee05d28085c09ec0217063d0085c03fc0b71004380208010e0aba004380898010e0ab2004380338010e157e004382af8010e0032004383d78010e0282004383618010e114a004382a98010e0a9e004382a58010e0a8e004380938010e00ea004380378010e0d36004382358010e08e6004384448010e0bfa004380858010e04c6004385888010e06d60043802180efe095603bf825680efe0bca03bf84b280efe0d0e03bf814280efe050603bf805d80efe120e03bf81df80f16041a03c582df80f1604ca03c580de80f16039a03c5852e80f160b1603c5802e80f1614ca03c5822b80f16002e05908021c0064008700410021c042c0087036b0021c157400870abf0021c157c008707af0021c049c00870b110021c11cc008701130021c1ff4008705590021c019c008701410021c1b0c008700730021c01ac0087069b0021c11ac008705050021c2874008708890021c0f14008708170021c15440087083f0021c15340087020d0021c1524008705450021c1504008709070021c02ec008708810021c111c0087087d0021c14bc008707d50021c1dfc008702830021c038c0087004301e4c01140793044501e4c2c640793059f01e4c16d40793042b01e4c114c0793023501e4c20d40793065b01e4c233c0ee5023580de808d60b7e02358142808d6046a03c9836780f260182083881e2c289c078b056101e2c042c078b004101e2c1574078b055f01e2c0064078b07af01e2c0504078b012701e2c01d4078b006b01e2c1a6c078b0abf01e2c044c078b029101e2c11cc078b088901e2c1564078b06c101e2c0f140793090701e4c02ec0793088101e4c111c0793087d01e4c1dfc079306a701e4c001c0793062d031c40f16003203c5802080f16021603c581b580f160aba03c5855f80f160abe03c583d780f16024e03c5858880f1608e603c5808980f160ffa03c5812980f160ab203c5803380f16028203c5836180f16114a03c582a980f160a9e03c582a580f160a8e03c5803480f1608d603c5828280f16144e03c5814880f16051e03c5844480f160ab603c582a080f160a8a03c582a480f160a9a03c582a880f160aea03c5810680f160e0603c5833d80f1608ce03c583c680f160b1e03c580de80f16072e03c582fb80f16117e03c5814080f16009e03c5846480f160b1603c5848080f16115a03c5814281a0a072f055d01cbc044c072f055901cbc019c072f06c301cbc0a44072f047301cbc0a3c072f049501cbc043c072f089301cbc1a0c072f028502df40dae0aba036b808980dae0ab2036b803380dae157e036b82af80dae0f5e036b80a080dae0d86036b842c80dae024e036b803a80dae00d6036b834d80dae144e036b814880dae08e6036b844480dae0b5a036b840b80dae0aa2036b82a680dae0a92036b82a280dae0a82036b848380dae0176036b844080dae088e036b843e80dae0efe036b834380dae0246036b800380dae126a036b84b980dae0c5a06388085c1574021701130085c1564021700670085c2afc0217055f0085c0064021707af0085c0504021706c30085c2294021701270085c1a6c02170a270085c11cc0217028f0085c22240217010b01b5c0dac072f04ab01cbc1a1c072f088f01cbc02ec072f0243048340dae0216036b802080dae04a6036b82ae80dae0226036b82ac80dae00ce036b855f80dae0abe036b800c80dae0f5e036b80a080dae0d86036b845280dae0aa6036b82a780dae0a96036b809380dae01ae036b834d80dae144e036b844480dae0ac2036b81b580e5e163e0397848f80e5e05060397807480e5e01c2039781cb80f16102e03c582a880f16107203c582a680f16041203c582a480f160a8a03c582a080f16107a03c5848380f1609c203c580e380f1610fa03c582df80f16049603c582e080f1609a606da81cbc1574072f055f01cbc1ebc072f014101cbc049c072f007501cbc01ac072f069b01cbc1414072f0abf01cbc09ec072f0a2701cbc044c072f055901cbc019c072f029101cbc2224072f055b01cbc17dc072f0ab701cbc043c072f063901cbc1a64072f027901cbc1a0c072f025101cbc0a14072f038301cbc241c072f09df01cbc14bc072f01e501cbc09540c69038382a380e0e1112038382af80e0e0ab6038382a080e0e0b1a038382c780e0e038e038380f180e0e1222038380d580e0e0a3e063681b5c042c06d7028701b5c010406d7055d01b5c044c06d7055901b5c019c06d70abf01b5c157c06d7001901b5c1ebc06d7014101b5c1b0c06d708a501b5c049c06d7006901b5c01ac06d7069b01b5c11ac06d70a2701b5c287406d7029101b5c11cc06d7088901b5c156c06d7024301b5c241c06d700bb01b5c220406d7044701b5c21f406d7052f01b5c1dfc06d7076301b5c111406d704b101b5c167406d705ab01b5c16ec06d705d301b5c10b406d7069701b5c016c0e79) (ReplayFast.packedGroup 3 0xabf01b5c006406d707af01b5c050406d706c301b5c229406d7055301b5c153c06d7054b01b5c049c06d7069b01b5c289c06d7047301b5c0a3c06d7036b01dfc12ac077f05e501dfc2194077f096501dfc1a1c077f088f01dfc030c077f027701dfc2ab4077f018f01dfc2a74077f018701dfc132c0e59036b814880dae157e036b813d80dae0aba036b82af80dae0032036b828280dae051e036b839180dae0086036b827180dae0226036b82ac80dae00ce036b83d780dae0282036b836180dae10b2036b809380dae01ae036b834d80dae144e036b844480dae0ab6036b82b080dae0196036b840b80dae0aa2036b82a680dae0a92036b82a280dae107a036b80b280dae06d603bf858f80efe123e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bf834d80efe08d603bf851380efe052203bf823980efe111203bf82ad80efe048603bf859380efe0a9203bf82a280efe107a03bf848b80efe160a03bf841a80efe107e03bf849280efe120603bf834c80efe005203bf802580efe102e03bf834480efe0d1e05f681b5c157c06d7004301b5c138c06d7055d01b5c044c06d7055901b5c019c06d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3bf82ae80efe022603bf82ac80efe00ce03bf855f80efe0abe03bf800c80efe0f5e03bf80a080efe0d8603bf845280efe024e03bf806b80efe00de03bf803680efe00d2) (ReplayFast.packedGroup 0 0xefe06d603bf802180efe0082))))))
def a2 : List (Nat × Nat) := [(33,0x3880f904e024410007f03e81680a8020), (133,0x1600a8030010006f03681840bc05c026010407c03c010006402000f), (282,0xd5c1c407c83c41d80d0057824410007f03d0184082020), (437,0x7101f20f004882000fe07d02d0150058020), (449,0x18d8ba21c407c83c81e20ee049024405c02c), (459,0x3ab1abc38817e0be03e41e20d006682c010007f03e819c0c2054), (479,0x3ab07101f209104001fc0fa05a02a0130058020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4384658010e0c9a004382a98010e0a9e004382a58010e0b12004382a38010e0bfe0043826f8010e0bae004385168010e15ee004380cb8010e1022036c8020c11c40c550019813d800660aba00198089800660ab20019803380066052200198147800661112001982ad800660e420019851780066110e0019832680066106e001982a9800660a9a001982a7800660aa2001982c480066102e001984b5800660a8a001982a080066120e0019805d800661306001983e2800660daa05a4800bc2afc002f0a27000bc1574002f0113000bc1564002f0067000bc11cc002f0889000bc157c002f0019000bc11ac002f069b000bc1ebc002f0127000bc0504002f06c3000bc2294002f0553000bc153c002f054b000bc0104002f0043000bc138c002f00e1000bc2c44002f00e9000bc126c002f04ab000bc12b4002f05e5000bc2194002f0965000bc1a1c002f077b000bc0a14002f00c3000bc0a0c002f0277000bc08ac002f001700dec18fc037b018f00dec2a74037b018700dec132c0e59001781318005e0aa6001782a78005e0a96001782a38005e00ea001780378005e0bfa001782ac8005e0a82001782a28005e0a92001782a68005e0aea001781068005e0b7e001781328005e037a001780e68005e14ba001782c58005e14ca0017802e8005e08ae0017800b81642045704210115c2c2c155900e982ae803a6157e00e982af803a6003200e983d7803a6024e00e98070803a6162200e98131803a6008600e98020803a604a600e98089803a60ab200e98033803a6028200e98361803a6114a00e9806b803a600da00e98034803a60d3600e98235803a60a0a00e98513803a608e600e98147803a6111200e982ad803a601d2022b8140808ae164e022b82a4808ae06d6022b8382808ae0cf6022b8233808ae10aa022b81df808ae102e022b841f808ae1616022b8106808ae1136022b811a808ae0186022b811580f260f9603c9846482402077f046901dfc094c077f055d01dfc157c077f07af01dfc0504077f012701dfc01a4077f069b01dfc1564077f046b01dfc2afc077f0a2701dfc156c077f06c101dfc1494077f039701dfc1cfc077f078501dfc0324077f083301dfc1f2c077f0223048040e5e0abe039782ad80e5e03c60397844480e5e0ab20397812880e5e001a0397831f80e5e031e039780c380e5e02de06e281b5c03a406d7055d01b5c2afc06d7055f01b5c006406d707af01b5c049c06d700e101b5c2c4406d7004101b5c010c06d7011301b5c156406d7006701b5c050406d706c301b5c035c06d7006901b5c01b406d7028101b5c2c9c06d7054901b5c289c06d7056101b5c11cc06d707fd01b5c098c06d7025701b5c01c406d7069b01b5c287406d7088901b5c0a0c06d700e301b5c0f2406d7081701b5c20fc06d70b0b01b5c083406d7089b01b5c08d406d70b1901b5c030c06d705f301b5c007c06d7083501b5c28c406d7044501b5c012406d7059d01b5c16d406d7045101b5c109c06d7076103a940a0601d20281851380a060ac2028182ae80a06157e028182af80a060032028183d780a06024e0281807080a0616220281823980a060226028183fe80a0600860281827180a060ab20281803380a0602820281836180a06114a028182a980a060a9e028182a580a060a8e0281803b80a0608d60281828280a06051e0281844480a060ab6028182a080a060a8a028182a480a060a9a028182a880a060aea0281840b80a0602ce0281810680a060e060281833b80a060cf60281813b80a0608ce028183c680a060b1e028180de80a06072e028182fb80a06117e0281814080dae007a036b802780dae1192036b829380dae0b16036b812a80dae0ca2036b826a81caa01d30a270074c158401d3055d0074c2afc01d3055f0074c006401d307af0074c049c01d300e10074c2c4401d304730074c044c01d307fd0074c010c01d304e30074c010401d305590074c019c01d301410074c1b0c01d308590074c035c01d300750074c01c401d3006d0074c01a401d3069b0074c11ac01d30a1d0074c0a4401d308890074c032c01d308170074c154401d3083f0074c153401d301670074c2c2c01d305490074c151401d305410074c226c01d300c30074c216c01d3000d0074c17cc01d3001f0074c1b3c01d306390074c095401d304450074c018401d3059f0074c169c01d306310074c16e401d3056f0074c09dc01d3064f0074c23e401d3072b0074c03e401d307710074c093c01d30435039e403860abe00e180218038609c600e182ae80386022600e182ac8038600ce00e1855f80386003200e183d780386028200e1836180386114a00e18093803860d3600e185138038608e600e1814780386111200e181b58038601c200e982b0803a6095600e98432803a60d0e00e98447803a6018600e9813b803a6048600e9844b803a6031e00e9854e803a6030e00e9826581cb201c3036b0070c157c01c300430070c138c01c3055d0070c044c01c305590070c019c01c30abf0070c006401c307af0070c050401c306c30070c229401c305530070c153c01c3054b0070c049c01c300d70070c289c01c308890070c0efc01c30b1f0070c247c01c302830070c03a401c300e101f2c0f1407cb03c901f2c205c07cb055101f2c20e407cb054d01f2c082407cb054901f2c151407cb083d01f2c071c07cb016501f2c1b6c07cb05bf01f2c134c0b8103c982ae80f260abe03c983d780f26028203c9803a80f26157e03c9851380f26022603c9814880f26111203c982ad80f260d8203c982fb80f26156e03c9831c80f2604f203c9806180f2604a203c9831f80f2603ca03c980c780f26030e050681e2c0a3c078b055d01e2c157c078b07af01e2c049c078b088f01e2c119c078b026b01e2c151c078b014101e2c035c078b006f01e2c1a6c078b055901e2c11ac078b0abf01e2c289c078b006701e2c11cc078b088901e2c1504078b058d01e2c245c078b090301e2c163c078b090d01e2c162c078b004b01e2c09fc1175) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe182ae80386022600e182ac8038600ce00e18444803860bfa00e182af803860ab600e180218038608de00e18509803860aca00e18465803860c9a00e1840b803860aa600e182ba80386022200e184c180386002200e182a780386074e00e1802e803860a9600e182708038602d200e184628038614ba00e1811881eea008705490021c1534008705510021c1574008701130021c11cc008708890021c157c008700430070c229401c308170070c154c01c308cb0070c153c01c305650070c152c01c305890070c14c401c305470070c17fc01c304df0070c02ec15ed0043813d8010e0522004381478010e1112004382af8010e0aba004382ad8010e0ab2004380888010e00820043836a8010e0aca) (ReplayFast.packedGroup 2 0x3a60aba00e98444803a6120e00e9805d803a60f8a00e982ad803a60daa05a48070c005c01c305410070c151401c305490070c153401c305510070c038401d306a90074c1a1401d306a504b5403860a8200e182a2803860a9200e182a6803860aa200e1800b80386157e00e1813d80386144e))))
def a3 : List (Nat × Nat) := [(11,0x1c407c824410007f03e81680a8020), (12,0x1d5838817c08e03e01e009c04881fc0fa06102d0150080020), (32,0xbc03e010007d03c81840ae037), (33,0xc6a1c40be05e01f00f104e024812208003f81f40c205a02a0100058018), (112,0x5d10e205f02f0136078827012208003f81f40b40540260100058020), (116,0x5d00e205f023809c04902440fe07d0308100040018), (459,0x2e8071015e09d0488088032017), (482,0xc6c5d10e203e41e209d04001fc0fa05a0268104058020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d0071c11cc01c701130071c010c01c707fd0071c156401c700670071c2afc01c700190071c1b0c01c7028f0071c0a4401c7027b0071c005c01c7022b0071c289c01c708890071c157c01c7055b0071c158401c700e10071c03a401c705450071c150401c709070071c277c01c700bb0071c079401c707c50071c21b401c705650071c038c03bf08cb00efc22bc03bf081700efc043c03bf069900efc142c03bf053b00efc20d403bf027900efc20e403bf069300efc1a7c03bf017300efc077c046b01d30380403a60aba00e98089803a60ab200e98033803a6157e00e9800c803a60d8600e98452803a60aa600e982a7803a60a9600e982a3803a60a8600e98239803a6111200e982af803a60ab600e982c4803a6037a00e982ff803a609b600e9826f803a60bae00e98086803a60a6200e980cb803a60a1600e9805d803a601860956800cc005c00330abf000cc09ec00330a27000cc0a440033055d000cc11cc0033028f000cc04cc0033014b000cc03a400330541000cc151400330235000cc1c84003300190140c221c050305610140c0edc050300bb0343403a6029600e980a4803a6026600e98147803a6052200e9855f803a604f600e9800b803a6045600e98021803a60aba00e98089803a60ab200e98033803a6111200e98483803a601d2028184c180a061426028182b280a0612620281849b80a060a7a0b16811ac052c046b0149011ac005c046b0abf011ac09ec046b055d011ac044c046b0291011ac11cc046b028f011ac2224046b0559011ac06f4046b0041011ac284c046b0531011ac2294046b00bb011ac154c046b054f011ac152c046b0589011ac151c046b0a2d011ac150c13e501bd82a4806f60a9a01bd82a8806f6008601bd800b806f6157e01bd813d806f6052201bd8147806f6111201bd82af806f60aba01bd82ad806f60ab201bd82b2806f6119601bd8326806f6102e01bd82a9806f6164601bd82a7806f60daa01bd82a5806f60b1201bd82a3806f60bfe01bd826f806f60bae01bd8516806f60a8601bd80cb806f606be01bd84078275a008700170021c2afc0087055d0021c044c008705590021c019c008704730021c157c0087004300dec06f4046b07af011ac049c046b078f011ac1a1c046b00bb01e5406f6144e01bd8021806f6092601bd824c806f6092e01bd84ad806f60aa601bd82a7806f6002e01bd855f806f604f601bd82ae806f60ab201bd8033806f6052201bd8147806f6111201bd8115806f606d601bd8212806f60aca01bd80de808d60bca02358460808d610ca0235813c808d601860235811a80a06025e0281850980a060502034b81a580e9e12ce03a7851682b2a050302910140c1c8405030aa90140c221c15950235813d808d60aba02358089808d6052202358239808d6051e02358298808d6046a0281805d80a060e420281844380eda037b001700dec0dac037b042500dec1594037b0abf00dec0a3c037b029100dec09ec037b022b00dec0a04037b054d00dec289c037b004300dec124c037b049900dec125c037b095b00dec154c037b054f00dec152c037b054700dec150c037b04ab00dec1574037b011300dec11cc037b088900dec1564037b013300dec0524037b014b00dec06f4074f0a1301d3c14c4074f088f01d3c1634074f027701d3c02ec074f057501d3c2b1c13e50043800b8010e157e0043813d8010e144e004382ae8010e0226004382ac8010e00ce004381488010e08e6004384448010e0abe004382ad8010e0ac20043802180e9e0d8603a7842c80e9e06d603a7828280e9e0d3603a783d780e9e00d603a7809380e9e0f1e03a782b280e9e119603a7849b80e9e102e03a7832180e9e0aa203a7805d80e9e10fa03a7829780e9e0a9a03a7850880e9e0ec603a7843680e9e049603a7812a80e9e0a9203a7825880e9e050603a7855880e9e0a8a03a7813c80e9e018203a782a080e9e107a03a7841c80e9e13be03a7851280e9e038e03a780f280e9e0c6a03a780c18192206d7055d01b5c044c06d7055901b5c019c06d70abf01b5c010c06d706c301b5c229406d7055301b5c153c06d7001701b5c09ec06d7029101b5c0a3c06d7088901b5c08ac06d700e101b5c0a0406d7054d01b5c154406d7081701b5c232c06d7056501b5c043406d7050b01b5c14ec06d7027901b5c030c06d7023501b5c04bc06d70a1301b5c0d2c06d7096701b5c28b41595034b82a580d2e0a8e034b82a180d2e1112034b82af80d2e0ab6034b82a080d2e0b1a034b82a280d2e09c2034b80e380d2e0b12034b844280d2e0bfe034b826d80d2e0bae034b80cb8275a046b055d011ac044c046b0473011ac2224046b023501a5c14c4069700bb048340a060ab6028182a480a06106e028182a280a0609b60af8811ac1574046b0113011ac1564046b0067011ac1b0c046b08a5011ac154c046b054f011ac152c046b0547011ac150c046b0473011ac2224046b055f011ac156c046b0541011ac1634046b0545011ac1384046b0549011ac1624046b054d011ac17fc046b04db011ac175c046b0551011ac065c046b0817011ac232c046b0565011ac0434046b0531011ac142c046b00bb011ac030c12ad00e1814880386051e00e1839080386145e00e1844380386102e00e1841b803860aa2054c8021c005c00870abf0021c09ec008702910021c0a3c0087055f0021c1574008705590021c04cc008701410021c04c40087013d0021c05240087014b0021c1ebc008700190021c08ac008701bd0021c1504008700e10021c1514008700b90021c223c008705490021c010c046b07c5011ac11a4046b054d011ac1e0c046b0565011ac1544046b08cb040b408ae096a022b825b808ae0972022b8354808ae0d8e022b81a5808ae145a050880dec09ec037b055d00dec044c037b055900dec019c037b088900dec156c037b090700dec02ec037b07c500dec1594037b08cb00dec03a4037b098300dec205c037b055100dec1534037b054900dec20dc037b054500dec136c15f1) (ReplayFast.packedGroup 3 0xabf0074c006401d306c30074c229401d305530074c153c01d3054b0074c151c01d305430074c005c01d3027b0074c0a4401d3028f0074c222401d3055f0074c156c01d305890074c06f401d305ff0074c136c01d304df0074c175c01d30a2d0074c284c01d301970074c27cc01d3080f04eb4038e0aba00e380898038e0ab200e380338038e157e00e3800c8038e0d8600e384528038e0aa600e382a78038e0a9600e382a38038e0a8600e380218038e04c600e385138038e08e600e384448038e0abe00e382ad8038e01c600e9824c803a6092e00e98255803a60d0e00e98432803a60ef600e9805d803a6018600e98506803a6076e00e984ab803a60bfe00e9826d803a609be00e980cb8175a01c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90700efc277c03bf00bb00efc096403bf01bd00efc20dc03bf054d00efc154403bf081700efc232c03bf06c100efc159403bf058300efc043403bf0a1300efc184c03bf050b00efc190403bf02790565406f60ab601bd82af806f603ca01bd826d806f609be01bd80cb8175a01d300e30074c04bc01d3055d0074c044c01d305590074c019c01d3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x670074c2afc01d300190074c1b0c01d308a50074c0a3c01d302910074c09ec01d300170074c08ac01d30a270074c11cc01d308890074c03a403bf054500efc150403bf) (ReplayFast.packedGroup 0 0x74c038c01d3012f0074c157401d301130074c156401d3))))))
def a4 : List (Nat × Nat) := [(12,0x7102fe09c04882000fe07d02d0150080020), (33,0x38809c04882000fe07d02d0150058020), (112,0x3ab07101f00f007002440fe07d02d01580a8040), (113,0x7102f809c04882000fe07d02d0150080020), (116,0x7101e209c04882000fe07d02d0150080020), (222,0x3880f1060827c122040), (277,0x1c407f03f01f00e00498244080020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5450021c16240087054f0021c210c008702030021c211c008705470021c1634008701690021c154c008706ab0021c22240087055b0021c1564008701e50021c05c40087094d0021c1c04008701850021c13ac008701f50021c07ec008701ff0021c0a14008704fb0021c173400870acf0021c29c4155d001982a9800660d560019855f800660aba0019823980066002e0019841080066029600198513800660226001982ac8006600ce00198444800660abe001982ad8006611be0019829680066012a001982c7800661086001980f180066036e001984ce829ca002f0abf000bc289c002f055d000bc044c002f0559000bc019c002f0473000bc0a3c002f0889000bc157c002f0017000cc0064008700430070c1ebc01c301270070c050401c3078f0070c1b0c01c305650070c232c01c309310070c205c01c305510070c153401c305490070c151401c305410070c038401c704ab0071c219401c7088f0071c030c01c7083f0071c2c2c0c7d00e180708038e0aba00e380898038e0ab200e380338038e157e00e382af8038e008600e383d78038e028200e383618038e002e00e382398038e0f1e00e382b28038e119600e3840b8038e0aa200e382a68038e0a9200e382a28038e0a8200e3842c8038e024e00e380368038e00d200e382358038e003200e383598038e04ae00e385138038e143a00e381478038e111200e382ad8038e0ac600e38071803a6107a00e983fe803a6162200e9841f803a6161600e9844d803a6018600e983e5803a60d9e00e98558803a600b600e98087803a611f200e98382803a60cf600e9828b803a60e9600e98457803a604ee00e98234803a6088a00e9800f803a601f200e9855e803a60e7a00e982cf803a6086a07708071c157401c701130071c156401c700670071c1b0c01c708cb0071c205c01c705510071c153401c705490071c157c01c704e30071c095c01c702910071c222401c701650071c243c01c708350071c1a6401c700e30074c09dc01d300b90074c2a7c01d30231041f4038e119600e3840b8038e0aa200e382a68038e0a9200e382a28038e0aba00e380898038e0ab200e380338038e052200e382398038e0ab600e383b18038e10da00e382588038e050600e384578038e0f7600e383478038e0096083a8070c157401c301130070c156401c300670070c2afc01c3055f0070c010c01c307af0070c050401c306c30070c005c01c304730070c1e3c01c305650070c232c01c308170070c154401c3054d0070c152401c305450070c150401c309310070c216401c301270070c006401c30a270070c222401c30ab30070c284401c300c30070c02e401c3063f0070c2c2c107d0043800c8010e002e0043855f8010e04f6004385138010e0aba004380898010e0522004381478010e008600e180708038e110e00e3805f81c8201c3055d0070c156401c300670070c1b0c01c308a50070c154c01c3054f0070c1acc01c308370070c162401c3054d0070c151401c305510070c150401c308170070c232c01c306c10070c159401c300ab0070c04340a150043800c8010e0d660043812b8010e002e0043855f8010e04f6004385138010e0aba004380898010e0522004382398010e051e004382ac8010e0292004380a58010e01c2004383908010e008600e384438038e084a00e382b08038e106e00e3820d8038e0aca00e382498038e093200e3824b8038e095600e383438038e0a9a00e383e98038e142600e384ad8038e0ef600e3813b8038e0aea00e381be8038e16160ac88070c052c01c301490070c157c01c300190070c138c01c300170070c2afc01c3055d0070c044c01c304730070c0a3c01c308890070c156401c300bf0070c20dc01c3054d0070c154401c300e10071c205c01c708a50071c232c01c705530071c159401c7054f0071c12bc01c705310071c284c01c705890071c223c01c702770071c151401c705750071c150401c701670071c17bc12cd00e1800c80386017e00e1841b803860a9a00e180a580386029200e1809e803860d6600e1800b80386157e00e18513803860aba00e182ac8038600ce00e182af8038604e200e1808880386008200e182b280386119600e18326803860aa600e182a7803860b1200e1802280386164a00e1858880386070200e182088038603360b0e805fc157c017f04e3005fc156c017f05ff005fc136c017f019f02eb401160aca00458465801160c9a004582a9801160a9e004582af8011609c600458444801160bfa004582ac801160b12004581ff80116038e004580b2801161412004584878011607f2004585308011608da0045802e8011600220045800a801160702004581f180116030e05f08021c05240087055f0021c0064008704e30021c005c00870abf0021c09ec0087055d0021c044c008702910021c11cc0087028f0021c1564008707210021c038400870a2f0021c221c008700bf0021c01040087064d0021c20dc008705650021c10740087054d0021c1e1c00870afb0021c1544008705750021c0a0c008700e70021c24fc008701670021c0ffc008700f30021c1eec00870ac301fc40066002e0019855f8006604f600198513800660aba00198089800660ab2001980338006605220019823980066051e00198444800660abe0019802180066003200458282801160f5e0045839280116024e004580a0801160f1e004583fe801160d86004582b28011610b20045846580116126e0045840b801160c86004582a88011601760045843e801160a9a004585088011610da0045834380116008a00e382a48038e050600e385588038e0ac600e384e58038e018200e3841a8038e0e720838800cc005c00330abf000cc09ec00330a27000cc157400330113000cc156400330067000cc0a440033028f000cc006401c706c30071c038c01d3012f0074c03a403bf072100efc038403bf088700efc158403bf041f00efc106c03bf04ab00efc179403bf08c100efc11c403bf067300efc03dc03bf00dd00efc0a1415c9) (ReplayFast.packedGroup 3 0x4382878010e00b20043802a8010e008600e383fc8038e0a4e00e385378038e007e00e3812f8038e009a00e382e8817da0087055d0021c157c00870abf0021c11cc008700170021c2084008701270021c1ebc008708470021c150400870a270021c151c0087058d0021c1514008705890021c153c008705530021c1aac008701690021c0064008700c10021c210c008700e10021c163c008700f70021c080c008702790021c04840087014b0021c09bc0087027b0021c1564008700670021c0184008700430071c29dc01c70a710071c093401c7058b0071c07040b8500e18444803860abe00e182ad8038603c600e180db80386133a0a728021c15740087055f0021c0184008702550021c15040087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19800b800661042001980a5800660226001982fc800660abe00198093800660f5e001982a0800660a8a001982c4800660a9e001982a9800660d560019832680066108e001982a3800660b1a00198092800660232001985138006608f6001982b0800660ab6001984208006602d20019800c8010e0182004384218010e01c2004382c78010e01ee) (ReplayFast.packedGroup 0 0x660aba001982ac8006600ce0019855f8006608e6))))
def a5 : List (Nat × Nat) := [(11,0xe2024410007f03e81680a8020), (12,0x17443880c005c027012208003f81f40e205a02600b0040018), (34,0x38813607c03c81e20c004e82440f007602b810007c02c), (95,0x3880f10608274122040), (112,0xe203c819e0af056824812208c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4384108010e024e004383d78010e0242004380a58010e0232004385138010e08f6004382b08010e0226004384448010e0ab6004383528010e0d82004382b78010e0b06004383218010e0d6a004383fc8010e0c7e0043812a8010e00c2004380f28010e0326004380bf8010e0dc6004382db8010e0a0e004381268010e02de0043813c8010e14ee0043846f8010e012a0404800cc156c003304dd000cc2afc0033055d000cc11cc00330017000cc20840033012b000cc045c00330119000cc12cc003300b7000cc09bc0033027b000cc289c00330113000cc1564003300190021c17fc00870043004ec2c7c013b009d0074c1b1c01d3046f0074c112c01d306110074c02a401d308730074c026401d307d90074c1cfc01d300870074c094401d307770074c0f0c01d306d101ca402760a82009d82a2802760a92009d82a6802760aa2009d82ec802760aba009d82af80276157e009d823980276002e009d841080276024e009d83d780276144e009d823d802760ac2009d804e803a60ade00e98352803a6126a00e98326803a60aa600e982a7803a60a9600e98562803a615420884804ec2afc013b055d004ec11cc013b0017004ec2084013b012b004ec2c7c013b055f004ec049c013b07af004ec04a4013b0121004ec052c013b0119004ec12cc013b00b7004ec289c013b0113004ec0a3c013b0099004ec0394013b0787004ec2394013b075d004ec030c013b0485004ec1d3c013b024b004ec027401d3058d0074c03a401e702650079c06ec01e707970079c03dc1091009d82af8027609be009d82ff802760aba009d82ac8027600ce009d8239802761112009d80e1802760fce009d8435802760c82009d80cb80276135a009d84eb8027606ae009d81b4802760d7a009d8102802760a86009d83fc8027601c2009d8030802761092009d853b8027601ee009d81268027614e2009d837f8027602ba03608021c2afc0087055d0021c11cc008700170021c20840087012b0021c052c008701170021c12cc008700b70021c11ec0087027b0021c2874008701130021c1564008700670021c0a44008705fd0021c156c00870043004ec11bc013b044b004ec1844013b00a9004ec283c013b0593004ec1f64013b075f004ec1cfc013b0741004ec1144013b064b004ec10cc013b007f004ec0304013b005b004ec11d4013b0683004ec027401e7076f0079c17e401e700f102d74010e0032004382a08010e0a8a004382a48010e0a9a004382a88010e0ab60043826e8010e0aba004382af8010e157e004382398010e002e004384108010e024e004383d78010e144e0043823d8010e0ac2004380898010e111200438021803ce0c9a00f384b5803ce0aa600f382a7803ce0a9600f382a3803ce154200f3857e803ce0a8600f38442803ce10d600f3835a803ce032e09d68021c00640087055b0021c13740087055d0021c157c00870abf0021c11cc008700170021c2084008701270021c1ebc0087011d0021c289c0087047b0021c1584008705590021c1a940087056f0021c010c01e7058d0079c038c01e700c30079c03a401e702650079c072401e701bb0079c20bc01e708490079c11b401e700290079c1fd413c500e98442803a610d600e980cb80d8a01c7058d0071c151c01c7054b0071c153c01c705530071c1aac01c70abf0071c157401c704730071c208401c7012b0071c052c01c70a270071c11ec01c705610071c02dc01c701130071c156401c700670071c237c01c705330071c1d7c01c7052d0071c025401c700ff0071c25dc01c704850071c212401c708430071c269401c709f104174010e144e0043800b8010e08f6004382b08010e0d4a004382b78010e0d82004382af8010e09be004382ff8010e0ab60043826e8010e0aba0043855f8010e08e6004384108010e024e004383d78010e0242004380a58010e0232004382598010e016e004380898010e0ab2004380338010e051e004384448010e0bfa004380e18010e0fce004384358010e158a004380cb8010e0a9e004382a98010e1082004383558010e02d2004383f68010e008600e380608038e018600e384218038e06ae00e384d78038e040600e380708038e089e00e383fc8038e13a600e383bf8038e06ca00e380308038e01ee00e3853b8038e14e200e382878038e049a00e381b08038e00aa00e3837f8038e099a00e382c98038e02a600e383e18038e0862056a8021c153c008705530021c1aac008704230021c2afc0087055d0021c11cc008700170021c20840087012b0021c052c00870a270021c11ec008705610021c02dc008701130021c1564008700670021c22240087055b0021c237c008705330021c1d7c0087052d0021c02540087009b0021c0a14008700ff0021c25dc008705ed0021c1214008708430021c2114008709a50021c13dc008700e10021c0dbc0087021d0474400660a82001982a2800660ab60019826e800660aba001982af80066157e0019823980066002e0019841080066024e001983d78006602960019808b80066144e0019823d800660ac20019825980066016e00198089800660ab20019803380066108e001982c4800660a8e001982a7800660b1a001982a9800660c9a00198352800660ade0019802180066003200e382378038e089600e380548038e141e00e3839f8038e12ee00e3802d8143a0087055d0021c1564008700670021c2afc008704730021c005c008708210021c052c008701130021c289c0087047b0021c15840087055f0021c049c008707af0021c1504008705450021c16240087054f0021c154c0087064d0021c1a940087056f0021c17e4008704e10021c211c008705470021c0a440087027b0021c0a3c008707230021c156c008704dd0021c155c008701290021c04ac008700b70021c2224008709270021c0264008709a70021c1d74008708450021c09cc008704850021c2664008709510021c1d3c008705790021c13dc0087024b0021c2694008701ad0021c162c008701c10021c13340c11) (ReplayFast.packedGroup 3 0x9d82a6802760aa2009d804e803a612ce00e98526803a608de00e98225803a60c2200e98054803a6141e00e98483803a60b2600e98491803a60fb200e984e9803a60efe00e9804382b8a013b055d004ec157c013b0abf004ec11cc013b0017004ec2084013b0127004ec1ebc013b0837004ec1534013b0551004ec0464013b0113004ec0a44013b028f004ec2224013b055b004ec010c013b064d004ec25ac013b0553004ec241c013b09df004ec153c013b044f004ec1fe4013b09d3004ec0794013b0193004ec05fc013b0589004ec0954013b024b004ec1b8c013b0545004ec195c013b083d004ec0544013b04c5004ec2024013b04d1038e4010e0aba004382af8010e157e004382398010e002e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f90074c18fc01d302550074c1aec01d3017f0074c290c01d306e30074c084401d3017b0397402760aba009d82af80276157e009d823980276002e009d841080276024e009d83d780276022e009d808c802760966009d805b8027608fa009d823b8027604f6009d851380276143a009d808980276051e009d8444802760bfa009d82ac80276106e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1270074c1ebc01d308850074c068c01d305ff0074c046401d3026f0074c09ec01d30a270074c044c01d302910074c222401d3055b0074c160c01d306430074c1ad401d3) (ReplayFast.packedGroup 0 0x1d3055d0074c157c01d30abf0074c11cc01d300170074c208401d3))))))
def a6 : List (Nat × Nat) := [(12,0x2e887101f20f004e024410007f03e8168058020), (33,0x7032e807101e00c004e026412208003f81f40b4020), (78,0x5d00e203c01800b804e024410007f03e8168058020), (113,0x1c0cba21c407c830415808003f81f40e205e02d0154058020), (116,0x5d00e203e418209c04c824410007f03e8168044020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64d0079c150c01e700190079c156c01e704dd0079c052c01e701190079c289c01e7047b0079c158401e700b70079c09bc01e701130079c156401e700670079c0a4401e7028f0079c222401e709f30079c23dc01e706b50079c113c01e707f90079c274c01e7077f0079c0d9c01e706670079c095401e7024b0079c001c01e706250079c079401e708410079c091401e7020d0079c1c0c01e700e90079c210c01e701710079c144c01e707010079c061401e704eb0079c07d401e701fb0079c07fc01e702330079c170401e708fb0079c08dc01e7052b0079c07b40e3100e982ae803a608e600e98410803a6029600e9805b803a6022600e982ac803a600ce00e98148803a6051e00e982fe803a60ab600e98060803a60c7600e98494803a600aa00e9822f826da0013055d0004c157c00130abf0004c11cc001300170004c2084001301270004c1ebc001308470004c151c001305430004c222400130a270004c1504001305450004c16240013054f0004c154c0013064d0004c1b04001305850004c1aac001300190004c04ac001301170004c0464001304b30004c02dc0013027b0004c044c001305590004c071c00130b050004c2104001309030004c2c7c0013058b0004c210c0013046d0004c0824001300430004c2114001302230004c025c001300090074c112c01d306110074c02a401d308730074c1f6401d307410074c192c01d300870074c091c01d307770074c1c4c01d309570074c07cc01d301710074c191c0dfd009781118025e0412009780e38025e1112009782af8025e042a009780ad8025e0efa0097837a8025e03e6009783238025e0c92009781168025e045e04f68004c211c001305470004c150c0013055d0004c11cc0013028f0004c2224001305fd0004c157c001309f30004c23dc0013057b0004c1ad40013044f0004c274c0013077f0004c26dc00130009004bc1894012f0367004bc092c012f025b004bc0914012f0171004bc1f0c012f066f004bc05540dfd0043804b823920033055d000cc157c00330abf000cc11cc00330017000cc208400330127000cc1ebc0033011f000cc044c0033028f000cc2224003305fd000cc1564003300190021c04a4008700f30021c259c008700430074c17fc01d308850074c1fc401d300e900aec099402bb045100aec1efc02bb00e700aec0e7402bb03e900aec11b4136d004384448010e0032004380948010e01e6004384b38010e0ab60043826e8010e0aba004382af8010e157e004382398010e002e004384108010e024e004383d78010e02960043808c8010e04f6004385138010e0ab2004380338010e05220043841b8010e0086015d82a6805760c9a015d82a88057612d6015d84838057613be015d83fc8057603ca015d80c98057602fe015d812a80576138a015d8371805761372015d82bf8057602de015d846f805760a66015d804a8057601f604088094c15740253055f0094c2afc025304730094c005c025308210094c049c025307af0094c04ac025301170094c0464025304b30094c02dc0253047d0094c09bc0253027b0094c289c02530a1d0094c044c025305fd0094c156c025305590094c1b1c0253046f0094c112c025306110094c02a402530a0f0094c21cc025305930094c1f640253075f0094c1cfc025307410094c1144025304570094c11740253064b0094c01fc025300c10094c09440253000f0094c1dd4025300790094c1654025304750094c1dfc025300990094c0f0c025303950094c0ed4025301e50368403ce0a8200f382a2803ce0a9200f382a6803ce0aa200f3800c803ce0ab600f3826e803ce0aba00f382af803ce157e00f38239803ce002e00f38410803ce024e00f383d7803ce144e00f3823d803ce0ac200f3813d803ce022600f38444803ce01e601298094805760c9a015d84b5805760aa6015d82a7805760a96015d82a3805761542015d857e805760a86015d84428057610d6015d835a80576032e09d68094c289c02530abf0094c09ec025300170094c1574025304730094c20840253055f0094c049c025307af0094c0064025300f30094c17fc0253047b0094c1584025306a50094c15bc025307c10094c02740253012900aec221402bb07f100aec06ec02bb084902c5404a6157e0129800b804a6016e01298513804a608f6012982b0804a60d4a012982b7804a602a6012982ae804a608e601298410804a600320129804e804a60f8201298360804a60ab60129826e804a60abe01298093804a60f5e01298148804a60ab201298562804a60a9e012982a9804a60d5601298421804a60252015d812c80576101e015d81ac8057613e2035a8094c17fc0253055b0094c13740253055f0094c04a402bb01bb00aec27c402bb086b00aec065c06c10153813d8054e05220153804a82612025303650094c0dbc0253019703f5403ce0a8200f382a2803ce08f600f382b0803ce052200f38147803ce0ab600f38423803ce0b1200f382a3803ce0a9e00f382a9803ce0c9a00f38355803ce0d4a00f382b7803ce0f8200f382c7803ce013a00f382c5803ce037200f3856c803ce034e00f38568803ce15aa00f3810f81482013b055d004ec1564013b0067004ec052c013b0113004ec17e4013b04b3004ec11cc013b05fd004ec11b4013b0457004ec2a5c013b048702c940066157e001982ae8006608e60019800b8006610420019808b8006602320019825980066016e0019823e8006604f60019850e80066022600198147800661112001982fe800660ab20019800c80276013a00f384b3803ce0d8e00f38237803ce089600f38308803ce015200f38507803ce120e00f382c9803ce0fb200f384e9803ce0efe00f38228803ce010e0ae2804ec156c013b04dd004ec0064013b009d0079c157401e7055f0079c2afc01e704730079c005c01e708210079c049c01e707af0079c048401e705590079c019c01e708850079c2b0401e702650079c06ec01e700e90079c114c01e704550079c0fb401e703eb0079c03dc0a21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe982a9803a60d5600e98326803a6108e00e982a3803a60ab600e9826e803a6029600e9808c803a604f600e98089803a6051e00e98444803a6089e00e983fc803a613a600e98333803a604aa00e98125803a6108200e98106803a60e0600e98074805ee1086017b8094805ee02ba017b82c5805ee044a017b80e6805ee02b2017b838d805ee0b86017b8267816f202bb055d00aec11cc02bb028f00aec17f402bb055900aec11b402bb045704db404a60abe012982ad804a603ca012980bf816da01e7055d0079c157c01e70abf0079c11cc01e700170079c208401e701270079c1ebc01e708470079c151c01e700090079c163401e705410079c151401e705890079c153c01e705530079c1aac01e7) (ReplayFast.packedGroup 2 0x2f7055d00bdc11cc02f7082100bdc04ac02f7014b00bdc12cc02f7011300bdc156402f7006700bdc0a4402f705fd00bdc156c02f700c100bdc24a402f7053b00bdc22ac02f7045f00bdc01540b2500e982ae803a60abe00e98239803a6104200e98093803a60f5e00e982a0803a60a8a00e982c4803a60a9e))))
def a7 : List (Nat × Nat) := [(4,0x2e887101f20c0056827012208003f81f40b4020), (12,0x3880f9078027012208003f81f40b4020), (33,0x8003f81f40c20550268124076020), (75,0x3880f907903c419e0c90568264124091), (78,0x1d58e061c40be82000fe07d038815405a029), (116,0x7562e887101f20f1060027013209104001fc0fa06102a80b404001d), (121,0x5d10e203e418009c04c024410007f03e8168040018), (148,0x3880cf04f8268132091), (169,0xe201fc0fa071030817009e020), (174,0xe202000fa07a02a80b405201d), (189,0x1d58e061c404001fc0fa06102a813c05a020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14b0053c045c014f047b0053c1584014f04b30053c02dc014f027b0053c044c014f05590053c019c014f02910053c2224014f05fd0053c156c014f00a70074c11bc01d3044b0074c184401d300a90074c283c01d308730074c164c01d3026d0074c1f6401d3075f0074c1cfc01d307410074c226c01d308f30074c096c01d3064b0074c10cc01d3007f0074c030401d3005b0074c003c01d302470074c150401d303d70074c0f6c01d306830074c189401d305450074c092401d305890074c153c01d305530074c193401d306a50074c25dc01d3056f0074c088c01d307130074c07cc01d305030074c058c01d304c9038e4029e144e00a7800b8029e04de00a780048029e0d6600a7854e8029e0abe00a782718029e157e00a782ae8029e08e600a784108029e025600a7805b8029e111200a782ad8029e014e00e984b3803a6113600e98261803a6033600e98061803a60f6200e9854c803a60ebe00e980c5803a604e600e982f8803a6147a00e980b18140a014f055b0053c1374014f00090053c1acc014f055f0053c138c014f055d0053c2afc014f04730053c005c014f08210053c049c014f07af0053c09bc014f0a270053c2224014f05410053c1514014f05890053c153c014f00a70074c130c01d3019b0074c2c4c01d307b10074c2a6401d308410074c062c01d300430074c17c401d308450074c058c01d302150074c265c0a0500a782ae8029e0abe00a7855f8029e08e600a7800b8029e104200a780938029e0f5e00a782a08029e0a8a00a782c48029e0a9e00a782a98029e0c9a00a784238029e0ab600a7826e8029e144e00a781378029e001200a783598029e153a00a7823d8029e0ac200a782ab8029e025600a7808e8029e029600a7808d8029e096600a7805b8029e04f600a780898029e0ab200a780338029e0bfa00a781b38029e018600a7846f8029e0a6600a782858029e0ebe00a784558029e051600a7802d8029e00b200a780878029e00aa00a781398029e014a00a783a58029e0b2600a784228029e012200a7839a8029e108600a78053803a6150a00e982fb803a60af200e9807c803a6118e058e8053c156c014f04dd0053c0a44014f037b0053c2664014f09770053c03dc014f01050053c1fd415a1000982ac80026157e0009800b800260966000982ae8002608e60009841080026025e0009800c800260abe00098093800260f5e0009809580026022e0009808c80026016e0009823d8002604f6000985138002602260009814880026051e00098444800260bfa000980048029e045600a782b28029e119600a782b18029e014e00e98443803a6145a00e98390803a6037a00e984ef803a60a8200e982a2803a60a9200e982a6803a60aa200e984df803a601d200f38237803ce089600f38054803ce10e600f38411803ce0b2600f3839f803ce073200f38217803ce001e00f383bf8189201d3035f0074c1ad406d900a782b28029e119600a783268029e0aa600a782a78029e016e00a7823e8029e0aba00a782398029e051e00a784448029e0ab200a7841b8029e077600a781f88029e0b1200a782a68029e089e00a784e98029e0efe00a782a28029e0aa200a782a08029e0b0600a7829e8029e0ae200a78053803a6104600e9843c803a6085a00e9800781892014f05650053c232c014f064d0053c154c014f054f0053c1624014f05450053c1504014f03f10053c156c014f06d50053c03a407010019823880066021a0019805381db20013055d0004c157c00130abf0004c11cc001300170004c2084001301270004c1ebc001300190004c002401e702410443400260aba000982af80026157e0009823980026002e0009841080026024e000983d78002602560009808b8002602320009805b8002604f600098148800261112000982ad800260ab200098004803ce01e6015184b380546149a015182378054608960151805480546120e015184ef805460ebe0151839f805460ff2015180f28054604f2015181288054604aa06348079c002401e7055b0079c137401e7055d0079c157c01e70abf0079c11cc01e700170079c208401e701270079c1ebc01e7012b0079c052c01e701190079c289c01e701130079c156401e700670079c0a4401e7028f0079c222401e705fd0079c03a401e704510079c0e6c01e703530079c26dc01e709df0079c068c01e700550079c14ec07dd00e9805b803a60aba00e98239803a6111200e982af803a60ab600e982c1803a60c8600e9835a803a60ff200e9831f803a604aa00e980f2803a6032600e980bf803a60dc600e98283803a604f200e98365803a60ebe00e9832b803a604e600e980a881bc20013055d0004c157c00130abf0004c11cc001300170004c2084001301270004c1ebc001308470004c151c001300190004c156c001304dd0004c052c001301170004c289c0013047b0004c1584001301130004c0a3c001305fd0004c1564001305410004c1514001305890004c153c001305530004c1934001300090074c163401d3017b0074c210c01d302090074c1c0c01d300e90079c03cc034f046f00d3c112c034f00a900d3c1ac4034f074100d3c096c034f045700d3c091c034f058b00d3c0894034f01cd038d403a6003200e982ae803a60abe00e9855f803a608e600e9800b803a6104200e98093803a60f5e00e982a0803a60a8a00e982c4803a60a9e00e98513803a608f600e982b0803a60aa600e98326803a6108e00e982a3803a6001200e982c6803a602f600e98421803a6041200e98360803a60d5600e982a1803a60ab600e9826e803a60aae00e98095803a6029600e98259803a6016e00e98089803a60ab200e98033803a6111200e982fe803a601d201a783218069e034601a782c38069e018601a782858069e0ebe01a784558069e051601a780878069e00aa01a781398069e014a01a782c98069e108a01a7822f8069e02b601a783be8069e0e6a057880d1c156c034704dd00d1c22240347055f00d1c07940347019300d1c05fc1389) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4dd0071c138c01c705ff0071c1abc01c70a7f0071c152c01c7054f0071c154c01c7064d0071c1a9401c7056f0071c1edc01c700e30074c1f0401d3009d01b74038e144e00e3800b8038e08f600e382b08038e001200e382ae8038e0abe00e3855f8038e08e600e384108038e024e00e383d78038e014e00e3805f8038e110600e380e18038e04ca00e382ad8038e09ba00e382718038e0bfe00e383578038e14fe00e382a58038e0a9e00e382a98038e0c9a00e383528038e0ade00e381378038e0d6600e3854e8038e01c600e9806180d8a014f0a270053c005c014f026f0053c0024014f06b30053c2a74014f055d0053c157c014f0abf0053c11cc014f08210053c049c014f07af0053c04ac014f) (ReplayFast.packedGroup 2 0xe980cf803a60d6600e982af803a609c600e98444803a60ab600e984f2803a6098600e983d8803a6153200e98281803a6031600e980b1817c201c70a270071c005c01c7047b0071c158401c700090071c157401c7055f0071c2afc01c704730071c208401c701270071c1ebc01c700a70071c02fc01c708830071c070c01c702650071c156c01c7))))
def a8 : List (Nat × Nat) := [(4,0xe2027012208003f81f40b4020), (12,0xbc02000fe07903a01840aa037), (83,0x1c407c830012208003f81f40b4020), (113,0x17443880f904c024410007f03e8168040018), (116,0xe203e41e40d40608274132091), (209,0xe203e41e40cf04f8264124091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33815f800ce0a86003382b9800ce0176003382b0800ce0a8e003382ab800ce0a96003382a7800ce0aa600338326800ce113a00338452800ce123a00338361800ce102a0033857f800ce0266003380a5800ce04e600338050800ce0a5e003383b1800ce10da0033815a800ce003600338234800ce051200338258800ce0506003384c9800ce0eee00338125800ce011200338420800ce00e200338157800ce000e00338353800ce006606248038c265400e306d70038c15e400e3002d01564005e11120017850e8005e0012001780538005e0a82001782a28005e0a92001782a68005e0aa20017855f8005e144e001782ae8005e0226001782ac8005e00ce001782398005e051e001782af8005e0ab60017800b801c600e600718271801c60d6600718261801c6128200718071801c60f5e00718036801c600e2015180938054602820151836180546120a0151840b805460aa601518360805460a9e015182a5805460a8e015182a1805460b0a01518549805460a7e01518061805460f96015184328054600b601518087805460ac20151828b8054604aa015182228054600c20151800f805460ae6015180a78054604ee0151805c805460e56015182ba805460496015180b68054602c2015180b5805460b1a015182b5805460d4e0151822e81d52029f055d00a7c157c029f07af00a7c049c029f011300a7c11cc029f076300a7c21b4029f04b1055b4038e144e00e384448038e143a00e380048038e014e00e380398038e0d6600e382af8038e0ab600e384a08038e098600e382718038e09ba00e3855f8038e0aba00e380898038e0ab200e380338038e08e600e385158038e065e00e3817a8038e053e00e384238038e05c600e382a78038e0ac200e382a38038e018600e382a98038e0a8600e383268038e114a00e382c28038e022200e383618038e002a00e383078038e0a7e00e3809c8038e04aa00e380308038e003e00e382b98038e01c6014f813b8053e0172014f83958053e064e014f81258053e02da014f80b08053e02d6014f81868053e0a06014f82b58053e0302014f822e8053e0eaa014f83538053e02a2014f83ee8053e04e6014f80508053e0de6014f80a780c9202a3055d00a8c156402a3006700a8c17f402a3007b00a8c127c02a3032500a8c17ac02a30963017f4038e0aba00e380898038e0ab200e380338038e157e00e383618038e029600e380a28038e001200e385138038e0d6600e382af8038e0ab600e384a08038e143a00e381718038e002a00e384448038e145600e382a78038e0aa600e383268038e065e00e382b08038e0aae00e380618038e108e00e382a38038e098600e382718038e09ba00e380538038e052200e382398038e0cbe00e382fe8038e0ec600e384368038e0ebe00e382318038e051200e382588038e04e600e380508038e12fa00e3826c8038e064a00e384b18038e132600e3817f8038e005a00e383538038e0af200e3826981632014f06950519401ce143a00738004801ce14520073855f801ce144e007382ae801ce0226007382ac801ce00ce00738148801ce08e600738147801ce1112007382af801ce0ab6007382a0801ce0a8a007382a4801ce0a9a007382a8801ce014e0073834d801ce0f5e00738035801ce00e600e380938038e028200e383618038e120a00e3840b8038e0aa600e383608038e0a9e00e382a58038e0a8e00e382a18038e14d600e384da8038e0b0a00e3805d8038e0a5e00e3829f8038e0d0e00e383b18038e10da00e3812a8038e088a00e380308038e003600e382b98038e0ac200e382588038e156e00e3813c8038e018200e384a68038e0afe00e381268038e02ea00e380bb8038e02f200e382b48038e0b1e00e3834c8038e005e00e383a38038e094605f68053c156c014f04dd0053c2874014f00090053c28a4014f0abf0053c09ec014f0a270053c1574014f01130053c1564014f00670053c0a44014f04730053c0a3c014f08890053c197c014f055f0053c28ac014f032f0053c0bd4014f08470053c0a84014f02cd0053c153c014f05610053c151c014f00bb0053c154c014f05570053c150c014f064d0053c2274014f08a50053c26d4014f091d0053c1b0c014f08150053c2bfc014f01e50053c05fc014f01330053c052c014f02730053c0284014f025d0053c1d8c014f086d0053c0c94014f08050053c0764014f04690053c12c4014f02ff0053c2974014f02390053c1ddc014f002d0053c15e4014f00890053c1a9c014f09510053c0884014f03270053c1634014f08b503914005e00120017855f8005e143a001782ae8005e0226001782ac8005e00ce001781478005e1112001782af8005e0566001785458005e0f5e001782a18005e024e001780a08005e0a8e001783618005e120a001782a58005e0aa6054e8004c2afc0013027b0004c289c001302910004c1574001304730004c0a3c0013055f0004c156c001305590004c005c0013026f0004c02dc001304b30004c2084001301270004c045c0013012b0004c04bc001307af0004c0064001300090053c1acc014f0a9d0053c029c01c700f30071c0f8c01c708730071c1b5401c500f38443803ce017e07208071c0f8c01c703810071c030c01c704c30071c066c01c7075f0071c09cc01c700a50071c1b9401c7015b02064029e144e00a7800b8029e04de00a780048029e0d6600a7854e8029e0abe00a782718029e0aba00a7855f8029e08e600a784108029e024e00a783d78029e029600a7808b8029e08f600a782b08029e096600a7805b8029e0ab200a780338029e052200a784448029e0ab600a7826e8029e014e00e382ff8038e110600e383578038e017e00e381328038e038600e38071803ce08de00f38225803ce015200f38507803ce10e600f3839f803ce113600f3802d803ce14fe00f38341803ce0a9600f382a7803ce0aa600f38326803ce0d4a00f384bb815ba01c70a270071c005c01c7026f0071c002401c700a70071c03a401c708890071c038c12cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x73836b801ce108200738533801ce036a099e8018c1574006304730018c044c006307630018c12c4006306a50018c157c006304df0018c201c006305ff0018c156c006304dd0018c222400630a1d0018c0024006300a70018c1504006305450018c15240063054d0018c2afc00630a270018c1564006300670018c0a44006309ed0018c0654006309d90018c175c0063056f0018c21ec006301530018c17dc0063057f0018c0b4c006308b30018c0c7c006308a50018c00c415fd0033800b800ce0ab60033826e800ce00120033855f800ce04f600338513800ce143a003382ae800ce0226003382ac800ce00ce00338239800ce051e00338444800ce052e00338545800ce052a00338154800ce109e) (ReplayFast.packedGroup 2 0x7382ae801ce0ab200738033801ce0bfa00738088801ce02260073855f801ce0d860073809e801ce00ba00738099801ce0bfe00738004801ce144e0073850e801ce0522007382ad801ce00e600e384078038e011200e3812f8038e14d200e380da82b4a0113099b0163401ce050600738444801ce0ab200738161801ce0eee00738125801ce0112))))
def a9 : List (Nat × Nat) := [(4,0x71012208003f81f40b4020), (11,0x3880f906002000fe07d02d0150040018), (24,0x75638187102f80f9060827c13809904902000fe07d02e01680a8020), (25,0x7101f209c04c02000fe07d02d0150040018), (56,0x72e38183e41d80e606683241820ad04c024011806401b809c030010), (57,0xd121c407c83241820ad04f027013209204001fc0fa06d02f01680ae05101c008002c014), (68,0x3880f906482b413809904800a0038010), (83,0x2e80288120010), (121,0x1c407f03f01f00e00608274122040), (167,0xeac7030e202000fe07d02f0170082020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1130044c1564011300670044c11cc011307630044c21b4011301230044c118c011306a70044c209c011305e30158401c60aba007182af801c60ab200718089801c600ce00718444801c6143a00718004801c61516007182a1801c60a8e007182a5801c60a9e007182a9801c6114a00718513801c6157e007182ad801c609ba0071800b801c600620071844e801c610ae00718019801c6055600718307801c600c20071812a801c6052200718361801c6026a007184c0801c6049a0071800a801c6029600718326801c6057e007182b0801c60aae00718359801c609be00718239801c600e60071852f801c6057a007183c3801c6056e007180b6801c600e20089813b802260e560089826a8022609ae008982658022609d6008980448024e04e6009380508024e056a009384ca8024e1326009382ea8024e0cf20093856180ab2011300730044c0af40113055d0044c1564011300670044c1b0c011301450044c04ec011301110044c157c011304df0044c17fc0113055b0044c1374011308890044c197c0113050d0044c1f74011307d10044c09b40113009b0044c099c011302b90044c0ad4011301f50044c2654011301ff0044c07f40113070f0044c13bc0113051d0044c1734011301e10044c0ac4011301b30044c172401130a710156401c6143a00718004801c60aba00718089801c608e60071855f801c600e60071815e801c60f0e0071815b801c60ab200718033801c60d86007180a5801c60f7a007180a2801c6027a00718088801c6111200718545801c60a86007182a3801c60a96007182a7801c60aa600718326801c6144e0071815f801c60ac2007182ab801c60bfa007183af801c60ec600718436801c610f600718050801c608c600718141801c60bee0071815a801c600ba0071813e801c200e708070039c156c00e704dd0039c09040ca500338359800ce0abe0033826f800ce100e003382ff800ce143a003382ae800ce022600338239800ce1112003380c8800ce0bae0033815e800ce0f0e0033815b800ce161a00338477800ce02da00338158800ce0f8202ae8018c005c0063055b0018c1374006308890018c2874006300090018c029c006305410018c1514006305490018c1534006305510018c2afc0063027b0018c289c0063055d0018c044c006305590018c019c006302910018c00cc006300730018c00c40113064d0044c205c011305530044c0444011306c30044c153c0113054b0044c151c011305430044c29ac011308150044c204401130aff0044c028401130a930044c0974011305670044c27640113017f0044c201414b900738444801ce143a00738053801ce0a82007382a2801ce0a92007382a6801ce0aa20073813d801ce0aba00738089801ce0ab200738033801ce052200738273801ce05360073845b801ce102a00738088801ce04e600738408801ce0a46007380ca80a7200630a270018c1b04006308890018c2874006300090018c029c006305410018c1514006305490018c153400630a290018c2afc0063055d0018c044c006305590018c019c006302910018c00c400e7014b0039c1b0c00e708a50039c154c00e7054f0039c152c00e705470039c150c00e709b50039c27b400e709d90039c15fc00e7058f0039c030400e700fb0299400c600120031855f800c6144e0031850e800c60aba00318239800c60062007382b0801ce0d0e0073805d80b620063055f0018c137c006308070018c17fc0063055b0018c1374006300090018c2afc00630a270018c28740063055d0018c044c006305590018c019c006308890018c00c400e700bb0039c02e400e70a6b0039c0b4400e705430039c151c00e7054b0039c153c00e705530039c227400e708a50039c215c00e706c30039c04e400e701430039c051400e700730044c0b0c0113060f0044c024c011302730044c0284011308450044c022401c7084d0071c038c02a302d700a8c090402a3082700a8c025402a301e900a8c212402a3084300a8c09940d1500e382ae8038e08e600e382af8038e0b9e00e383408038e059600e380288038e12da02c68049c157401270a1d0049c002401270abf0049c00c4012700bb0049c289c012708890049c29ac012705430049c151c0127054b0049c153c012705530049c2274012708a50049c215c012701130049c1564012700670049c1b0c012701430049c0514012700730049c0b0c0127060f0049c007c012700150049c0a44012701350049c2604012701110049c0a64012708510049c15cc012700b90049c0b440127055f0049c137c012708070049c17fc0127055b0049c13740127028f0049c1434012707dd0049c10e40127008f0049c1894012702d30049c024c01c7084d0071c117401c700e300a8c0b5c02a3024100a8c209c02a301e900a8c212402a3026500a8c23ac11cd00e382ae8038e08e600e383fe8038e027200e382e78038e15e600e381658038e13e202c6804ac2224012b055b004ac0904012b0223045c4024e100e009382ad8024e09ba009380448024e059e0093804d8024e05ae009381208194a011305590044c0b0c011300150044c2224011300890049c267c0127025f0049c11b4012701b50534401ce0d4a007382af801ce09be00738403801ce0bfe007382ad801ce09ba00738444801ce0aba007384f6801ce032a007380bf801ce1086007382eb801ce13860073852f801ce0ade00738275801ce012a007383e8801ce031a00738244801ce0dc6007381268024a00630a270018c1b04006306a50018c156c006304dd0018c2874006300090018c28a400630abf0018c1574006301130018c1564006300670018c0a44006304730018c0a3c006308890018c1d8c0063086d0018c118c006304690018c0a24006300310039c26d400e705430039c151c00e7054b0039c153c00e705530039c227400e708a50039c247400e706c30039c051400e7075f0039c09cc00e700a10039c122c00e708450039c01cc01c7084d0071c048c01c702410071c088c0dcd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7b855f801ee0226007b82ac801ee00ce007b8444801ee143a007b8004801ee1516007b82a1801ee0a8e007b82a5801ee0a9e007b82a9801ee114a007b8361801ee0296007b8038801ee055e007b8588801ee144e007b82ad801ee09ba007b800b801ee0062007b844e801ee10ae007b8019801ee0556007b8307801ee003e007b800a801ee0522007b809a801ee1302007b8088801ee057e007b82b0801ee052a007b8359801ee109e007b82b9801ee0abe007b826f801ee100e007b82ff801ee0a1a007b83ee801ee0872007b8047801ee0c4a007b815c801ee08ba007b803d8024e0126009f815e8027e0ede009f81208027e104e009f804f802e603d200b98158802e60e2200b98132823aa0127055d0049c11cc0127014b0049c1ff4012701390049c222401270a8b0049c150c012705470049c152c0127054f0049c154c0127064d0049c0afc012705610049c2bcc012705cf0049c0ab4012709f10158401ee0aba007b8089801ee0ab2007b8033801ee0d86007b80a5801ee1112007b8545801ee0a86007b82a3801ee0a96007b82a7801ee0aa6007b82af801ee09be007b8403801ee0bfe007b82ad801ee09ba007b8147801ee00f60093804d8024e11ce0093815e8024e04ca00938120807a2011308890044c2a2c011305430044c151c0113054b0044c153c011305530044c1934011306a50044c0afc011305610044c157c011304df0044c201c011305ff0044c156c011304dd0044c15740113) (ReplayFast.packedGroup 0 0x1ee0aba))))
def a10 : List (Nat × Nat) := [(24,0x3880f904e02000fe07d02d0150040018), (25,0x7101e40d606082e013e09d04c02400fe07d0308178040018), (56,0x7101f20ad04c02000fe07d02d0150040018), (57,0x1c407c83c41820ad), (61,0x7101f209804001fc0fa05a02c0150040018), (68,0xe205f026c0f9079030413009004001fc0fa05c016806002c010), (74,0xe203e41e20d806783341920c1)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f8268800be005e004383138010e09b2004383a38010e04ca0043827e8010e01f20043833a8010e09ee004382fb8010e0f460043817f8010e08da0043822d8164a006b00c1001ac03ec0a6500338004800ce143a00338150800ce157e00338513800ce0abe003382ad800ce02a600338194800ce0a26003384a6800ce049a003380bc800ce14ee031c8018c15740063055f0018c2afc006304730018c005c006308210018c049c006307af0018c04740063014b0018c289c0063047b0018c15840063055b0018c1374006300090018c2874006302910018c2224006302b30018c2a2c006305ff0018c137c006305430018c151c0063054b0018c153c006305530018c1934006300310019c00cc006b02af001ac05ec006b02b9001ac00d4008702bd0021c0904008708270021c07a4008702b10021c0994008701cb0021c238c055900358444800d61516003582a1800d60a8e003582a5800d60a9e003582a9800d60c9a0035814b800d608f6003582b0800d60f820035804e800d60562003584f880ab20067055f0019c2874006702b30019c137c006705ff0019c0a5c006700b70019c156c006704dd0019c1574006701130019c1564006700670019c2224006700730019c0af4006701530019c00cc006b02b9001ac19c4006b09eb001ac0aac006b02b1001ac030c0a5900318444800c6143a00318004800c61516003182a1800c60a8e003182a5800c60a9e003182a9800c60c9a003182af800c60aba0031855f800c608e60031800b800c6104200318093800c60f5e00318159800c609be003182ff800c6052e00318513800c608f6003182b0800c60ab60031826e800c6022600318154800c6006200358157800d602f6003580ae800d6057200358156800d613e200358158800d60f820035815e800d60482003580e5807a20063028f0018c1574006304730018c044c006300170018c002400630a1d0018c0aa40063044f0018c274c0063024b0018c157c00630abf0018c2084006301190018c1fe4006300610018c0954006306b50018c0aac006308890018c2a2c006305430018c151c0063054b0018c153c006305530018c1934006302970018c049c006307af0018c0acc006301210018c04ac0063011d0018c04b40063014b0018c289c0063047b0018c1584006300b70018c09bc006305590018c019c006300730018c0af4006305f90018c054c006302b90018c144c006300330018c00c4006b02b7001ac010c006b0927001ac0264006b02b5001ac1d74006b09c1001ac1214006b02ad001ac2694006b09e7001ac25dc006b003503a2400ce111200338545800ce0a86003382a3800ce0a96003382a7800ce0aa600338326800ce0ab200338132800ce037e003380da800ce055a00338158800ce08da003384f1800ce005207f48018c01cc006302bd0018c157c006304df0018c17fc006302970018c156c006304dd0018c1574006305590018c019c006302910018c2224006309d50018c0ac4006300f70018c29dc00630a710018c0934006302ad0018c1c04006306d70018c1334006301d30018c17340063021f036f4005e0ab60017826e8005e11120017850e8005e0012001780538005e0a82001782a28005e0a92001782a68005e0aa20017855f8005e04f6001785138005e0aba001780898005e0ab2001780338005e08e6001781478005e0abe0017800b800c6100e00318018800ce0d6600338019801ee1282007b8434801ee033a007b8120801ee10d6007b8038801ee0112007b8049801ee00f6009f84528027e102e009f82a98027e0aea009f83528027e0a9e009f85888027e0a96009f80a58027e0a8e009f82a18027e1526009f80618027e10ca009f83c38027e0ac2056e803dc222400f70a1d003dc002400f700a7003dc150400f70545003dc152400f7054d003dc2afc00f7055d003dc044c00f70559003dc019c00f706c3003dc01ec013f014b004fc1934013f0b1102ba4024e05be0093818a8024e061e0093806181e1a011308070044c156c011304dd0044c06740113086b0044c21a4011304c30044c1acc011309db0044c27bc11e1007b82ae801ee0226007b82ac801ee00ce007b855f801ee0d86007b809c801ee08e6007b80a5801ee04ca007b8451801ee0ffa007b809d801ee026a007b8513801ee0902007b82b0801ee0012007b850e801ee0abe007b8352801ee14be007b82fb801ee0ade007b83fd801ee1586007b8340801ee1036007b833080b7200e308070038c156c00e304dd0038c067400e3086b0038c130c00e309e50038c1acc00e308890038c197c00e3055f0038c24ac00e301bf04ed400ce0062003382af800ce002e0033826f800ce100e003382ff800ce0ab60033826e800ce00120033855f800ce144e0033850e800ce0aba00338089800ce0ab200338033800ce111200338545800ce0a86003382a3800ce0a96003382a7800ce0aa60033844e800ce114a0033842b800ce0d86003380a5800ce006600718155801c600e2007b8157801ee1622007b815b801ee00f6008981398022601420089815a802260112009381208024e104e0093804a8024e03d2009381588024e05720093813281a2a011300090044c287401130abf0044c222401130a8b0044c150c011305470044c152c0113054f0044c154c011308a50044c01ec011300a10044c0ad401130a270044c005c0113055d0044c044c011305590044c019c011306c30044c04f40113014b0044c156c011304dd0044c00c40113089d0044c215c011300330044c0aac011300150044c01c4011302af0044c0224012700cf0049c09cc01270b110049c0adc0127060f0049c04e4012701110049c1934012702bf0049c1584012705570049c1acc012705ff0049c0a44012704730049c17f40127055f0049c297c012702bd0049c1a040127077b0049c039c012705cf0049c0994012700510049c118c012702890049c198c012702b10049c26f4012702ad0049c0174012709930049c1274012701af0049c17840cf1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2f50021c2224008708470021c151c008705430021c16140087053f0021c15cc00870a2b0021c153c008705530021c1934008700310021c289c0087047b0021c1584008705570021c04ac0087014b0021c046c008704b30021c02dc0087055b0021c137400870a290021c14f4008701130021c1564008700670021c17f4008709410021c0b8c008700c30021c237c0087075f0021c142c008705330021c22ac008702730021c02940087028b0021c016c0087010f0021c0154008703250021c1cd40087074b0021c164c008709630021c0244008702ff0021c0ca40087045b0021c1164008709770021c15e40087066b0021c0cb4008708c7046d400be0abe002f8270800be143a002f800b800be08fa002f8004800be0aba002f855f800be08e6002f8410800be024e002f83d7800be0542002f817a800be1112002f8423800be0a8e002f82a1800be0b0a002f829f800be0ae6002f8515800be0a9e002f82a9800be0c9a002f8018800be0242002f80a5800be0232002f8513800be08f6002f82b0800be0966002f805b800be04de002f82ad800be09ba002f8514800be0226002f82ac800be00ce002f8148800be051e002f832f800be0bfa002f8166800be136a002f8227800be0ff2002f84e9800be0efe002f812a800be00c2002f8125800be0066002f8196800be121e002f818e800be0d32002f801a800be0652002f8289800be129a002f8126800be02ea002f80bb800be0caa002f82b4800be098a) (ReplayFast.packedGroup 1 0x870a1d0021c005c0087047d0021c00240087055d0021c157c00870abf0021c11cc008708210021c049c008707af0021c0a840087))))
def a11 : List (Nat × Nat) := [(11,0x1c407c82000fe07d02d0150040018), (23,0x7101f20c0056827010007f03e8168040018), (24,0x1c407c826010007f03e8168040018), (25,0x1c40bf04b81a80c004f826813208003f81f40e205c02d0100054020), (26,0x17e04001fc0fa06102780f807602f), (33,0x3880f9060027410007f03e8168040018), (56,0x3880fc07c83c81c00c10568274132090), (68,0xe203e41e40cd0608274132090), (73,0xf006602b013c09003f81f40f406101e00b0040010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d0018c044c006308890018c157c006305590018c0504006301310018c052c006307af0018c0cbc00630a2b0018c15840063054f0018c154c0063064d0018c229400630a5f0018c1e0c00630ae70018c11a41599002f8148800be157e002f813d800be051e002f8391800be000e002f82ad800be09ba002f8444800be143a002f8004800be014e002f82a0800be0a8a002f82a4800be0a9a002f82a8800be144e002f82ae800be0ab2002f8033800be08e6002f82af800be002e002f83d7800be01ae002f8093800be0282002f84b0800be0196002f82b0800be0d0e002f805d80b62002f027b000bc2874002f055d000bc044c002f0559000bc019c002f0889000bc28ac002f02cd000bc153c002f0983000bc22940aa5000780048001e144e0007850e8001e0aba000780898001e0522000784448001e002e000780188001e000e002f8017800ce0d660033814d800ce0d6a0033814e800ce032a003384ec819fa005f002f0019c001c006700310019c15740067055f0019c2afc006704730019c005c006708210019c049c006707af0019c047c0067014b0019c09bc0067055b0019c1374006700090019c289c00670a1d0019c044c006700330021c010c00f7007b0048c130c012308690048c0674012300890048c2a64012302410048c21ac012300930048c062c012309cf0048c0cec012302650048c177c012302610048c03ac0123024b037d401ee143a007b8513801ee157e007b8004801ee0aba007b8239801ee002e007b8410801ee0296007b82af801ee024e007b83d7801ee0062007b8003801ee0066007b8021801ee005e007b8095801ee016e007b82ad801ee09ba007b8089801ee0ab2007b8033801ee0522007b804e801ee00f60091806180246101e009183af802460a160091816b8024604e6009180528024605160091812080246059e0091811181c1a00f7055f003dc137c00f705ff003dc156c00f704dd003dc0bb400f7009f003dc090400f701cb00f44010e0abe0043826f8010e0bfe004382ad8010e09ba004382ae8010e0ab2004380338010e0522004384448010e13da004380ca8010e13b2004382eb8010e06420043801a80d020067002f0019c001c006700310019c15740067055f0019c2afc006704730019c005c006708210019c049c006707af0019c047c006700b70019c09bc0067055b0019c1374006700090019c289c00670a1d0019c044c006702870019c054c006700430019c00cc00f704c3003dc067400f70089003dc2a6400f7086b003dc024c00f7018b003dc273c00f70265003dc039c00f705df003dc098400f7024b037d400ce143a0033855f800ce0012003382ae800ce08e60033800b800ce1042003380a5800ce005e00338513800ce006200338003800ce016e003380a9800ce00860033803d800ce0226003382ac800ce00ce00338148800ce0ab600338048800ce006600a184f880286013a00a1804f80286018600a18407802860a1600a181638028600aa00a1822b82742013f02c3004fc057405b9009d8164802760d6a02de803dc157400f70113003dc156400f70067003dc1f0400f7052d003dc030c05bd004381488010e1112004384f68010e13b2004381888010e0f82031e8017c001c005f00310017c005c005f026f0017c2224005f0a1d0017c0024005f00a70017c1504005f05450017c1524005f054d0017c1544005f0abf0017c09ec005f0a270017c1574005f01130017c0a3c005f00730017c01c4005f002f0021c0a6c0087094f0021c1ad400870043003dc0a7400f702a3003dc06541019002f8147800be144e002f855f800be04f6002f8004800be000e002f8018800be00e2002f8039800be0aba002f8239800be002e002f8410800be0296002f823d800be0ac2002f8444800be143a002f8053800be0a82002f82a2800be0a92002f82a6800be0226002f82ac800be00ce002f8148800be005e007b816b801ee0ade007b835a801ee0d4a007b8176801ee0c9a007b84f6801ee13b2007b82bf801ee006a03208017c0a3c005f0a270017c2afc005f027b0017c0024005f00070017c00c4005f00710017c17fc005f055d0017c157c005f04730017c005c005f08210017c049c005f07af0017c0484005f014b0017c0464005f00b70017c2874005f01130017c2224005f055b0017c1564005f01530017c00bc00f70043003dc01ec013b0033004ec06d4013b01ab004ec0244013b09a1004ec0b3c013b06b5017240246143a00918148802460aba009182ad802460ab20091817480246101e02d2803dc287400f70a29003dc14f400f7055d003dc044c00f70559003dc019c00f70473003dc222400f7055f003dc03dc00f7052d003dc030c00f70a93003dc0b0c00f709ad003dc1fe400f70061003dc29c400f7099b04254010e013608e48019c0b2c006706b50170400be0ab6002f826e800be1112002f8053800be0a82002f82a2800be0a92002f82a6800be0aba002f8089800be0ab2002f8033800be0522002f84f6800be032a002f84ec800be1086002f82bf800be10d6002f818f800be0a9e002f8132800be037e002f807b800be0a5a002f82a5800be14ba09e08003c00c4000f055d0003c157c000f0abf0003c11cc000f00170003c2084000f01270003c1ebc000f01210003c052c000f01190003c289c000f047b0003c1584000f00b70003c11f4000f026f0003c156c000f04dd0003c2874000f00090003c28a4000f01130003c1564000f00670003c0a44000f028f0003c2224000f0a2b0003c0bd4000f08470003c0a84000f054f0003c151c000f05530003c150c000f064d0003c1614000f053f0003c15cc000f00430003c0b34000f09b50003c00bc000f044f0003c1fe4000f09d30003c0c34000f077f0003c0954000f00610003c05ec000f015d0003c001c00670033003dc0ca400f702ff003dc189400f7032d003dc144c00f70225003dc253400f70915003dc093400f70655003dc0c7400f70627003dc133c00f70157003dc09940e35) (ReplayFast.packedGroup 3 0x5dc8018c001c006306c70018c094c006308890018c2874006300090018c029c006305410018c1514006305490018c1534006305510018c2afc0063027b0018c289c0063055d0018c044c006305590018c019c006302910018c11cc0063028f0018c157c006302870018c1c8c0063002f0018c00c4008706c30021c2294008708170021c154c0087054f0021c152c00870a2b0021c1ebc008700cb0021c01a40087006f0021c049c008705610021c295c008704ab0021c2594008706870021c1794008708c10021c0d0c008708fd0021c0a0c008700c90021c0404008700f70021c2624008703370021c00cc0087077b04b4400ce000a081e8018c0a1c006300090018c2afc00630a270018c28740063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1782398005e002e002f80178010e0f5e004380358010e00d2004380938010e0282004383618010e114a0043840b8010e0aa6004382a78010e0a96004382a38010e0a86004385358010e0176004383f18010e0d0e004383b18010e04aa004382b08010e029e0043813c8010e01820043831a8010e0afe004381288010e03ae0043852d8010e0452) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1781468005e11120017850e8005e0012001780538005e0a82001782a28005e0a92001782a68005e0aa20017855f8005e04f6001785138005e0aba001780898005e00ce) (ReplayFast.packedGroup 0 0x1782ad8005e0abe001780f28005e0ab2001780038005e08de001781298005e09ba))))))
def a12 : List (Nat × Nat) := [(3,0xe203e410007f03e8168040018), (11,0x7101f20c004f827010007f03e81680a8020), (24,0x7101f20c004f82000fe07d03881680a8020), (25,0x1c409404600b004901800a4040019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b826f8012e144e004b84448012e13ba004a8037c2afc00df0a270037c193400df08a50037c00bc00df048102b04012e1112004b850e8012e0012004b80538012e0a82004b82a28012e0a92004b82a68012e157e004b82bf8012e163e004b80a98012e0aea004b813b8012e02da0620800dc052c0037055f000dc005c003704df000dc201c003705ff000dc001c0037055b000dc137400370889000dc287400370009000dc029c00370541000dc2afc00370a27000dc0a440037055d000dc11cc0037002d000dc158400370031000dc1a940037001b0025c15bc009702410025c209c009700730025c07a4009702650025c072c0097004b0037c229400df05530037c153c00df054b0037c151c00df058f0037c163400df08e302c54012e0012004b855f8012e04f6004b850e8012e0aba004b80898012e0ab2004b80338012e1306004b859180b2200370abf000dc002400370007000dc00c4003706a5000dc289c0037055d000dc11cc00370a1d000dc052c0037002d000dc158400370889000dc029c00370287000dc006c0097002f0025c2294009705530025c153c0097054b0025c151c009705430025c163400970a6b0025c02ec024500318444800c6143a00318053800c60a82003182a2800c60a92003182a6800c60aa20031813d800c60aba00318089800c60ab200318033800c60c9a0031840b800c60aa6003184c1800c60a9e00318535800c60a96003182a38150a005b06870016c02ec05b1001b81318006e0aba001b80a58006e0f7a001b809b8006e0266001b800b8006e0ab2001b80038006e08de001b84448006e143a001b80048006e014e001b855f8006e08e6001b81478006e0abe001b80178006e114a001b82a98006e0a9e001b82a58006e0a8e001b82a18006e14d6001b805d8006e0cfa001b82978006e0036002d8223800b6146e002d83bb800b60d0e002d8436800b610f6002d8222800b60496002d8141800b60bee002d82ce800b60dae002d82dd800b60b16002d8001800b6005a0031806c81d6a005f055d0017c052c005f02870017c297c005f01310017c044c005f05590017c1e0c005f0ae70017c11a41599001782ac8005e000e001782378005e00120017855f8005e144e0017850e8005e0aba001780898005e00ce001781488005e08e6001784448005e0abe001782ad8005e002e002f823d800be016e002f8259800be1042002f8225800be0152002f82b0800be141e002f8093800be022e002f80a5800be0256002f840c800be0ebe002f839f800be0f5e002f813c800be0182002f8128800be00b6002f8515800be05c6002f8547800be0652002f82a7800be03ca002f8166800be0aa6002f80c3800be0c9a002f8380800be02f2002f818e800be0d32002f8350817da002f0559000bc001c002f046f000bc1b1c002f0253000bc2224002f0a1d000bc0024002f00a7000bc1504002f0545000bc1524002f054d000bc1544002f0a29000bc2afc002f027b000bc289c002f055d000bc044c002f0067000bc0a44002f055f000bc005c005f071f0017c00bc006306c30018c2294006308170018c154c006306a50018c1b040063054f0018c152c00630a2b0018c151c006307af0018c150c0063006d0018c049c006309b50018c2a4c006304e30018c030c006305f30018c219400630a570018c0954006305610018c010c006300490018c053c0063058d0018c0f14006302770018c15d40063016d0310400be0d8e002f82ae800be0ab2002f8033800be1112002f82af800be0282002f8098800be026a002f83d7800be053e002f8515800be05ea002f8423800be05c6002f82a7800be0a8e002f8061800be001a002f83c4800be0aa6002f82a1800be0e96002f800f800be114a002f82c2800be0f06002f8414800be0a7e002f8224800be0872002f82b981892002f0559000bc001c002f046f000bc1b1c002f0889000bc2874002f0009000bc029c002f0541000bc1514002f0549000bc1534002f0551000bc2afc002f0a27000bc1574002f0113000bc019c002f0473000bc157c002f055b000bc0794002f0031000bc005c005f002f0025c1b0c009708a50025c205c009705530025c1a940097054f0025c152c00970a2b0025c151c009707af0025c049c009700430025c012c00df058d0037c1ff400df0b110037c15d400df00690037c15fc00df02010037c012400df05610037c1a1c00df05e50037c219400df02770037c0a1400df02790450401260a8e004982ad8012609ba004982a0801260aba00498089801260ab2004980338012605220049823980126111200498027801260b160049811280126122a004982c7801260d3200498024822fa009f055d0027c1564009f00670027c11cc009f004f0461401a6052200698060801a61182006982b0824a20097055d0025c157c009707af0025c049c0097006f0025c044c009705590025c019c00970abf0025c1b0c009708a50025c154c0097054f0025c152c009705470025c222400970a1d0025c0024009700a70025c1504009705450025c15240097054d0025c1544009708170025c156c009701e50025c001c0097046f0025c1b1c00970a270025c0a44009704730025c098c009709170025c0f140097058f0025c15d4009706990025c00d40097079f0025c15fc00970a5d0025c162c009702010025c012c00d306890034c1a3c00d305f70034c158400d308910034c1a1c00d308650034c0a1400d302770034c09e41141004382b78010e068e05608017c005c005f00310017c1564005f00070017c11bc005f06c70017c156c005f04dd0017c2224005f0a1d0017c0024005f00a70017c2afc005f027b0017c289c005f055d0017c044c005f00670017c17f4005f055f0017c0504005f01310017c04f4005f07af0017c28ac005f08470017c0cb4005f054f0017c154c005f08a50017c263c005f01110017c2c8c005f08290017c0044005f06c50017c0174005f030d0017c091c005f007d0017c245c005f03250017c1cc414b9) (ReplayFast.packedGroup 3 0x4b80038012e0ab6004b826e8012e1112004b850e8012e0012004b80538012e0a82004b82a28012e0a92004b82a68012e0aa2004b855f8012e144e004b82ac8012e0262004b80a28012e0036004b80c38012e0322004b82eb8012e0096007b8021801ee0d4a007b840b801ee1316007b83c1801ee0146007b8127801ee0ebe007b813b81cb2009700170025c006c009701910025c052c009701450025c001c009706c70025c222400970a1d0025c0024009700a70025c1504009705450025c15240097054d0025c2afc00970a270025c15740097006f0025c154c0097054f0025c152c009705470025c012c00f7058d003dc1f0400f70b11003dc163c00f708ef02ba4012e0322004b82af8012e030e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7003dc005c00f70807003dc2b8400f705f9003dc02ec00f7046f003dc094c00f7055b003dc137400f7028d003dc0a4400f70977003dc2b7400f70adf003dc17dc00f70683003dc037c00f7087b003dc0a2c00f7005b003dc045c00f7012d003dc204c00f705dd003dc033400f7027f03a24012e0abe004b800b8012e09be004b84038012e0bfe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa1d003dc002400f700a7003dc150400f70545003dc152400f7054d003dc154400f7055d003dc044c00f70559003dc019c00f70abf003dc1b0c00f70817003dc1b0400f7) (ReplayFast.packedGroup 0 0xf70a27003dc222400f7))))))
def a13 : List (Nat × Nat) := [(11,0xe203e418008003f81f40b4020), (13,0x38817f07c827010007f03e81680a8020), (22,0x17c04e024010007d0398184078010), (23,0x3ab1c0c38817f04001fc0fa071030815c040019), (24,0x1c0838809c04801fc0fa06102d0150040019), (33,0xe820f207802400e0010), (36,0xeac70331b174438817e0a083e41e40f1049024010007f03e810407002d), (37,0x38817f07c827c10007f03e81680a8020), (39,0x1d58e061c40a082000fe07d02080e005a029), (52,0x1c0c2fc0f204001fc0fa064030813c07c03b), (55,0x1ac438817f04001fc0fa07102d0150040019), (61,0x7560e205f81f208003f81f40e205a02a00b004001d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5470037c163c00df0a5d0037c150c00df058d0037c162c00df08eb0037c00ec00df06890037c1fbc00df0a930037c115c00df081d0037c1d6400df00010037c000c00df00050037c1a3400df097f0037c26cc0b31005d82ac8017608de005d800480176157e005d850e801760aba005d8033801760bfa005d8088801761646005d80088017600ba006f8185801be005202fa8030c150400c302910030c151c00c3058f0030c163400c308e302c5400be0ab2002f8237800be1112002f850e800be0012002f8053800be0a82002f82a2800be0a92002f82a6800be0aa2002f855f800be144e002f82ae800be0226002f8033800be0522002f82fe800be0086002f817b800be054e002f8176800be0d4a002f8061800be001a002f83c4800be102e002f849d800be1046002f83a5800be003e002f83c1800be1052002f84be800be086a002f8224800be00fa002f8047800be0942002f82cb81c420037014b000dc04e400370135000dc04c40037004b000dc156400370007000dc11bc003706c7000dc094c00370889000dc287400370009000dc029c00370541000dc151400370549000dc153400370551000dc2afc00370a27000dc157400370113000dc019c00370291000dc11cc0037055f000dc01bc00370553000dc153c0037054b000dc151c00370543000dc2a4c003700c3000dc25fc0037000d000dc1e2400370585000dc1d2c00370445000dc01840037001f000dc14fc00370573000dc02740037002f000dc006c00f7058d003dc039c00f7077b003dc1a0400f70965003dc17a400f70469003dc119c00f70051003dc166c00f70435003dc14e400f70755003dc10b40ee9001b82ac8006e157e001b84448006e143a001b80048006e014e001b82a08006e0a8a001b82a48006e0a9a001b82a88006e000e001b80988006e0aba001b80338006e0096001b80378006e0aa6001b82a78006e0a96001b82a38006e0a86001b85498006e0186001b809a8006e001a001b83a58006e0f12001b800f8006e0522001b85138006e04a6001b84bf8006e0b0a001b829f8006e0d8e001b82228006e0ae6001b804e8006e0226001b82398006e0f0e001b82ba8006e0036007b800b801ee08de007b8049801ee0ac2007a804ec205c013b0823004ec1e0c013b0435004ec11240c49009380b68024e04c6009380a58024e027a0093812b8024e0aba009382398024e0bfa009382af8024e0ab2009382568024e0d0e009384b28024e00ba0093813b8024e0506009383c88024e0f66009380da8297200f70263003dc222400f70a1d003dc002400f700a7003dc150400f70545003dc152400f7054d003dc001c00f7006f003dc157400f70113003dc11cc00f70abf003dc012c00f70553003dc153c00f7054b003dc151c00f70543003dc2a4c00f700c3003dc1e1c00f70575003dc156400f7000d003dc052c00f707bd003dc04f400f70a27003dc019c00f705fd003dc157c00f70977003dc01ec0127027d0049c179c012705eb0049c173412d1007b82ae801ee0296007b83de801ee12ee007b8444801ee143a007b8004801ee0096007b8003801ee00de007b82a9801ee0a9e007b82a5801ee0a8e007b82a1801ee1526007b80a3801ee026a007b8098801ee051a007b855f801ee0226007b82ac801ee00ce007b8566801ee0bee007b806f801ee15de087a8017c2afc005f0a270017c1204005f056100174006e0096001b80038006e143a001b80048006e1452001b855f8006e144e001b82ae8006e0226001b82ac8006e00ce001b81488006e1112001b80188006e0036007b8360801ee0d86007b84da801ee114a007b82a1801ee0aa6007b82a3801ee0a9e054a8025c157c009700170025c137c009708070025c17fc009700070025c1b1c0097055b0025c1374009708890025c2874009700090025c029c009705410025c1514009705490025c1534009705510025c2afc00970a270025c1574009701130025c1564009700670025c012c00f706c3003dc229400f70817003dc154c00f706a5003dc153c00f7054b003dc151c00f70543003dc01ec01270a6b0049c19c4012701870049c0644012705d70049c010c012700910049c1634012707c10049c163c012708ef04f4402460aa6009182a7802460a96009182a2802460a92009182a6802460aba009182ac8024600ce009184448024613ba009180da802460afe0091801a8163a00f7055d003dc044c00f70559003dc019c00f70abf003dc012c00f706c3003dc229400f70553003dc153c00f7054b003dc151c00f70889003dc287400f70009003dc029c00f70541003dc151400f70549003dc153400f70551003dc205c00f706a5003dc157c00f70017003dc137c00f70807003dc17fc00f70007003dc11bc00f7055b003dc137400f70a27003dc0a4400f70473003dc17f400f700bb003dc111c00f7007b0048c010c012302410048c209c012300730048c07a40123058f0048c1634012302650048c072c0123058b0048c115c012308e30048c1584012304ab0048c164c0d0d007b8003801ee088e007b855f801ee0176007b82ae801ee0226007b82ac801ee00ce007b8025801ee0d86007b8452801ee0aa6007b82a7801ee0a96007b82a3801ee1112007b850e801ee0012007b8053801ee0a82007b82a2801ee0a92007b82a6801ee0aa2007b840b801ee0d4a007b800b801ee0d8e007b8513801ee08e6007b82af801ee050e007b80a9801ee0afe007b803d802460b1a00918073802460f8200918091802460b1e0091808c80246023e009184f8802460e76009182c58024600c20091822b8024600a20756803dc157400f70113003dc156400f70067003dc2afc00f7004b003dc1b0c00f708a5003dc222400f70a1d003dc002400f700a7003dc150400f70545003dc152400f7054d003dc02ec00f70153003dc15fc00f70553003dc153c00f7054b003dc005c00f70a27003dc157c00f70263003dc01ec012305610048c1794012302850048c03dc0123058f0048c05e40e6d) (ReplayFast.packedGroup 3 0x2f8239800be0abe002f852b800be0f9e002f8296800be12ee002f808d800be0afe002f82c7800be0e96002f84f8800be049a002f82c5800be0e6e002f82e8800be00a2058c800dc012c0037055f000dc005c003704df000dc201c003705ff000dc156400370007000dc11bc00370253000dc156c003704dd000dc0a3400370889000dc287400370009000dc029c00370541000dc151400370549000dc153400370551000dc289c0037055d000dc044c00370067000dc0a4400370473000dc04c400370135000dc04dc0037013d000dc05140037014b000dc006c005f002f002ec090400bb0827002ec01cc00bb01e9002ec099400bb01cb002ec017400df08a50037c154c00df054f0037c152c00df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f8004800be0096002f8089800be0d86002f8452800be0aa6002f82a7800be0a96002f82a3800be0a86002f8549800be0186002f8299800be050a002f82ad800be0a16002f802c800be144e002f8432800be0ac2002f8003800be001a002f8053800be0a82002f82a2800be0a92002f82a6800be0aa2002f840b800be002e002f8237800be0d8e) (ReplayFast.packedGroup 0 0xbe0aba002f82ac800be00ce002f800d800be157e002f8444800be143a))))
def a14 : List (Nat × Nat) := [(13,0x1c40bf83e410007f03e81680a8020), (23,0x1c407c82000fe07d03881680a8020), (37,0x1c407c827c10007f03e81680a8020), (48,0x3ab1c0cc6c5d10e202b81580a804001fc0fa030), (72,0xd605f90e205f81e40c105882b413e09d04001fc0fa061), (78,0x3811abcaa811803081680a8037010006401e00a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x182b980006003600018545800061046000180188000600020003859180c6a0003055f0000c137c000305ff0000c156c000304db0000c175c00030a8d0000c1574000305590000c019c000301c50000c282c000303090000c000400070003000fc19c4003f0625000fc0bcc003f001f03074006e0522001b84448006e032a001b80ce826d2002f055f000bc0054002f04df000bc156c002f04db000bc17fc002f055d000bc044c002f0473000bc2224002f0559000bc1a94002f08cb000bc010c002f0565000bc175c002f0041000bc284c002f0531000bc2294002f00bb000bc154c002f054f000bc152c002f0547000bc150c002f0a8b000bc067414d500158444800560ab20015819980056145600158020800560a9e001584528154a002300070008c222400230a1d0008c0024002300a70008c1504002305450008c15240023054d0008c154400230a290008c14f400230abf0008c289c0023055d0008c044c002305590008c019c002302910008c11cc0023028f0008c157c0023055b0008c0a1c00230011000ac1b0c002b0937000ac205c002b0565000ac27f4002b010d000ac1e3c002b0561000ac142c002b0767000ac1ebc002b032f000ac030c002b00f7000ac136c002b02ef000ac0c8c002b09f9000ac27d4002b002d000ac04bc005d0011814880046000e0011855f8004604f60011814780046050e001183908004611120011850e80046001200118053800460a82001182a2800460a92001182a6800460aa200118513800460aba00118089800460ab2001180338004608e6001182af800460ab6001180a08004602720011809e800460292001180a5800460f5e0011800b800460bfe0011826d8004600220015826f8005603d2001580f38005604ca0015800a8006e102e001b80208006e0636001b83408006e0c1e001b85918006e003602f2800ac1574002b0113000ac232c002b09fd000ac1594002b0561000ac12bc002b077b018b400460ab60011800b8004609b6001182ff8004605220011813d80046051e00118143800460e420011844480046014e001182a0800460a8a001182a4800460a9a001182a8800460abe001182ac8004609c2001180f48004603ce001184fd80046036a0011801780046102e001180208004614c60011800a800460022004b800d80bca005f05590017c232c005f09fd0017c1594005f05610017c12bc005f04710017c19cc005f00dd01824006e0ab6001b826d8006e0aba001b80898006e0522001b82398006e051e001b84fc8006e032a001b81548006e0582001b805d814c2002f0889000bc029c002f0541000bc1514002f0549000bc1534002f0551000bc0a3c002f055d000bc1564002f0333000bc0cbc002f04af000bc1a8c002f0041000bc1584002f0acd04374001e143a000780048001e14520007829e8001e157e0007813d8001e0aba000780898001e0ab2000780338001e08e6000784448001e0bfa000782ad8001e09ba000780038005e08de0017800b8006e0036002f823d800be016e002f8259800be1042002f8225800be0c22002f8054800be141e002f808b800be0296002f82c9800be1032002f839f800be0e82002f83ec800be04b6002f8228800be085e002f802d800be048e002f8325800be00fe002f83b3800be005e004b80258014600a2005d854880176135a005d817680176044e005d80e581c6a00a3004b0028c156400a3055d0028c019c00a301130028c2afc00a3001b0028c11ec00a300070028c09ec00a304730028c184400a308210028c02dc00a304b30028c283c00a3014b0028c112c00a300a90028c1f6400a3046f0028c17f400a305930028c114400a301170028c1d0400a3042f0028c192c00a3007f0028c156c00a3073f0028c016c00a307670028c00bc00a302470028c003c00a302510028c04ac00a3075f0028c030400a302790028c09b400a301190028c11dc00a3026f0028c005c00a305ff0028c1b1c00a308890028c287400a300090028c029c00a305410028c151400a305490028c153400a305510028c289c00a3055f0028c014400bb064d002ec154c00bb057f002ec153c00bb0567002ec152c00bb0987002ec151c00bb04eb002ec150c00bb058d002ec063400bb0457002ec272400bb0775002ec064400bb0079002ec29ac00bb0667023a4014608f6005182b0801460abe0051826f80146100e005182ff801460ab60051826e80146111200518053801460aba00518089801460cbe005183528014600860051812080146104e005182eb8014603d2005180c88014604ca005180e58014600c2005182a5801460a9e0051842280146108600518111801460e260051837b8014603e20051846b8014603b20051811e80146150600518165801460616005180ae80bf2009705590025c1574009700670025c044c00970abf0025c006c0097047b0025c001c0097027b0025c11cc009706110025c2084009700b70025c12cc00970a0f0025c052c0097044b0025c02a4009707d90025c11bc009705fd0025c164c009704510025c045c009707410025c10bc0097064b0025c01fc0097055b0025c1cfc0097005b0025c1d9c0097002f0025c04ac0097075f0025c0304009708190025c04640097047d0025c005c009700090025c289c00970a1d0025c0a3c009708890025c098c009700730025c0bb4009703410025c2774009702d70025c274c0097077f0025c021c15c5002f82fc800be01e2002f804c800be0b5e0474800dc157c00370017000dc137c00370807000dc17fc0037055b000dc137400370889000dc287400370009000dc029c00370541000dc151400370549000dc153400370551000dc2afc00370a27000dc157400370113000dc156400370067000dc012c0037001b0017c1b0c005f08a50017c205c005f05530017c1a94005f054f0017c152c005f05470017c150c005f0a930017c030c005f08650017c1584005f002f0028c010c00a302410028c209c00a300730028c07a400a302650028c072c00c1) (ReplayFast.packedGroup 3 0x430001c152c0007050b0001c1ebc000705470001c030c00070a2b0001c150c00070a930001c17fc000704db0001c137c000705d70001c006c000701910001c2a2c00070a6b0001c284c000700bb0001c04bc0f890001800880006143a0001800480006000e0001854680006111200018053800060a82000182a2800060a92000182a6800060aa20001851480006157e00018513800060aba00018089800060abe000182ad800060ab2000180a0800060262000180a4800060296000183d780006002a000182ff8000609b60001826f80006002e0001832680006102e00018466800060aa600018020800060a9e0001817c800060692000182a5800060bae000182a3800060a86000182c2800060a7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1d0000c0024000300a70000c1504000305450000c15240003054d0000c154400030a290000c14f400030abf0000c289c0003055d0000c044c000305590000c019c000304730000c157c0003055b0000c0044000300010001c1b0c000708a50001c24dc000708170001c154c000705650001c1a94000706c10001c153c0007010d0001c1e3c0007) (ReplayFast.packedGroup 0 0x300070000c22240003))))
def a15 : List (Nat × Nat) := [(0,0x71010007f03e81680a8020), (3,0x7101f208003f81f40b4020), (13,0x1748afe1c4060828413207f03e8184044020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2630007c1384001f00090007c09dc001f00b30007c123c001f0a790007c0ebc001f05270007c13fc001f08d30007c082c001f01690007c0984001f06570007c1fa4001f06ef0007c1bb4001f03a30007c091c001f02650007c27fc001f0a010007c04541599000982af8002609c2000981318002611120009848c80026120e00098423800260aba00098239800260ab200098382800260ec60009843d800260506000980728002608ce000982fb80026075e000980b480026155e000983dd800260746000980268200a000f055d0003c157c000f01410003c1ebc000f01350003c001c001304190004c287c06fd000782ae8001e0abe000780a08001e0f5e0007841b8001e0a9a000782a88001e0bb2000780998001e0002000780a58001e14360007848c8001e111200078003800260c9a000982c0800260aa6000982a7800260b12000982a2800260a82000984838002612b209668003c0a3c000f02910003c1574000f055f0003c0504000f07af0003c04cc000f00010003c052c000f0a1b0003c000c000f04830003c1584000f09190003c0a1c000f05590003c019c000f08890003c2944000f00070004c0024001f000f0008c256400230b130008c0f74002303fd0008c103c002300c70008c039c0cc9000f82ae8003e0abe000f80a08003e0f5e000f84238003e0a8e000f80998003e0002000f80a58003e1436000f848c8003e0f7a000f809a8003e0ab2000f80338003e08e6000f81478003e1112000f81bc8003e12ce000f81b38003e06e2000f85408003e018e000f80108003e01ce000f83a48003e0fe6000f833d8003e049a000f81ba8003e08ce000f81058003e02ce000f82e38003e15e6058a8004c24640013055d0004c052c001307bd0004c11cc0013028f0004c0d74001303a50004c039c001307c10004c19ec00130467056d4001e0aba000782af8001e0282000783d78001e108e000782a38001e0a86000784448001e0d82000782c28001e051e000781488001e0266000780008001e02960007850d8001e0006000780898001e09c2000780038002603ba000980078002602ca000982f88002606f2000981b380026150200098063800260042000983108002604ee00088007c156c001f05590007c073c001f055f0007c078c001f055d0007c0504001f07af0007c211c001f05470007c150c001f08890007c1b04001f05850007c1a94001f028f0007c0a44001f01330007c0004001f014b0007c286c001f00030007c2464001f013f0007c04dc001f01350007c1374001f02750007c11e4001f01130007c019c001f04730007c0ecc001f035d0007c23d4001f038b0007c15f4001f03a90007c14a4001f0a810007c2914001f07a90007c1bc4001f07ff0007c0084001f09810007c0eb4001f01590007c014c001f00570007c149c001f066b0007c0e8c001f00470007c11640fc9000781478001e0522000782ae8001e0abe000780a08001e0f5e000780998001e0002000780a58001e1436000780018001e026a000780038003e001e001180d080046033603788007c0004001f01350007c1574001f055f0007c0504001f07af0007c04cc001f014b0007c286c001f028f0007c0a44001f00030007c001c001f09190007c156c001f04dd0007c09d4001f08890007c197c001f000f0008c256400230b130008c2374002304c30008c28f41255000f80008003e026a000f82ae8003e0abe000f80a08003e0f5e000f80998003e0296000f850d8003e051e000f81488003e0006000f80038003e02ca000f82708003e1232000f809f8003e0ab6000f826e8003e0226000f82ac8003e00ce000f82398003e1112000f832f8003e06f2000f84b38003e0af6000f847b8003e06ce000f82a08003e018e000f83ff8003e0042000f82a28003e04a2000f80098003e0a4e000f83a48003e0b12000f821f8003e049a000f82a78003e0c32000f80048003e04ee000f80598003e1492000f83108003e1082000f811d8003e0312000f81058003e03b2000f83378003e097e06ee8004c052c001307050004c1f7c001302830004c293c001302690004c082c11790007848c8001e0ab60007826e8001e04ea000784448001e0abe000782ae8001e0766000781ae8001e0716000782948001e1502000783ff8001e147a000781288001e0c8e000784e18001e0cda000783788001e09d60007826a8001e09ae000780ac8001e0476000784b88001e14e6000783848001e09f2079a8001c211c000705470001c150c000709190001c29b400070a9501bc40006143a000182ae8000608e600018444800060bfa000182af800060ab6000182ac80006157e0001800480006145200018053800060a82000182a2800060a92000182a6800060aa20001800380006151a000180008000e08fa0003805b8000e0966000384108000e0232000380938000e022e000380978000e0f5e0003800c8000e06660003817c8000e0aca000382ff8000e09b60003826f8000e1196000383268000e0aa6000382a78000e0a96000382a38000e0a86000382c28000e0a7e000382b98000e0006000f81a48003e0bae000f800d8003e1516000f82378003e1046000f82258003e0152000f84398003e0b26000f839f8003e05e6000f82178003e001e001180c8800460c4a001183bf829aa000700070001c156400070abf0001c0004000704b30001c1574000704730001c20840007012f0001c0064000705650001c232c0007064d0001c154c0007054f0001c152c000705470001c150c0007055f0001c2874000700090001c049c000707af0001c0ccc000704df0001c156c000704db0001c17fc000702f90001c052c000701170001c02dc0007047b0001c2224000700a70001c1504000705450001c15240007054d0001c154400070a290001c09ec000701130001c019c000702910001c0a3c000702870001c17e4000707210001c079c0007001b0001c2a2c0007046f0001c112c000700a90001c283c0007073f0001c229c0007005b0001c03c40ecd) (ReplayFast.packedGroup 3 0xf809a8003e000e000f842f8003e0aba000f82af8003e0282000f83d78003e0266000f80a58003e1436000f848c8003e0f7a000f82398003e051e000f84448003e0766000f81c58003e0c86000f80cc8003e001e001181d28004601ce001183e0800460fe60011833d8004611b6001181d78004608ce001180b780046041600118579800460746001180dc81e2a001f055d0007c04cc001f00010007c052c001f0a1b0007c04d4001f085f0007c157c001f01410007c1ebc001f038b0007c0664001f02750007c2464001f05290007c120c001f05610007c1564001f046f0007c094c001f07bd0007c04fc001f01370007c0a1c001f01130007c019c001f02910007c11cc001f028f0007c2224001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e3000bc211c002f055d000bc09dc002f00b3000bc1ca4002f03d9000bc1354002f07b9000bc29cc002f0577000bc17140b1d001582ae8005608e6001582ac800560e0a0015843d80056124200158141800560bee0015836e8005604ca08028008c157c002304e30008c2a74002301870008c063c002304cb03934003e0002000f82418003e0ac2) (ReplayFast.packedGroup 0 0xbc0984002f0165000bc157c002f))))
def a16 : List (Nat × Nat) := [(0,0x38808003f81f40b4020), (1,0xe203f81f80f9079030013e0910300100038018), (3,0xe205fc1f20c004882000fe07d0388180040018), (4,0x75638187102f812806002b413809104001f40f4071032017008001c), (7,0xe061c40bf83e41e40c004e024410007f03e81c40c0020), (8,0x7101e409f04e824812208c), (10,0x3ab1c0c38817c09402f015a0aa04602000fa07a03881900b8029), (11,0x75638197e43880c0056828013c09d04881f40c805d02d810005601e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8103800f60002003d813a800f60d8e003d8294800f6106e003d82a6800f60906003d82b0800f60abe003d82ae800f60ab6003d80f2800f60032003d80cc800f610c2003d810d800f6125e003d805a800f6030a003d8375800f60232003d851c82552004705590011c002c0047046f0011c1b1c004708470011c151c004700010011c120c004705610011c1574004700670011c001c0047002b0011c044c004705f90011c09d4004704730011c22240047055f0011c156c004700170011c04640047011b0011c047c004701250011c24bc0047095d0011c00bc0047089b0011c0e2c004703dd0011c23cc004703db0011c0684004702070011c00c4004703d30011c039c004707c10011c0f54004701e30011c05cc0047003d0011c092c004701670011c057c004701630011c0f64004705030011c0914004701a90011c00fc004702610011c149c004707550011c008c0083045d0312400fe02e6003f8319800fe0dfa003f813282232007b07c1001ec0f54007b055d001ec11cc007b06ed001ec1bbc007b0265001ec06e4007b0247001ec0f3c007b0457001ec2174007b069102fb400c60abe00318271800c611120031844d800c60a82003182ae800c60ab200318033800c60056003181ed800c60226003182fc800c6002e00318092800c6108e00318241800c60ac200318148800c608e6003182ad800c602ca00318070800c60b1e0031807b800c60a5a00318341800c609220031802c800c60a4e00318130800c6007e0031800f800c60bee003181e7800c6009a05d08017c2224005f055f0017c156c005f01e50017c0064005f03b30017c104c005f01870017c063c005f080b0017c0044005f01710017c057c005f06e30017c060c0a05001982ad800660abe001980f28006609ba00198444800660cbe001982ae800660a5200198525800660332001981d880066040e00198430800660436001980b880066030a001980c1800660dd6001983708006609d6001980ed800660a360019827f8006609da0019826c8006609760019825e81bba001708370005c1534001705510005c1764001700070005c00040017047f0005c22240017055f0005c15740017055b0005c002c0033064d000cc16040033096b000cc154c0033054f000cc162400330545000cc150400330967000cc256400330943000cc241c0033089b000cc1b241345000b82ae8002e0ab2000b80338002e0226000b80038002e0bf2000b80008002e1112000b800b8002e0032000b8005800be0236002f8359800be12ba002f81b3800be12b203dc8015c03d4127100198000800660aba001982ac8006600ce00198003800660226001982fc80066002e0019808d8006612ba0019809280066023a0019808c80066108e001982a3800660ab60019826e8006608e600198147800661112001980058006611b2001981b3800660716001981ee80066113600198479800660426001980d280066016a0019800e800660f9a001982a0800660e86001982938006608c20019812780066089a001982a280066087600198372800660c4a001982c48006602b20019853a80066005603ce800bc120c002f0561000bc295c002f048d00074002e0002000b82418002e0ac2000b82ae8002e0ab2000b80338002e0226000b80038002e0bf2000b81488002e08e6000b81478002e0006000b805a8002e003a000b80078002e0232000b808e8002e024a000b83e68002e0e86000b82938002e08c2000b82328002e089a000b81258002e0876000b80168002e002e000b8005800660f3a0a4c8005c06640017043b0005c092c0017055d0005c044c001708890005c157c0017055b0005c250c001709670005c1904001708f70005c0dc4001706250005c1f040017000b000cc00f4003308db000cc0dd4003305f7000cc05bc0033020b000cc171c0031002d854a80de2002f0001000bc005c005b079d05264005e04c2001782af8005e09c20017800f8005e0aba001780898005e1112001782ad8005e1286001784b38005e0c820017847b8005e002e002d800c81892003f01c1000fc13340c1100198423800660a8e001982ae8006608e600198444800660ab2001982c58006600560019806d800660ba2001983ad8006604ca0019802680066048e0019846d8006602de0862800bc1904002f0483000bc1584002f055d000bc1564002f0067000bc044c002f05f9000bc2224002f05f7000bc25dc002f003f000bc24e4002f08db000bc038406ed000f83de8003e10f605f68003c0004000f055f0003c1574000f01330003c0504000f01350003c052c000f07af0003c286c000f00070007c217c001f000f000bc1064002f03b9000bc288407c1000f80008003e026a000f80038003e10be000f82ae8003e0abe000f80a08003e0f5e000f841b8003e0a9a000f82a88003e0bb2000f80998003e0296000f850d8003e1232000f84448003e001e001783268005e0b02001782a98005e0a9e001782c48005e0a8a001782a08005e120e001785258226a001f00010007c120c001f05610007c04d4001f00070007c217c001f055d0007c157c001f01410007c1ebc001f08470007c151c001f01330007c052c001f0a1b0007c2464001f07bd0007c0a1c001f04730007c0a3c001f08890007c1a94001f000f000bc138c002f0017000cc0064003f03dd000fc226c003f03d3000fc0684003f00e7000fc1f04003f07f3000fc19ec003f03d5000fc0f64003f0467000fc082c003f0167000fc2964003f0af3000fc1324003f058b000fc147c0b8d001982ae800661496001985858006607fa001982078006601660122800bc157c002f04e3000bc120c002f0561000bc211c002f0547000bc1574002f014b000bc1ef4002f013f000bc04dc002f0113000bc1564002f0067000bc11cc002f0889000bc0594002f0011000bc0f74002f089b000bc0684002f0541000bc1514002f0589000bc153c002f0a47000bc149c002f0261000bc005c00330705000cc005400330283000cc1eec0b15) (ReplayFast.packedGroup 3 0x2384838008e0a82002382a28008e0a92002382a68008e0afe002381038008e10c20023810d8008e030a002383758008e04ee0023851c82552001700010005c120c001705610005c1574001705590005c019c001700070005c00ac001701130005c17e40017028d0005c11fc001704790005c11cc001708890005c20dc0017054d0005c1544001705d90005c002c004706c70011c11bc004700230013c1934004f05810013c154c004f057f0013c153c004f05890013c1514004f05410013c00f4004f089b0013c031c004f095d0013c25ec004f000d0013c14cc004f0027001fc0094007f011b001fc1154007f00f1001fc286c007f07bd001fc29ec007f05b3001fc11a4007f0801001fc1e140ed5))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2382418008e0ac2002380158008e050e002382ad8008e09ba0023813a8008e08fe002381488008e08e6002381478008e111200238011800f60e46003d84af800f60aa2003d841f800f60a9a003d8585800f60a92003d8483800f60a8a05408013c03940fe5002382ad8008e0abe002380f28008e1112002382ae8008e0a52002385258008e0332) (ReplayFast.packedGroup 1 0x8e0aba002380008008e004e002382ac8008e00ce002380898008e0bf20023800b8008e0c9a))))
def a17 : List (Nat × Nat) := [(3,0x7102fe0f9060024410007f03e81c40c0020), (5,0xe203e41e40c004882000fe07d0388180080020), (7,0xeac7030be02000fe07d03881980b803b), (11,0x38185f82f80f204001fc0fa071033016c07c03b), (12,0xe203e41e40e106d030013e092048813808001c), (15,0x1780ad05502a412208c), (17,0xe205f82f816007c83c818009f049024410007f03e81c404001c), (19,0x5f010007d038816c09a03b), (21,0xbf02000fe07d038816c09e03e), (22,0xe203f81f80f9079038018009f0488180080018), (23,0xe203e41e40da060027c124091030013808001c), (24,0xe061c40bf03c81800ad04f027412409104001fc0fa07102d810007001e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa70023c1504008f05450023c1524008f054d0023c1544008f05d90023c0a1c008f055b0023c1374008f04830023c11cc008f02590023c1adc008f09b10023c0d14008f02a50023c1604008f033f0023c154c008f05610023c005c008f09ed0023c153c008f01190023c047c008f01210023c0aec008f054b0023c24bc008f02d50023c061c008f06710023c2a94008f01910023c2774008f02650023c0c4c008f0a7f0023c039c008f07510023c05e4008f024b0023c1974008f04cb0393400fe0016003f8003800fe0002003f850e800fe0aba003f8099800fe026a003f80a5800fe1436003f8013800fe007e004780208011e05aa0047819c8011e05d60047842f8011e0576004781a280222008305ff0020c28a40083055b0020c13740083055f0020c1ab4008308670020c20c40083085f0161400fe0aba003f80a5800fe004e003f809d800fe0abe003f826f800fe0bfe003f8444800fe014e003f8143800fe0ab6003f826e800fe0906003f812c800fe0d6e003f850a800fe1362003f8152800fe05aa003f819c800fe0ac2003f82a9800fe0ce2003f80c8800fe0a9e003f8132800fe1546003f8477800fe0a960a7e8005c222400170a1d0005c001c001700a70005c1504001705450005c0004001704830005c1574001701130005c1564001700670005c0cc40017032b0005c1624001708470005c15840017054f0005c151c001705530005c150c0017064d0005c002c007f05f9001fc005c007f011b001fc2574007f02e3001fc28d4007f09f7001fc2a2c007f097501664002e108e000b82a38002e0a86000b850e8002e0542000b81988002e0002000b84448002e0aba000b80998002e026a000b80a58002e1436000b80138002e059a000b81938002e12f2000b84ac8002e05c6000b842f82a2a000f055b0003c1374000f00010003c1574000f01130003c1564000f00670003c2224000f00070005c182c001708070005c294c0017000b001fc17e4007f003f0020c005c008305810020c1764008305510020c1534008305490020c1514008305410020c0104008f08850023c220c008f086b0023c259c008f07a10023c065c008f06c70023c1b24008f095d044d4010604ca004180dd8010603860824801fc1574007f0559001fc019c007f0001001fc002c007f002b001fc001c007f0807001fc294c007f09b1001fc154c007f054f001fc152c007f0483001fc182c007f0561001fc0a1c007f055b001fc1374007f0889001fc0464007f011b001fc2574007f0023001fc2a6c007f0351001fc226c007f092f001fc2a84007f088305754008e0aa6002382a78008e0a96002380008008e0906002383058008e0ac2002384038008e14a6002382ff8008e050e002382ad8008e09ba002381488008e1112002382af8008e0aba002380cb8008e0d76002384358008e04ca002380dd8008e0386002385508008e104a002382a48008e0a9a002382bf8008e13da002380b88008e12ce002384978008e15d6002380c38008e1016002380088008e0dc6002380af8008e030605028005c001c001708070005c294c001709b10005c154c0017054f0005c152c001700010005c120c0017060b0005c1584001702870005c156c001704dd0005c0a440017055d0005c04cc0017014b0005c009c00170a1b0005c008c001702590005c1aec0017000b001fc2bac007f0581001fc2c2c007f05d9041f4008e0aba002380008008e0296002380138008e026a002380038008e100e002385298008e1362002382a98008e0a9e002382a58008e0906002383058008e0ac2002382ad8008e09ba002383da8008e0abe0023826f8008e0bfe002381438008e051a002380898008e111200238011800fe1106003f8357800fe04ca003f80e1800fe1542003f8520800fe10be003f82fd800fe12ce003f85898102a0047055d0011c04cc004700010011c052c00470a1b0011c04d4004709b10011c154c0047054f0011c152c004705470011c150c004704830011c182c004705610011c201c004708890011c255c0047034d0011c217c15f9000b84d88002e0aa6000b82a78002e0a96000b82af8002e09be000b84038002e0bfe000b83058002e0522000b812c8002e032e000b835d8002e15d6000b84358002e0fd6000b83578002e1616000b81328002e0386000b81fd8002e0816000b847181002000f00010003c09d4000f055d0003c044c000f05590003c019c000f055f0003c001c001705f90005c002c004704e50011c13a4004708530011c008c007f07af001fc01ac007f006d001fc049c007f095d001fc286c007f003d001fc1804007f0581001fc1544007f054d001fc1524007f0545001fc1504007f0607001fc28840c89003d82ae800f60abe003d83d7800f6024e003d8000800f60226003d8148800f608e6003d8147800f60c5e003d8301800f6091a06ce8011c002c004706230011c154c0047054f0011c1574004705590011c019c004700010011c001c0047002b0011c044c004705f90011c0a1c004702910011c0a3c004708890011c157c004708370011c1054004704190011c288c004705890011c1534004705550011c1514004705510011c1834004705410011c26a400470023001ec225c007b061d001ec2574007b011b04d54008e1446002382aa8008e0002002382ae8008e08e6002381478008e0abe002382ad8008e0ab2002380f28008e1442002384308008e0772002380bf8008e016a002381bf8008e0c0a092e8005c1574001705590005c019c001700010005c001c0017002b0005c044c001705f90005c0a1c001702910005c0a3c001708890005c157c0017000b0011c1a6c004707af0011c01ac0047006d0011c035c004701270011c286c0047095d0011c005c0047064d0011c154c0047054f0011c152c004705470011c150c004700270011c008c007b089b001ec255c007b0541001ec1514007b0549001ec1534007b0551001ec15fc007b0575001ec1764007b0581001ec0684007b0b0f001ec08641115) (ReplayFast.packedGroup 3 0x4d802580136009a0051808d8014612ba005181758014605e20051851a801460d5a00518020801460ac2005184ba80aaa009b055d0026c1564009b00670026c044c009b05f90026c0a1c009b00010026c005c009b0a19050b4012e0bfe004b84448012e143a004b80538012e0a82004b82a28012e0a92004b82a68012e0aa2004b82ec8012e0ab6004b826e8012e0002004b823f8012e0abe004b82ae8012e0c9a004b82c08012e0aa6004b83568012e0a9e004b82a58012e0a8e004b82a18012e14d6004b85498012e0d9209a28023c1574008f05590023c019c008f00010023c00fc008f002b0023c044c008f05f90023c157c008f000b0023c137c008f05ff0023c2224008f0a1d0023c001c008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f9001fc2224007f00a7001fc1504007f0545001fc1524007f054d001fc1544007f05d9001fc005c007f064d001fc1604007f0553001fc27dc007f054f001fc29ac007f054b001fc151c0a85000b80038002e0ab6000b826e8002e0002000b82418002e143a000b82ae8002e0ab2000b80338002e0abe000b8005800fe0bfe003f801f8011e008e) (ReplayFast.packedGroup 0 0x7f055d001fc1564007f0067001fc044c007f))))
def a18 : List (Nat × Nat) := [(3,0x1c407c824410007f03e81c40c0020), (5,0x1c407c82000fe07d0388180080020), (17,0xd601c408e03e418209f04882000fe07d038813804001e), (30,0xe061c407982000fe07d0388198082020), (31,0x38817e0be03c813e09004001fc0fa071030016c038010), (32,0x1c408f03e41c20c104f02400fe05b0200080038010), (37,0x7020e205f81f20c104f024010007f03e8180080020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4670029c0a0c00a700e70029c03fc00a700fd0029c040400a7054f0029c21d400a705150029c152c00a700d10029c035400a70a1b0029c008c00a707590029c1ae400a70969044d401360aba004d82ac8013600ce004d800080136000e004d805e801360016004d829980136050a004d835f801360516004d8089801360a5a004d8239801360f0e004d80588013602a6004d813d80136050e004d82ad8013609ba004d813a801360522004d8147801361112004d82af801360e46004d836580136001e004d801480136024e004d808d801360256004d83d7801360a2a004d83af8013604da004d804d8013604e6004d83858013609fa004d827f8013609d6004d801e8013612ba004d81ea8013607b2004d81ed8013607ae004d80b98013612de004d80f78013609ee004d80fb807f2007b0a9d001ec0ec4007b03ad001ec0ebc007b01710458400a60aba002982ac800a600ce00298000800a6017a00298299800a6050a00298089800a60a5a00298058800a602a60029823f800a608f200298239800a6051e00298482800a60c3600298073800a601fe00298080800a60f2a0aec8007c02f4001f05330007c03c4001f01130007c11cc001f07870007c02c4001f028d0007c11fc001f04790007c0a3c001f02570007c0074001f07930007c2424001f05150007c24cc001f009b0007c0464001f07db0007c21dc001f07430007c10f4001f07170007c02bc0ed1000b80008002e000e000b805e8002e0162000b813d8002e050e000b82ad8002e09ba000b82418002e0522000b82ae8002e08e6000b81478002e0abe000b82ac8002e0266000b80a08002e026a000b809b8002e028a000b80a58002e1436000b83d78002e0a2a000b83af8002e0c52000b830d8002e020e000b81398002e08c6000b82338002e01ce000b80848002e007e000b82b08002e007a000b80058003e0bfe000f826f8003e001e00298326800a60aa6002982a7800a60a96002982a3800a6009a00298441800a60d5e002983db800a603860029841e800a6105a002982c7800a6005207588026c151c009b05430026c0004009b08890026c255c009b085f0026c2bd415f9000f80058003e0bfe000f82ad8003e051e000f81488003e050e000f80038003e04f6000f80008003e017a000f80588003e028a000f83af8003e04e6000f801f8003e007a000f82418003e0ac2000f828a8003e0aba000f82398003e0296000f830d8003e0212000f807f8003e01ce000f83148003e08ce000f80838003e0136000f82af8003e0282000f83d78003e0266000f850d8003e026e000f80898003e0f0e000f80a98003e09ba000f81468003e1112000f82ac8003e001e004d83608013604fa004d84018013600a2004d831f80136009a005384418014e0f6e005380e1820ba00a305590028c043c00a301350028c11fc00a304790028c157400a3055b0028c217c00a307ff0028c1da400a300570028c004c00a300ad0028c1c540fc1004d8444801360abe004d81c280136071e004d81c680136070e004d80e4801360bb605d48005c156c0017028f0005c0a44001702870005c001c0017027b0005c0004001700bd0005c02c4001701450005c1d7c001702730005c00fc001705150005c1574001704730005c052c0017061b0005c03fc001700e70005c18a4001702890005c026c0017055f0005c0504001707af0005c04cc00170a1b0005c04d4001701130005c1e1c001701530005c1374001702750005c1c8c001706cb0005c20dc0017070b0005c15340017023b0005c13ac0017000b0026c1934009b05530026c15d4009b0ae90026c2b5c009b05670026c217c009b08d101ae4002e0002000b80038002e017a000b83658002e0ab6000b81478002e0522000b81438002e04f6000b80588002e028a000b83af8002e04e6000b801f8002e04ea000b82ae8002e08e6000b80a58002e0c52000b81448002e09ba000b83918002e0e16000b811d8002e09d6000b81458002e007a000b82418002e0ac2000b828a8002e0c36000b807f8002e01ce000b80838002e0136000b83de8002e0abe000b80a08002e0f5e000b80998002e1436000b809b8002e026a000b80898002e0f0e000b80a98002e051a000b823f8002e08f2000b82ac8002e001e000b800580136008e004d842f801360ffe004d83b48013600ae004d800980136015a004d838a81f82008f03d90023c234407ad003f8305800fe0e460614801ec156c007b055f001ec0794007b0259001ec0004007b0007001ec02c4007b00bd001ec0514007b0515001ec0a3c007b055d001ec11cc007b014b001ec186c007b0109001ec039c007b0629001ec119c007b0141001ec1ebc007b0133001ec286c007b0137001ec044c007b0787001ec054c007b04dd001ec120c007b0559001ec1584007b003d001fc065c007f0023001fc21ac007f07eb001fc1934007f01c3001fc003c007f0803001fc0e7c007f0b0b01f9400f60002003d8241800f60ac2003d82ad800f60abe003d80f2800f604b2003d8147800f6000e003d82ae800f608e6003d80a5800f60c36003d8073800f60c52003d8144800f6017a003d8058800f6028a003d83af800f604e6003d83de800f60282003d83d7800f60266003d850d800f6026e003d80a9800f604f6003d8143800f609ba003d8089800f60522003d8444800f60ab2003d8391800f60d96003d8385800f615d2003d80eb800f60c9a003d8005800f6030e003d80c7800f61016003d832b81b8a0017000901d24001e00020007850e8001e0aba000780898001e0ab2000780338001e1112000782af8001e000e000b80538002e0a82000b82a28002e0a92000b82a68002e0aa2000b8005800f60f5e003d8035800f600da003d8093800f60282003d850d800f612ba003d82fc800f6007a003f800b800fe007e004783268011e1526004782a98011e0a86004782a78011e0a960546801ec1574007b0559001ec019c007b0113001ec157c007b07af001ec0504007b05f9001ec00f40c01) (ReplayFast.packedGroup 3 0x4830011c15840047055b0011c1afc004700550011c01640047052d0011c17e4004704dd0011c157c004701970011c008c00df086b0037c1fac00df064d0037c06ec00df05f70037c1fdc00df03f50037c0e8400df03f70037c23441539005d8092801760232005d823f8017608f2005d812b80176003a005d843b801760e86005d83ed801760a4e005d83b4801760876005d805781c5a00a705590029c156c00a700010029c001c00a7055d0029c019c00a7000b0029c1afc00a700550029c016400a7005b0029c02f400a701130029c14b400a705330029c02c400a701530029c11fc00a704790029c0a4400a704730029c0a3c00a708890029c157c00a709050029c18a400a7061b0029c154c00a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10011c1574004705590011c019c0047000b0011c0134004700530011c046c0047095d0011c0a44004704730011c044c0047028d0011c001c004700b10011c02f4004701530011c1e1c004705330011c03c40047012b0011c1d7c004705150011c026c0047005d0011c1ae4004701050011c040c0047011d0011c0464004708070011c17fc0047) (ReplayFast.packedGroup 0 0x47))))
def a19 : List (Nat × Nat) := [(3,0xe203e410007f03e81c40c0020), (5,0x1c40bf83e412208003f81f40e2020), (7,0x5f82000f905c02000fe07d03881840b604e01f00ec04001d), (17,0x3880f9079027c12208003f81f40e2020), (20,0x7102fc17c060024410007f03e81c40c2020), (30,0x3880f207703501a00c004f824812204e026012008001c), (31,0xfe07e03e41e60f0070036016e091), (35,0xf906a830013c09d026012008001e), (38,0x3880f9079030012208003f81f40e2020), (40,0x1c40bf81fc0f006e034019c0b6059027012004001f), (41,0x38817c07c830412208003f81f40e2020), (46,0x17d03d01e00d406102f01700b6059027013009003e01e00ec04001d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb851f8002e075a000b81d18002e06ba000b80028002e0f0a000b802b81d6a000f055b0003c1374000f028d0003c0004000f04830003c2874000f055d0003c044c000f05590003c019c000f04730003c2224000f00070005c02c4001700bd0005c054c001707870005c002c001f00a70007c1504001f05450007c1524001f054d0007c1544001f000f0011c008c005305f90014c1afc005305330014c14b4005300590014c0154005300f10014c00a4009b011b0026c0474009b012b0026c2574009b05150026c1d7c009b009b0026c040c009b01050026c09cc009b005d0026c013400a704f10029c13cc00a704f50029c180400a705370029c14d400a7056d0029c15e400a702270029c1fdc060d004d807880136050a004d82ae801360226004d8239801361112004d82b080136009a005383598014e00a6006f8549801be05d2006f8170801be0a86006f84f8801be0a8e006f816e801be0a96006f82e8801be0a9e006f84bb801be0c9a05528029c1acc00a7055f0029c137c00a708070029c17fc00a708890029c029c00a705410029c151400a705490029c153400a7055b0029c137400a7065f0029c156400a706710029c064400a707c70029c014c00df05750037c20ac00df064d0037c273400df05f70037c1fdc0601005383598014e1112005382af8014e11de005384768014e11aa0053818f8014e099206688026c157c009b029b0026c0b4c009b02c30026c0b2c009b09f10026c05e4009b02c70026c1cdc009b07590026c115c0591002982ac800a60ab600298000800a60aba00298033800a60d7e0029802a800a600b20029805e800a6022600298296800a60a6600298058800a608fe0029823c800a608e600298147800a60abe00298482800a60c520029830d800a60aa600298233800a6050600298073800a601fe0029807e800a60202002982a7800a60a2a002982a5800a601aa002983ac825a20047000f0011c222400470a1d0011c002c004700a70011c1504004705450011c15240047054d0011c15440047055d0011c044c004704730011c001c004700010011c02f4004707870011c02c4004701530011c0a1c0047028d0011c0a3c004705590011c04cc004701370011c05140047014b0011c286c004705150011c1d7c004707bd0011c18a40047061b0011c21ec0047009b0011c118c004704670011c0a24004702830011c039c004700ff0011c0424004701070011c0144004700230014c0b6c0053033d0014c0c64005306010014c1ecc005306030014c200c060d002381398008e026e002381468008e04ea00238011800a6009a00288028c04d400a3047f0028c120c00a304790028c217c00a309bb0028c014400a707690029c11540b65004d82af8013609be004d82ad8013609ba004d8444801360ab2004d81728013605be004d8173801361326004d80b680136132a004d82ea8013609ee004d816e801360fda004d83ac80136036a0a668014c04d40053047f0014c120c005304790014c0b0c005302c50014c217c005300510014c16cc0ed1002382ff8008e1112002382af8008e0ab200238011800a60d66002980c8800a6009a00298477800a611da0029846a800a60052005382648014e11760053833480c7a009b08890026c029c009b05410026c1514009b05490026c1534009b030f0026c2774105500298359800a60ab60029826e800a61112002982af800a611da0029846a800a609d600298264800a6047600298334800a60e1200298181800a6044e03348011c17fc0047055b0011c1374004708890011c157c004705590011c0a6c004702d10011c0b4c004702cf0011c0b24004709ed0011c2704004709930011c2654004702c70011c13dc004707590011c22ec004701ad0011c0974004702cb0011c06d40c3d000f80058003e0aba000f80898003e08e6000f80038003e0002000f805e8003e0f0e000f80588003e02a6000f813d8003e050e000f82ad8003e09ba000f850e8003e0ab2000f80338003e0522000f81478003e1112000f82af8003e0e46000f83658003e0046000f8007800a60052004d8093801360236004d8095801360f5e004d84ae801360a2a004d819480136064e004d8198801361456004d81668013605c6004d804d80136108a004d84a082622005305590014c156c005300010014c001c0053055d0014c019c00530a1d0014c02f4005301130014c11cc005307870014c002c005302910014c09ec005302870014c0a3c005307230014c008c005306bf0014c0154005305330014c2224005300a70014c1504005305450014c13740053047f0014c11e4005309050014c186c005309330014c154c005301010014c035c0053054f03694008e0d96002380588008e0ab60023826e8008e04ea002382ae8008e08e6002381478008e1112002382af8008e0266002380a08008e028a002380a58008e1436002383d78008e0a2a002383af8008e0c52002381668008e064e002381988008e14560023804d8008e04e6002381448008e108a002383858008e11a20023811d813aa001700010005c001c001700bd0005c02c40017027b0005c0a1c001702910005c0a3c0017055b0005c002c004700230014c182c0053003f0014c00a4009b02730026c04ac0ebd002382ae8008e0ab2002380338008e0002002380038008e017a002380058008e0a66002380788008e050a002382ad8008e0d7e0023802a8008e00b2002381458008e0226002382968008e08e6002383c38008e0162002380a98008e09ba002381468008e0abe002380268008e0bfe002384038008e09be002380298008e02360023808e8008e0256002384ae8008e0a2a002383af8008e0136002380818008e020a002381398008e00ba00238011801be00de00798441801e60d5e007983db801e60386007981e6801e607a20079822b81d6200df05ff0037c156c00df04dd0037c222400df055f0037c0e3400df03910037c0e2400df096f0037c1cd400df01bb0037c05cc00df04f70037c06c40c6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x889002ac256400ab01a1002ac0ddc00ab092d05274014e07b6005381ee8014e07be005380d0824b20027013f0009c04d4002702750009c1574002705590009c019c002700230009c1ffc002700210009c004c00a707df0029c1d2400a705270029c129400a704410029c1c5c00a700830029c03bc00a707710029c00ec0ba5004d8008801361496004d80b280ff2005307a50014c03b40ba5002381ee8008e07be002381ec8008e0a52002380d08008e042e0023811f81b32001f0b0b0007c292c081d000b81448002e08ce000b82348002e08c6000b848c8002e0ab6000b826e8002e0ab2000b81d98002e076a000b82948002e047e000b84388002e0dce000b811d8002e04fe000b81118002e044a) (ReplayFast.packedGroup 2 0x27055d0009c157c002701410009c1ebc002701350009c09d4002705590009c019c002702910009c156c0027000f0009c008c00270013002cc217c00b307ff002cc008400b3005b002cc172c00b30057002cc103c00b30b1301bc4015e1112005784ac8015e06ea005781bd8015e15120372802ac0a3c00ab))))
def a20 : List (Nat × Nat) := [(3,0x7101f208003f81f40e2020), (5,0xe204a02300fe07c83c81b40c004e02440ea070030010004001c), (7,0x3880f2060027c13a0920488180098040), (9,0x38817f07c83c818009d049024410007f03d01c00da06403001780b805b02600f0040010), (17,0xf9079036818009e04e8248122070030013008001e), (20,0x7003681a80c804c01700b005600a), (38,0x3880f2060027c13a092048818008002c), (40,0xe205fc0fe07d03c01b80d406803201840b6059027012004001f), (41,0x1f80f9079033018009e04e8248122070030013808001e), (42,0x3880f907903841980c004e824812207d0368138080018), (43,0x1c407c83c81c20c004e8248122070026010005c018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53b0002c08ec000b01d50002c09fc000b02230002c0894000b02850002c0f6c000b0a3f0002c2ae4000b03d70002c162c000b09d70002c2974000b000503ad401be00de0012803cc0d5400f3079d0526401be106e006f82a6801be0aa2006f82ec801be0ab6006f826e801be0aba006f82ac801be00ce006f8148801be009a006f8285801be0a76006f813c801be00b6006f82c0801be0826006f82fb801be0d26006f834c8101a00b70529002dc066400b7020f002dc08fc0dd1004d814580136021e004d82fb801360b02004d8294821c20027055b0009c157c002701e50009c20dc0027054d0009c1544002705d90009c1574002705590009c019c002705fd0009c15bc002704170009c1a940027064f0009c043c0027050b0009c1d9c00270aa70009c17d40027025104304003e0002000f81488003e051e000f82ad8003e028a000f80078004e04f6001380588004e017a001383af8004e04e600138009800fe0db2003e8009c15740027055f0009c0504002707af0009c0004002701330009c286c002701350009c001c0027055b0009c1374002704830009c2224002705610009c004c009b07b50026c0904009b056f0026c1a94009b064d0026c154c009b054f0026c152c009b003b0026c1acc009b019f0026c220c009b00110026c2a84009b089b0026c217c009b07ff0026c259c009b02510026c270c01d1003b8003800ee0ab6003b826e800ee0f6a003b8120800ee0ade003b8352800ee0c9a003b82a9800ee0a9e003b82a5800ee0002003b81a7800ee15fa003b842f82baa0027055d0009c0a3c002704730009c00040027000f0009c18a4002702890009c02c4002701450009c02f40027075f0009c14540027061b0009c157c002701410009c1ebc002701330009c286c002700070009c044c002709190009c004c007704e3001dc00440077003b0026c2c44009b0b1f0026c0214009b07df0026c0084009b03df0026c0f4c009b0ae90026c0594009b01c70026c2c740c99003b8040800ee04e6003b805e800ee0162003b809a800ee051a003b813a800ee08fe003b823c800ee0aba003b8089800ee0ab2003b8033800ee0ab6003b801d8013610be004d84dd801360042004d843f801360ed2004d8253801360fbe004d821f80136015e004d804681c5a007704dd001dc0f7c00770047001dc0f5c007704eb001dc088c0077023b0384400461112001182af800460ab6001180f280046031e00118405800460022003b80c3800ee0cae003b80af800ee0dc6003b80c18140a0027055d0009c0004002701330009c286c0027055f0009c0504002707af0009c2464002701450009c003c002700bd0009c02c4002705150009c1d7c002700810009c09cc0027028f0009c11cc002706290009c0a24002701350009c001c0027055b0009c1374002702750009c1564002703b50009c0eb4002702230009c1c240027023b0009c075c002704eb0009c004c0077038b001dc217c0077035d001dc131c0077015b03794004e0aba001382af8004e0282001383d78004e1112001380008004e02660013850d8004e1232001384838004e0a82001382a28004e0b12001382a78004e0aa6001383268004e04ea001382ad8004e051e001382398004e001e001383148004e0512001380588004e028a0013805e8004e0ebe001381398004e09ba001380038004e076a0013828a8004e0102001381d68004e0446001383848004e0476001382758004e0ab2001380e88004e03aa001380eb8004e1326001382418004e0ac2001381368004e0c36001380898004e0026003b81d7800ee1622003b858f800ee010a003b81d2800ee0762003b83ef800ee09c2003b80e3800ee02e2003b812a800ee163a003b8371800ee0c8e003b80be81de2002708890009c2464002709070009c1504002705450009c16240027054f0009c154c0027064d0009c088c002702830009c1574002701130009c157c00270b050009c07ac002703a50009c1bdc0027069d0009c1a9c0027014d0009c055400270b090009c146c002705010009c195c002705bf0009c07e40e01000f82ae8003e0abe000f80a08003e0f5e000f80008003e0266000f850d8003e000e000f82ad8003e09ba000f81468003e0906000f80898003e0522000f80078004e0c16001382ff8004e09be001383da8004e14a6001382b08004e0482001382b78004e078e001384418004e0d5e001381328004e03860013828c8004e08060013801d8004e11d609c68007c1574001f055f0007c0504001f07af0007c0004001f01330007c286c001f01350007c003c002704190009c287c002703b90009c28840027037f0009c217c07c1000f82ae8003e0002000f80998003e1436000f82af8003e0282000f83d78003e1232000f809a8003e000e000f813a8003e1112000f80098003e04ee000f80598003e009a000f80078016e0046005b842f8016e00aa005b82948016e12b2005b80d08016e06f6005b811f81b3200ab040f002ac2c4c06f1004d848c8013604ea004d81d980136076a004d829480136041e004d811f801361556004d837c801360716004d842f82a020027055d0009c0004002701330009c286c0027055f0009c0504002707af0009c2464002701370009c04c4002700070009c09d4002701130009c0a44002704730009c0a3c002707050009c1d8c002702890009c12c40027000b0009c004c009b00c50026c031c009b002f0026c008c009b026b00294004e0aba001382af8004e0282001383d78004e026a001380038004e0ab60013826e8004e00020013813a8004e143a001380898004e0ab2001380338004e0522001382398004e051e001380098013604d6004d807580136009a0055802c8015610be005583ff801560042005581288015600b60055830b8015600aa006f81bc801be11ba006f80cd801be0986066c802cc156c00b304dd002cc157c00b3055d002cc156400b303dd002cc0f7c00b30053002cc14a400b301a1002cc21c400b30293002cc08ec1475) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x580338001608e600058147800160abe0005812b80016016a0005800e800160d920005850d800160f0200058382800160f26000584ae80016006e0005802f8001600c6000580358001608c60005823380016051200058258800160a4e000583d78001604c20005822a80016094e00058002801be017a006f835f801be0a2a006f8299801be0fae006f8087801be0116006f8042801be0882006f82d881c5a000b08370002c1534000b05510002c1764000b08470002c151c000b05430002c156c000b04dd0002c1574000b05590002c019c000b02910002c2224000b055f0002c01e4000b006f0002c0f74000b03df0002c226c000b05290002c08fc000b004d0002c21c4000b06e70002c1d9c000b) (ReplayFast.packedGroup 2 0xec2464003b055b000ec1374003b055d000ec1564003b0067000ec0044003b002f000ec0ed4003b03b3000ec14ec003b023f000ec016c003b028b000ec246c0cb100058000800160906000582b080016001e000580038001604ea0005823c800160aba00058089800160ab2))))
def a21 : List (Nat × Nat) := [(2,0x7102f80f9079030012208003f81f404001d), (7,0x1c40bf85f01f209104001fc0fa020), (8,0x3880f204f8274124091), (9,0xeac1c40bf04d81e00c004f824410007f03d01c00d40640300150080038), (14,0x7102fc0f9079036818009f04882000fe07a038018008001c), (29,0x7560e204781f20c104e024410007f03e810004001c), (31,0x7f03f01f20f3070036016e091), (38,0x1d58dda0f907a03c81e20da05c02480fe07703501900c0037), (42,0x7101f20f2070030013a0910300130080018), (44,0x1c407f03f01f20f407903681980c004f0274124091038018008001e), (45,0xf907903c41c20de06d027c124091), (60,0xe203e41800930488180080020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x55d0010c044c004305590010c019c004302910010c11cc0043056f0010c0f1c004301990010c0084005f04b10017c24f4005f03c30017c081c005f08610017c05c4005f021b0017c0944005f07c90017c1b84005f06390017c09dc005f02550017c193c005f07050017c129c0a4d00218352800860c9a002182a9800860a9e002182a5800860332002182a0800860a8a002182a4800860a9a002182a8800860bb2002182ae800860226002182ac8008600ce0021823980086051e002182af800860cf6002183b180086111e002181418008604ee0021824680086077a00218285800860a660021810580086021e002183e48008612e60021810d80086155e0021807d80f0a001b00050006c0004001b04830006c1584001b000f0006c001c001b055b0006c1374001b047f0006c11e4001b055d0006c1564001b00670006c11cc001b028f0006c2224001b08370006c2464001b054d0006c1544001b05d90006c0034004300bd0010c18a40043061b0010c1afc004309050010c14cc004304b10010c128c0043010f0010c154c0043064f0010c17dc0043054f0010c15bc004305890010c1514004305410010c241c004300110010c226c004308a90010c034c004309330010c08a41131000d841b800360a9a000d82a8800360bb2000d8002800361232000d8000800360906000d82b080036001e000d8003800360ab6000d826e8003604ea000d82ae800360226000d82ac8003600ce000d823980036051e000d800e80036005e000d800680086004a002181ee800860b02002180638008612ba00218010800de0a1600378299800de00ca00378087800de0a4e00378254800de0bee003783fe800de0962003781fe800de111e003785828103a004b05290012c0684004b023f0012c2a1c004b06cd0012c09e4004b02770012c142c004b07630012c0a2c004b02890438400360abe000d80178003609c6000d82ae800360226000d80008003604ea000d800380036001e000d800280036003a000d841b800360a9a000d82a8800361232000d8241800360ac2000d82ad8003609ba000d823f8003608f2000d82ac8003600ce000d8444800360cbe000d82b780036082e000d81ef800360d4a000d84ac800360342000d80638003612ba000d83268003606f6000d852a800360a16000d80128003608de000d84c680036001a0037839e800de0516003782ba800de048e00378105800de02ce0037810b800de14b2003783d5800de0dde003783e4800de0992003780ee800de0312003783cc800de0a060037826080762005f055d0017c044c005f00010017c09d4005f00070017c003c005f00050017c0074005f09190017c211c005f04830017c1584005f05590017c019c005f02910017c11cc005f028f0017c2224005f03b50017c241c005f03b30017c0e2c005f05410017c083c005f095d0017c1514005f00250017c00e4005f05890017c002c005f054f0017c19ec005f05530017c2c0c005f064d0017c1c0c0749) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2f81ca800be0d36002f8241800be0ac2002f8089800be08e6002f8147800be0cf6002f83b1800be1606002f8246800be070e002f83fe82ada0043055d0010c157c0043000d0010c1ebc004300770010c01d40043069b0010c0014004300010010c120c004305610010c003c004300070010c156c004304dd0010c09d4004301130010c1564004300670010c0a44004304730010c2224004300110010c241c004305410010c1514004305490010c1534004305510010c1764004300210017c00bc00bf0289002fc12c400bf0037002fc160400bf0039002fc031400bf048d002fc124400bf03c1002fc1c1400bf0527002fc098400bf04a7002fc1a4c00bf0a05002fc1a640755003982ae800e60abe003983d7800e600ee0039834d800e6000200398241800e60ac2003982ad800e609ba0039813a800e60226003982ac800e600ce00398239800e60a1600398299800e6029e00398026800e6091e003982548149a006f0529001bc016c006f0871001bc09e4006f028b0285400be0a82002f82a2800be0a92002f82a6800be0aa2002f82ec800be0906002f82b0800be0aba002f8089800be0ab2002f8033800be08e6002f8147800be0cf6002f83b1800be111e002f813b800be091a002f8555800be0a16002f84d8800be0b02002f8087800be0d4e02428010c22240043069b0010c241c004305410010c1514004305490010c1534004305510010c17640043055b0010c157c004301e50010c11e40043) (ReplayFast.packedGroup 3 0xb00210002c226c000b05410002c1514000b05490002c1534000b05510002c1764000b00050017c120c005f05610017c155c005f00070017c156c005f04dd0017c09d4005f01130017c255c005f03930017c0e54005f05430017c14a4005f023f0017c151c005f054b0017c153c005f05530017c1934005f002f002fc0a2400bf04b1002fc21c400bf06e7002fc244c00bf0039002fc2a0c00bf023b002fc088c00bf053b002fc09e400bf0389002fc2aec0721002f8444800be0002002f82ae800be0ab2002f8033800be001e002f82af800be001a002f83d7800be00da002f84ae800be000a002f84ab800be0a86002f82a3800be0a96002f82a7800be0aa6002f8326800be000e))))
def a22 : List (Nat × Nat) := [(2,0xe205f82f80f9079030014409c049024410007f03e81800b604101f00ec04001e), (6,0x7102f80f9079030012208003f81f4080020), (16,0xe205f01f20f2060027c12208003f81f40c0020), (18,0x17e0be03e41e40f1070836817009d049024410007f03e81e807c03c), (27,0x5f81f20f407903c41c20da05c027c12409104001fc0f403e), (28,0x3819bb438817e07c83d01e40f104001fc0fa0640300178082020)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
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
  exact h23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1429 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1429 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1429 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1429 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1429 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1429 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1429 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1429 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1429 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1429 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1429 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1429 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1429 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1429 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1429 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1429 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1429 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1429 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1429 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1429 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1429 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1429 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1429 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1429 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1429 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1429 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1429 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1429 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1429 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1429 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1429 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1429 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1429 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1429 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1429 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1429 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1429 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1429 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1429 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1429 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1429 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1429 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1429 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1429 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1429 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1429 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1429 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1429 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1429 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1429 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1429 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1429 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1429 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1429 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1429 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1429 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1429 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1429 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1429 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1429 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1429 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1429 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1429 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1429 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1429 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1429 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1429 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1429 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1429 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1429 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1429 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1429 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1429 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1429 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1429 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1429 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1429 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1429 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1429 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1429 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1429 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1429 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1429 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1429 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1429 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1429 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1429 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1429 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1429 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1429 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1429 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1429 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1429 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1429 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1429 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1429 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1429 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1429 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1429 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1429 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1429 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1429 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1429 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1429 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1429 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1429 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1429 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1429 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1429 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1429 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1429 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1429 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1429 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1429 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1429 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1429 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1429 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1429 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1429 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1429 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1429 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1429 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1429 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1429 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1429 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1429 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1429 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1429 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1429 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1429 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1429 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1429 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 1, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1429 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8449) : outRef i%2≠0 → outRef i/2<1429 ∧ newAt (outRef i/2)=i := by
  by_cases he0_66 : i<4224
  · by_cases he0_33 : i<2112
    · by_cases he0_16 : i<1024
      · by_cases he0_8 : i<512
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
      · by_cases he16_24 : i<1536
        · by_cases he16_20 : i<1280
          · by_cases he16_18 : i<1152
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
          · by_cases he20_22 : i<1408
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
        · by_cases he24_28 : i<1792
          · by_cases he24_26 : i<1664
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
          · by_cases he28_30 : i<1920
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · by_cases he31_32 : i<2048
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
    · by_cases he33_49 : i<3136
      · by_cases he33_41 : i<2624
        · by_cases he33_37 : i<2368
          · by_cases he33_35 : i<2240
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
          · by_cases he37_39 : i<2496
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
        · by_cases he41_45 : i<2880
          · by_cases he41_43 : i<2752
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
          · by_cases he45_47 : i<3008
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
      · by_cases he49_57 : i<3648
        · by_cases he49_53 : i<3392
          · by_cases he49_51 : i<3264
            · by_cases he49_50 : i<3200
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
        · by_cases he57_61 : i<3904
          · by_cases he57_59 : i<3776
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
          · by_cases he61_63 : i<4032
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · by_cases he64_65 : i<4160
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
  · by_cases he66_99 : i<6336
    · by_cases he66_82 : i<5248
      · by_cases he66_74 : i<4736
        · by_cases he66_70 : i<4480
          · by_cases he66_68 : i<4352
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
        · by_cases he74_78 : i<4992
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
      · by_cases he82_90 : i<5760
        · by_cases he82_86 : i<5504
          · by_cases he82_84 : i<5376
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
        · by_cases he90_94 : i<6016
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · by_cases he97_98 : i<6272
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
    · by_cases he99_116 : i<7424
      · by_cases he99_107 : i<6848
        · by_cases he99_103 : i<6592
          · by_cases he99_101 : i<6464
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
          · by_cases he103_105 : i<6720
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
        · by_cases he107_111 : i<7104
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
      · by_cases he116_124 : i<7936
        · by_cases he116_120 : i<7680
          · by_cases he116_118 : i<7552
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
          · by_cases he120_122 : i<7808
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
        · by_cases he124_128 : i<8192
          · by_cases he124_126 : i<8064
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
          · by_cases he128_130 : i<8320
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · by_cases he131_132 : i<8448
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8449 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8449 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8449 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8449 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8449 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8449 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8449 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8449 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8449 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8449 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8449 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8449 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8449 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8449 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8449 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8449 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8449 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8449 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8449 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8449 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8449 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8449 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 21, newAt (1408+i.val)<8449 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1429) : newAt i<8449 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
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
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
