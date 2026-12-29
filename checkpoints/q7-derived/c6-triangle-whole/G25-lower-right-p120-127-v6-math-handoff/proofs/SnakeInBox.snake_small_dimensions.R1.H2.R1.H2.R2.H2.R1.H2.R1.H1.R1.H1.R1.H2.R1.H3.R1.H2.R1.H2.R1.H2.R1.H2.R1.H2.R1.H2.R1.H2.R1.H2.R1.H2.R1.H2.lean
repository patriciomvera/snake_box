import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x194104d193cf4118bc6551950f4d18dd0391928f2c8cf232d8c563088bce2da43fa2f2413cfa80b4c2d13ea82d03ea4f6139bce7639b0e78062c18939b63058bc22d78bbc2c528ac2c30b082c0289082d05f881e207417b19a444805a02a3110c29e0d8c35f0d782930a4828f091023f else (if page < 2 then 0x55b167411c837c0de55400b7c260097c1945580118551411354f953c8d6e3548d2a33f8cc23188c2e2f632b8c8546c519b46811a230c4c384418c3c443126930d51024a3110530ee3538d2631727f8f912828a318d223168c262db1fa47ea39448021fb4e7e20c91ab198c6413d80640 else 0x4a7529c4a912a75c8d7df8e963688d3a3448c3d1c74499123449513c44e506341c106e3ddcf763e015ba5f6638e8d9e35d8d3631c8c3a2e1313cc4c313968e5c757452d40b5c2d3d6122d6cb4e2d6974258349d2277d5b05c009db5c6867556a160919e967519d15a419de34c8c6c436)) else (if page < 4 then 0x75b9cd46965d037345cff6731d006725b366d25b3e6cddaa26a7da9d69b1a4f6985a5669419ab669d4e553994ef539d4f153cd7a253c97a05e8d8315e9583361763b58ed23b28ea236b8d8635a8d463478c823128bf62e58e9e36a8d4139a4e993aa5d2a3a68da631e5cd17385cd52f7 else (if page < 5 then 0x7f8de487f99e43793dfec78fa05e7911fe182d9e477f9605576a53534d213444ecdcf248ed2357441c677ccdfed7bf1f867bddef66d45b4c6b51ad26b45f7d6999ef47b159e5678d9e27bb9d6f703dded7095d4478c1c337579c00777dc1c78b9d066d21cd86d09db676edac276d1abf else 0x897a14b8a6614c8a6a1188925ffe7ff600587d5fc17f01f647a95ea37a9a1fb7975e5c87a1e08781e19c8715ca5864a1bb6e7964d5ac56be5ae16bb5af56bc6d59b558592160857dada69c1a6f8575a6e856e15a69b615567a5e6852c14c952c55157a715227a7609c7a6551f844de3f))) else (if page < 9 then (if page < 7 then 0x1c6c7151c3057c15ec57815c4568157c55714b051814244fa13a44d5130048b533a15154c187b61e5873618583e60d181560097ec5db57585ce96d958755bc51153f54be51d345090733f00f823a20e35318cb5d28f09e220fc7c81a103800b842660656142850e144852214a8516149 else (if page < 8 then 0x3fe8fed3f8cfd43c5cf153c4cf063bf0ef53b7ced43b20eba3a84de33788ddc3754dbc36c8dab367cd923610c083018c042ff4bf52f80bc02ed4ba82e60b852bd4af22bc0aeb2b44ab92ab0aa02a44a8329cca5224a4927249491d23c48e123508c022cc8a321887481d1c7411cf0724 else 0x35dc0f61ec42940a301820594156055015105302cc8fd9857614d82860958225e3978b5e1d78158ed63858d963057f55fc57e95f3521d484520147051794564ce13374cd132e4c9d31d4c5522d48b122a489922047fd1f243890e043790ce42d1093421102d40ad029409101d405500d)) else (if page < 11 then (if page < 10 then 0x88a22136481fb683c5e007ed60b27ec20b175ea09e761df587d46051731dcda7379ed27375ed1826dec76b5dac46a8daa16a799e867399af66b59b05f1984528e4b492cfd3e82d1d0584d98b45415136427252ed3d952612700f63497c7c61ef07c138b91e71efd1e3478810a0424d85 else 0x5336120517d66082bd35d813d25561dd86f8fd63e68f963e48f8a3e18f823df8f7a3dd8f723da8f6586800d12f456c559c793134b4d29f1a790618a4dd5d7d6e3599e84461860f95d7c6e391ce8770c9a31f4c1e43d219143cccf4392938c5322133810229d8a7229b8a2a27b89be242) else (if page < 12 then 0x30393ef7e69a8c44c9dd27e51f157c4d8518a7d6b463b4fab84510dd20ad1935dc13d33680c404d5113f40f1afd01f14b8001c00a732407a78a18f049012f14895dd97889a926a14d6300300161e4d24f43950323c714ca4d6579c5b9171859b17d75eed73f580182f5fc004d615185c else 0x5ea186d6168c575c3613f7e6e1da6af62a083b0b58590db035e851a45c19ead431466e529548140c0cad30361db70b9e257c3a069607127015ba1b915b15a65ed807914b4ea05a6d70b314214172821384fd1f0a7745d200c512f86c49dd87c6dd9084da12f7f4dfd55a1200d6ee98c8)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x6e2e0280d25a4068599ff8086023843db7e62759a08621f1c7c5987d7e59b1d6c618b27e721ee84120686a361406c7007100dc31525e9ff605b44234add4a0147d3fb836d40b4ee12e36b158802811fce585d43c649db3d2bf092f6955b96628d70a417507461b96da00c1e1c6236115 else (if page < 15 then 0x7ea476805a8c460b3d9a10c354c16db81215d793d51038cf237b4e044b612e20685415505c3d20f98408101d6c3463d18a462e0161d481dc0c0a1326e5dff068d14bc8339e197a421218489fd68965a2f6885a946c4df076f69b2e89360e9844a0eb74b5d295ca1dd386d9b6f67c5b8a else 0x69fdd3324e92d005048140a1c27e050c5f730f90435021a178099fae6785a9880198697f41d2677c59d86e499dd4905dd032edb7a52f94bf09d1e1784c5f5c77ca13a7fd5a157bad9977de9a8f666590a6a11cfe663d8ef5afc7d132e0c640c309381771ab92d0936c1da92e04f0883a)) else (if page < 17 then 0x7ad1b863a3d5815608fc504c63ef28fa19e06c823101d030742447501bb16ea6a59b77392e3f21655df45ea51db7e956de0fcc3f432d99f26fc02a85f39357881508640d0f1e59b9740533135b49450e7577deb54308a0d1069fda52cdaf76745f7b54920fc7edd82a4100e4838f9145 else (if page < 18 then 0x496005d1064800453440d1fdc3db32dd27a07440484deccbd4a243ec049503b33101981df83d007013913d44e0a415916577dd04848f552631d899e46d9f094bcd7b38a7911801cd3f078edcaf70dc8c63fec0fe0368e4c38044174f60cfc14e527f2ae9bf63c98e813a00fba1602095 else 0xfb45b43294f8f43b927716dccbf176c20543a819f3c7cf69280c321041012b179ccdf262cf8e2c90b063d3c7ee3d48ce066cc329462495f531480453113a71ded39541049f070751bc73153564925d28531cf32041d293619d8291305d3815084d612a5d766098f0e435ded98038de9))) else (if page < 22 then (if page < 20 then 0x3cac3e474c200a2d4600f19f518031fd67979d17a6860ce520bbd0875c407ef5f3167c0fac67c1d8c11d4d153c1330dfd97af9ebd7ac8e537aa5a327c914bd59dc3265c3847825b421e6b3011f1a514a101f9f267c793686e4d0ef5418f923a2410d7ab1f385eb020132bcf4832a02ee else (if page < 21 then 0x3d55ed7811004452e81300f5c75b2c0c96032283dd16b5a33709cb406c69fee1585bc82c84d014b7829621750e9794211f7935078339a0f9217d43116049303040afd35d0d752d8988962e5a296354a107c95e3643f11044619ccb51108081ffc1cb0f1d1bd0e75c8e1ba8cc067e5c5a else 0x62099b262dda183955b247b9110163343d456ecfef6450b1a45cc5ba74854ac32e89671d343c53308f7869d039e5300b596498b39790220a59851d018a55af5cb0cab4a351be014055e18105df76b12816df1b8579ac1ec1648c788518dec24d47554a2167d70f182e5b9e0220465a2e)) else (if page < 24 then (if page < 23 then 0x4dd94b62ab534c52b9486616534d74f469a5aa13ff1235e1352bd7994dbddfc5bc14ad52c936914710f5136d3492831296391d1084a02091666d90c64250f618358886ced8e101f58e8209982b012da4343a17946319c632198a5621fd8cb6619a426331a44661d8bd1ae447b63398c9 else 0x795dfe915e4da13d289bf67d499315f51d14391e5e013111a3540b883c6866d6c6c66f1621b7540c54667005766448009e353905152add484fc550143ad26263d4b3a662de3a706dc315a49c19450d41349c84344dd0381020140049cd2651989fef7591b7614b8e545a996854435367) else (if page < 25 then 0x580c3ef4751c3f707db5d467168d7d2d2664ccd1af7d09c347ca119d46c150a46e19b168291b4717df0c6435f2278d51d20fe4c494a55c3671a4c25719830e71951b94d0851e7cbc51d7d318a846e86674ff12744fe138b65e585b8a88cc91d2582c4e1172e896d66f5a54f56420851a else 0x8fdc00146961ec)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xfc63dd8f7439d8f763dd8f763dd8f763dd4d351068f763dd8f763dd8f763dd8f7418d7dea3dd44663dd8f763dd8f75fc15b663dd7c2d4e18f74c4943fa3dd00011c40eb409b811d3b240f851b485dd4c44a133b340dcbd44f9f0d786066a65d5e210fd20e2442d409147c51e14751c6 else (if page < 2 then 0x8f763dd8f763dd8f742ac0c9480216d91c32004e528f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd5afa3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f74e518f763dd0afa3dd8f763dd8f763dd8f752628f763dd69963dd8f763dd8f763dd8f743fb5255e38 else 0x7bb63dd1b8a3dd8f763dd8f763dd8f763dd8f75f9e8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f75f028f763dd327e3dd0ff23dd8f763dd8f763dd59ea3dd8f763dd8f763dd48b565d8f763dd8f763dd8f75a69717a3dd148a3dd8f763dd8f763dd8f763dd6a5a3dd)) else (if page < 4 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd46b63dd8f763dd8f74f8e8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else (if page < 5 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd13ca3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f753a68f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd))) else (if page < 9 then (if page < 7 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else (if page < 8 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd)) else (if page < 11 then (if page < 10 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd) else (if page < 12 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else (if page < 15 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd)) else (if page < 17 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else (if page < 18 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd))) else (if page < 22 then (if page < 20 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else (if page < 21 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd)) else (if page < 24 then (if page < 23 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd) else (if page < 25 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x23dd8f763dd8f763dd)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3880c405a011e204101880b6080c405a011e203101680a7101680a4023c406202f008c101880bc023c406202f014e202f0148047880c405e02dc405e02d008e202f01680a65e12d9784a65e11f9784765e119978447881bc06202f968467881b406202dc405e02d015f602f015802fb01680ac017ac05e02d015de02d015802fb01780b4057c40d2031014e901880a404ff80dc05e027c405e029013e701b80bc04fb80bc04e007dc052027003ee02f014809e3e11d8f84663e1118e8466d80ec03600bb603b00f806ed807c03600bec03e01b005f601d00d802fb00f80740375c06e01f00bee01f00b801eb807c032017dc03e01900bfc032017003f102880c4023880bc02200f9e02f007801e7807c01e00b9e01f008803e7804401e00bc405a011006cd00e804401b6807402200d9a01d006802ed00e80340173402200d005e2029008802648064022009,0xa5e0a300a0209d409a60979094b091d08ef08c208940867083a0824080e07f807e207cc07b6078807720744071706ea06bd068f06620635060705d905ac057f0551052404f704ca04b4049e048804720444041603e803bb038e03610333030602d802ab027f0251022401f601c8019a016c013f011100e400b60089005b002e0000) else (if page < 2 then (0x19e06f027811f3c0be051027df028813c01fb409a045006cd025811401b7409a04b022db027812c017a4092045004d902481140139c09e047003d7027812408f8a0650228017140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da08466800c0040010407c03c01c0082800c00400104078038018008304102041018e08104072031c102080f40638204101f80c7f80fc05e01ffe03f01b807ff80fc06e02ffe03f01d807ff80fc07602ffe03f01d80dff01d80dc03ff80ec06e02ffe04101f80de080fc06e02f8203f01d807e761379d84be7611f9d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401abb01d80ac03737097cdc23f3708ecdc2233603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d807c037019009802d6e07701b809edc06e02700bc081c4082031e20410188047880c4052011e204101880a6080c4052011,0xc410c120be30bb50b870b590b2b0afd0acf0aa10a730a450a1609e709b80989095a0944092e0918090208ec08d608c008aa084607e207b307840755072606f806ca069c066e0640061205e505b8058a055c052e0518050204ec0488042403c00391037b0365034f033902d50271020d01a90145011600e700b8008a005c002e0000) else (0x3f81dc0ae037f207702b80dfc81dc0ce037fe07903b80dff81e40ee057fe07903b819ee2161b88506e212fb884b6e211de206d03480c7f81bc09e02fde06702780bf881bc09e02ffe07103780bf881bc0d602fe206d02680b7e81c40da02de206d03580b7c81a4092029e206902480a7c81c40d2029f20710348127c81c40d2067b0853ec2141b084eec212fb0847ec211db08447f817c09e01fbe057027807f0817c09e01ffe06102f813ff81840be057fe06102f816fe817409a01dfa06102e80770817409a01dfa06102e8137e81740b601dba05b0268077081740b601dfa06102e816f081740b604df20590248067c81840b2019f206102c8127c81840b2055f205902b8067c81840b2057c20510248047881840a2049e206102881370814409e011e2061028813e8813c092011c205102781268813c09a011a784be9e11fa701b80bc050027812808c00e,0xa660a380a0a09dc09ae09800952093c0926091008fa08e408b60888085a082c07fe07d007a207740746071806ea06bc068e0660064a0634061e060805f205dc05c60598056a053c050e04e004b204840456042803fa03cc039e03700342031402e602b8028a025c022e020001d201a401760148011a00ec00be0090007a00640000))) else (if page < 4 then (0x6c82e4142099d9050826412b4209904a82276414209904bd0826412e095a104f826412f6e09f04b821edc13e09904bcf826412e087a104e824411b9a0ad04e82373415a091046d6827412208dcd05682341175a09d046822f3412208d045f48324152089a104c8244113920a904c822724152091044d48264122089a904c822410f52091044821e040e2061020c081e40c20418103c81c40830207d0308106040fa071020c081f40f20418103e81e40c30207f0388106040fe071030c081fc0f20618103f81e40e30207f03e8186040fe07d038c081fc0fa079bf85f6fe179bf85c6fe161bf8506fe13bbf84defe12fbf84b6fe11fbf8476fe119bf8446fa161be8506fa12ffe07b02d80eff81ec0d603bfe07d03d80eff81f40f605bbc8586f2141bc847fc81d40d20598103c81d40b3e40ee06902cc081e40ee039,0x9df09b009810952092308f408c5089608670838080907da07ab077c074d071e06ef06c0069106620633060405d505a605770548051904ea04bb048c045d042e03ff03d003a103720343031402fe02e802d202bc02a60290027a0264024e02380222020c01f601e001ca01b401860158012a00fc00e600d000ba008c005d002f0000) else (if page < 5 then (0x1fe0bf05b82bffc17e0bb04fff82fc1760afbf05d82dc13ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bfd02f81780bb05902a8135f40be05e02ec1640aa01d7d02f81780bb0590268075f40bc05d82c815409a01d5e82ec15603bf605f02e016e0b2053025bd817c0b805b82c812c036f605c02dc1640a604b00dafc16e0a704bd882b4152091c105882b4153fe0ef05f82bfbc17e0af053f782fc15e0abef05782ac14f7e0af055829fb415a0ab046d682ac14a08dbb05782ac117760ad055822ebc15a0ab045dd82bc15a0abe90548294113d20b9054829fa41520a7052db82bc14e087b7054829c10f5e0a9053821edc15e0a9053f08304142099e10508264123c20c105082778414209d048e0828413a099e1060828413fc20a104f82470414209f04cd0827c132091c1050827c13b4209f04e82470417e0a104fd0827c136097dd050827411bba0a104e82568413a095046ee828413a09bbf05d827c1377609f04d822eec13e09d04dcf827413608b,0xcd10ca20c730c440c150be60bb70b880b590b2a0afb0acc0a9d0a6e0a3f09e90993093d08e708b80862080c07b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4041fe0f1070c041fe0f9060c041fe0f9078c041fe0fd060c041fe0fd078c041fe0df05fc041fa0ed06eff83bc19e0aff1077833c15ffe0f107782bffc1e20ef067fe83b419a0adf1076833415be20e906482a6020e106c8287841ba0d9050f0837c1ba0a1e106f83741a3fe0df067827f841be0cf04fff83841be0cffd06e833413bc20dd0668277e41c20d9064f883841a20cdd10678324123c20d10678327841a20cf066f703781a00cf065031811dbc0d0067832818c08e02777833c11e04fef06f833c09fde0cf063813fbc19e0cb027f7834419e04fdf068833c09fda0cd06282377419a0c5046f6837419a0c5ed066832c18bba0cd06583173c19a0cb045f4832418a089d90648314113d20d90648317441920c5044f483441920c5d9068832418b920c70628227a41920c7062e7832418e08780030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e01600408003041780b805802800810106082840830106082f41430106082fc0830106082fc1430106082fc173820bf05c82870417e0bd020c041fe0c105fff82fc15e09f,0xcbb0c8b0c5b0c2b0bfb0bcb0b9b0b6b0b3c0b0d0ade0aaf0a800a510a2209f209c3099409650936090708d808a9087a084b081c07ed07be078f073906e306b406850656062705f805c9059a056b053c050d04de04af04800451042203f303c4039503660337030802b1025b020401ad017d014d011d00ed00bd008e005f002f0000)))) else (if page < 9 then (if page < 7 then (0x1e60ba01d004fcc16c036009f982b805c013fe07982400fc010fc07982400f8010f807982400f0010f307802400e0010f307002400c0010f3067024009c010f30660240098010f305d0240074010f3057024005c010f30560240058010f30540240050010f3048008c021e609e0480078021e609c0480070021e609000980433c18a0c10278114083c506271408901040ff81fff40fbf2079f3039f881c7bc0dfda06de9034ef817f740bbb2059d1028e68137240937e03fbd01edc80e6c40635e02fad016d580aea40534e027a5012cf807e7403b3601b9900ccb805e5402b220118d006c5802e240130e0078083c41c20c18083e41c20c18083f41c20c18083f41e20c18083f41f20c18083fc1c20c18083fc1e20c1,0x8b108820853082407e807ac0770073406f806bc06800644060805cc05900561052504e904ba0471045b0445042f041a040503f003db03c603b1039c03870372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150012000f000c00090006000300000) else (if page < 8 then (0x1e60c00560100059e60ba05600e8059e60b605600d8059e60ae05600b8059fc0f305401f8051f80f305401f0051f00f305401e0051e60e00540180051e60ce0540138051e60cc0540130051e60c00540100051e60ba05400e8051e60b605400d8051e60ae05400b8051e60ac05400b0051fc0f303f008ff01e607c011f983c00e0023f30700180047e60c0020008fcc17403a011f982d806c023f305700b8047e60ac016008fcc150028011ff03cc13c07e00f7e03cc13c07c00f7c03cc13c07800f7983c013c07000f79838013c06000f79833013c04c00f7982e813c03a00f7982d813c03600f7982b813c02e00f7982b013c02c00f7982a013c02800f7f03cc13807e00e7e03cc13807c00e7c03cc13807800e7983c013807000e79833013804c00e79830013804000e7982e813803a00e7982d813803600e7982b813802e00e7982b013802c00e7982a013802800e79827813801e00e7f03cc13007e00c7e03cc13007c00c7c03cc13007800c7983c013007000c79830013004000c7982e813003a00c7982d813003600c7982b813002e00c7982b013002c00c7982a013002800c79827013001c00c7f03cc0fc013fc07981f0027e60f0038004fcc1c0060009f98300080013,0xe3d0e010dc50d890d4d0d110cd50c990c5d0c210be50ba90b6d0b310af50ab90a8a0a5b0a2c09fd09ce099f09700941091208e308a7086b082f07f307b7077b073f070306c7068b064f061305d7059b055f052304e704ab046f043303f703bb037f0343030702cb028f0253021701db019f0163012700eb00bc008d005e002f0000) else (0x13808f2015002f4032015ac01a00bf006802e3805c00f3803c00f1c0120079c012007b802400fe009003c600bed4757fe07c03cc0fc078fc07c03cc0f8078fe07983c00fc070fc07983c00f8070f807983c00f0070fe07983800fc060fc07983800f8060f807983800f0060f307803800e0060fe07983380fc04efc07983380f804ef807983380f004ef307803380e004efe07983300fc04cfc07983300f804cf807983300f004cf307803300e004cfe07983000fc040fc07983000f8040f807983000f0040f307003000c0040f3067030009c040f30660300098040fe07982e80fc03afc07982e80f803af807982e80f003af307802e80e003af307002e80c003af306702e809c03af306602e809803afe07982d80fc036fc07982d80f8036f807982d80f0036f307802d80e0036f307002d80c0036f306002d8080036f305d02d8074036fe07982b80fc02efc07982b80f802ef807982b80f002ef307002b80c002ef306602b809802ef305d02b807402ef305b02b806c02efe07982b00fc02cfc07982b00f802cf807982b00f002cf307802b00e002cf307002b00c002cf306702b009c02cf306602b009802c,0xd6d0d5a0d3b0d1c0cfc0cde0cbd0c9d0c7c0c5c0c3d0c1f0c0c0bf40bb80b7c0b400b040ac80a8c0a500a1409d8099c0960092408e808ac0870083407f807bc07800744070806cc06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 11 then (if page < 10 then (0x1e60d7f306af203501980c80628213f417a0adfd06082f70417a09dc105e82b7f417a0bbbd05d82b70417a0bbb90548267e41820b9c105c8267041720a9b905b82a7041720b7f405e02e01640a404a528256f412b7a0a5b904adc8296f41735a0a9052e582ac1175609b045e582341175608d045cd82341178e0a7043d3825c10f8e089043d3822410f16087f2075032fd03c81d6e816c037f407a01df405a01dfa04101ec101e8076080f405bf407a03bf407601df407602d8203d01df901c8067c810407304072029f203901bf203700cf2037014c101c80dfa8056500afa015e404bd4067980579019f6037019da025002d2025002d6023,0x7c507b0079b07520730070e06ec06ca06a8068606640642062005fe05dc05ba0598054f053a0525051004fb04e604d104af048d046b04490427040503e303c1039f037d036803470326030502e402c402a30282026102400220020001df01be019d017c015b013b011b00fa00e600d300c000ad0099008600730053003300130000) else (0x1c506701038a0ce06071409c040e2830009dc405d710075c405b71006ddac1fc07eed60fc03e7683a0eb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da82c0da62bff6907f03f00fc07caa80860420018009f00f305b0104073f00f304c01840b2049f30640122000ff079833c17609ff305f02ec13e09d01d7982f81780bb04f0270075e60f00748320151fe0f306782bc13ff00f307803a41917e04001fc0fa06e02f00f807700070830417c0bc0580267b81760b0057829811dcc0d6064031c10d0007f83cc1dc0bef807983801b20c88003081780b005001f008003e01a0077883841820be05e02c0133dc0be05802bc14c08ec105f02f0170081018ff03c01de0ea073033a800c0040010407c03001050018008002080f007002f01058010006102e013c09a02000fdc0100071036018409e030017f1419a0c9b802000e2068030813c06002fb002000c205e02e01400412e03700f806002f015009b0417604101df0830417c0bc05c02c0081c20de06e03601a00c1f3059fd83cfdc1e7ea0f3f3075f9839fcc1cbe60db,0xcbd0c9a0c770c540c310c1b0c050bef0bd90bb40b8f0b770b5f0b470b2f0b170aff0ae70acf0ab70a9f0a870a6f0a570a1809d9099d0954093208e8089f0849080d07d10795073106da06910655061805dc055f050904c00477042e03d70373030f02ab0288022401cd0176014700f100a80093007e00690054003f002a00150000)) else (if page < 12 then (0x17401e609e00f7982e815804101ef983c01da0cc0567982b81580ab04570307981fc0de064017c001fa0f307003041390007e83cc1e00c505e02b2000f907983c01820a88003e41e60f005c02a3b5840418207c03c70235783cfcc19e0be05e02ec15c0ac027f9834419e0c50488213cc1780bb04f80bc05a02be2030417ff00da06b035015c0780177203501980c805a02a00dc04401f00bf803a01800b805702b01520a605200c3cc1c006a03301900c17c04001f40e806c02e00f25c06e01f00c005e023bf02000fe07d037017807601ff305f02f01760aa01d75638b83a81cc07103780be5807103280ec05e02dc104e826813208caa808402780bc01e004f106082f81780b80500103901c40d4069014808802400a0030013901c40da066016808802400a0030013cc1780b80520252aa021009e01f0078013f81e60e006f827bcc13809804a8213cc17c0b805b8278130036f80798260082039f307802f81700af05481c006df80e006e83681a809ce006f83681ac0ce04f7503681980cb0456d02e813c09b04543c0e406a0330190045c80b405602a008802400a003001256022009002800c0049681d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0c002065e31a82e8075c08dda0e00306da35783581a805602a6d836183580adac0d0e0ce02772c38b83980cdc58dda0e403270236c83680b5ac0d0e0cc0267563a083c00e1d58e5a0ea0355540450210014004ed20fc07c01f00f1dac1f0078,0x11851153111710db109f105310090fb20f680f1e0edf0eba0e570e0e0db80d950d3f0cc30c460bfd0ba60b5c0af80aaf0a560a0c09d00984092e08b2083607fa07ae0772073606e006a4064105f805af0573053704ed047e043403dd03ab03790347031502e302b1027f0233020101cf019d016b0139010700d500a3006400250000) else (0xf307801c00d406603276b08003cc19a0bb03e76b08003cc1920c103c6af07981fc0be05400fe870e283cc0abfa0f30760370183f80f30768330159fc0e006f83681ac0cef305f02ec15a09a045eb1079fe83cc1d80e105e6af07981f40ba05600ef983b81bc0cf065023810c04edc05e028013a09a04676b079833c17c0810388187cc1e00bb04f0100063c507983c00e0055f307402e016c0b005702a4149c507982b80aa02ef307802b8150031008f9833813c0408083fc1fa0f303c0103cc19c0be05d82780594006001c408203e01e00e0041e60ce04f007bfc1e60ee06f033bcc1d00be05b82bc15209e048ff03cc19c09ef907983601900b70544001f20f306c02de000f307803801820a103e01e00e1fc0fa0790278134076037f306e02ec12007c0380043f01e60f00768333cc1c20b804c82400f00700087983c012005102781278183cc0fe0710378192e903cc120084027807c01e004f306082bc15a03a0085f8079830417009401600a38183cc0fe06f032013f8a0fe07981f80abc08d860f302f813c03ffe0f30770378183e60c1048fc83cc1d00d8060fe03cc15809c01ef141e60c105f02dc15c0a8ff07e83cc1c00c104e7141fe0f306082dc13c098bc03b01b807c03a0190067c03cc16c09801cde02c015a0aa0520233f01e60dd0660273e01e60e906402a3e41e60e10608267e41e60e106c0307f41e60e10668307cc1e00ef06702bbf81e60ef06702bb5783cc0fe05f02a013fc41d80e807083401820b0f305702b015608ff304f824411e084,0x11b8116f112310d7108b1059101d0fe10f980f4f0f370efb0eaf0e4c0e030daa0d610d240cc10c840c3b0c0c0bc20b790b150ae60aaa0a470a1809cf0992092108cc0876083a07d7078e074206dc0693063a05ee05b105650529050704cb048f043803ef03980343030702be02820246020a01ce01920156011a00ce0078003c0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0xee05802bc1540a60474001e20ee07603a01612c03600c005a02a0067403601a00c90630223601700a004c8258111a00b0050024411c0888003c41d80e806802c2000f107703a01a00b08003fc1f40f606f02fb7817c0a004f826811d900a804c0240112084c6053025811c088043fc03c01d20e60720323e01e00e90730390151e00e907303901900a8a804c02401120860427e03b41d40e406602b3b01780b005682a8119d80bc05802b414808ccc056027012008d0427e03c01da0ea07202b3fc1e60f1070833e000ff079833c17df20f3078836016fd40ba05602ac115fa0fa07c8370183d80c105682a411955003e0110078012aa071422008402800b404001100600200091c01d807c03a0190067f03c81840a003700f8067880fd078830415f1e01f00dc04001f00d004400f4107f02ec16e0ae04001fc0dc03e01d80dc06002f00771416e037c105f02e016009f04e8102d81200360084001fc0fa06e03601780b604d01f4001fa0fa07a033418a0bc8003f81e80e206e03601a00bc05001f71417603bbc02000fa07903b01a0071dc0be05802bc13608bc805402601120860424e817407a01f00ec05401a8003f41e60f1056f140ca04de2010407fe20e406a034419e0c50427503681960ad0488236d30270039698130018e406a033018a0a90488227b817c0b005782a811d9809c0480234114084e283e01e607802afc03cc17a08102080b7880f305e80b6d383f01e607cf307001800b405602a5540050018009e60f106702f815e09ed006602801380910470228110084e203cc19c0bf,0x121811cf1185113b10f210a9106010160fcc0f820f390ef00ea70e5e0e150dcc0d830d3a0cf10ca80c5f0c160bda0b9d0b610b250ae90aad0a6e09e109970942090508a107ef07cc0776074706d70680060305e00589054004f704a004630440041d03c7037e0359033402de0295024c020f01c601960164011b00e900a000300000) else (if page < 15 then (0xff07e83c41dc0d005802b63006102b80dc04001900a46006e02000c8050022007b001f40c204f026810403f2e03700f806002f013002f3c1920a604b02381100878e01f40c202000e8050019c20c105f02e015e0ad0207f833c17c09f04d025811d0e027007802000f005001afc08003f81e80ec06e02f5f010007d03d01d00b803c9701b807c030017809801d6004001840bc05802800825006801c00c00520260124b00d803c01800b4054024bc01e40ec07403401600717804001e40ec07403400e220050010004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03e01780a804c00e9701b806002f015009801d7004001c40dc06c0340142e008003881b80d80680185c010007103701a00a0030b802000e206e03601400610007e83c41dc0cf06682c23005801c008003201600a46007002000c80580280088e00f004001d00d0050019fe0f3078837819e0c1ee06082ec15e0ad0474001fe0f3067830415fe20c905c02b4152088e106082f815a0a90204001fa0fa07a0370177fc0bf05d02d815c09e8003841bc0dc0680282020fc07c03c01c00c08083f81f00f00700303f81e00ef075039815d0107f03f01f00f00707402e01600a90530223a01600a90530290111940aa04d023811808bec05802b41540a40467803001620ae05602a3c01800b105702b0121d80dc068033419408c8003fc1f40f6077037bf41f40f407603701790007f83e81ec0ee05f4001fa0fa07a0370179f00e006c83581a8098e006c83581a80c804c5e010007903b01a00b1c00dd06d035019809cfc07003741b40d40666f02f813e09a04b023b4016009104702301117c0b005782a814c08e,0x141413be1367131012b91262120c11b5115f110910b2105b10040fad0f560eff0ea80e510dfa0da30d4c0cf50c9e0c470bf00b990b420aeb0a940a3d09e6098f093808e10898084f080507bc0773072906e00696064c060205b9056f052604dd0494044b040203b90370032602dd02930249020001b7016d012400db009200490000) else (0x7982f81780b70548264115e60d806082d813c09d04cc7809e04101b807c034019bc02000f207603a012407119023009802c00e004001ec207602f01600ae04600b58409402a00d003801800b88812805401a00700300171f023009802c00e004001ec007f03e818409e01d008df80fe07d038813c07601fb801fc0fa07102800bc05b7e03f81d80e206102780fb601820a004c8258111e20ee07603a01c20b0e203fc1e20c105c02b7a01700b0054829010f780af05682a411808be203f41e20c105c02c3b583cc19a0ad04e81f2000ff07983c017c0ae8003e41e60e005c0263b019a0c105682a413b6e0b00548290132087ee05f02bc1540a90477982f816e0a904f821fcc17c0b704f826406d0007e83cc1c00bb04e50017608002080ec041bc0c105b827c13208ee106082ec15e0a90204001820bb05782a40812a03500b805802b0057101e60ce056827bf41e60f10668307e41e60f106082a7c419a0ad0548277fc1f20f306c0307fc1e60f106082bf0413a09904b02239816c0ae054029f9816c0a8053821ba81740ae05602afa81740ae055822b9816c0ae053821b901580a805282136817409c04d822b5816c09e04c025f5816c09804b821b5013809804a8213880cf027e002000f207602c010407c03c010006402d0007903b01d00c205e02c0140070020c0036010407603801780b40480208003e81840bc050010007402800c8f017807c037010007c0340198f01fc09e03e010007c034011f305f02ec1600af05302441173a05d01fc0b603e01d80c803b7e03f81d80dc05b02780f807718034812408a03801000640297804001e40ec07103280e2f808003e81e80aa04501e5e010007903a015c070017,0x138b133512df1288123111da1183112c10d5107e10270fd00f790f220ed90e900e460dfd0db40d6a0d1e0cd40c8a0c410bf80baf0b660b1d0ad30a890a4009f709ad0963092608ea08ae0872083607fa07be07820746070a06ce06920656061a05de05a20566054304b9043c03cc035c02f80294023101cd0169010500ae00570000))) else (if page < 17 then (0x3341780b005682a8149dc0bb05802bc15a09f04763406682ec05c02c0146b032e8714098048d5c1c502601232e03b015203a01700b2aa013402200d00373e376f982f815003a0140078039f20f30788384193780a003e01880b404001f00b004401c008aa8049008802801355009e01100780123806102680f004001d00a00332e03c41dc0be056823807402e8003081780b005001c008003201600a4d816c03e01c00dc04c013d5e0da06b03500fe06102f8152ec14009d04a02301177c0b704f82741340990474b809e03e01d80c005e02d01376a381c780bc04f01f008003e016008f603841a00cd06502b413bc0c1c807203501980c93a05d01fc0ba05b01f00f0076032f1074033c19a0af056f0207981680ac0548f016c09e03e01d808003e00e8f01840b603e01d808003e00e8003c81d80c205e02a8140070020e1058024411c08c04470833c17c09f04b02463803c0100074034014008802f5707140cb9701e60c105782b4075bb01b40d606a63605b02b806c02ebf00ac0165f805400a357033809db6c1b405acb80c002065c05d00eb1a02d806d8d015c02ed600ce0660138099f80f007503901780b005682a8149ac019c0ae02700bb8a13a03d00f807803b01b806a5c07f03580f806002f015003a000f1076034019e0b0057c001820be0580280081c20bc04e826812808cee06f034019e0ca04b821f2c15c0ac055f10182041ff07d03d81dc0e106082fa000f1077034019a0c1056f101e60f006e033813c070e204b80e206701f00bc05b2e02780f806002f015009a5007103280e006002901350018008002080ec06e030,0x1296124d11f711ab116c113a10ee10af1097104110050f7c0f3d0efe0e9a0e340db70d600cfa0cb10c5b0bf70bdf0b7b0b250ad90a680a1f09e0097c091808a8085f081607b2078d0741070f06d006ab06860661063c061705f205cd05a8056904f904ba045603f2039b0351030802b202830260020a01b3015c010500ae00570000) else (if page < 18 then (0xbc04d81e20c905b02c015209904001e40ec03e01c00de5c0ae03901b80c803e01b80c005e02d009003800980080037010407c03c01c00c005e02a0075b02000fe076037017807c03801b80c802d8008003881b80d805002080f80780380184001c40dc06c02800f806002f013003bc81b80ce03e01b80c806002f015005ad80bc05801f00dc04c02000f806401d0007903a01a00c205e02c0140070020fe07d03d01e40b804f01f00f006f780b004f01f007c0320160088023901a80c8037017809c02400a0025f810007f03e81d80dc03e01dff03e81c40c205e02680ec0417e03f81e40e206e02f00f806f1e02f00f807602000f807401dc80d4066014809402400a0034001e40e206e03280ec05e02dfa07403881840bc04d01e008220050010007402200e00580223806102d80ec04001d00a4780bc03b010007c02c00e88014005a02000880380117c04001fc0fa07402680ef8812e03881ac07c02f014cb00e206b01d80c005a024be02000fa07403580ec05b7004001c40dc06c024811406100070830417c0b80580276e008003e81c40d004f01800b71a03d817c0b8059025806dc507c83cc0838008003881b809e04d02080e006002d0106af0b003cc10007d03081780a002000cf983c015009002080c78a0f305f02e016e0ae0547982d815004101cf0307e03cc0e206d03301938b07141e7fc0f305b010407e02ff3057013c02200f0027e03cc15804101ec001c20c105e02e01600af04ff101f2091e203cc1780af056827c123e60f0054026008203100c7f03cc1e00ac04081040592808e00f0070030014809804001d00d00165803c01800b4054009002cb80e206b01f00ec06002f0134a00e206702080dc0520249701c40dc03e01b80bc05200ebe01f40f40740360184079c403f81f4041e60e003001000217e03f81e80dc05702780f806f9783880c004e0100039c4067827c134099048cb80e206e01f00dc05e02a014e3405702a006e027c6c5d105702a006e027c680ae05600ec0575f8120010f907983a01c20b8,0x176016ae1609157f14f5146b13ee137212f512781209119a112b10c7106510010f9d0f3b0ed80e760e120dbb0d640d0d0cb60c5f0c080bb10b4d0af60a920a390a09097f08ff08b6085f082307ca07a5075c071306d70673065005f905a3054d04c2046b040703b0034c02f502c50289022501d9018f012b00ec00a00061003c0000) else (0x8003f81f40ec04f01d808003e01d0075b01d80bc04f01f00dc05201f00c8047f81f40dc06102f01700a003b01b8082000fe071033817806e03001780ab8817e09702000fe06701f00c005f0007f03e81d00dc06c02f00ec06f780b004f02480f806e01f00c8046000fa07403081780b605001d8083f81f40e204f01d808003e01a008f102f011804001e40c202000c8022dc10007f035810407603701800bf8a11003080b40400110070030011e60f106683141820af05682a40518007903881b80a004101f00f00530007d03d01d00d803e01d80a80352c08e00c005a02a010007403400ce204b0238030016808003a005aa812801800a404c019005001bf81f40e204f01d807c03a011b001fc0fa061028013c09a0208003c81c409203001480800332e038819c07c03701800bc0557c08e02000fa05b01d808003b0007d036015407602000f8076ec0fe07903880ec06e02f014cd816c04101d80dc04c016b802000e206702800bc0536003f81f40c204f02680833c1920af054825811c0878e017007602000f80740197003e81c40dc06802800c23809c030816c07601d00cff83c41820bc05b82c0081c509b01d808203b01b805be41e20c105f02f015e040be02000fe07d03a01b00771c03e813405a02000e8052f808003e81b00c205b01df100fe07d03880f805e02d8f01fc09e02f010007c035c405f02b413e09d048f983c01580a802080c78419a0c10568274129e60be05d82bc15a03af305f02dc15e0a901b7c83cc1e20e00608263fc1fa0c105b82c00812803400dc05e02d014cb006002d015007400b7803f81f40f204901bf3f07f03f00fc07ce7e0fe07801f80e174813809000e00432416e09f04e82672f03001200400085d204f024003c010ba40980480060021e20c905682a4133cfc1f80f003e01c3a083c015007001474107802b80e002ee806082b41520a6e203841820b0e06023,0x15d0155314d6145a13ea13791309129a122a11bb114a10da10690ff90f890f190ea80e440dde0d7c0d180cb50c510bed0b8a0b270ad00a790a2209cc0975091e08c70871081a07c4076d071606bf0668061105c7057e053504ec04a3045a041103c7037d033302f402b50276023a01fb01bc017d0141010200c30084004800180000)))) else (if page < 22 then (if page < 20 then (0x12802480dc06002f01680a63c06102780f804001f00d003b3418a0c104e8268133fe0f1076034019e0c10585f010007d03a01b009a01d8003c41dc0ec0648314161ab838a05102780475707142e008003881b80d804f01850018004101f00f006e0300106ae0e281840a204fe204001820a0e7e0fc07802040fe061d6065d0e283301913605b01d807c03b01c00dc04d780b803e01e00ec04001f00e80380198d01820bf01b00bb5707140ab3605b01d807c037013005b58197438a065d6065d0e281c40a204f8003f81f40dc05e01f00ec05e02000f807401dac0cba1c5028813c0231802c012405202000c805358197438a005fa05f02ec15409a01d5f010007d03d01e409a04501e4001f40f407903081700a004901e0083c41d80e8068033c1600afd106683141780b00568293341960c505e02c015a0a4d106483141700b005482926c0b603f81e407c03b01c00dc04d920c505c02c01520a60527402e01600ad0548222000f106483141820b805b02c015c0ad054c001820be05682a4081ac0cba1c5030814409f1c02e008003a01a0066b032e87140abc5060014401f1803c815406e02000f80670010006802080f807603701780a4011c407982b413e08bd5c1c5002df81fc08003f81f40dc06402f015006e02200f804a000e106082f817009d02055402780bc01e004e807303041700b605702b4153d80c105682a81530007f03e81d00dc05e02680f8077dc0c105f02dc15e0a90476af0b803f8100071036014008a030017f7034019e0ca063030411c0419d02e80fe07d01f00f007603201563405b02b8150027940114070030014809800bd00e605c02d81600ae05482934419a0c506082b4153c0c1d40e607201a80cc064c004001e40d005802080f807802000c8023000fa06102f014009a04101f00e004155028206e027812407c03701800bc0530007f03d01840ae05002480f806e020bc05c01f00f004001f00e806801c00c,0x164115ea1586153d14e71490143913fa1387132312e412b41268122911c51149110a10e5108e105c10100f790f2d0ed60ea40e5b0df70d7a0d240cce0c780c220bb10b5b0b120a870a3d09f109a70975094508ee08710834080f076a071306d40671063505c5056f04ef048c041b03dc0385032202d9028001f6017900f9007c0000) else (if page < 21 then (0x504100079038819c06e030014e483141700b005682a414d0007f03e41e80e807302e016d5500bc03e01c008003e01900a004401c00a0027e83841820be05c028008155008a01d008803400d780b803e01d808003e01d00c803a3004901b808003e01900a4700aa04501d808003e01dd6065d0e282000fa07903081780a003c00e8066800c003e81c408203801800823c05e01b80bc04001f00c803b57071416c080030817809e04c010007c032011e806082c015a0a904472035019e0cc064831415e0a904e8246f808003e81e809a02d00ef883341820ad0548233880bf057dd207f03cc13c090030817c021fc0f307803bc19e08fe2050410007903081540780380100076000fd07a038019e0cd06002c015a09e0488238041da42f00fe07883b01a00cf05802bc0fc07402c00e2740ba01f00f0076032006802ff81e609503f0070031800bb05b82000fe06e02f010407c03b01b80c005fc405f827f880ff05fff83cc1dc0cf05f027f2f030417e0b701d00d805dac0cba1c50b002000c205e02c013c041fe0fc07d03e01ec0e006f033c1800beba00dc0608230038018c680b604f010407f740120010ba009800c5d004f007ae80270039740b4e022ba45a90115d22d3827804401ebb04f826c10c084de05f02ec16e0a004f8238109f00f007203201700b00548290111d00c805c02c015a0a904c0240109dac38a0fe07c02000fa06e01d80dc035f80f007503901980c105d02c015c0ad054f883841820bb054827efd02b012004101880bfb585f81fc0f804001f40e203b01b80bee008003881b80ca0500187a03041700b205682a41298d016c0ae03f80ff2e02e816c08003f81e40dc05e01f005ad80fe07903881b80bc03e01c00dc064016bc03e01c008003e01900b005001c008bc05c01f00ec04001f00e805001d7e01580a802080c6f017009a03e01e00ec04001f00e804401dfe0de068033c1940c605782463c05e01f008003e013a003000f206102080f8078020d006782bc15a0910460223fc19e0bb05782a414c091,0x175716f3169d1639159f154914fd148e143713e0134612e2127e11e4119b111e10c7107e105b0ff50fac0f2e0e890de20d7e0d350c910c6e0c4b0c020ba90b290aac0a600a2109fc09d709b2098d09680943090408c8086507f507850705067b063205e60566050f04b9047a03fa037002f40285024601bd015a011000ac00560000) else (0x8a0430213e01e00e406782c015e0ad054826412c08e043f7037817c0b0057828013e08e0426c02801320960445e026c0b604001e40e805701f00e006e026fd07d03b01b80b005682338a0f605f02e016e0b205371427407d03580f0076037017e082c015a0a904782123c06102f010407c01f00b003bb583f41ec0c103881a4093740b6056027808203f0167883b819e0c105f02bc154084e284e80d603e01d80dc03e01db802000e206b02781340610007903401840bc05001c00a4040019008c001f00ec070835019a0c806282f01600ad0520280131820be05c02bc15a0a00206ae05b027813809802f013c08203b0104001fc0f205e02780dc05e02000f80667813407c03b00f807403201600a5e02480dc05e02000f806402800e8003e81e80f206102f014009a04501e0082e008003881b80d8050014de02e81600ae056829011808ac205e02680f807602000f807402200e80030417c0bc05782a4081c08d866ae0e283681ac06102e816403bf20f107483501980c50424b00d804d01e00c005a02900ef703841a00cf065031815e09fd841c506a7101fe0f3060813b880f3078030413a0319701b807c02f0150098023c081e606102d0164093c081e607903081680b3abc1e60e004001f40f207103081780a003b01c00832f02e816c09e02080fc06f8d8ba20ae05401040635500bc05c01f00f004001f00e806401c00c0027101fc0ce05681f809c0108003f81b80c205e02c815c09e03e00f80463c07f02780f807602000f8074023c407d02bc15a09abf02000fe07a03c813c07c037de05b828013e09a0477703041600af055027c11dc406082c01411803c812406e02000f80640116c07602f013c07c037013008003e016008fd03c81840bc04f02680b4041fa0f907b03a01830007103701a00a003801800a404c0248e013407602000e80680333c09203e01b808003e01a00c8052000fe07903a01b80d005e01f00df5783f81c006102f815009f00070836019e09f048f0307801c35783cc1c007902d01640a9fa0f107703a01a00b0e2813400b820b805682a414c088,0x17f417d2173b16cb168f160415ae155714f314aa144613ed1397133412d0127911ef113d10e710670fea0f7b0f0c0e820e2b0dc80d4c0cf50c750c1f0bbb0b580b330af60aac0a550a0909bd091608bd087107d7078006f60685064805e4059b0545051504b1042703c50389030c02b5024601d6017d0133010e00b5006c00490000))) else (if page < 24 then (if page < 23 then (0x65d0e283cc1c20cc06081fc0fa06e02f00f8077c507983c41c20c105f02dc140040cb80f3060827c07401cf306082ec13e09d01d7c83cc1c20c10568280081c0c1820ad05002040fe07d02076b07983841920c103c65c079830413e09d01d79838418a0c104f8274133c0c23e0f303f81f40f206402f015008203e011004b8a0fe07983c00de04fd5e17e07f03cc10007f03e81900a804f01f7141fc0f306082e40fa04f00f8058021fa0f3078838413b0006082f01700af05001035783cc1c0060e0617e07e03e01e607f032017809e03e01dfe83cc1c20c105e02775783cc1c006002a4001e20c105c02b4140040fd07083041700b00500102000fe07d03c81b80bc04d01f00ef2e87141e60b605702400fe079038813c07c03000865d0e285c01e608003c81c409e030017ff03cc16c09004001fc0fa07903701900bc05402480f8044010f306082f817609a01d71410007f03e81b80bc03e01e00ec06e01af804001f40f206102f01700ae05001bca00e206502080e0052026bf02000fe07902f013c06e02fbf01fc0f207102f013c07c037f907b03d01e20d805c7883341760b0056821bb819e0be05802bc14c084e203b81600af04f82138812e07e03e01e60c104001f40f207103701840a0030017eaf07983c01c008003e81e40c205e01d80e0040011e203e81780a004f825810c084e807203501980c505802bc15a0a90488237901a80cf06282c01520a00488212c0027812004f017803c009c507c03c419e0cd06002b41500910425d0060828413c03700e005f5783c01b40d606a01c2e8026006e02200b80280099209104502271a15f826c12e09402d815c0a804201b809e04501f00e006e030017ff03e41c20cf062830413c0990307101dc0b00578238109c405782a8152091ba00c105080700317401820a100f0072e8030414201e00c57827c11e084ad048823410d8a0a904882281139e09f04782132415208a044e682b411a086ee05f02bc15a0a90470212bf1554025600aaa09000900433c15e08f04257824411e084,0x176716cd165c161015c71571150b14bf1473141d1376132c129f122111e5118e115c10cf108610470ff00f9a0f2a0e830e030d380cef0c640be70b900b2c0ac80a7f0a3609e0099608d7083007cc074206d2067905fb05a2055604fd04ce03f30383033902fc02bd027e023f021001e101a501760147011800c2009d005e002f0000) else (0x1c407f838418209fff079838419e0be057f6b0e203cc1e00c105401e00218d02500f807983c015004101b80bc047c0c38814107981e40e204101800bc053c407982f412203000ce802c013e09b0488230111c404001e40d00580208080033c407983c41820b80580240021e60f006002b0150031b4e0f305700bb880ff07983b819e09ff3035019006e02f0138028009e60c005f027c0e206f02000beaa83cc1500280117101fc0f306082c00fc02900f7101fc0fc07982a0051e60f005602a0062011fd066830415a0a90467983c015c0ac0188046300f8079838009203800c8050023c20cf06082f813e09604755507982b0059e60e006002f81760b702f8103cc1bc0be05d82dc13e099048e5d0e283cc18006102ff0307981bc0c804f017eaf2aa03cc0a801f00d806402e004f3010f030b883cc10007d03c81c40c803b01b80b6000f106082f01520a00207982b415209d04cfe03cc17404101efe03e01e60f004081078b83f01f00f306002000e204f024810407c03c01c00c005f7e41f80f807983c01800ae04001b808203e01d80df880f306082b015009c04c0213c81c40c205e02c013c06002f0148077880fa05e028013e099048821bfc1e60e106702f815c09fe283cc1c20d005e02ec14009f04e8247880f3070833c14009f048f141e60e003f817c09fc507c03cc1c20be05d828013e09c048e001fc0f206e02f010407c03c01c00dc061c0c2fc0f305d02d810007f03c81b80c805e01f6b032e87140fe07d03c81b809e03b01bfc03cc1e00c005702a00fe04001f00dc01dc0c2fc0f304001fc0f206e032017807c03bfe07e03cc1e00cf06082e8120080032015009e03b01b80bc02000efc07983c41820ba04801fc0c805e02780f807803201780b4020004d5e17e08083f81e60f106081fc0c805402780fbb59ac0cba1c508083c418207f037013c076037bf03cc1e008003f81c00dc06402f00f8076037f307802d81580360188046000f1076034019e0c1057f141e60c105b827c133e60de05f02e816c0a004f827013008ee283cc1c20c1050027c13a09804801fc08003b0085b01fc0f206e030817807603801b809bab1c5c1e607f037813f8103cc0fe05f02a013f2e97441e60e1060828013e09d04c01fc08003b017e5d0e283cc1c20c1050027c13a09803f810007c03b,0x1a7d1a4019f7199119111891184717f1178d172916e016ae16641601159e155f14fb14b11468141f13d61365130f12dd127a121711cb117f110c10f7106a10130fd70f9b0f520e910dea0d860d0a0ca60c500bd20b7b0b310ab30a29098f090f088507f80720064805ae0514047c042603cf03850308026301e6019a014e00a70000)) else (if page < 25 then (0x65d0e285801e60e004001e40bc05002781378187141e60b604001f40f206402f00f807603700f807401dfc0f306000c7cc19e0c505802b4140091f3067831416009f04e8247cc19e0c505802741320910477983c017409002080e806397438a17f07e83e41e60bc05c02000e206e030817809f0007e83e41e60c505e02c0153c0c2fc0f304001fc0e206e032017807c03b01bfc03cc17c0af05681e0075f00f307802400f0041018f141e60be05b82bc153fc0f907983c019e0c506002c015a0a904f8247880f305802bc15a0a9f307802ec15e0a902000ec063e60f005601e0082031f90798244083e60f00560240082031f1075033c1600af05602a412208e043f983c419e0cc05802bc1580a80488223cc1580a80480104063e60f1076833c19a0c806282c015e0a8048f141e60f107603341800b005782a3c419e0be05802bc14c084f3078833c1980b005782b0153c407982c015e0a904ff9830015c031d5e0f307002000fa07903081780a805002480f807803700f803b5783cc0be054027807f5783cc1c008003c81d00c205e02d01500a0037f3070833c18a0b0054827c123fa0cd05682a41232e037013c07c02f015009803fc507983b81bc0cf06682c015a0a9048f020e283cc1c00cc040017809e03c00e8050019c507f03e01e60f006002fc1600ae05682a4123e60f00570240082031f305d82c015a0aa052027812a03ae203cc1e00c005682a4062010e203cc17c0b005682a7cc15c0ac0480104062010ff07e83cc1e20cf06282c0153d00d8068033c1920a904502131a02b8120041018f982b815004101880472e87141fc0f307882e00fa061028013c07dabc2f817807c03cc10007d0308150076037cba1c507983000fa06102080fb2e87141e60f1070030016007d02080efcc10b740aaa0f807981e3a003cfb587101e20c105e02e01600400106af079804ee815541e60f00386af0bf03cc10007f03c81900a804f02080ef5783cc1c007902d0167880ff07e83cc1e00e1e283e41e604ee060f303881bc0c804fbc04a010007903380dc060029c680f3060829806c02ee203cc13e09003881bc05e010,0x186717da171916ea1694163e15db158514d1146d13d3137d132712dd124611fc11991150112110d8105b0fde0f950f0b0e9a0e440de10d970d680c9a0c4e0bb40b510b150ab10a330999090108b8084807e4079a074406e1067e063f05f6056904dc047603f603e103a2038a031702f202b3022601da01900160011400b000640000) else (0xe204001fe0fd07982c015e07802080c7fc1fa0f907982c015e041f30600100063fe0fd07983b81c20cf,0x14c00ce007800490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1604 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9207 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x10000000000000000000000000000000000000000000000001a008000000000000000180000000000001000000000000020002000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9208 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9208 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9208 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9208 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9208 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9208 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9208 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9208 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9208 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9208 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9208 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9208 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9208 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9208 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9208 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9208 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9208 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9208 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9208 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9208 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9208 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9208 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9208 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9208 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9208 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 4, refAt (1600+i.val)<9208 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1604) : refAt i<9208 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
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
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_17 : i<1088
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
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
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9208, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1604) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9208, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1604
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbf017dc1acc05f70c73017dc0fa405f70829017dc0eac05f70a6304f34045e0af20117860d8045e178e0117806a8045e02960117808b80bee16c202fb81ed80bee078a02fb821080bee070602fb821780bee0ace02fb84d480bee13be02fb82b180bee0abe02fb82ad80bee0aae02fb851980bee0aa602fb858380bee0b8202fb846a80bee108e02fb801281a22022f0579008bc13f4022f0ac1008bc1284022f0bc7008bc1434022f0509008bc1404022f04ff008bc0434022f0519008bc1d94022f0341008bc045c05f70595017dc0b7c05f70987017dc048c05f7058d017dc215405f7056d017dc13e40e2102df808e80b7e0a9202df828e80b7e06b202df827e80b7e0a0602df81b680b7e10ee02df81f680b7e14c602df860680b7e024e03ae816ec15e405bb0c83016ec02bc05bb04a1016ec2f1c05bb066d016ec17f405bb02b9016ec022405bb007d016ec194405bb0833016ec101405bb014b016ec156c05bb010d016ec1d9405bb055f016ec047405bb0c7f043c40ae60af202b985e380ae60a0202b9827f80ae609fa02b9859480ae6151202b9822a80ae613da02b9850280ae6039e02b980a580ae60a3202b983b280ae6023a02b9855b80ae6024608768111c02bc0447034f0111c320c04470c7b0111c3124044703310111c306c0447050d0111c142c044705010111c13fc0447057d0111c1a04044705730111c15dc044706ef0111c072c044707bd0111c194c044705b30111c2fb404470c5b0111c01f40447022b0111c192c04470b010111c20240447078d0111c14f4044702df0111c0b7404470b0d037a4072e0aee01cb86418072e189201cb81988072e189601cb84968072e117601cb82778229a015f0c830057c31ec015f0c490057c0cc4015f02b90057c02bc039701cb0111c317c04470223017dc15f405f707bd017dc15dc05f70c63017dc13bc05f708a7045d4088e03960223860d8088e178e022382868088e0a16022385818088e05e2022383698088e163e0223838b8088e066e0223813d8088e04fe022382bc8088e1182022381a18088e05ae022385df8088e0a9a022382c08088e177a022382318088e08ba0223822b8088e0ca20223842a8088e021a022380a58088e0bd6022384c38088e0a32022383b28088e10ee0223809282ae203970c1b00e5c2f1c0397050d00e5c142c039704fd00e5c140c039702ed00e5c14cc0397071700e5c089c0397033700e5c29240397027b00e5c09fc0397028100e5c0d0c039702d700e5c0d640397057900e5c23040397043300e5c2efc0397054d00e5c0f240397045700e5c1a7c0397058100e5c118c039701cb0111c2064044708550111c033c044703470111c17ac0447014b0111c0664044709350111c27b4044707650111c1de404470ab9043b402be057200af8641802be18f600af8624802be066200af860d802be178e00af827e802be06aa00af8111802be05da00af817d802be0b0200af8231802be10aa00af8258802be0bd600af82b3802be0ac600af82af802be0ab600af82ab802be183200af8113802be160600af829f802be163e00af81e4802be158200af82bc802be0d2200af84d4802be0c5600af82e0802be015e0317819b80c5e04f60317813f80c5e0866031782a680c5e084a0317806780c5e01aa0317846a80c5e108e0317801282122015f03310057c306c015f0c490057c31ec015f02230057c0bb4015f02270057c2c0c015f0b1f0057c15e4015f02fb0057c1604015f08550057c13f4015f0ac10057c14fc015f03c90057c18ac015f05eb0057c0bfc015f04570057c27b4015f05670057c158c015f055f0057c156c015f05570057c320c015f02b90057c118c015f04b10057c0d54015f032f0057c2f1c015f0c4f0057c0c5c015f0a0d0057c0fcc015f08630057c127c015f00810057c02bc14ab0987052ac28ec14ab0b2d022340c5e0b020317842a80c5e0bd6031782b380c5e0ac6031782af80c5e0ab6031782ab80c5e1832031782bc80c5e07920317860d80c5e1352031782e080c5e09fa0317856080c5e0c56031785e380c5e18ce0317811680c5e0a9a0317821280c5e147a031782a780c5e019e0317801180c5e01aa0aec8113c306c044f057d0113c1a04044f0b3b03424088e1906022386248088e06620223862f8088e0446022782be8089e0f7a022782bb8089e18c6022782778089e114e08ba8111c320c04470c5f0111c0ae404470c7b0111c3124044703310111c306c04470bc70111c13f404470b030111c14fc044702f10111c2c7c044703590111c2b04044705790111c2304044705810111c1cb404470c690111c0f24044708550111c2ff404470c790111c18ac044705eb0111c09ec0447027f0111c089c04470223018bc2b6c086502b9864180ae618f602b9862480ae6066202b9860d80ae60a0e02b9828080ae609fa02b9828180ae6190a02b982c080ae610aa02b982f580ae60ace02b982b180ae60abe02b982ad80ae605720317817b80c5e18be0317863480c5e08ba0317818b8295616020a5580418295610620a55861882956187e0a5581ac829560afa0a55827d829560d2e0a5582f38295605e20a5585018295616120a558599829560d3a0a55817a82956053a0a08815cc0cc405730c49015cc31ec05730c83015cc321405730581015cc2154057305eb015cc159c05730563015cc157c0573055b015cc14340573050b015cc321c05730359015cc15f405730579015cc0bc405730717015cc0ae414ab0a550640c30ac1903077f05064295618f60a558643829560afa0a5586248295605e20a558640829560a7e0a55860d8295616060a5581ac8295606620a55864182956190a0a5582c08295610aa0a5582f5829560ace0a5582b1829560abe0a5582ad82956178e0a558286829560a120a5582808295609fa0a5582818295618be0a5586348295608ba0a55827c8295614aa0c898041832260e220c89827d8322610620c89853181c22190f03310643c3124190f0c7b0643c321c1905) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8900e7c2064039f034700e7c1bc4039f057900e7c2c0c039f050d00e7c142c039f071700e7c0b5c039f028100e7c09fc039f033700e7c02bc039f04a100e7c2f1c039f077f00e7c0b9c039f04fb00e7c0b94039f02ab00e7c045c039f022300e7c157c039f055b00e7c209c039f055700e7c20c4039f05ff00e7c0204039f0a3b00e7c280c039f031500e7c079c039f024300e7c28d4039f06ff00e7c0c9c039f01cf017dc071c05f704b9017dc254405f700cf017dc034c05f700dd017dc062c05f70199017dc251405f70953017dc2bdc05f7013103444073e178e01cf822c8073e089201cf85028073e039e02fb809780bee029605208111c158c04470c1d0111c159c0447056d0111c21540bd5011784148045e086a0117860f810ba011305fd0044c1dfc177d008380578020e19060083863d8020e1892008381988020e1836008382868020e0a16008381118020e1606008381788020e0da60083838b8020e163e0083819b8020e04f6008381a18020e05ae008380418022608620089825280ae2010703310041c306c01070c490041c088c01070b030041c31ec010702f10041c2c7c010706d30041c0cdc0107027b0041c14340107050b0041c1c5c010703430041c0b5c010702dd0041c0d640107027f0041c14fc01070c830041c02bc010704a10041c2f1c0107066d0041c1424010704fd0041c140c010700890041c021c01070083008bc045c05f70651017dc0cd405f704a5017dc12bc05f7) (ReplayFast.packedGroup 1 0xe7c0cc4039f0c7b00e7c320c039f008300e7c3124039f02ed00e7c14cc039f027b00e7c306c039f050300e7c089c039f04fd00e7c2924039f035900e7c1a7c039f))))
def a0 : List (Nat × Nat) := [(65,0x10007983c0180031), (68,0xff07983c41dc0d005d02c008203d), (87,0x7983000f0031), (139,0x1c507e03cc1c00c005d010407c03a), (229,0x3880f3078030013e031), (231,0x100079830015a031), (273,0xcba1c507e03cc1e20e006002c008203b), (275,0x3cc1e20ee06703001600af), (348,0x7141e60f007003000f207002f010407c03c), (366,0x38a0f307803801800ba056017807c031), (367,0xe283cc1c00cf05781e40c205d02c8130050010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c782ac8071e076201c780438245a02af057d00abc0d6402af04d100abc306c02af050500abc140c02af051d00abc1b9c02af015700e3c071c039f02c700e7c271c039f02c900e7c13e40e5901c7827f8071e0a0a01c7829a8071e098a01c7826081c8a02af04d100abc0ab402af09c500abc2bfc02af04d303ef404f60112013d8041804f606aa013d8057804f6069e013d8641804f618f6013d8624804f60662013d860d804f6182e013d85e3804f60a1a013d845d804f61602013d80e3804f606b2013d82be804f6027a015782f38055e05e20157863c8055e0a3a015780f48055e0a92015783818055e0622015780ee8055e0d52015784528055e097e015782608055e02420157859e8055e0a6e0157819b8055e05ea015781638055e0562015781578055e15ea015785df8055e1312015780ab8073e02a2090880e3c0224038f0c7b00e3c3124038f033100e3c306c038f01cb00e3c2c7c038f02f103de404f61836013d8580804f60a06013d8282804f60dca013d8287804f60a12013d827f804f609fa013d81ac804f60afa013d82f3804f609f6013d8178804f618f2013d808b804f603ae013d85fe804f60d2a013d8396804f60476013d827c804f6164a013d837c804f61406013d8387804f603fe013d80fe804f6048204de808bc0a6c022f029f008bc2c4c14050089804180226190600898057802260942008981a78022618f6008986248022606620089860d802260a0a0089827e802260a060089817680226044e0089858180226163e008981ac802260d3e008980448045e027a011780e38045e09f60117808b8073e04fe01cf80eb8073e053601cf857f8073e0f5a01cf811d81bfa022f0089008bc0cc4022f0c1b008bc3124022f0c7b008bc0bb4022f0227008bc2c0c022f0b1f008bc14fc022f0083008bc0bfc022f02f7008bc320c022f066d008bc15a4022f0565008bc313c022f0695008bc08ec022f0239008bc2bfc022f0231008bc045c039f0a3d00e7c157c039f022302cd4045e18920117860d8045e06620117863d8045e05da011781138045e189e011780448045e16060117834a8045e04760117857f8045e0462011786418045e01060117817b8045e0472011785df8045e0656011781938045e015e011781a78045e09420117809e8045e163e011781ac8045e0a7e0117817f8045e06aa011785e38045e022e01cf80678073e039e0281811180a0601be028182af80a060ab60281841380a060aae0281841880a06090e028182ff80a0601020281805380a0614760281801380a0618ea0a3480ebc306c03af0b0300ebc141c03af050100ebc141403af027f00ebc0bd403af02c700ebc16c403af04bd00ebc08ec03af07ad037f4071e05ce0c50809ec306c027b02ed009ec089c027b0b03009ec2c7c027b0579009ec0d64027b0357009ec14fc027b02ff009ec0bdc027b0355009ec2f1c027b066d009ec15a4027b0565009ec1584027b055d009ec1564027b04fd009ec140c027b0b09009ec0cdc027b027b009ec09fc027b02f5009ec045c027b0bbf009ec088c027b00cf009ec157c027b00d5009ec156c027b0557009ec17fc027b01c7009ec1524027b04fb009ec0394027b0c3b009ec18d4027901c785df8071e183601c781138071e160601c785848071e066e01c782818071e09fa01c7858f8071e06b201c7834f8071e09fe01c781728071e121a01c783878071e039e01c786148071e064e01c7811d81bfa027b0bc7009ec211c027b0359009ec0d5c027b051d009ec1edc027b0549009ec28d4027b00e1009ec009c027b08e1009ec27f4027b013d03444022606620089860d8022618920089863d8022605da008981138022616060089858f8022601060089817f8022605ee0089864180226015e00898250802260cda008982b4802260aca008980448071e038e01d780eb80a0603ce028182ad80a060abe0281811180a060b360281813d80a060a6e0281834a80a06045a0281811f82bfa03cf055700f3c20cc03cf007b051d4075e183601d781768075e044e01d785818075e163e01d7828e8075e05ee01d784568075e0a0601d7827e8075e06b201d7834f8075e0a7e01d7817f8075e06aa01d783368075e0ad201d782b28075e0a0e01d7827f8075e0a0a01d7862c8075e15fe01d7829a8075e055a01d780f08075e141201d783818075e05ea01d780eb8079e189e01e7834a8079e18ce01e781938079e047e01e780e78079e147a01e785598079e0abe01e782cd8079e183a042680e7c2f1c039f00cf00e7c045c039f00dd00e7c088c039f055f00e7c156c039f082700e7c155c039f094d00e7c17fc039f001f051c4071e066201c7860d8071e189201c7863d8071e05da01c781138071e160601c7858f8071e011201c7828e8071e06b201c786418071e18aa01c786298314201130c1b0044c140c011303310044c312401130c7b0044c0bb4011302270044c13f401130b030044c2c7c011303590044c1a7c011300830044c0bdc01130c830044c3134011306730044c13ec01130c550044c2724011302ab062b4020e19060083863d8020e1892008381988020e18360083827e8020e0a06008380418022605da0089829980226044e008985248022606b20089834f802260de2008980e780226011201c783a28071e185601c7827d8071e18aa01c781558315a011301cf0044c0cc401130c7b0044c320c011300830044c3124011302ed0044c14cc0113027b0044c306c011305030044c089c011304fd0044c2924011303590044c1a7c0113008900e3c1bc4038f034500e3c2064038f0b0300e3c1434038f050b00e3c1c5c038f02d700e3c0a04038f027f00e3c0cdc038f00af00e3c0d3c038f0bc700e3c045c038f067300e3c088c038f051d00e3c0adc038f055f00e3c1524038f061300e3c156c038f082700e3c155c038f083300e3c17fc038f007b00e3c28ec038f070300e3c0c44038f01d700e3c28e4038f0a9d00e3c0484038f00d100e3c2624038f0a0500e3c071c08b1) (ReplayFast.packedGroup 3 0x1cf809e8073e18c601cf81ac8073e015e01cf81a78073e010601cf80448073e0afa01cf85818073e18f601cf81788073e161201cf817a8073e02ae01cf827d8073e04f601cf819b8073e0a7e01cf82688073e06aa01cf86418073e094201cf85e38073e0cda01cf82b48073e0aca01cf82b08073e0aba01cf82ac8073e0bce01cf81518073e138601cf81658073e054a01cf86398073e09a601cf82758073e0e4601cf82528073e048a01cf81168073e019e01cf830b8073e15fe01cf80698073e062a01cf80f18073e038e01cf80e78075e073201d780438243a039f0bc700e7c1b14039f047b00e7c0f14039f086501e14071e011201c786418071e0cda01c782b48071e0aca01c782b08071e0aba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34f00ebc020c03af008900ebc15f403af0b0300ebc31ec03af02f100ebc2c2403af02f500ebc055c03af04fb00ebc320c03af066d00ebc15a403af056500ebc158403af055d00ebc156403af069300ebc132c03af02c700ebc0a7403af029f00ebc26f403af04eb00ebc0e6403af008704874073e0a0601cf827e8073e183601cf81988073e1892) (ReplayFast.packedGroup 1 0x3af01cf00ebc140c03af04fd00ebc306c03af033100ebc312403af013d00ebc318c03af035900ebc02bc03af))))
def a1 : List (Nat × Nat) := [(65,0x8003cc180031), (68,0x7983c4180031), (139,0x68033c1920c706282bc15a091), (158,0xf306002b4150031), (171,0x1c508083e01e60f0077037819a0c005802b415208e), (227,0x1e60c004e024006201c), (231,0xf3068830015a031), (235,0x79830015a09c0480234062018), (243,0x5f80560240082031)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b8094804ee0c1a013b82b6804ee0fd6013b84b7804ee0346013b8017804ee10a6013b8416804ee004a05968094c19dc025305670094c181c025305eb0094c2154025309010094c304c025304870094c1aec025303590094c306c02530bc70094c19b40253034d0094c13f4025305030094c13ec0253058b0094c2dcc02530a830094c05e4025308e30094c1274025301bd0094c23e4025301a30094c0094025300230094c211c0b5500df806a8037e183600df85818037e097a00df81978037e00fa00df83138037e066200df83368037e0ad200df82b28037e0ac200df82ae8037e0ab200df82878037e0a1200df82838037e0a0a00df82818037e01be01298279804a604760129834a804a60dfe01298550804a6066e01298136804a613c201298214804a60f5a0129839d804a6083a012981df804a60d6e012982af804a609a201298272804a61432012983ee804a6010e012982b1804a613a201298410804a610fe012980f1804a60af6012982c5804a60c6a012981d4804a60b7a01298094804ee04520b568094c2f1c025304210094c2eac159900df803e8037e0c4e00df80418037e04da00df84cd8037e17ba00df81b38037e00f20364806ac306c01ab0b03006ac01f401ab0627006ac0cc401ab050d006ac142c01ab0275006ac18a401ab0739006ac203401ab0695006ac0d0c01ab0355006ac0bf401ab02f9006ac08ec01ab023f006ac035401bf0083006fc249c01bf0bdd006fc0d9c01bf0373006fc01e406c900d5803e803560c4e00d5862d803560af600d585e3803560a0200d5827f8035609fa00d5806a8037e165200df85448037e08ba00df832f8037e086200df81b98037e08aa00df822f8037e13e600df824e8037e097200df84b88037e156e00df84248037e02fa0796806ac01f401ab0627006ac2f1c01ab0089006ac02bc01ab049d006ac035401bf0a3b006fc0ddc01bf0371006fc155c01bf010d006fc156c01bf0ab5006fc157c01bf056702b140356178e00d5800d8035600fe00d5841980356080a00d58205803560ab600d5855a803560abe00d582b38158a019f007d0067c189c019f066d0067c15a4019f05650067c1584019f055d0067c1564019f03bb0067c01fc122100af803e802be0c4e00af81ba802be00fe04088044c01f4011306270044c0ff40113007f01b54020e00fa008383138020e172606b6803ec0cc400fb0c1b003ec2f1c00fb034d003ec13f400fb0503003ec312400fb0c7b003ec320c00fb00af003ec128400fb0083003ec0d5400fb0089003ec04f400fb0bed003ec316c00fb0b01003ec04ec00fb0315003ec035400fb0b1f003ec0d5c00fb0359003ec15f400fb0b31003ec14fc00fb01ed003ec046400fb01e1003ec132400fb07cf003ec1bfc00fb0337003ec09ec00fb027f003ec0c9c00fb05fd003ec033c00fb00d3003ec037400fb00df003ec055c00fb007d0094c0f44025303fd0094c0eec025303fb0094c0e94025304010094c27940253094d0094c2b9402530a6f0094c2514025306a30094c04a402f7017b02ef4055e0942015785e38055e0a020157827f8055e069a0157827e8055e1652015781ee8055e0cbe015781e38055e0862015782118055e0762015782228055e1076015784f28055e129a015785728055e128a015780948055e02f605de808cc306c02330b01008cc141c02330aff008cc08b402330a01008cc1b3c0dfd00d5804480356190600d5809e8035618b600d585f680356010600d581aa80356015e00d5863d80356189200d585e380356049a00d58178803560afa00d582b8803560ae600d582ba803560aee00d580e580356163a00d58325803560f8e00d58329803560c9e00d5811f8035604b600d581a28035601a200d5806a8046600fa011983ff804661512011981cc80466089a011985f880466135e011983fd804660232015780178212202770c49009dc306c02770089009dc320c0277013d009dc316c02770b01009dc2fb402770083009dc0d54027700af009dc0d3c02770c7b009dc0cc402770bc7009dc055c0277024d009dc0bc40277057d009dc15cc02770575009dc15dc027701cb009dc2c740277064b009dc1f1c02770653009dc193c0277023f009dc096c0277053d009dc077c0277014b009dc01f4027707ff009dc1c0c02770841009dc115402770399009dc11340277033d009dc04ec038f011f03b24055e18920157860d8055e0112015786418055e027a0157862d8055e1602015785f68055e01060157863d8055e0662015783368055e0ad2015782b28055e09fe015782828055e09fa015782818055e163e015781ac8055e0afa015782f38055e0a7e015783818055e0d2e015785888055e03a6015780ec8055e055a0157829a8055e058e015781a18055e05ae0157817a8055e0d2a015786338055e047e0157816e8055e1566015785748055e00fa0422809ec0224027b0083009ec02bc027b034f009ec31ec027b0c49009ec0cc4027b0c1b009ec141c027b0501009ec13f4027b0503009ec04f402af0c6300abc0d6402af057d00abc2c0c02af02f100abc2c2402af02f500abc055c038f04fb00e3c073c038f01c700ebc075c03bb0aff00eec16c403bb081304a34075e09a201d7811d8075e0fba01d7838f8075e09f2063c80e3c073c038f050300e3c13f4038f0c1b00e3c0cc4038f0c4900e3c04f4038f0c6300e3c0d64038f00af00e3c0d3c038f008300e3c0224038f057d00e3c2c0c038f0c7b00e3c0bc4038f0b0900e3c0bd4038f015700e3c13ec038f027f00e3c09ec038f033700e3c14fc038f035500e3c320c038f04a100e3c2f1c038f066d00e3c15a4038f056500e3c1584038f055d00e3c1564038f031500e3c0774038f0c7300e3c1294038f00cf00e3c034c038f01ff00e3c075c038f01c70111c1b14044703c70111c021c122101ff860d807fe160601ff827f807fe178201ff80f1807fe0f4201ff84a382bfa03bb0c1b00eec2c0c03bb050700eec140403bb011700eec1a74058d) (ReplayFast.packedGroup 4 0x5ee010e017b82bd805ee010a017b803f805ee0036017b803e805ee0662017b85e3805ee0cda017b82b4805ee0aca017b82af805ee0b36017b82b1805ee13b6017b84d9805ee0ace017b82f5805ee16c2017b842a805ee151a017b82b7805ee0382017b8636805ee0346017b80d7805ee0eca017b828c805ee02ae017b81dc805ee0776017b8268805ee09e6017b811d805ee0c2e017b843f805ee03c6017b81e1805ee025e03a080abc2f1c02af050100abc13fc02af04fd00abc004c02af084500abc2aac02af082d02cb404f600fa013d8133804f604e6013d819b804f6010e013d82bd804f616d6013d8042804f600fe013d8189804f60cda013d82b4804f60aca013d809e8055e02f6015782ad8055e0abe015782cd8055e02ae056280bdc01f402f7033100bdc306c02f7050f00bdc142402f7050700bdc140c02f7083100bdc20cc02f704d100bdc139402f70a1900bdc13cc02f7023b00bdc185c02f7082100bdc078c02f70b5700bdc08a40b79015782b38055e0276015782f58055e0ade0854809ec01f4027b0331009ec306c027b050f009ec1424027b0507009ec140c027b03b9009ec0eec027b04d1009ec1394027b0a19009ec13cc027b023b009ec185c027b0821009ec078c027b0b57009ec08a40b79013b833b804ee0ace013b8303804ee0bd6013b842a804ee178e013b8280804ee09fe013b827e804ee0026))
def a2 : List (Nat × Nat) := [(62,0x3cc180031), (65,0x1e60f005b02b006c031), (68,0x1e60ba05601c4074031), (87,0x1f00f305601e00e2031), (103,0x1e60ac04f01c406201e), (106,0x1c507f83cc1e00ee06782bc116031), (111,0x38a0f307803b819e0af04581c406c031), (140,0x1fe0f3077033c1600af05602a412208a), (148,0x34387141e60e106603040fe071037013c07c03b01b807c01c00a), (157,0x1a1c38a0f307083040fe071037013c07c03b01b807c02200a), (158,0xe283f81e60f007082fc15e08b03880dc062011), (171,0x1abc23c0f304001fc0dc06102f01640a804f01f00ec03e011), (189,0x18d438a0fe07983801740af04f022c0e206e01f00dc062011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55b0047c155c011f0c110047c1a1c011f008f00c0c0cdc0303027300c0c099c030309e100c0c17fc0303043100c0c008c0303018100cac15ec032b0c0900cac0a14032b0c6900cac22ec032b0c5b00cac05e4032b07dd00cac24f4032b01e300cac0274032b03b100cac009c0d7d0181803e806060c4e0181806f8060606e60181827e806060a020181827f806061652018184d4806060ace018182b1806060abe018182ad806060aae0181860880606011e01818139806060bfe0181836480606065e018184f08060606260181834380606004601818133806060862018182438060604da0181819b80606182e018182c48060608ce0181841d806060cbe0181806a8060608c2018185448060618360181858180606097a0181819880606178e018182828060616d6018184f980606170a0181842980606006a018180d180606172a018180bd8060611a6018183ad80606080e0181818a8060609e60181811d806060fba018183d681bfa02f7035500bdc008c02f70bc700bdc214c02f7009d00bdc11bc02f7086900bdc2a6c02f7009500bdc152402f70181033d4023e0626008f827e8023e0a02008f827f8023e01be008f85948023e1352008f82b38023e0ac6008f82af8023e0ab6008f82ab8023e1822008f83438023e182e008f82c48023e08ce008f841d8023e00fa008f83138023e06e6008f832f8023e01aa008f82308023e1512008f860d8023e1606008f81988023e178e008f841b8023e10e2008f834a8023e167a008f81958023e0476008f811f8023e064e008f862d8023e17ba008f84198023e0862008f82bd8023e09ca008f84cd8023e094e008f85b58023e10ce008f84f98023e170a008f82db8023e090e008f805c8023e011e017b85ca805ee06aa017b8294805ee102e017b827b805ee09ea017b82b6805ee13d2017b81d8805ee132a017b822a805ee0152017b810f805ee11c205fe8047c02e4011f04870047c129c011f0bc70047c0674011f01a90047c06ac011f08d30047c0294011f046d0047c0654011f008f00bdc05fc109100df806a8037e183600df85818037e062600df803e8037e0c4e00df81988037e178e00df83368037e0ad200df82b28037e0ac200df82ae8037e0ab200df82868037e0a0200df827f8037e09fa00df806f805ee02f601c781bc8071e147601c781b18071e06ba01c782ab8071e146201c782ad8071e0aaa01c782af8071e160a01c782b18071e13b601c784d98071e13a201c782b38071e0d0e01c782f58071e10aa01c7831b8071e038e01cb85b08072e10ba01cb80e08072e039601cf834a8073e065601cf811d8073e047e01cf862d8073e011201cf82d08073e0af601cf82438073e017201cf86368073e094e01cf80868073e035601cf80d78073e0eca01cf828c8073e132a01cf81a08073e109a01cf82b68073e0d9a01cf8543802ba0397066d00e5c189c03970a3b00e5c155c0397055b00e5c157c039709db00e5c158c0397056700e5c17ac0397063700e5c2744039706bb00e5c306c03970bc700e5c15a40397056500e5c15840397055d00e5c15640397033700e5c09cc0397026700e5c0d840397036b00e5c008c03970c6d00e5c068c039701a900e5c23540397063500e5c11cc0397094d02bd4071e0cda01c7803e8071e0c4e01c780bd8071e147601c782ab8071e0ab601c782af8071e13b601c7806a8071e06f201c782b18071e0ace01c782f58071e0c6e01c781898071e06ba01c782b48071e0aca01c782b08071e0aba01c782ac8071e06c601c785188071e0aaa01c785828071e13a201c783438071e136601c7806f8071e0d7601c780e38072e066e01cb81398072e04ce01cb81b08072e06d601cb833c8072e004601cb82438072e025201cb82bd8072e181201cb80648072e14260c688094c159c025305eb0094c2154025306270094c306c02530bc70094c19b4025305690094c1594025305610094c1574025305590094c18d40253012900e5c23540397060d00e5c068c039707eb02b64071e0cda01c7803e8071e0c4e01c780bd8071e147601c782ab8071e0ab601c782af8071e13b601c7806a8071e06f201c782b18071e0ace01c782f58071e0c6e01c7842a8071e136601c7806f8071e0d7601c7860d8071e160601c7825e8071e066201c782b48071e0aca01c782b08071e0aba01c782828071e0d2a01c7859e8071e065601c7811d8071e047e01c783d68071e18b601c780448071e0b4201c782728071e0af601c782438071e017201c782538071e0a2601c783038071e09ee01c782b68071e037201c7829d8071e0356099480bdc037c02f706bb00bdc035402f70c1b00bdc2c0c02f704bd00bdc0c4c02f7007d00bdc0cc402f7066d00bdc15a402f7056500bdc158402f7055d00bdc141402f7008700bdc01fc02f7057b00bdc2dac02f701c700bdc1a5402f70b3d00bdc0cac02f7023b00bdc08fc02f707ad00bdc022402f705a100bdc20cc02f7040d00bdc139402f7055b00bdc02e402f7055f00bdc158c02f7017b00e5c04ec03970a3700e5c087c039702d9057d405ee00fe017b8419805ee0ab6017b82af805ee0ac6017b82b3805ee0bd6017b842a805ee010e017b82bd805ee081a017b8336805ee1366017b8303805ee13b6017b8044805ee0172017b8243805ee0036017b803e805ee0662017b85e3805ee02f601cb82028072e0d7201cb83318072e074a01cb86368072e095201cb80d58072e035e01cb84ca8072e0f1601cb83b28072e0ada01cb85438072e09ee01cb863881602038f00d500e3c021c038f057b00e3c2dac038f008500e3c01fc038f00df00e3c306c038f0b0300e3c0d64038f007d00e3c0cc4038f050f00e3c1424038f04fd00e3c140c038f033700e3c09cc038f026700e3c04f4038f05bf00e3c05ec038f055b00e3c20c4038f083300e3c1344038f04e500e3c2864038f04f300e3c08ec038f061700e3c21fc038f01e300e3c132c038f04fb00e3c16f4038f09c300e3c076c038f02c700e3c0a7414c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f3006ac306c01ab0aff006ac0cc401ab050f006ac142401ab0501006ac13f401ab0503006ac134401ab04e5006ac286401ab022d006ac2bbc01ab0b09006ac2a0401ab0537006ac29f401ab0273006ac075401ab04c1006ac16bc01ab04fb006ac192401ab079d006ac271401ab098d006ac07ac01ab07d3006ac0b1c01ab02b3006ac16fc01ab022503324023e00fa008f83138023e0662008f860d8023e011e00d582bf80356117600d5862d8035615de00d5811d80356161200d585508035604ea06488047c0c4c011f032f0047c01f4011f06270047c2f1c011f05010047c13fc011f04fd0047c0354011f00df0047c2ca4011f04610047c0dcc011f05670047c26a4011f05630047c157c011f) (ReplayFast.packedGroup 2 0x38f007d00e3c189c038f037500e3c021407e5019585e380656037a019580a88065611c6019580bc80656151e019580cf8065603660195835680656092a0195853880e720303046100c0c1174030303c700c0c108c0303039900c0c1b0c08a900df81698037e044a0664806ac01f401ab))))
def a3 : List (Nat × Nat) := [(71,0x7141e60f007702bc116031), (106,0xfe07983b818a0af05682a4114031), (111,0x38419a0c105e027413408c), (148,0x6870e283cc1c20c103f81c40dc05e02780f807603700f8058014004), (189,0x3b595501e60c105b02040bc04f01f00dc06401f0088028012007), (192,0x1fc0f807983c01c00b604f02600e0050), (202,0xfc07982600fe07903881b80bc04901f00e006e01f), (227,0x1f00f305401e00e2031)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9385b58024e15fe009382838024e0a020093827f8024e09fa009382818024e066e009381398024e04da009380e98024e01be009380f58024e09f6009382d88024e0536009380f08024e0b7e009381638024e067a009381518024e0542009381528024e0c4a009383fe8024e0f420093830c8024e0302009383ba8024e0396009380e78024e038e009381938024e1756009380de8024e1686009380bc8024e032a009380d48024e0366009380b48024e012601ed824681d7203c3007d00f0c189c03c308bb00f0c13cc03c30b5d00f0c089403c302cb00f0c2ddc03c302c700f0c0d0c03c301d900f0c072c03c301cf00f0c071c03c3049d00f0c06f403c30b4300f0c05e403c301b300f0c077c03c304b900f0c1ab403c3015300f0c05a403c3097501f44077e00fa01df83138077e07ea01df804280dda03bb04ab04ca4076608c201d9821880766084601d982228076608be01d983208117203a7007d00e9c09b403a7027300e9c0cdc03a70c1b00e9c189c03a7035900e9c023c03a700d500e9c22ec03a7057f00e9c2c0c03a7073b00e9c15ec03a7032d00e9c2bfc03a7030f00e9c0cbc03a70c1700e9c2f1c03a7050100e9c13fc03a704fd00e9c074c03b3000900ecc2ca403b303dd00ecc0e1403b3046100ecc0dcc03b3043100ecc0f1c03b3042300ecc242403b303b100ecc26a403b309f300ecc121c03b3001300ecc000c03b304a900ecc009c03b30aa900ecc00d403b300a900ecc236403b300a700ecc2b9403b305a903df4002600fa000981368002604e60009819b800260c4e0009845d800260af6000985b58002609e60009860d8002615fe000981878002606ae000980e580026039e000980eb80026001201d981aa80766037a01d982f880dd203af007d00ebc2f1c03af050d00ebc142403af008500ebc077403af03e900ebc0f3c03af03b900ebc2f8c03af03a300ebc0c2403af013f00ebc004c03af0a7500ebc12a403af071100ebc0d0413c50009813980026066e00098279800260c4e0009860d80026178e00098336800260ad2000982b2800260ac2000982ae800260ab200098286800260a120009851d800261106000981b18002606ba000983198002606c2000981af800260aae000982a98002614620009809f80026095200098013800260ab6000982aa800261696000982af80026160a00098345800260ac6000984e8800260b0a00098306800260612000982c5800260c6a000980048075e0e2201d781a08278a03a7007d00e9c09b403a7027300e9c0cdc03a70c1b00e9c189c03a7035900e9c023c03a700d500e9c22ec03a7057f00e9c2c0c03a7073b00e9c15ec03a70b6b00e9c0d5c03a70bc700e9c142c03a7050900e9c141403a701d300ebc147403af054900ebc150403af00e100ebc18e403af01d700ecc13a403b3062500ecc29ec03b30a9700ecc0cfc03b3035500ecc076403bf01cb00efc073c03bf0bab00efc077403bf063300efc0ddc03bf037100efc0d7c03bf013104bd40776010a01dd81f480776077201dd81fa8077612b603a280ecc2f1c03b30a8900ecc118403b3037300ecc10c403b303c700ecc115403b303b100ecc2e1403b3001300ecc009c0a5d01d7803e8075e0c4e01d7845d8075e0af601d7831c8075e06ae01d781ac8075e01c201d785e38075e03ae01d985448076608c201d981b98076608ba01d9821880766078e01d9822a80766076201d985c280766002601d980df80766023a01d98013814ba03af057b00ebc071c03af01cb00ebc073c03af015100ebc2eac03af01bd00ebc2d0c03af017900ebc06cc03af070b00ebc047403af089300ebc021407e101d3803e8074e04e601d382df8074e04da01d3819b8074e183601d383138074e06b201d380478074e01aa01d3845d8074e0afe01d385818074e0e7601d382bd8074e16d601d3857f8074e0a0e01d382808074e09fa01d382818074e09f601d382d88074e067201d3814d8074e058e01d3819e8074e054601d381508074e054a01d383128074e03ae01d380e38074e039601d380e78074e093a01d385d58074e037a01d385a18074e02f201d380e980766035201d9818d807660eea01d981938076613ca01d9831980766010a03e880ebc2f1c03af0a8900ebc118403af065f00ebc0dcc03af043100ebc0f1c03af045500ebc111403af03b100ebc2e1403af001305664074e0cda01d380e38074e039601d380e78074e175601d385a18074e142a01d380d78074e18fe087880cac01f4032b062700cac22ec032b057b00cac2dac032b057f00cac13fc032b07a100cac1864032b018100cac1dd4032b01c700cac072c032b01cf00cac0c9c032b0bab00cac2d0c032b017900cac06a4032b01b100cac2794032b0ad101f44037e0a0200df803e8037e183600df83138037e06b200df80478037e01aa00df845d8037e0afe00df85818037e0e7600df81398037e0b5e00df81368037e066e00df82bd8037e16d600df82798037e15fe00df81988037e0a0e00df827f8037e0b9a00df83d08037e01be0195828e806560536019582d880656032a01d382df8074e058e01d3819e8074e054601d381508074e054a01d383128074e0eea01d3830c8074e030201d381938074e048a01d380e38074e039601d380e78074e0dba01d385d58074e037a01d385a18074e02f201d381a38074e035201d380d88074e13ca01d3856880fa2032b007d00cac13cc032b033100cac2d74032b081500cac18f4032b04dd036d4037e00fa00df82e68037e0c4e00df845d8037e0af600df85b58037e09e600df81ac8037e183600df827f8037e09fa00df82818037e0a9200df827d8037e0a8200df831c8037e01be01958386806560c4a0195830c806560302019580e3806560396019580e780656032a01d381748074e05aa067480e7c01f4039f062700e7c1adc039f008501f34072e00fa01cb83138072e06f201cb804280fda032b015100cac2eac032b01bd00cac2d0c032b017900cac0654039701b300e5c1ab40795) (ReplayFast.packedGroup 3 0x169824e805a609320169824d805a615ba0169814a805a607e6016981b2805a60b3e0169858b805a6163601698182805a612b601de804dc01f40137009b00b4c06a402d300ad00b4c1f9c02d301dd00b4c077c02d3016900c0c0214030303f100c0c2d7403030bd500eb405a600fa01698313805a60662016985e3805a60cda016982b4805a60aca016982b0805a60aba016982ac805a61106016981b1805a606e2016982a9805a60a26016985ae805a617aa01698306805a6145e01698273805a606be016981b6805a6121e0169801382a4a01bf007d006fc18cc01bf008501f44024e00fa0093860d8024e0c4e009381ac8024e011e0093806a8024e1176009382bf8024e16060093839d8024e0af6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b82438026e1836009b82bf8026e1606009b82798026e06ae009b804d8060602f2018180e38060609d2018182f780606060a018183b8806060a52018180ef8060617560181829d80606035601dc804dc073c01370487004dc026c13c90169803e805a609e601698313805a6066201698336805a60ad2016982b2805a60ac2016982ae805a60666) (ReplayFast.packedGroup 1 0x9b803e8026e0c4e009b845d8026e0af6009b85b58026e0396009b80e78026e01be009b805c8026e00fa009b83138026e1176009b82bd8026e039e009b806f8026e02d2))))
def a4 : List (Nat × Nat) := [(4,0x38a0fe07983c01c20bf05d02bc15a0a804e02280e2031), (73,0x1c507f03cc1e00ee05f82bc15a031), (77,0xe283f81e60f005f02e816c0af05682a012c07101880a804c006), (111,0x7982e815e0ad05401c4074031), (229,0x1fc0f305401f80e2031), (231,0x1e60b605401c406c031), (235,0x3cc1c20bc05d02a013c09c03f81c409e04501f00c4022006), (236,0x1fc0fc07c03cc1e00cc05d02d80e004f), (238,0x9d02e80fe07d01f00ec06402a), (239,0x1f80f305401f00e2031)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c70099c16fc026702250099c04cc02ff017900bfc270402ff097d00bfc027402ff0aa901c5404ce178e01338231804ce088e013381d9804ce0956013380998282a02d303070352403b6013600ed803b803b6183600ed8018803b600fa00ed83d9803b60c9200ed8573803b6066200ed859e803b6009200ed82bd803b602fe00ed8076805a602d2018181fd8060609e6093a80bfc306c02ff017f00c0c08c403030aff00c0c08ec0303040d00c0c04fc0775017f8214805fe027e03be80b4c01dc02d3033100b4c306c02d3007d00b4c00c402d307b300b4c192402d30b3d00b4c023c02d3004900b4c2f1c02d3066d00b4c15a402d3056500b4c158402d3050500b4c03b402d307ad00b4c107402d305a500b4c209c02d3042900b4c0f5402d303bf00b4c0df402d303fb00b4c0c3c02d3055700b4c157c02d300bd00b4c004c02d30a3300b4c158c02d309db00b4c26cc02d309d100b4c154c02d3056700b4c2c1c02d305eb00b4c1a1c02d3002b00b4c1d4c02d301a300b4c2e6402d306a505af403b6000600ed803b803b6183600ed8018803b600fa00ed83d9803b60c9200ed8573803b6065600ed8198803b6167a00ed8193803b6011e00ed8024803b6178e00ed8336803b60a1e00ed8285803b6069a00ed8281803b609c200ed812b803b60b7600ed8118803b6063600ed857f803b60d5600ed811d803b6099200ed8419803b617a600ed8206803b607fa00ed81dd803b60b9a00ed82ad803b6017a00ed8009803b610a600ed81d2803b60abe00ed8054803b6004e00ed82b1803b613b600ed84e8803b60d4e00ed82b3803b60a9e00ed80c9803b60bd600ed83f7803b601da084e804dc306c01370031004dc01f4013707b3004dc192401370ae7004dc0cc401370b3d004dc01240137057b004dc023c01370627004dc2f1c0137066d004dc15a401370565004dc15840137055d004dc15640137050f004dc142c01370379004dc28ec01370363004dc0d7401370361004dc0dac01370557004dc28c4013700bd004dc04fc0137055b004dc15540137055f004dc2c1401370563004dc276c013709b3004dc274401370567004dc18d4013705eb004dc0264013705a5004dc138401370257004dc16ec0137031b004dc2354013701a3004dc2e6401370817004dc0a54013701f9004dc13dc013706d105af402660af6009983368026613b6009982b1802660ace009982f5802660c5e0099842a802660ad2009982b2802660ac2009982ae802660ab200998313802661836009984e8802660c6a0099809f80266017a009985e3802660a0e00998282802660d76009985cb802660f5a0099818780266097a00998343802660d9e009980158026609e600998352802660ea60099849d8026603460b5e8047c306c011f007d0047c00c4011f07b30047c1924011f0b030047c0cc4011f00490047c189c011f0bc70047c19b4011f05690047c1594011f05610047c1574011f05590047c143c011f050d0047c13b4011f02670047c1abc011f05370047c0984011f073b0047c097c011f05430047c0c9c011f023f0047c0c7c011f0aff0047c08c4011f022d0047c12fc011f04c30047c3154011f07b10047c15ec011f093b0047c023c01330099004dc0de4013706b7004dc0dd401370361004dc243c01370179004dc03040137013f004dc007c01370791004dc027413b90099803b8026607f600998206802660776009981c78026608120099806080266027e009980bc825f2011f0bc70047c0f9c011f03650047c0fdc011f03f30047c0ee4011f038d0047c05e4011f00c10047c04fc011f001f054d4012618360049858f80126167600498581819220063007d0018c0cc400630c1b0018c00c4009305770024c2cec0093080f0330400c600fa00318198800c618360031804c800c600620049813a801260092008f857782c220093007d0024c0264009300310024c14340093050b0024c09d4009307130024c0be4009302fd0024c0d54009306290024c0d0c0093080d0024c306c0093008f0024c2bfc009306270024c0cc400930c170024c2f1c009305010024c13fc009304fd0024c22ec0093057b0024c15fc00930b030024c2cf40093073b0024c08c400930049004dc2ca401370a89004dc197c01370373004dc242401370455004dc11740137045f004dc10c401370423004dc27cc01370499004dc12e401370971004dc212401370ab7004dc05f40f2d0049803e801260c4e0049845d801260af6004985e380126039e004980e38012603be0049806f80126093a004980248026e06ca009b84188026e07e2009b82ad8026e166e009b82af8026e0ace05628024c12ac009304b90024c01f4009306270024c2f1c009300850024c012401370371004dc0434013708db004dc2ad4013708ef004dc047410ed0099860d80266011e0099857f8026600fa00998313802660662009982838026618b6009982bf8026616060099804980266045a009985ee8026606e6009981b28026600f203668049c14dc012706cf037f400c6183600318047800c615fe00318187800c606b20031803e800c60c4e00318198800c6182e003185e3800c60a020031827f800c609fa00318279800c601aa0031845d800c60af6003182bf800c616d600318581800c60e7600318049800c60d2a0031859e800c6065600318193800c6046200318261800c6013600318594800c60b1200318230800c606e600318218800c6084600318484800c60ace003184d4800c613e600318233800c6090e0031805c800c6093200318001800c60ac6003182af800c60ab6003182ab800c6182200318433800c60b0a003180188026613ca0099804c805a6015a016983ad805a611b2016980ee805a6000a016981d8805a60fb204448018c02e40063007d0018c189c006308bb0018c15ec0063065f0018c2a2400630b850018c305c006305890018c119c006301790018c05fc0063045d0018c2124006304e90018c17bc0063003100b4c14a402d305ed00b4c12ac1695) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4fd0076c1a7c01db0b030076c141c01db05010076c141401db00ed0099c1aec026707ad0099c12f4026704c50099c1b3c026704f30099c24ec0267017f0099c16c4026702c70099c0d0c0267007d0099c00c4026707b30099c306c026706490099c2c0c026705030099c0cc4026700490099c0d64026704fd0099c1a7c026705070099c1404026705b10099c0b1c026705bf0099c0c34026708170099c08940267008f0099c2b9c026706cf0099c13cc0267052d0099c04cc0303044b00c0c0edc030303cd00c0c0e7c0303043700c0c00340c350133803e804ce0062013383d9804ce183601338324804ce160601338281804ce066201338024804ce06b20133827e804ce0d3e01338283804ce0a02013382d8804ce058e013382df804ce061a01338047804ce15ce01338367804ce09e601338296804ce02d20133849d804ce0af601338099806060782018181e58060607920181832080f0a026700310099c01f40267008f0099c141c02670c1b0099c1ecc026706490099c2b9c026706cf0099c13cc0267093b0099c0cc4026700490099c1aec02670b3d0099c0c9c0267057b0099c140c026703590099c13f40267069f0099c2c0c026700c10099c04cc03030c6b00c0c0e540303017904be405fe0a3a017f83098212a026700130099c03040267007d0099c05a4026704f30099c1264026706490099c0cc402670bc70099c141c026705010099c205c026702950099c202c026704e70099c16c40267) (ReplayFast.packedGroup 1 0x76c026c01db0c1b0076c00c401db007d0076c1ecc01db06490076c2b9c01db03310076c2cf401db008f0076c140c01db00490076c0d6401db))))
def a5 : List (Nat × Nat) := [(24,0xf307803b815e031), (36,0x3880fe07983b81600af), (71,0x1e60ee05d82bc13c031), (73,0x7703a81600af056029811c08a), (76,0x65d2aa07141e60f106082f81740af05582a014e07f02000ec06e01f), (77,0xf307702f815e0a804f0100062010), (118,0xf307702f815e0a804f0100062029), (180,0xfd07983c41820ad), (191,0x1c507c03cc1e20cf06682bc15a0a8)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe98024803a6158200e9801e803a6183600e98282803a60c9200e98581803a604da00e9819b803a6002200e98081803a615fe00e98187803a602d200e98047803a60a0600e981ac803a60d3e00e981ab803a6065e00e985e3803a60a0e00e98280803a6002a00e9807a803a6026600e982af803a60ab600e984f0803a60aae00e98418803a6093200e9809f803a6065600e98240803a60dfe00e98519803a6064e00e98262803a60aa600e980bd803a6160e00e982c2803a6135200e98072803a601d2018182f5806060a920181842a806060a3a018182b7806060b6201818163806060b7e018184368060616e6018185af80606035209c080bdc281c02f7009d042f404fe090e013f8009804fe09fa013f8560804fe007a013f860d804fe15fe013f8187804fe178e013f809f805ee02f60181834380606160e018182a980606146601818345806061202018181f08060603ba018182f5806060152018184ef8060610a60181842380606004a084880bdc306c02f70aff00bdc140c02f7035900bdc13f402f7064900bdc1a7c02f7035700bdc141c02f7050100bdc26a402f700e500bdc03a402f705eb00bdc152402f7085500bdc147402f7029b00bdc15bc02f7056d00bdc16c402f701dd00bdc0b1c02f701ab00bdc16fc02f7086d05af404fe178e013f81c4804fe140e013f81c3804fe015201dc8099c05a4026703590099c306c0267066d0099c15a4026705650099c1584026704fd0099c140c026705630099c276c026709d10099c159c026706870099c17ac02670c130099c2c1c026709010099c2154026705530099c15bc0267056d0099c28cc0267062f0099c155c026705a50099c2e8c02670b970099c19ec0267080b027d4040e097a0103811d8040e0f5a06fe807ac0cc401eb007d007ac00c401eb07b3007ac012401eb0627007ac306c01eb066d007ac15a401eb0565007ac158401eb055d007ac156401eb0505007ac28ec01eb0363007ac0d7401eb0557007ac28c401eb055b007ac155401eb055f007ac2c1401eb09d1007ac1a1c01eb0585007ac0c3c01eb023b007ac1eb40dfd0015827e8005615820015801e80056066e0015803e800560c4e001585e3800560a020015818980056002a00f58015803d60b5e00f583a9803d6015200f5807a8040e06f20103835b8040e06ee010382438040e0322010382558028a01eb0015007ac00ac01eb0337007ac2f1c01eb04fd007ac2b0401eb003d007ac1d4c01eb00a9007ac00d401eb007d007ac19b401eb00f50081c040c026705eb0099c21540267056d0099c0644026704ab0099c1a9c0267081d0099c11e4026709e10099c0f9c0267055f0099c000c026709d503ad4040e00560103800a8040e08d20103819b8040e0ace010384f98040e0ac6010382af8040e0ab6010384f08040e0aae010384188040e090e010385198040e00060103846c8040e0eb60103834d8040e062a010380028040e14a2010382e68040e10ee010382488040e15220a38807ac305c01eb056b007ac2f1c01eb056f007ac10a401eb03f7007ac154401eb0855007ac121c01eb0003007ac12ac01eb05eb007ac294401eb09f303ad400f6027e003d8315800f60ade08548008c023c00230c1b0008c01f4002300310008c1ecc002306490008c2c0c002304fd0008c0cc4002300490008c2b04002306270008c141c0023003d0008c0c4c00230aff0008c024c002304bf0008c130c002303270008c026c002300ed0008c03d4002300110081c04fc0207062b0081c15bc10a900f581dc803d600ee03ba8076c0ff401db007701f440046002200ed804c803b608d200ed803e803b6178e00ed8336803b60ad200ed82b2803b60ac200ed82ae803b6090e00ed8015803b60ea600ed801a803b6013a00ed8054803b6014e00ed81f1803b60b4200ed8419803b6000600ed824c803b6146600ed82ad803b6012a00ed82af803b6003e00ed84ea803b6071e00ed846c803b60f62069a8053c129c014f005100534026e178e009b81bc8026e06c2009b81b58026e0d6e009b81b38026e027e009b800a8026e0056009b82438026e094e009b80288026e0ea6009b80548029a007b007d001ec189c007b0c1b001ec2f1c007b066d001ec15a4007b0565001ec1584007b055d001ec1564007b009b001ec0de4007b0a3b001ec0d8c007b035d001ec0d94007b0361001ec0dac007b06b7001ec155c007b0a31001ec1264007b013f001ec121c007b055b001ec1554007b055f001ec2c14007b09d1001ec18d4007b0687001ec008c007b003d0076c235401db009d004a4026e00fa009b85e38026e0cda009b804c8026e013600ed8418803b607ee00ed81f4803b6079e00ed85f1803b6077200ed81f1803b60ab600ed8243803b6027e00ed8009803b60abe00ed82b1803b613b600ed84e8803b613aa00ed82b3803b60d0e00ed82f5803b6004600ed842a803b60c5e00ed846a803b610d600ed85cb803b6034600ed8434803b602f600ed82a4803b6174a067a804dc2f1c0137066d004dc01dc01370499004dc20cc01370bd3004dc1034013703fd004dc0eec0137055b004dc121c0137013f004dc004c0137055f004dc274401370687004dc008c0137003d004dc23540137009d004a4026607ce0099803b80fea00730331001cc01f400730031001cc1ecc00730049001cc15ec0073008f001cc192400730357001cc306c00730bc7001cc19b40073050f001cc142c00730b3d001cc2b9c0073009b001cc03b400730831001cc0fdc007303e9001cc0f3c00730be3001cc0ee40073055b001cc04fc00730013001cc157c00730563001cc276c007309d1001cc275400730099001cc159c007303e7001cc17ac007304e1001cc095c007305bb001cc08c40073062f001cc0c6c00730aff001cc153c007308d5001cc0c4c007306ab001cc08ec007304c9001cc00e401eb0035007ac040c01eb03e3007ac173401eb08d3007ac003c01eb03a3007ac21a401eb0471007ac251401eb0879007ac03d40201) (ReplayFast.packedGroup 3 0xe983d9803a60c9200e98581803a604da00e9819b803a6002200e98081803a6011e00e98281803a6009200e981ac803a609fa00e9834f803a6158200e985e3803a60cda00e982b4803a60aca00e9801e803a601d201338319804ce10720133821b804ce0b36013381bf804ce07ae013381f4804ce083a01338009804ce0ac6013384ed804ce1366013384e8804ce13aa013382ad804ce0006013382b3804ce0aae01338519804ce0aa601338583804ce0b0a0133807a804ce006a013380d1804ce0eb6013385cc804ce000a01338405810aa01eb0bc7007ac140401eb04ff007ac13f401eb078f007ac214c01eb002d007ac009401eb082d02cb403a600fa00e98018803a60f6600e9827e803a60662))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69f0008c19b4002300390008c0cdc0023026d0008c004401d301690074c03a402670a370099c0f34026703c10099c0efc026703cb0099c155c0267055b0099c157c026705630099c276c026705670099c17ac026708550099c18bc02670ba30099c2e5c026705810099c1bc40267080b0563403a60a0a00e98198803a6183600e9803e803a60062) (ReplayFast.packedGroup 1 0x2303310008c01f4002300310008c1ecc002300490008c15ec0023008f0008c306c002305030008c0d64002304fd0008c19240023))))
def a6 : List (Nat × Nat) := [(8,0x3cc1dc0af0540278080031), (10,0x7141fc0fc07982fc1740b6054027809e03b01880b803e00b), (30,0xd860fe079817c09e01f), (76,0x3cc16c0ac05400d8062011), (77,0x3f81e60ba05b02b013c09002780f802000b), (83,0x9d02e807c03b01900b403400b), (118,0x3cc1740ac05400e8062011), (122,0x35784781e607f02f015009e03e01b807c02200b), (129,0xee07302d81600af05682a011c08b), (189,0xb602f00f8070037013008003e013)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f8047803a6010200e981bc803a606de00e981b5803a606ee00e981ba803a60c82036c8047c0fbc011f03f70047c0fa4011f03f30047c0fd4011f064101f6400e600fa00398313800e60d6e0039804080f9a004f08c10013c0d64004f0c1b0013c141c004f05010013c13f4004f05030013c1a7c004f017f0013c16c4132d001181988004600fa00118018800460f6600118024800460c4e0011860d800460a1e00118285800460c92001180088009e004e0039835d800e609c200398136800e615e600398118800e6124e00398573800e615fe0039811d83152004f00110013c306c004f05030013c0cc4004f007d0013c00c4004f07b30013c0124004f03590013c13f4004f06490013c1a7c004f0b030013c141c004f04ff0013c1414004f0027001cc0a3400730b91001cc1bc4007300390047c0354011f02e50047c3134011f02b10047c265c011f05350047c12f4011f022d0049400e6183600398281800e606620039803e800e60062003983d9800e60092003981ac800e609fa00398324800e60d3e00398008800e6004e00398146800e60de200398460800e6160600398313800e60a0e00398280800e60a0a0039862a800e60c2600398081800e602fe0039814e800e60b6209968013c0cc4004f007d0013c00c4004f07b30013c0124004f00110013c2304004f0c1b0013c140c004f03590013c13f4004f06490013c1a7c004f0b030013c189c004f05070013c1404004f05050013c2cf4004f0027001cc3154007307ad001cc040c0073017f001cc1314007305b104cb4009e1836002780188009e00fa002783d98009e0c92002785738009e06620027859e8009e0022002780478009e0a06002780248009e06b20027827e8009e0d3e002785818009e0a0e0027827f8009e0a0a0027806a8009e045a002786268009e0d9e0027828e8009e055a0027829a8265a0023008f0008c306c0023007d0008c00c4002307b30008c192400230b030008c0044004f0027001cc0cdc0073099b001cc00e400a300510074c02dc01d300c1021b40146083a0051805e810a2004f03310013c01f4004f00310013c1ecc004f00490013c0d64004f03570013c0044004f06490013c0354004f0c4d0013c1474004f05490013c0394004f07bb0013c1ee4004f04e50013c15ec004f008f0013c306c004f05030013c13f4004f069f0013c2c0c004f0ac10013c189c004f066d0013c15a4004f05650013c1584004f055d0013c1564004f05070013c13fc004f05050013c0144004f0b3d0013c2b9c004f099b0013c0c9c004f022d0013c0cac004f06cf0013c133c004f00390013c14d4004f003d0013c18d4004f02c70013c16fc004f030d0013c2694004f08170013c2e44004f02290013c0d1c004f00e90013c03c4004f04290013c109c004f04250013c0ea4004f01910013c12e4004f01b70013c009c12c500f1803e803c60c4e00f18078804860812012181ba804860766012181cd80486001e061a8078c2f1c01e300f10090c048411e100f185e3803c6073e00f181ce803c6071600f180bc803c6036e097e8077c048412e500e981b5803a6083a00e98219803a6072a00e98090825ca01ab007d006ac139401ab0329006ac0cc401ab0031006ac1ecc01ab0049006ac0d6401ab0c1b006ac143c01ab0509006ac13f401ab0503006ac13cc01ab00d50074c286401d309670074c1f7401d304fb0074c078c01d3090d03ce4014600fa0051813680146006200518008801460f7200518198801460f6600518024801460af600518047801460c92005181ac8014606ae00518626801460a3a005183dd801460a92005180708014601c600518028803a6086e00e98414803a6083a00e9821a803a6086600e982b1803a6123a00e980db803a60ace00e980d982da200a3066d0028c15a400a305650028c158400a3055d0028c156400a3007d0028c189c00a3026d0028c00e400a303310028c00c400a307b30028c012400a3057b0028c306c00a303590028c0d5c00a300110028c192400a30c4d0028c147400a305490028c039400a306350028c038400a307bb0028c13f400a30ac10028c00f400a307b90028c023c00a305030028c1a7c00a3032f0028c305c00a3056b0028c2f1c00a300510074c15bc01d303790074c103401d304290074c154401d304650074c215401d3010b0074c003c01d304a70074c04fc01d304b90074c127401d305eb0074c00d401d301890074c159c01d3075b0074c158c01d300ef0074c000401d300f10074c157c01d30a530074c1d7c01d3055b0074c0adc01d302b30074c05f401d305570074c28fc01d308490074c009c01d3012b04c0401460cda005182b4801460aca005182b0801460aba005182ac8014600fa00518313801461836005181ac8014606ae0051828e801460a9200518072801460c6a005180718014601c20051845980146178e00518074801460bd6005182b3801460ac6005182af801460ab6005184f0801460aae0051841980146090e0051851d80146001e005180858014602660051823380146170e0051809f80146006a0051804e801460152005180d1801460122005183ad8014608c60051860c8014610d20051802880772012304870048c1274012301790048c02440303078900c0c00941091013f85e3804fe0eaa013f8423804fe004a08488099c16040267056d0099c06440267091d0099c06dc026701b30552403a60c4e00e985e3803a610aa00e985af803a60b0200e982b6803a6034600e980ce803a6036600e9848e803a60ea600e98470803a60d6e00e981fd803a6063e00e981d4803a6021600e98469803a613f600e9800080e4a00730031001cc01f400730011001cc1ee400730331001cc1ecc00730049001cc15ec0073008f001cc19240073066d001cc28dc007303cd001cc0f04007303bf001cc0f2400730557001cc156c0073055f001cc158c007309db001cc159c007305eb001cc21540073062f001cc2e8c00730b97001cc15b4007307bb001cc1a941899) (ReplayFast.packedGroup 3 0x2784608009e004e00e9806a803a6133600e98116803a603ce00e9857f803a60ab600e982d2803a6047e00e982af803a60b3600e982b1803a613b600e984d9803a6090e00e982b3803a60bd600e9842a803a60ade00e982c0803a6138200e980d4803a6015a00e98607803a603ba00e982c9803a60ada00e983dd83132004f03310013c01f4004f00310013c1ecc004f00490013c2304004f0c1b0013c0044004f0b150013c09cc004f052b0013c2a84004f06270013c1404004f04ff0013c3154004f02390013c05a4004f023b0013c2bfc004f02310013c1314004f00270074c00e401d3008f0074c147401d302e70074c184c01d306fd0074c1f8c01d302910074c19c415f5008f803e8023e0c4e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf18084803c60ac600f182af803c60ab600f182ab803c6146a00f18074803c608c600f18098825ea01d3049d05c44009e06620027860d8009e00220027858a8009e00fa002781398009e0a56002781938009e1542002781958009e0062002783d98009e0092002783138009e0cda002782b48009e0aca002782b08009e0196002780648009e018a) (ReplayFast.packedGroup 1 0x3c6178e00f18280803c609fa00f1827f803c6106e00f1805c803c6026600f18233803c610aa00f185c3803c60bd600f182cc803c60ace))))
def a7 : List (Nat × Nat) := [(8,0xf307702bc13c031), (19,0xf307702bc082031), (28,0x1e60b6054010406c031), (40,0x1fc0f305d02d807e01f), (71,0x3f81f80f807983381980ba054010406e031), (72,0xe0417e09b03cc16c07f03c81b80a804f01f00ec06e01f), (106,0x1e60ee05782b4152031), (116,0xb603f81e40dc06102f00ec06e026), (119,0x7902f013c09203e01b807c032011), (120,0xe2e0fc07c03cc1c00b604e01fc0bc04f02480ec06e026), (159,0x1c0823c0f302f015009e03e01d80dc03e00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27860d8009e0a1e002782848009e0a0e0027827f8009e0a0a002782818009e0b7a002783868009e0faa002785c68009e0c4a002781478009e0dc60027826f8009e1432002781198009e0dae002783808009e0e320027826481b3a002302730008c13fc002304fd0008c2e3c00230c670008c1c340c8d000b803e8002e0c4e000b81988002e1836000b82878002e0a16000b82818002e0062000b83d98002e0092000b80088002e162a000b81398002e1542000b82958002e004e000b82bd8002e01aa000b8005802660d76009982708026604ae0099811880266171e0099835c8026606360099857f802660b7a0099811f802660476009983d2802660b860099819a8026609ee0099804c8049e01da012782ad8049e0abe012782b18049e0ace012782f58049e10aa012780908049e01e2056e8090c087c16f900f182b1803c60ace00f182f5803c610aa00f18492803c616c200f182c0803ae0cda00eb84db803aa01db05570076c20c401db08330076c01dc147500eb80df803ae175600eb81ab803ae178e00eb8336803ae0a0200eb827f803ae09fa00eb82b1803ae136600eb82b3803ae0bd600eb842a803ae0ada00eb825c803ae032200eb84b8803ae15a600eb8416803ae150e00eb843c803ae0b2e00eb8521803ae01d600ed80bb81fd20133007d004cc189c013300ed01b54002e01aa000b81988002e00fa000b80188002e0f66000b80248002e004e000b82bf8002e0af6000b860d8002e0022000b858a8002e04e6000b82958002e064e000b85508002e178e000b83368002e0a0e000b82828002e0f5a000b825e8002e098a000b82618002e17aa000b804c8002e015a000b80788002e1756000b8005804860d9e0121841480486085e012182798048602d2012182b18048613b6012184d980486136e0121849d80486086a012182b38048602fe01218219804860972012180db804860bd6012182158048602f201218621804860c5e012184ac80486031e012180d781daa001700110005c0cc40017007d0005c00c4001707b30005c0124001700270005c15fc00170c1b0005c2c54001702730005c14ac001705050005c0354001707ad0005c130c00170bd50005c15ec00170aa10005c0c9c001704bd0005c1314001700990005c02b4001700f10005c2eac0017030f0005c0cac001703230005c0d2c001706270005c2f1c0017066d0005c15a4001705650005c15840017055d0005c15640017050f0005c1434001704ed0005c21f400170b790005c097c0017093b0005c0c7c0017000b0090c28ec024303630090c0d74024303670090c0dd4024303710090c0d7c024305570090c28c4024301bf0090c156c024305550090c157c02430b050090c2744024309b70090c1a1c024300070090c03cc024303410090c04c40c7d00f3828c803ce028609b48005c2eac00170bc70005c19b4001701210005c20c4001703cf0005c2f8c001703f30005c21bc001703f10005c0f8c0017055b0005c1274001701790005c06fc001704b30005c002c01e7010f0079c157c01e708430079c274401e706870079c219c01e7012b0079c03cc024f01270099c1fcc0a31012b82b1804ae0ace012b8087804ae178e012b8336804ae150e012b8621804ae1486012b824a804ae0286083c8090c2eac024303570090c2f1c0243066d0090c01dc024300030090c20cc02430bd30090c1024024304050090c0e940243055b0090c06fc0243010f0090c29d40243055f0090c158c024309d10090c159c024306870090c219c024308d90090c0504024307f10090c1d94024300f30606403c601aa00f1860d803c6002200f1858a803c600fa00f18018803c60f6600f18313803c6066200f181bc803c607ee00f1821b803c600ee00f1843e81032015b0c1b0056c140c015b03590056c13f4015b057f0056c1a7c015b057b0056c0cac015b08b30056c1ecc015b06270056c305c015b056b0056c2f1c015b05070056c1404015b06af0056c1b3c015b04f30056c05a4015b093b0056c05fc015b05b10056c0b1c015b03430056c02b401e3056f0078c18b401e303790078c154401e3044b0078c119401e3045b0078c215401e3010f0078c12e401e301c50078c04b401e309710078c2d24109100ad8243802b6178e00ad805c802b6015a00f181ba803c608c600f18223803c608ae00f18087803c603ba00f180a482562015b00b90056c121c015b049d0056c2704015b00ad0078c077401e3056d0078c116401e304670078c2e1c01d1009980088026606620099803e802660062009983d980266009200998013802660afe0099860d80266162a00998139802660a56009982828026601aa009983d6802660986009985ea802660af6009985508026606ae0099831380266178e00998336802660d6e009984138026608520099821080266013200f18087803c60abe00f185d5803c609e600f1811c803c602d200f182b1803c6127600f1820e803c6084e00f18212803c602fe00f180c8803c6095600f180db803c615a6058a806ac306c01ab0503006ac0cc401ab007d006ac00c401ab07b3006ac012401ab0359006ac13f401ab0027006ac15fc01ab069f006ac15ec01ab0011006ac2c5401ab0273006ac14ac01ab0327006ac2a8401ab08b3006ac0d5c01ab0627006ac2f1c01ab04ff006ac141401ab04e5006ac1ee401ab00d50078c266c01e3022d0078c1ae401e30c4d0078c2bfc01e3051d0078c1eec01e302ad0078c08fc01e305490078c14d401e306230078c0b1c01e300e10078c2b0c01e303430078c03c4024306b70090c1074024304290090c1094024304270090c0ea4024304210090c042c024301bf0090c06440243013104e5403c601e20121821b8048606d60121821a804860866012181d580486085e0121848e80486031a07ec8078c305c01e3056b0078c2f1c01e300f10090c15bc024303790090c1544024304650090c0edc0243045b0090c21540243010b0090c12e4024301c50090c04c4024309710090c2d241091) (ReplayFast.packedGroup 3 0xd58067803560aae00d580428035609e600d582cf8035609a200d5843f803560b4a00d5812480356048e0af2804cc064401330bc7004cc1404013304ff004cc13f4013300b9004cc25ec01330983004cc04940133082d02cb400c61836003185e3800c60cda003182b4800c60aca003182b0800c60aba003182ac800c60fd60031831a800c6034608d48013c01f4004f04e90013c1474004f000b0013c15fc004f02ef0013c306c004f0b030013c0cc4004f05070013c1404004f04fd0013c140c004f02730013c1ae4004f05b50013c0044004f00270018c086c00630add0018c1bb4006306d70018c1e8c006304c7038c4009e0a020027827e8009e0b6a0027803e8009e04e6002782748009e0662))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd580e0803560bd600d5842a803560ada00d585e38035611ca00d5843c80356013200d582c580356095600d5816080356057a00d5815d8035613a200d583578035600fa00d5831380356066200d582b4803560aca00d582b0803560aba00d582ac803560a1e00d582858035601d600d582c08035609d200d5801380356006200d5851b803561222) (ReplayFast.packedGroup 1 0x356001600d581a480356175600d5833680356136600d582b1803560ace00d585ad80356136e00d5827e803560a0200d5827f803560afe00d58177803561652))))
def a8 : List (Nat × Nat) := [(5,0x7983b815e031), (8,0x1c507c83cc1c00c806082dc15e09f), (19,0x38a0fc07c83cc1c00de06803341940ba057827c080031), (24,0x3cc12007f03e81c40bc04f01d807c02c004), (76,0x6af07982000fe07d03701840bc0540280124076037), (86,0x38a0f307883b81c00c606082f816c0af05582a011c08a02000ec06e026), (106,0x32e87141f80f307002bc0fe04f02000ec062016), (117,0x32e87141f80f307001fc0f206102780f0076016), (118,0x5f805602a0120031), (120,0x65d0e283f01e60f1070030413007f02780f0076016), (121,0x8003081780b8050010007403400c), (144,0x1c507983c41c20c105f02dc13e040)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2784828009e15020027818c8009e1042002783738009e0622002781248009e004e0173814b805ce0bfe017380fd805ce00260173851c805ce09360173800f8284202af00b900abc0d5c02af035900abc038402af0bc700abc140402af04fd00abc13fc02af083700abc21c402af0a8900abc115402af045f00abc27a402af04ab00abc064402af0b4b00abc25ec02af098300abc12dc10910149805c8052606b2014981ab805260a92014980718052601ca014982818052609fa0149860d8052609f60149803e8052609ca01498313805260aae0149851d805260662014985e3805260a1a01498284805260d66014981aa80526060a0149829e80526120a01498392805261066014981888052600fe01498007805261822014985ca80526033a06c68095c01f4025704e50095c002c025703530095c03540257055f0095c156c0257011d0095c15fc025702ef0095c189c025705570095c28ec02570bab0095c0d64025703490095c0cbc025703310095c2f1c025705010095c13f4025704ff0095c20dc025708710095c14740257012b00a4c29f402930c0300a4c17ec0293083300a4c02e40293007f00a4c2ca40293045500a4c11140293083b00a4c27cc0293014300a4c242c0293067500a4c17cc0293034100a4c0d540293051900a4c06bc172901438096825ea0257007d0095c13940257000b0095c0d4c025700d50095c157c0257055b0095c04740257057f0095c0af4025702ef0095c306c02570b030095c189c025705570095c28ec02570bab0095c0d24025703310095c2f1c0257050d0095c1424025705010095c13f4025703270095c092c025702470095c08b40257022b0095c2b2c025702970095c14a402570aff0095c209c025704870095c02e40257012b00a1c1c2402870a3500a1c12a40287014300a4c1f740293072100a4c17ec0293083300a4c0c7c0293071500a4c01fc02930b4b022f4050e146a014382548050e01720143803e8050e09ca014383138050e1476014385d58050e06620143860d8050e178e014382878050e0a12014382838050e09fa014382818050e062a0143836c8050e1432014382688050e0632014383ce8050e10420143861c8050e063a014381a88050e10aa014385448050e162e014382f68050e1552014380d18238a025703210095c1ae402570b190095c2c6c02570b2b0095c126c025708530095c02740129011d803e804760c4e011d82ab804761476011d81ac8047606ae011d8005804760662011d860d804760a1e011d8284804760a0e011d82828047609fa011d82818047606b6011d80f3804760102011d82938047609e6011d84188047609ca011d84b3804761432011d82688047609f6011d84df80476121a011d839b80476048e011d82de80476161a011d80f18185a01ab0bab006ac002c01ab0349006ac01f401ab0bc7006ac19b401ab0563006ac276c01ab09b3006ac159c01ab05eb006ac2d6c01ab0855006ac26dc01ab00d5008ec032c023b00c5008ec2304023b0581008ec2e7c023b01af008ec1d94023b0c7f008ec047410f100d5833680356136600d582b1803560ace00d585ad80356136e00d582f58035610aa00d584ed80356175600d581ac80356001600d581a48035600fa00d58198803560a0200d5827f8035609fa00d582bf8035605de00d5815d80356057a00d5815f80356165200d580e08035601aa012b81a8804ae09ee012b8099804ae035e012b80b9804ae0256014380a180526173e014982c0805260bda01498637817c20287007d00a1c189c0287066d00a1c15a40287056500a1c15840287055d00a1c15640287033700a1c02e4028700bd00a1c2444028703bf00a1c021402870c6701dc404ae00fa012b827b804ae06a2012b8336804ae1366012b82b1804ae0ace012b85ad804ae09fa012b8280804ae09fe012b8005804ae0afe012b8177804ae1652012b80e0804ae1836012b8581804ae0bd6012b842a804ae13b6012b81ac804ae0692012b8198804ae0a1e012b8286804ae0a16012b8284804ae0a06012b8139804ae0292012b82f6804ae0286012b85cf804ae0a92012b827d804ae0172012b8575804ae0256015783a68055e09c20157812b8055e15e6015781188055e068e0157814b8055e0422015781238055e15fe0157838a8055e056a072080a4c01f40293033100a4c205c0293021702fa4050e00fa014381398050e09ee014381a88050e0cda014384d98050e0ac6014382b38050e16b60143827e8050e0a020143827f8050e0016014382bf8050e05de014385948050e0382014382f58050e10aa014384ed8050e0692014383138050e1836014382878050e0a16014382828050e0a06014381828050e0bda014385cf8050e0172014380958050e09c2014385798050e0462014385c78050e18ce014383708050e0e1e0143837281be2026704f70099c0d440267066d0099c26cc026705630099c159c02670b5b0099c26dc026705eb0099c215402670bc70099c1434026705090099c1464026707650099c0d04026707110099c17b40267011d0099c31fc10f1012b803e804ae0662012b860d804ae0a1e012b8284804ae09fa012b8041804ae039e012b8272804ae1432012b835c804ae052e012b810d81e7201ab066d006ac26cc01ab0563006ac159c01ab0b5b006ac13f401ab0501006ac13fc01ab000b006ac15fc01ab02ef006ac2ca401ab01c1006ac0b0401ab02bd006ac0aec01ab09b7006ac17ac01ab0855006ac2eac01ab06af006ac0d4c01ab0349006ac01f401ab0627006ac0cc401ab0bc7006ac15a401ab0565006ac158401ab056d006ac239401ab058b006ac21e401ab0099006ac03540257031b0095c049c025705a50095c020c025706b70095c073c025705570095c13cc025704d10095c21fc0257012b0099c092402670a370099c2b2c026700270393404ae0382012b81a9804ae178e012b83f5804ae00a2012b80d1804ae035e012b80ab81d92024f050f0093c142c024f04e10093c09b404ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2780718009e004e01738125805ce048e01738116805ce045601738294805ce15fe01738413805ce06260173805c805ce029201738419805ce00fe01738007805ce18220173822a805ce172a01738433805ce10d2017380ce825a2029304d1043f4009e00fa002783138009e0016002781a98009e01aa002782af8009e0ab60027808e8009e0afe002781778009e0256002782a48009e0c72002782818009e09fa0027860d8009e06b20027827d8009e09ca002781948009e05820027815e8009e0576002782ab8009e1476002785d58009e0d5e002781a48009e065e002781988009e178e002782838009e0a0a002786018009e0172002780a48009e02ae0027803f8009e1066002783188009e09a2) (ReplayFast.packedGroup 2 0x27803e8009e09ca002780058009e06a60027806a8009e0abe002782ad8009e023a002782bf8009e05de002783138009e0aae0027851d8009e1756002781ac8009e06ae002781a48009e06620027860d8009e178e0027827e8009e0a06002780958009e0a920027827d8009e01ca))))
def a9 : List (Nat × Nat) := [(19,0x38a0f307002f015e0a903f813c076031), (106,0x65d0e283cc1c00af03f813c076031), (142,0x2fc07141fc0f3057813c082031), (147,0x1e60c105b82bc12c036), (153,0xcba1c50b003f41e60e006082000bc04f), (161,0xfe07d03701840bc05002680ec06e020), (164,0x19a0bc05802b41540a9), (171,0x1c507e03cc1e00e003f81c00dc05e0280124076037)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bb006ac296401ab06af006ac0d6401ab0c1b006ac140c01ab0821006ac091c01ab023b006ac2bfc01ab06e9006ac1bac01ab02a9006ac147401ab0511006ac076401ab0341006ac077c01ab01c7006ac12ac01ab01910476401e600fa00798313801e617ba007981b9801e606ca0079803c80d9a001b000b0006c141c001b05050006c0d4c001b05270006c01f4001b03310006c0014001b09030006c189c001b08bb0006c15ec001b02c10006c2964001b06af0006c0d64001b05010006c087c001b0bd50006c1bb4001b000d006ac2dbc01ab01ef006ac1e8c01ab07ad006ac13340e01000d803e800360662000d8313800361176000d810f80036102e000d8184800360616000d8481800360af6000d83578003606a6000d85c6800361716000d835c800361702000d85ee8003609ae000d82af800361256000d82ad8003603b2000d8042820c2000b03530002c002c000b007d0002c0cc4000b0c1b0002c141c000b05050002c0014001b05710006c15cc001b05770006c2974001b080f0006c2a7c001b00b90006c003401ab0527006ac296401ab0abd006ac198401ab0c61006ac086c01ab0bb7006ac26ac01ab0239006ac2bfc01ab023103804003600fa000d82b98003609c2000d82bb8003609da000d852e800360a52000d85e380036112a000d8407800360ae2000d81a9800360016000d81a4800360c4e000d8198800361836000d860b800360ad6000d82808003609fe000d8177800360d82000d849d800360d0a000d85f7800360ce2000d83458003608a2000d822c800360b06000d858a800361896000d83e2800360272000d80bc8003617be000d834c800360eb2000d800180036033e000d80d9825b2000b03530002c002c000b03490002c01f4000b06270002c19b4000b03590002c0014001b057b0006c3024001b00cb0006c0314001b000d006ac0bbc01ab0649006ac164c01ab044f006ac0dbc01ab082f006ac09cc01ab0563006ac020401ab007b006ac17ac01ab055f006ac0fbc01ab0403006ac215401ab0c67006ac05a401ab0967006ac209c01ab056d006ac208c01ab0179006ac239c01ab04b9006ac06d411a1000d803e80036000a000d82bd80036018a000d8065800361812000d81a9800360016000d81a4800360c4e000d85e3800360cda000d8283800360a02000d827f800360a0a000d827e800360a4e000d845d8003618d2000d819480036001a00d5804380356147600d581b8803560aae00d582ad803560abe00d582b18035613b600d584d9803560ace00d582f58035610ba00d585cf80356035e00d58063803560a3200d583b28035605be00d5809183032018f01130063c044410f1000d803e80036000a000d82bd800360c4e000d845d8003609ca000d86048003618d2000d862d80036018a000d8063800360196000d83578003606b2000d8005800360692000d8198800360a02000d827f8003609fa000d8594800361512000d81b98003608aa000d832f800361076000d8013800360d76000d80238003601d2000d800680356064e00d5808a8035614fa05488023c04d4008f013704244009e09fa002782808009e09fe002785948009e0ace002782b18009e0abe002782728009e065e002784f0816da001b0a890006c2f1c001b04870006c2e54001b01ab0006c06bc001b05190006c1d94001b084d055b4001606a6000580058001606920005803e800160c4e000585e3800160a020005827f8001609fa000585d58001601aa000582af800160ab6000582ab8001614760005808e800160afe0005817780016004e0005841880016010a000585948001608aa000584f980016000a000d81998003609c2000d82738003609d2000d8413800360732000d822e80036037e000d857080036008e00e88002c002c000b03530002c0354000b055f0002c156c000b011d0002c15fc000b02ef0002c01f4000b06270002c155c000b0a3b0002c009c000b08310002c0214000b04550002c03b4000b04f30002c0014001b03550006c06fc001b01bb0006c190c16c50005827e800160a02000580058001606a60005806a800160abe000582ad80016023a000582bf8001605de0005827f8001600fa00058313800160aae0005851d80016004e0005841880016010a00058594800161352000586088001610ce0005860b800160b12000582338001613e60005822a8001601da000582798001600060005815e80016183600058581800161756000581ab80016069200058197800160662000585e3800160a1e00058285800160256000580a280016035e000580a080016029a000583ad80016062a0005800280036088a000d843b800360262000d80ab8003608be000d82118003613c2000d8601800361186000d82ea800360462000d814b80036048e000d851b8003615fe000d810881c82000b03150002c3044000b08670002c306c000b0bc70002c0034000b08730002c001402e700f700b9c0ec402e7058500b9c040402e7023b00b9c11d402e7072100b9c235402e70201051b404c606a2013185e3804c60eb60131818a804c61836013183ec804c605d20131851a804c60dba0131846c804c6047605848095c305c025705890095c119c02570a890095c13f4025705010095c13fc02570b290095c2b0402570bc70095c20dc025708710095c1434025705190095c1d94025703410095c2b24025703b10095c04940257090b0095c1f64025706cd0095c11140257045d0095c048c156d012585e38049612b201258092804ae157208768013c002c004f03530013c0354004f055f0013c156c004f011d0013c15fc004f02ef0013c01f4004f06270013c155c004f0a3b0013c2eac004f0bc70013c1404004f04fd0013c13fc004f08370013c21c4004f03290013c1394004f00270095c136c025703350095c13dc025704f50095c18c402570a350095c01fc0257000f0095c2ca4025704550095c117c025709f30095c27a4025701910095c1e4c025707ed0095c04c4025704950095c066c0ed1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd006ac1dc401ab04e7006ac13a401ab06e5006ac0354022b060d008ac2d74022b0309008ac13ec022b0817008ac1c44022b0341008ac0b84022b06f9008ac1b84022b030f008ac044c022b01d7008ac2a24022b065f008ac0ec4022b0445008ac0f1c022b0b85008ac12a4022b001305054044e0cda011382b48044e0aca011382b08044e0aba011382ac8044e06be011384878044e06c2011381b68044e08f60113800f82b5a01ab007d006ac0cc401ab0005006ac240c01ab06bb006ac13fc01ab000d006ac189c01ab08bb006ac01e401ab0771006ac139c01ab07a1006ac13a401ab04d5006ac13cc01ab0507006ac141401ab0353006ac002c01ab0527006ac15ec01ab02bf006ac0b0401ab) (ReplayFast.packedGroup 2 0x1b007d0006c0cc4001b00050006c240c001b06bb0006c01e4001b04f30006c141c001b05050006c0d4c001b000b0006c149c001b06270006c22ec001b057b0006c0afc001b02bb0006c1abc001b03590006c0d5c001b0c1b0006c2f1c001b050d0006c1424001b04fd0006c140c001b))))
def a10 : List (Nat × Nat) := [(2,0x1e60e005781fc076031), (6,0x1e60f005f02bc15007f01f00ec06e031), (19,0x3cc1e00c105782a40e0036), (35,0xe040f303f81840be054), (60,0xf307802b0150031), (99,0xd6065d0e281c40c2051), (137,0x3cc19809e04e026012004f01f00ec06e010), (146,0x3811ab838a16007981fc0fa06102e81640a004f), (149,0x1c50b003cc1e00c105682000fe07003081780a004f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9803e80026066200098002800261206000981ac800260016000980048004e0046001381368004e0492001381258004e004a001380098020a004b007d0012c1394004b03310012c306c004b04fd0012c140c004b04f30012c0524004b0a7d027d4004e090e0013803e8004e0046001381398004e0662001380028004e1206001383578004e06b2001380058004e0692001383138004e18b6001382bd8004e00ae001380428004e0956001380c88004e004a001385448004e06e60013832f8004e078e001385c28004e00260029809f800a60152002980d1800a6014600298448800a6005e08488012c01f4004b00050012c0cc4004b09030012c0d64004b00570012c0214004b01910012c12ac004b06270012c316c004b057b0012c008c004b026d0012c09cc004b04fd0012c2b04004b03570012c0d4c004b000b0012c0d24004b0c1b0012c2f1c004b05010012c13fc004b00cf0012c06e4004b003d0012c00a4004b096f0012c1fac004b013d0012c01fc004b00130012c00ac004b002f0012c068c004b01b50012c2f4c004b05850012c20b4004b08d50012c1e0c004b09a90012c00940b2d0085803e802160c4e0085822f8021606ee0085803f8102a00af04f7002bc0c240be500298357800a606a600298313800a60cda002982b4800a60aca002982b0800a60aba002982ac800a61476002981b1800a606ba0029804d800a60aae00298518800a60ab6002982aa800a60abe00298582800a60ac6002984e8803520047007d0011c0024004704e50011c141c004705050011c0d4c0047000b0011c149c00470a590011c0cc4004700050011c240c004703490011c189c0047066d0011c319c004700150011c008c00530c5b0014c15ec005305130014c0b04005303350014c13dc005304f50014c00a400af0085002bc28ec00af0367002bc0ddc00af0557002bc015c012301b90048c06440123055b0048c157c012305630048c26cc012309d90048c2e8c012305670048c0dd4012306070048c22040123034503584021600fa0085819880216120600858357802160cda008582b4802160aca008582b0802160aba0085803f80216106600858205802160b42008581d2802160ab6008584ad802160abe0085851b8021617460085810f80216015e0085830882e320053007d0014c0cc4005309030014c189c00530c5b0014c15ec00530c170014c1404005304fd0014c13fc005308370014c21c400530b290014c162400530a890014c0dcc0053065f0014c101c0053090b0014c0ec4005305670014c26a4005309f30014c119c00530b850014c158c0053055f0014c156c005305570014c3044005308670014c00a4010b03550042c06dc010b08170042c1174010b0b730042c087c010b02290042c183c010b05490042c0f1c010b03990042c0cfc12e50029827e800a60a020029827f800a61652002982b3800a60ac6002982af800a60ab6002982ab800a61822002980c8800a61076002985e3800a6172a002985a5800a6033a002980da800a60052008584698021614c200858434821da004700050011c0024004700150011c121c0047007d0011c1394004703310011c240c004706af0011c002c004703490011c189c00470c1b0011c143c004705090011c13cc004707350011c2864004704d10011c14a4004708c10011c31a4004701790011c008c010b00870042c021401230b5d0048c0c240123053902de402160a020085827e8021609fe0085841b8021610e200858283802160a0600858410802161216008581958021611ce008580d580772004700050011c0024004700150011c01f4004703310011c240c004707350011c2304004706270011c31a4004701790011c0324004704e50011c13cc004705290011c121c00470c670011c141c004705050011c0d4c0047000b0011c149c00470a590011c0d240047066d0011c15a4004705650011c15840047055d0011c156400470a3b0011c155c0047055b0011c157c004705630011c26cc004709d10011c159c004705eb0011c2154004700230042c2444010b021f0042c0b64010b08ab0042c1bb4010b03090042c0c7c010b0a2501bb4008e00fa002383138008e1476002382ab8008e0ab6002382af8008e0ac6002382b38008e06ba002383368008e0ad2002382b28008e0ac2002382ae8008e0ab2002381b18008e1462002382aa8008e160a002382838008e0a0a002381a98008e0016002382938008e14b2002381a48008e06620023860d8008e0a060023833c8008e11f20023818d8008e003e0023801180216121e0085857e8153a002b007d000ac0cc4002b0903000ac319c002b04e5000ac189c002b05b7000ac020c002b06b7000ac021c0e69000980028002600fa000983138002606620009845d8002600f200098279800260012001580068005609c2001581368144a001b01cf02114002600fa0009803c8002609e60009819880026000a00098481800260c4e0009845d800260af6000983578002606a60009800580026069200098197800260cda000982b4800260aca000982b0800260aba000982ac800260d76000980068002604e60009804880026010a0009851d8002606c6000981ae8002606c2000982ab800261462000982ad800260aaa000982af80026160a000982b18002613a20009806a8002606260009800a8002616ba0008806ac0d4c01ab04fd006ac2b0401ab003d006ac04a401ab002303434021600fa008580058021606920085819880216000a00858481802160c4e0085845d802160af6008580068021604e600858048802160d760085803c8021609e6008583578021606a60085819780216027a0085804280356001200d581dc80356106200d585ae803560ab600d5800a803560abe00d5809d8158a012306bb0048c189c012305010048c13fc012304fd0048c2ca401230a890048c0dcc0123065f0048c0f1c0123083b0048c2e14012300130048c04fc0123009d0048c068c01230b950048c024401ab0355006ac17c408b9) (ReplayFast.packedGroup 3 0x5610002c0d4c000b00050004c240c001306af0004c0024001b02ef0006c0c34001b057f0006c1924001b08c10006c09cc001b000d0009c079c00270c550009c156c002704e50009c319c0027055f0009c22ac002705a50009c158c002704f70009c159c002705930009c17ac002708550009c15b400270ba302c04003600fa000d80058003605de000d832480036043e000d8139800360662000d8481800360afe000d846080036061a000d81ac8003609fa000d82798003602d2000d8296800361156000d826a8003609ca000d8270800360072000d8047800360a3a000d817382b7a001300050004c01f4001300090006c0cdc001b00c50006c02e4001b00150006c01e4001b000d0009c13840ee1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90006c316c001b00790006c3184001b05770006c15fc001b02f10006c0de4001b040d0006c01fc08c1000980058002600fa00098313800260662000983d98002605de000981bc80026081a000983248002600f60009803b800260afe0009862580fda000b000b0002c0d24000b007d0002c189c000b03310002c19b4000b05690002c1594000b) (ReplayFast.packedGroup 0 0x1300050004c002c0013007d0004c189c0013))))
def a11 : List (Nat × Nat) := [(2,0xf305781fc076031), (4,0xf305782b0076031), (18,0x3cc18a0ad05502a414c031), (43,0x3f41e60f007083141820ac)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6270005c19b4001705690005c1594001705610005c1574001705590005c0da400170a3b0005c0d8c0017035d0005c0d94001706b70005c0ddc001700430005c155c00170a310005c156c001705550005c157c00170b050005c276c001709b30005c2744001709a30005400360a1a000d8285800360602000d817581c4a001700050005c01f4001706270005c0da400170a3b0005c155c0017055b0005c157c001705630005c159c001705eb0005c2f2c001704f30005c2f1c0017066d0005c15a4001705650005c15840017055d0005c1564001703790005c02fc001707510005c018c001701a70005c24c400170b690005c244400170b750005c14a4001701bb0005c06dc0017021f0005c13a408ad000980028002600fa00098313800260cda000982b4800260aca000982b080026156200098612828ea000b007d0002c189c000b000b0002c0014001305750004c0034001300130004c0bbc00130009000ac15fc002b0267000ac24a418a9001380068004e000a0013803e8004e0a020013827f8004e09fa0013803c8004e1072001382b18004e0ace001385948004e01be00138133824a2001b00050006c15d4001b000b0006c01f4001b06270006c004c001b000d000ac09d4002b02f1000ac15fc002b0c73000ac24a418b5000d80098003600fa000d827280036000a000d82ba800360016000d81a4800360c4e000d8198800361836000d8336800360ad2000d82b2800360a0e000d8281800360046000d8279800360c66000d841c8003609a2000d800a800360a52000d82b18003613b6000d84d98003613a2000d8633800361252000d82b3800360862000d820e800360b36000d821b8003606fe000d81eb8003618e6000d82ad80036001a002982bd800a60e6a0029814a800a60aae002981e0800a60c0e00298519800a600a2002982a9800a6160e00298014800be086a002f8410800be134e002f811d800be0346002f807a816120053066d0014c26cc005305630014c159c005306070014c17ac005308550014c0d44005301330014c17b4005301af04714008e0026002380028008e00fa002380148008e04ce00228014c02240861002380098008e000a002382ba8008e18ce002380418008e0a0e002382828008e0016002382938008e00fa002383138008e18b6002382bd8008e057e0023852c8008e09ca002381948008e06b2002381978008e06620023860d8008e178e002382878008e0a1a002382848008e09fe0023827e8008e0a06002382768008e04c2002383e18008e04be002383308008e0f82002382a28008e0a520023814b8008e048e0023818f8008e145a002381918008e0436002381088008e0f3a002384a38008e0dd20023826f8008e0a920023827d8008e0e1a0023811b8008e0c4a002383938008e0c3200238011800a60abe002985bd800a60ab60029843d800a60aae00298259800a614760029858b800a6001e0029823d800a617ae0029801981cfa004703570011c0d64004700e10011c01f4004706270011c316c0047057b0011c1404004704ff0011c13f4004705630011c159c004705eb0011c2ca400470b610011c2154004700af0011c054400470a8d0011c152c0047056f0011c05e4004701330011c06340e150013803e8004e09ca001380028004e0aea001380058004e0c4e001383368004e0f66001381778004e0c92001382bf8004e04e6001380628004e0012001385bc8004e1442001384948004e03ce001382ad8004e0abe001382b18004e0ace001382c98004e0bd6001385b08004e10aa001384db8004e1846001382b68004e060e07c88004c0014001305750004c002c001302ef0004c15fc0013007d0004c1ecc0013066d0004c15a4001305650004c10b40013059b0004c156c0239000580058001600fa0005819880016000a000980048004e0046001383d98004e05de001382b78004e08a60013842a8004e0bd6001382b38004e0ac6001382af8004e0ab6001380148004e07ee001386318004e023a00128014c1924005303230014c01f4005306270014c0de4005303310014c02040053057f05f04008e0012002380028008e00160023803e8008e0c4e002381988008e1836002382868008e00460029845d800a60052002f813a800be05e2002f82bf800be0cae002f82b9800be0aee002f8553800be162a002f811c800be145a002f811881c02005301cb02304008e00fa002380048008e09e6002380028008e0016002381988008e1836002382878008e0a12002382838008e0a06002386318008e09ca0023850c8008e09a2002381ac8008e002a002380098008e118200238011800a60052002f8017800e6048e00398116800e60c2e00398410800e615fe003980f18187a005f007d0017c1394005f03310017c29f4005f053d0482400a600fa00298198800a6183600298181800a6118e0029829c816f20047007d0011c189c004703790011c021c08c1001380048004e002a001381988004e18c6001380028004e00160013803e8004e0c4e001382bf8004e0af60013839a8004e0026002381788008e08b60023808780de2002b0331000ac318c002b0359000ac002c002b0249000ac092c0049001380058004e0662001380048004e18c6001382bf8004e05e20013827e8004e1582001382bd8004e000a001382b78004e10aa001382f58004e0ace001382b18004e0abe001382ad8004e0aae001380068004e146e0013801e8004e13520013803e8004e0c4e001381bc8004e0712001381f08004e1466001382a98004e160e001384338004e0c5a001382878004e09ca001382848004e14320013818c8004e0d5e001382798004e178e001382808004e09fe001386338004e0a520013839a8004e104e001380288004e08b60013809f8004e006e001380a28004e0eca0013828c8004e1592001385278004e14ce001383be8004e024608488006c01f4001b050f0006c1394001b05090006c2864001b03310006c306c001b02730006c1ae4001b0add0006c086c0b79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f8017800ce000600338037800ce17d6003382a9800ce160e003382c2800ce0066003981d3800e60a8a003981de800e60182003983c7800e6034609a68019c1fb400670141046c400be0ac6002f82b3800be0bd6002f842a800be0ade002f8004800be0af6002f8002800be00fa002f81f2800be017e00228014c01f4005303310014c0c34005308170014c087c0053022502a14008e0ac6002382b38008e0bd60023842a8008e0ade002383038008e178e002380dd8008e1846002385b48008e09ce002380d78008e117a038c800ac156c002b0825000ac01bc1061001380028004e0cda0013800c8004e115e001384128004e13a2055e8005c00240017057b0005c00140017007d0005c18840017) (ReplayFast.packedGroup 2 0xbe000a002f800a800be0abe002f82b1800be0ace002f82ba800be0012002f82bd800be00fa002f82bf800be001a002f82f5800be10aa002f82b7800be0c0e002f80dd800be1202002f8609800be0cda002f84ea800be13a2002f8009800be1836002f85e3800be0c5e))))
def a12 : List (Nat × Nat) := [(2,0x3cc15e031), (4,0x7982a0082031), (5,0x7141fc0fc07982f815a0a801880a8034010), (6,0x1fe0f3078833c1820be), (9,0x38a0f302780c402200f), (10,0x63405702a0062011), (17,0x197438a0fe07983c41820a803e81900c2054028013c07c028), (20,0xf3078838417c0bc05d8100074031), (23,0x3cc1e20be05d82a011407d03201840a803a01b80c4034011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f90021c2cfc008700770021c1e84008706eb0021c010c00f30015003cc042c00f3055f003cc158c00f30567003cc17ac00f30855003cc15b400f30c23003cc2d6c00f3030d003cc202c00f302c3003cc0afc0dd1004380028010e00fa004383138010e1836004385e38010e0cda004382b48010e0aca004382b08010e0aba004382ac8010e06d2004381b28010e0d6e004381b08010e121e00438021801e609320079801e801e60c6a00798534801e615aa0079800f801e6013a007982458025200ef0009003bc15fc00ef0c1b003bc140c00ef0359003bc13f400ef069f003bc01f400ef0331003bc27e400ef0357003bc152400ef00e3003bc038400ef057b003bc2b0400ef034b003bc001400ef0627003bc00e400ef0369003bc28ec00ef0363003bc0ddc00ef0379003bc0d8400ef0557003bc059c00ef003d003bc156c00ef055f003bc158c00ef0567003bc014400ef063b003bc2d8400ef0109061140146036e0b4e801cc00240073057f001cc306c00730503001cc0d64007304fd001cc1a7c0073007d001cc0cc4007309f9001cc0d5c00730549001cc03840073057b001cc001400730015001cc042c0073055f001cc158c00730567001cc17ac00730855001cc15b400730c23001cc2d6c00730b21001cc184c0c0900338002800ce00fa00338313800ce0822003381b5800ce00de03e88017c15d4005f007d0017c189c005f066d0017c15a4005f05650017c1aec005f02650017c2914005f036b0017c01bc07d100298005800a6066e0029803e800a602d2002982ba800a606b2002981ab800a6000a00298313800a606620029860d800a60cda002982b4800a60aca00298287800a60a120029827e800a60a0600298272800a60f720029850c800a609a200298014800be061a002f8017800ce0b7a00338486800ce0452003382a4800ce09f6003385ac800ce01c200338071800ce131a0033852f800ce05ce00338405800ce184e00338585800ce056a00338302800ce0692003382af800ce0b36003383e8800ce0e5e003381a2800ce0ac6003381a1800ce0ace003382f5800ce10aa003382c0800ce0ada00338135800ce00fa00338313800ce000a00338613800ce0abe003382b1800ce0ace003382f5800ce10aa003382b7800ce120200338065800ce169e0033825c800ce00e6003385478103a005f007d0017c00a4005f030d0017c1394005f000b0017c15d4005f03590017c0014005f06270017c0cc4005f0c1b0017c19b4005f05690017c1594005f04fd0017c140c005f07b70017c0894005f04fb0017c2d64005f09bb0017c309c005f026502cd400a609a20029803e800a60a1e00298272800a60a120029850c800a6183600298198800a615de002983dc800a600160029819b800a602d200298279800a60aea002981ac800a6000a0029827e800a60a0600298014800be04ca002f8135800be04d2002f832e800be0c92002f82df800be1866002f81a2800be05ca002f834f800be047a002f827d800be15fe002f84e2800be0f6e002f82de800be03aa002f8540800be098a002f8162800be058e002f81a4800be005e0033822d800ce08b200338210800ce08ae003385d5800ce036e0033825c82a3a005f0c1b0017c01f4005f03310017c2bbc005f05030017c15d4005f03590017c13f4005f000b0017c00a4005f026b0017c09a4005f06490017c1a7c005f05bf0017c13cc005f04d10017c0014005f04e50017c0994005f065d0017c0b94005f04fb0017c2714005f050f0017c1424005f0a190017c30cc005f023d0017c2bfc005f07b70017c16f4005f01d50017c2a04005f04c50017c0b1c005f03490017c0b14005f03270017c297c005f03150017c0b9c005f03570017c1524005f00e30017c0384005f032b0017c0c64005f07b90017c0cdc005f01690017c0cb4005f06270017c19b4005f05690017c1594005f05610017c1574005f05590017c0424005f002f0019c0d8c006703770019c0de4006703750019c296c006701b705a7400be0aea002f860b800be0ad6002f8280800be09fa002f827f800be106e002f8438800be005e0033848d800ce083200338213800ce0b06003385d5800ce1576003380df800ce034e0b448017c15d4005f0bc70017c308c005f055f0017c21d4005f055b0017c2aec005f05570017c0184005f0773051a400a600fa00298272800a600160029819b800a602d200298279800a60aea002981ac800a6000a00298313800a606620029860d800a60cda002982b4800a60aca0029827e800a60a06002982cd800a61052002981b5800a6086a00298217800a6184e002982bf800a60af60029834f800a613aa00298611800a6060200298175800a6127e002984dd800a6101604fa8005c01f4001701690005c13cc001705750005c0014001706270005c19b4001705690005c15940017000b0014c10440053059b0014c20a40053036b0014c10d40053055b0014c309c005305630014c26cc005300150014c155c0053057f0014c15ec005307350014c26e4005305670014c1394005307b90014c0034005309d50014c10bc005303550014c1724005304330014c10dc00530a8d0014c308c005300c30014c2c6400530b170014c12d414d9000b803e8002e09e6000b82ba8002e06b2000b81988002e1836000b82878002e0a1a000b82848002e09fa000b82818002e04c2000b811e8002e15fe000b8005800a609ca002983dc800a6143200298268800a60fbe00298172800a609f6002983db800a60a86002982de800a614420029810d800a603de002980ea800a60a6206f68005c01f4001704f30005c143c0017050d0005c097c0017031f0005c09840017023d0005c0cac001701690005c15d4001700050005c19b4001705690005c1594001705610005c1884001700090005c15fc0017000d0005c002c005300150014c157c005305630014c159c005305eb0014c2154005300290017c2d84005f09db0017c26cc005f056d0017c00bc006708350019c01bc07cd) (ReplayFast.packedGroup 3 0x57f003bc1a7c00ef057b003bc001400ef007d003bc0cc400ef066d003bc005400ef055f003bc158c00ef09db003bc26cc00ef0879003bc275400ef0567003bc17ac00ef0855003bc15b400ef056f003bc308c00ef0b5b003bc0c3400ef0b73003bc0a4c00ef04b9003bc06dc00ef0225003bc2da400ef0615003bc06d400ef0077003cc0d1c00f309f7003cc0e9c00f3006f01d1401de061a00778302801de13ea00778153801de058205108021c1414008700050021c1ebc00870c1b0021c140c008703590021c13f4008700090021c15fc0087069f0021c15ec0087007d0021c05a400870ac10021c0d5c008706270021c0cc4008704ff0021c1524008704fb0021c0394008700e10021c0b9c0087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79851d801e60aae007982ad801e60abe007982b1801e60ace007982f5801e610aa00798002801e606d200798198801e6178e00798336801e60ad2007982b2801e60ac2007982ae801e60ab200798186801e616e600798149801e6036e00798114801e615b2090e803bc147400ef0339003bc306c00ef0503003bc0d6400ef04fd003bc002400ef) (ReplayFast.packedGroup 0 0x79803e801e60c4e))))
def a13 : List (Nat × Nat) := [(5,0x1e60f105f02b4074031), (20,0x1e60f105682a4074031), (23,0x1e60bf05b82a0074031), (25,0xf305d02a0074031), (28,0x1c507e03cc1e20ec06402e015009e04c80f8062011), (33,0xe283cc1e20c805d82e016c0ad054027807c031), (40,0x3f81e60b604801fc0fa07903701900bc05402480f8044010), (59,0xe283f81f80f307883241780b805400f8062011), (60,0x3cc1e20e106482f017007f03e817809e04001b80c403e010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf80db8003e037e000f85e18003e0066000f80358003e001e004384128010e0b46004381bd8010e17d60043820c8010e082a004382af8010e0aae004382a98010e0e66004385b28010e0452004384e88010e160e004381a08010e146a0043851c8010e09660aae8019c306c006705030019c0d64006704fd0019c1a7c00670bc70019c19b40067050d0019c1424006703fb0019c20cc00670bd30019c102c006704050019c12740067055b0019c1eec006707330019c2d94006702e10019c08a40067055f0019c13ec006703a50019c0e3c006709d10019c0b940067047b0019c30a400670313053c400be00fa002f8276800be000a002f8313800be0cda002f82b4800be0aca002f82b0800be0aba002f8017800ce143e00338035800ce0afe003381dd800ce04d205e88017c01f4005f04ed0017c0014005f06270017c19b4005f05690017c1594005f05610017c168c005f03bd0017c079c005f02690017c17a40afd002d81a9800b6003e002d8005800b60052002d827e800b60aea002d8560800b606b2002d8002800b60662002d860d800b6178e002d8336800b60ad2002d82b2800b60ac2002d8281800b60646002d801e800b60c92002d834f800b6005a002f828e800be05ca002f8017800ce150a003381a4800ce0066004381e98010e104a004382d18010e0cb6004382078010e0826004382af8010e0aae0043824e8010e02f2004385418010e0ac6004383ac8010e0ace004380d18010e0352004380d98010e01ea004384298010e11fe0b268019c0d4c006704fd0019c15d400670ac10019c00f40067002d0019c007c0067000b0019c00a4006703310019c2f1c0067066d0019c15a4006705650019c15840067055d0019c01ac006703fb0019c16840067049d0019c05e400670b450019c2b64006701a90019c06cc006708ff051c400be003e002f8005800be000a002f803e800be0662002f85e3800be0a0e002f8281800be0dbe002f8302800be005e00338035800ce07f600338205800ce080200338202800ce168a003380d782522005f0bc70017c1064005f04130017c0fe4005f0a99020a400b606a6002d800f800b60016002d82ba800b606b2002d81ab800b6000a002d803e800b61836002d827e800b60a06002d82a4800b609f6002d8070800b601c6002d83dd800b6005a002f8412800be0832002f8207800be0abe002f848e800be0ac6002f80d9800be16d205668016c01ac005b03fb0016c102c005b091d0016c06cc1689001f803e8007e0016001f80148007e0f72001f827e8007e0aea001f85608007e000a001f83138007e0cda001f86168007e06d2001f851d8007e06c6001f81b58007e06ea001f82bf8007e0af6001f82ab8007e09da001f82f48007e0ab6001f819b8007e04d6001f81348007e04ca001f82af8007e06f2001f81b08007e0ac6001f84ed8007e1366001f80b38007e007a001f82b38007e0bd6001f842a8007e003e002d82b6800b6036e002d8028800b6005a0548800fc01f4003f0627000fc002c003f0029000fc1ee4003f0375000fc0dac003f04ed000fc0014003f0575000fc30b4003f057f000fc15ec003f05e9000fc0994003f06b7000fc1274003f026b000fc13f4003f0ac1000fc09a4003f0361000fc00f4003f0369000fc19b4003f0a3b000fc155c003f055b000fc157c003f09d1000fc0d74003f0569000fc1594003f0561000fc1574003f0559000fc0d8c003f0a31000fc1554003f0b05000fc268c003f0379000fc0cdc003f0c1b000fc140c003f0359000fc1a7c003f0331000fc2f1c003f050d000fc1424003f07bb000fc0c1c003f0733000fc13ec003f0bc3000fc0b94003f0a85000fc0afc003f002d000fc06fc003f0893000fc2d94003f02e1000fc08a4003f035f000fc1be4003f090f000fc11ec003f0311000fc007c1421002d803e800b60c4e002d83dc800b606ea002d835b800b602f2002d824e800b6000a002d81b4800b60662002d85e3800b60cda002d82b4800b60aca002d82b0800b60aba002d82ac800b6168a002d856c800b60352002d80d9800b611fe090e8014c00140053007d0014c189c0053066d0014c15a4005305650014c1584005300ed0014c168c005300290016c0d94005b006901b3400a6000a00298336800a60ad2002982b2800a60ac20029803e800a60c4e00298076800a60b4600298035800a600de03e28005c15d4001703590005c00140017007d0005c0cc400170c1b0005c19b4001704fd0005c140c001701690005c002c005303370014c00a4005b00090016c15fc005b057b0016c1a7c005b002f0016c00cc005b02690016c09ac005b00430016c0ccc005b04e90016c0a24005b02870016c01e4005b00150016c157c005b05630016c276c005b09b30016c159c005b05eb0016c2154005b056d0016c15bc005b05810016c2dd4005b0b690016c068c005b019d0016c06cc005b007b0016c00b400ff0879003fc162c00ff0339003fc0b9c00ff06130379401ee000a007b81de801ee00de03b88016c15d4005b066d0016c0014005b00150016c157c005b09b30016c158c005b05670016c0024005b057b0016c181c005b04b90016c17ac005b09db0016c18bc005b09010016c2754005b09d10016c004c005b00330016c01f4005b04f30016c0d5c005b0c1b0016c2f1c005b050f0016c1434005b05010016c13fc005b04fd0016c1e3c005b08530016c0c7c005b07810016c0974005b05970016c08f4005b082d0016c00b400f706b5003dc161400f700f9003dc2f8c00f7000303ad401e609ce00798313801e60cda007982b4801e60aca007982b0801e60aba007982ac801e60d6e007981bb801e606c200798487801e6003e0b668021c00240087057b0021c01f4008701690021c13cc008704fd0021c2b04008706270021c19b400870043003cc01dc00f30a3b003cc1adc00f30377003cc0de400f30361003cc155c00f3003d003cc156c00f3055f003cc158c00f30567003cc01e400f70b61003dc26dc1845) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f0007c168c001f04110007c079c001f04ed0007c15fc001f05e90007c0cdc001f026b0007c0994001f000f020d400be0016002f803e800be0052002f83dc800be003e002f8016800be0aea002f8002800be0c4e002f8336800be0ad2002f82b2800be0ac2002f82ae800be143e002f8035800be0afe002f81fe800be09da002f82f4800be066e002f8135800be04ca002f800781032005b00050016c105c005b006b02044003e06a6000f82ba8003e0016000f800f8003e005e000f81918003e0c92000f827e8003e1582000f801e8003e00fa000f82768003e0026000f80148003e000a000f85e38003e0cda000f82b48003e0aca000f82b08003e0a1a000f82848003e005a000f81aa8003e0196) (ReplayFast.packedGroup 2 0xb80028002e00fa000b83138002e0cda000b82b48002e0aca000b82b08002e0aba000b82ba8002e0016000f80078007e0af6001f80f38007e143e05a28007c002c001f007d0007c00a4001f07b90007c007c001f002d0007c15d4001f00050007c189c001f066d0007c15a4001f05650007c1584001f))))
def a14 : List (Nat × Nat) := [(5,0x7983c4074031), (20,0x7982b0150031), (22,0x1f00f305601e0062011), (25,0xe284001e60f106783041760b605602a414207c03c81800bc03e016007c02200e), (61,0x1e60a804f00c403c011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8313800b6143e002d82bf800b60052002d83dc800b609ca002d8007800b60016002d8016801a6002600698035801a61066006982ad801a60abe006982b1801a613b6006984ea801a60ace006982f5801a610aa006985e5801a600d20085827b8021609ea008581d28021600fe0085819b80216017600858006815ba00ff040b003fc20cc00ff055b003fc157c00ff0563003fc159c00ff066d003fc26cc00ff0569003fc159400ff0561003fc157400ff05a1003fc15fc00ff0085003fc17fc00ff0c45003f402161066008582ad802160abe008582b1802160ace008582f58021610aa008582bf802160cda00858040802160ade00858611802161746008582028021607f60083813780482010302770006401fe0816007f8419801fe0ab6007f82af801fe0ac6007f82b3801fe0bd6007f842a801fe0cda007f84ed801fe178e007f8470801fe0346007f85af801fe0ade007f836a801fe005e007f8202801fe07f6007f80e2831f200d3006b0034c20cc00d3055b0034c157c00d305630034c159c00d300510034c003c00d3066d0034c275400d309b30034c15a400d305650034c158400d3055d0034c168400d300130034c01f400d300290034c1ee400d3002d0034c306c00d305030034c0d6400d304fd0034c189c00d30a1f0034c15fc00d3069f0034c002c00d303310034c01a400ff073d003fc0c0400ff02eb003fc30ac00ff093f003fc1b5400ff000d003fc09dc00ff0343003fc1bc400ff040b003fc0fec00ff0405003fc0cdc00ff05ff003fc0b9400ff04ab003fc071400ff0c4702a4401a600d600698419801a60ab6006982af801a60ac6006982b3801a60bd60069842a801a600a200698336801a61366006982b4801a60aca006982b0801a60aba006982d0801a6001e00698009801a6183600698281801a606b20069827e801a600fa00698313801a6143e006982bf801a60d3e00698283801a6000a00698005801a60d5e006983d5801a60052006983dc801a609ca00698198801a6178e00698286801a60a120069827f801a60ade00698303801a6017600698034801fe0816007f83dd801fe060e007f8388801fe09f6007f8200801fe052a007f85e1801fe0682007f8172801fe0426007f8542801fe0bfe007f8161801fe057a007f803c801fe074a007f85b2801fe0442007f8104801fe041e007f8387801fe0e420c28803cc12a4141500698005801a600d600698419801a60ab6006982af801a60ac6006982b3801a60bd60069842a801a60ade0069805d801a600a200698336801a6136600698007801a60c0e006984ed801a61796006984ea801a60ad2006982b2801a60ac2006982ae801a60b4200698009801a600fa00698014801a60f7200698016801a60c4e0069850f801a609ca00698198801a6178e006985d1801a6036e00698611801a607f600698202801a6061a00698289801a6178600698137801a6044a006982ff801a613ae03a48028c01f400a300290028c139400a300050028c189c00a303310028c2f1c00a305770028c203c00a30bef0028c13b400a30c150028c215400a305eb0028c159c00a305630028c157c00a3055b0028c209400a3006b04194003e00fa000f83138003e0662000f85e38003e0cda000f82b48003e0aca000f82b08003e0aba000f80078014600a200698014801a6143e00698272801a60af6006985f7801a60fb60069855f801a600d600698205801a6112a040c8028c003c00a3007d0028c189c00a303310028c05a400a300510034c15cc00d305e30034c30bc00d30abf0034c138400d30bdf0034c01bc17dd0051803e8014602d20051827980146001e0051800580146000a005183138014606620051860d801460cda00518287801460a1200518283801460a0a0051827e801460a06005181ac801460d5e005182bd8014618120051806580146018a0051861380146001200518039801460abe005182728014615de0051850c8014609a2005181ba8014606de005181bb801460ac6005184ed8014609720051834f801460ace005182f58014600860051827d8014606da0051817280146121a0051839b801461342005183ce80146161a0051814f80146005e005180f18014606f20051830b801460bee0051826780146133a005181a180b12008704f30021c052400870a5f0021c07940f51000f80058003e000a000f803e8003e0c4e000f81988003e1836000f85e38003e0cda000f82838003e0a02000f827f8003e0a0a000f827e8003e0a06000f84128003e06d2000f840f8003e0abe000f82b18003e0ace000f82f58003e10aa000f80078010e09e60043800f8010e06b2004383578010e0af6004386048010e184a004382f08010e09ca00438021801461342005181728014609f6005180a48014614be005180f281ea20087007d0021c143c008700050021c189c008703690021c3094008704e50021c142400870a190021c306c008703310021c2bbc008700c50021c20940087055f0021c19b400870bc70021c158c008705670021c17ac008708550021c13cc0087001f0021c2744008709db0021c196c008701690021c10640087000b0021c1404008704fd0021c1aec0087002f0021c106c008700430028c0ef400a3026f0028c1f3400a307cb0028c2bfc00a3079d0028c078c00a302010028c1edc00a302170028c2a8c00a306650028c0b640e0d004384128010e0abe004382b18010e0ace004382f58010e06f6004385f58010e0aa6004385838010e0cda004382b48010e0aca004382b08010e0b46004382ab8010e07a6004385e38010e0d920043833c8010e16da0043846a8010e11c2004383a98010e17920043851a8010e178203908017c09c40019001f82b98007e101e001f827083052001f00050007c2094001f055f0007c158c001f05670007c17ac001f08550007c19b4001f05690007c1594001f05610007c168c001f007d0007c189c001f03310007c2f1c001f00290007c0fe4001f01e70007c1394001f057b0007c1a341829) (ReplayFast.packedGroup 4 0x565002ac158400ab055d002ac287c00ab057f002ac01a400ab09db002ac2f2c00ab09d1002ac0d7400ab0559002ac0d8c00ab0a31002ac155400ab0b05002ac268c00ab0367002ac0154010f00290043c1ee4010f03750043c1abc010f04e50043c0014010f0bc70043c1434010f05090043c13dc010f03070043c1c44010f0bc30043c0d04010f02130043c0d84010f07310043c1aec010f00850043c2e7c010f01bf0043c224c010f0b650043c08a4010f035f0043c29cc121d008585e3802160a1e00858285802160346008580d38021611aa008583a8802160636008581938095200d7007d0035c002c00d700510035c19b400d705690035c159400d705610035c157400d706270035c287c00d7057f0035c00b400d70a3b0035c155c00d7055b0035c157c00d705630035c159c00d705eb0035c215400d700690035c003c00d709d10035c0d7400d705590035c0d8c00d70a310035c155400d70b050035c268c00d703670035c015400d700290035c1ee400d703750035c139400d703310035c01ac010b04f70042c0c1c0529006b8336801ae0ab6006b82af801ae1366006b82b1801ae0ace006b8303801ae13b6006b82f5801ae1796006b842a801ae0ad2006b82b2801ae0ac2006b8287801ae0a16006b82b6801ae16be006b85d1801ae034e006b82d2801ae0ea2006b819382bca00d303370034c02ec00d3000d02b7400b600a2002d8336800b60ad2002d82b2800b60ac2002d82ae800b600fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x557002ac156c00ab055f002ac158c00ab0567002ac17ac00ab0855002ac15bc00ab006b002ac014400ab066d002ac26cc00ab000f002ac181c00ab000b002ac15a400ab) (ReplayFast.packedGroup 0 0xab007d002ac189c00ab002d002ac28ec00ab))))
def a15 : List (Nat × Nat) := [(7,0x7983c409c031), (15,0x1dac3880f106082f0160020), (22,0x1e60f105600c405e011), (23,0x1fe0f3078833c1820b7), (33,0xf107503341820ba05802b815a0a9), (40,0x1c407983c4158031), (42,0x3f81fa0f307882b006202f), (52,0x3b583cc1e20cf06080fc07602f), (60,0xbc05c02680f807602000f807402200e), (63,0x38a0fc07c03cc1e20c105c02b00f206e028013c08003e01d80b003a00e), (64,0x1fe0f3078833c18209f), (65,0xe283cc1e20e106082dc13e040), (66,0x17f07982e016e06e02f00f807603601780a803e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2710015c085c05310003803e8000e0052000382798000e0016000380028000e06620003860d8000e178e000382878000e0a12000382838000e09fa000382818000e104a000382af8000e0ac6000382b38000e0bd60003842a8000e003e000381ac8000e0d5e00038001800ae0602002b8015800b60012002d8272800b61432002d8021800b609f6002d8486800b61376002d82de800b60c3a002d8138800b6042e02988015c01f4005700030015c0c04005700050015c20940057055f0015c003c005706270015c0da40057066d0015c2f1c005703310015c00a4005704f30015c158c005705670015c17ac005708550015c007c005709d50015c196c005703590015c05a4005704190015c002c00570c1b0015c13f4005705030015c15fc0057093f0015c1a7c0057073d0015c0bac005706d50015c103c005703430015c202c00570b610015c13ec0057067b0015c12e4005701c50015c25c41885000380028000e104a000382af8000e001e0003803e8000e0c4e000381b48000e0cda000385e38000e0662000380148000e09e6000382b18000e0ace000382f58000e10aa0003800f8000e13aa000384ed8000e00260003832d8000e0016000383578000e0ad2000382b28000e0ac2000382d18000e0aae000380b48000e0832000382858000e0a12000382838000e0ade000383038000e0c5e000380158000e061a000380168000e16fe0003828e8000e05ce000381678000e0086000384058000e0de6000380048000e07ca000383048000e0c2600038001800d6057a00358274800d61682003585bb800d610a20035814a800d605c200358109800d6146a0035838c800d600f60035818a800d615520035801a81d6a005b007d0016c00ac005b030d0016c0014005b08250016c157c005b05630016c159c005b05eb0016c2154005b056f0016c2f1c005b03310016c00a4005b04f30016c007c005b000b0016c19b4005b05690016c1594005b05610016c0cdc005b00c50016c02e4005b09b90016c18841069002b8002800ae00fa002b8014800ae02d2002b820c800ae0016002b8412800ae0abe002b82b1800ae0ace002b82f5800ae10aa002b82b7800ae0322002b85e3800ae0662002b8279800ae003e002b832d800ae001e002b8303800ae0c4e002b81b4800ae0cda002b84ea800ae0956002b82b4800ae0aca002b82b0800ae0b46002b82ab800ae16c2002b8015800b6066e002d805c800b6106a002d8270800b61172002d8035800b60f7204168015c158c005705670015c17ac005708550015c15bc005701bb0015c19b4005709db0015c18bc00570bc70015c308c005707570015c139c005701af0015c22f4147100298007800a6001600298002800a600fa00298313800a606620029860d800a6178e00298336800a60ad2002982b2800a60ac200298286800a60a1200298283800a609fe0029827e800a60a0600298014800ae09ca002b83dc800ae00a2002b81ac800ae0d5e002b83d5800ae005a002b8412800ae0b46002b81b4800ae07f2002b832d800ae0abe002b82ab800ae03ce002b8009800ae094e002b82b1800ae0afe002b82b3800ae0d3e002b82f5800ae10aa002b802a800ae0ade002b8303800ae00560087827b8021e0f76008781838021e0e220087814a8021e17860087827d8021e0826008781a08021e066e008781098021e05ca008781de8021e150a008785058021e05860087815e8021e146a008785b28021e0442008781048021e041e008783878021e0e420c288015c003c005700050015c00b4005708250015c157c005705630015c159c005705eb0015c19b4005700510015c276c005708550015c01540057056f0015c18bc0057065b0015c181c0057037b0015c2fac005705530015c2c1c0057007d0015c189c005703690015c27540057000b0015c0fe4005704a70015c004c005705690015c1594005705610015c168c005701e70015c1404005704fd0015c13fc005700290015c1ee4005705e10015c139400570bc70015c15b400570ba30015c06dc005708350015c01ac005700830015c0ef4005700bd0015c175400570b550015c068c0057019d0015c21e40057078f0015c234c0057002b0434401ae0cda006b82b1801ae0ace006b82f5801ae10aa006b82b7801ae13b6006b8317801ae0ada006b85d1801ae0a1e006b8285801ae16c2006b8075801ae1846006b818d801ae066e0256802ac001400ab002d002ac209400ab055f002ac158c00ab0567002ac17ac00ab0855002ac014400ab007d002ac189c00ab066d002ac15a400ab0565002ac158400ab05a3002ac079c00ab057f002ac003c00ab0369002ac275400ab065b002ac140400ab04fd002ac13fc00ab0029002ac1ee400ab05e1002ac0d6400ab000b002ac0cc400ab0bc7002ac1cf400ab0c2b002ac1b5400ab002f002ac0d0c00ab056d002ac2d8400ab040f002ac12e400ab01c5002ac25c41885002d8028800b606b2002d803e800b60052002d83dc800b6001e002d8005800b60c4e002d8198800b6178e002d8336800b60ad2002d82b2800b60ac2002d82ae800b6143e002d82bf800b6005a0055851d8015606ea005582ab801560ab6005582af801560ac6005584d9801560ace005582f58015610aa0055802a801ae0e7a006b8615801ae0daa006b8017801ae0686006b82b6801ae16c2006b835b801ae0972006b80e2801ae136e006b84b88310a00ab007d002ac002c00ab0051002ac19b400ab0569002ac159400ab0561002ac157400ab0627002ac287c00ab057f002ac00b400ab0a3b002ac155c00ab055b002ac157c00ab0563002ac159c00ab05eb002ac215400ab0069002ac276c00ab000f002ac2f2c00ab09d1002ac26cc00ab0367002ac129c00ab0029002ac1ee400ab0375002ac1abc00ab034d002ac140c00ab056f002ac181c00ab00550035c15b400d70b5f0035c2e6c00d704b90035c06dc00d70b550035c06cc00d701b50035c122400d708cb0035c21e400d707f90035c05d4109d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b827e800ae0a06002b81ac800ae005600518004801460afe0051834f801460e7a005181758014613f20051836a80146068600518405801460de2005181a38014609f6005185638014606720051801a801460abe005182b1801460ace005182f58014616c20051842a801460ada005182c0801460956002c801ac156c006b0015001ac155c1475002d80e2800b60972002d8336800b610f2002d84db800b6025a002d863f800b6033605d88015c002c005706af0015c0d640057007d0015c0c04005700290015c13cc005700050015c0cc400570c1b0015c143c005705090015c141c005704fd0015c140c005704e50015c2864005700430015c13ec0057090d0015c26ec005705bd0015c18740057) (ReplayFast.packedGroup 2 0x1460056005180018014600fa005180148014602d200518313801460662005182b9801460bc6005186178014609c2005185ef8014600de0bee8015c00a40057007d0015c00ac00a305730028c13840fc1002b803e800ae0602002b8014800ae02d2002b8007800ae0016002b8002800ae0c4e002b8198800ae1836))))
def a16 : List (Nat × Nat) := [(1,0x7983c406202e), (20,0x7983c4158031), (21,0x7f83cc1e2031), (22,0x32e87141e60e003e81e40d806102f013c09003c), (26,0x63405702a0120031), (40,0xe203cc1e2031), (53,0xcba1c507f03f01e60f107002e016e079028013c07803b)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0007c31b4001f01af0007c06c4001f01330007c1d34001f034703354002e0006000b81988002e06aa000b80de8002e18de05808004c1abc0013007d0004c189c001303790004c0014001300010004c30d40013057b0004c19b400130a3b0004c155c0013055b0004c157c001309d10004c0d74001305690004c1594001305610004c1574001305590004c0d8c00130a310004c155400130b050004c268c001309b30004c276c001303730004c15fc001303770004c06e41739000380008000e000a0003803e8000e0c4e0003832c8000e06d2000381b98000e00e203648000c00140003007d0000c189c0003066d0000c002c0003000f0000c00a4000301690000c000c0003002b0000c0144000300010004c0024003b04e5000ec13a4003b0035000ec157c003b0563000ec276c003b0567000ec17ac003b0855000ec2f2c003b056d000ec15bc003b0581000ec2e8c003b06b7000ec01bc07cd0009800080026001600098028800260d5e000980158002600060009803e8002600520009827980026001e00098002800260c4e00098198800260cda0009800e800260042000980048008e006a002382af8008e0ac6002384ed8008e0ace002382f58008e10aa002385e58008e0ade002385cb8008e052a002385ac8008e042607308010c00040043000b0010c0144004306af0010c0d64004300290010c00140043007d0010c0cc400430c1b0010c141c004304fd0010c140c004304d10010c010c0043065d0010c0b9409f5001d8000800760016001d8028800760d5e001d8015800760006001d803e800760052001d80b480076001e001d8002800760c4e001d8198800760cda001d82b4800760aca001d82b0800760a0e001d821480076084e001d82d280076104e001d835b8007602ce001d805d800760abe001d8037800760ac6001d84d98007613aa001d8611800761062001d82b3800760842001d8021800760c0e0b7e8000c002c000300510000c1abc000303590000c00ac000300030000c01f4000300290000c05a4000304f30000c003c000300050000c189c000303310000c306c0003050f0000c1424000305070000c13f4000305030000c1aec000304e10000c0004003b07b9000ec2864003b04d1000ec010c003b0319000ec13ec003b02e5000ec29f4003b090d000ec1cdc003b07df000ec0c9c003b05bd000ec0c44003b0b0d000ec078c003b06cb000ec185c003b0347000ec0cac003b0021000ec01cc003b0019000ec0074004703370011c1ae40b75001d82bf800760c4e001d80b4800760042001d8270800760d76001d83578007606b2001d81ab800760046001d8225800761506001c8011c05a400470c170011c15ac00470bc70011c059c00470023001cc1d4400730583001cc15b40073068b001cc0e1c00730449001cc0e740073005f001cc017400730105001cc215400730553001cc039c00730107001cc128c00730741001cc1d6c00730b85001cc2c1c00730873001cc03dc007304750080400761836001d85e3800760ade001d81c48007607c2001d823280076073e001d842a800760946001d82f5800760ace001d82b1800760abe001d82ad800760aae001d8519800760aa6001d8583800760a9e001d800e800e60e820039802f800e60fee0039807f81d42003b04e1000ec143c003b050b000ec0c6c003b001d001cc095c0073026f051b4008e0956002380b38008e0322002383a88008e0156002380cb8008e014a002382468008e112e0023849c8008e06aa002380db8008e16b2002381128115a004303570010c19b4004305690010c1594004305610010c1574004305590010c0d8c0043035d0010c0ddc004303790010c0dd40043036d0010c28c4004304ab0010c059c004300bb0010c0644004301b70010c273400430a830010c1554004301970010c2c14004309a303a84000600fa000182708000600a200018015800060006000180148000602d20001800780006001600018002800060c4e00018336800060ad2000182b2800060ac2000182ae800060ab20001801a800061172000182af80006066e00018137800060ac6000184ed800061366000184e8800060ace000182f58000612020001842a80006179600018518800060ada000182b7800060aaa0001830380006165e000180008008606c2002180108008e0a3a002385bf8008e16c2002384db8308a0043007d0010c00a4004301690010c189c004300050010c00d40043055f0010c158c004305670010c17ac004308550010c15b4004300510010c00ac0043000f0010c1524004300210011c2d84004701090611400860052002182818008609fa0021860d8008600a2002181ac8008609f600218173800860a920021803e800860c4e002181b2800860cda0021800280086006a002182af800861366002182b1800860ace00218007800860056002182f58008610aa002182b7800860c0e00218004800860afe0021834f8008600160021819880086178e002182b4800860aca002182b0800860aba002182ac800860a160021828480086061a002183028008616b20021830980086044a00218114800861682002181af80086121e0021819f8008611c20021823d80086006e09d28000c01440003066d0000c01f4000306270000c0014000300350000c157c000309d10000c003c000300030000c15a4000305650000c15840003055d0000c1564000305630000c159c000305eb0000c240400030a310000c155400030b2f0000c26cc0003002b0000c21540003056f0000c181c000300290000c05a40003056d0000c276c00030c1b0000c140c000303590000c13f4000300090000c15fc0003069f0000c13cc0003000b0000c0cc400030bc70000c142c000305090000c01bc0003007b0000c2754000300770000c008c000305490000c13ec000303f10000c0b9c0003030d0000c1bcc000300390000c2d64000306130000c0e34000302250000c2d04000300010010c0e8c0043033f0010c29cc004308eb0010c00840cd1) (ReplayFast.packedGroup 3 0x1d828e8007610f2001d829e8007615aa001d83da8007603fa090e8007c000c001f00010007c0014001f007d0007c0cc4001f05070007c1414001f05030007c0bf4001f02f90007c1b9c001f051d05114002e00fa000b80018002e09ca000b83138002e000a000b80008002e186a000b81988002e1836000b827e8002e06d6000b83308002e16f2000b81348002e0f3a000b810d80a5a0013007d0004c189c001303790004c02fc0013066d0004c28ec001305570004c156c0013055f0004c26cc001305630004c159c001300050004c000400130c350004c15ec001306070004c17ac001308550004c0dcc001309d90004c276c0013006d0004c0d9c001304f30004c016c001303590004c00240017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d81b38007609e6001d8287800760006001d8272800760a12001d850c800760016001d8004800760d5e001d8007800760fae001d813b8007606c2001d8622800760662001d81498007613a2001d81ae800760ad2001d82b2800760ac2001d82ae800760ab2001d81b1800761462001d82aa80076160a001d84d1800760632001d85e3800760676) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d803e800760c4e001d851d800760aae001d82ad800760abe001d84d9800760ac6001d82b380076000a001d800080076186a001d82bd80076068a001d81b98007600da) (ReplayFast.packedGroup 0 0x760cda))))))
def a17 : List (Nat × Nat) := [(0,0x3cc1e2031), (1,0x3cc150031), (4,0x1c507f03cc0d003b01b80c405e010), (5,0x1e60bc04a80e8062010), (7,0xe284041fe0f307482e815a031), (14,0xe283cc1d20cd01b80c405e010)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2385e08008e041a002381128008e0b76002381458008e0faa002383888008e14460023828e8008e0a7a0a268010c01f40043050f0010c000c004304e50010c142400430a190010c0024004305770010c1aec004300010010c0014004303310010c306c0043050b0010c141c004305050010c13f4004305030010c1e74004302290010c07f4004301f70010c07ec004302570010c29940043028b0010c17d4004306450010c288c0043051d03734006e0006001b82688006e00fa001b82878006e09ca001b82848006e1432001b860d8006e0662001b85778006e09e6001b83138006e000a001b80008006e186a001b82bf8006e06b2001b80048006e0a0e001b82828006e09fa001b82818006e0292001b84108006e0c2e001b827d8006e1246001b80f18006e0996001b84e18006e0e52001b83ce8006e171e001b80ed8006e14ca001b814e8006e058e001b82df8006e04520b568005c15dc001703590005c0024001700030005c001400170c1b0005c141c00170aff0005c1ea40017022f00124002600fa000980018002609ca0009831380026000a0009800080026186a0009819880026183600098287800260a1200098283800260ae6000981ac800260012000b81b48002e17b2000b82798002e1432000b82688002e0016001b800e8006e0cc2001b800c8006e00360021856780086056e0021810581a4a00370bc7000dc01f400370005000dc00240037040f000dc19b400370569000dc159400370561000dc168c00370557000dc15cc00370627000dc000400370c35000dc15ec00370369000dc004c0037000b000dc143c00370003000dc139400370509000dc2f6400370a19000dc0074003703bd000dc198400370411000dc196c00370825000dc157c00370563000dc159c00370c45000dc003c00370037000dc0c640037037b000dc2fac00370553000dc2c1c003709d1000dc141400370313000dc12f400370687000dc1e9c0037077b000dc2a04003701fb01c8400660d96001984cf80066099207a88007c02dc001f08d50007c23841655000b803e8002e000a000b80008002e0c4e000b80048002e06d2000b85ec8002e09e6000b80018002e09ca000b861a8002e0662000b814b8002e0016000f813481982001700050005c15cc001700090005c196c001708250005c157c001705630005c159c0017007d0005c189c001700010005c30d40017057b0005c000c001704e50005c0cc4001703690005c2f64001704f30005c0a5c001702930005c0a0c0017041b0005c181c001703550005c0cdc0017066d0005c276c00170c170005c241c001705eb0005c301c001705050005c2684001703450005c006c0017040f0005c141c001704110005c31b4001701b10005c1d34001703470005c1b2c0017099f0005c13240f510009803e800260c4e000980028002600020009861a800260ae6000982bd80026000600098272800260662000982808002609fa0009827f80026106e00098438800260a1e00098284800260a0e00098282800260a06000980048002e00ea000b85ec8002e0032000b85948002e1512000b832f8002e0846000b82798002e1432000b82688002e1342000b82b38002e1076000b84f98002e0ac6000b82af8002e0016000f848c8003e16d6000f850b8003e170a000f8007800860862002182438008600420023800e8008e0526002381aa8008e172a002380d58008e035e002380958008e08aa002385ab8008e1216002384108008e065601dc8010c0004004300090010c01d4004305730010c01f4004300050010c2f64004304f30010c143c004300030010c1394004305090010c2864004304fd0010c1404004304ff0010c2ca4004305670010c158c0043000f0010c10c4004306270010c30d40043057b0010c2a240043065f0010c20dc004308710010c0064004304230010c1414004309a10010c002c004309190010c2e140043055f0010c285c00430b6b0010c20ec004303c70010c1cc40043013f0010c14a4004301a305ca400761836001d827e80076042e001d810d81e72001f007d0007c000c001f04e50007c189c001f00050007c0004001f0c350007c0cc4001f0c1b0007c13f4001f06af0007c1984001f0b710007c09a4001f079d0007c086c052d000b827e8002e0a02000b80008002e09fe000b85948002e0ace000b82b18002e00fa000b82878002e0006000b82728002e0a12000b850c8002e09e6000b83138002e000a000b861a8002e0662000b860d8002e0016000f83578003e0cc2000f81358003e16e2000f814b8003e0436079c8005c13f4001705010005c0004001704ff0005c2ca40017083b0005c26a4001700030005c13440017007d0005c143c001704e50005c142400170a190005c13cc0017065f0005c2a24001703850005c189c001700050005c30d40017057b0005c2b04001703310005c20dc001708710005c1434001705070005c0d34001705030005c10c40017000f0005c02d4001707d70005c0a4c001702770005c0f1c0017062b0005c04fc001700630005c02a40017000b000ec1c44003b090b000ec2084003b04ab000ec0cac003b07a9000ec2bc4003b0313000ec19fc003b08e9000ec05941879000b818c8002e178e000b81a08002e041a000b850780ec20013007d0004c189c001300050004c000400130c350004c15cc0013057b0004c000c001304e50004c0cc400130bc70004c19b4001305690004c1594001305610004c1574001305590004c143c0013050d0004c1424001305070004c1414001305030004c0dcc00130a3b0004c0d8c0013035d0004c1adc0013006d0004c155c00130a310004c0d9c0013055b0004c1554001304f30004c2864001309a10004c157c00130b050004c0c64001303450004c158c001309b30004c2744001309a30004c159c0013000b0004c1abc001300b50004c0024003b000f000ec1f5c003b0293000ec09dc003b0361000ec3114003b001d0010c288c004307110010c0d040043020d0010c283c06bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5090014c2864005304cd0014c008c005306650014c1e74005300250014c13ec00530bdb0014c09bc005302710014c15ec00530c170014c241c005304110014c106c005303a70014c0ef40053095b020c4009609ca0025853e8009603b6002581298009614ca0025815381f920047007d0011c13cc004700030011c1394004703310011c189c004700050011c000400470c350011c0084004702930011c141c004700190011c15dc004703590011c140c004702f30011c0acc14450021803e800860a1e002180018008609ca0021828480086143200218279800860012002182bb800860d760021800080086000a002183138008606620021860d800860a1a00218283800860a060021800e800860042) (ReplayFast.packedGroup 2 0x53007d0014c0014005300010014c2f64005300030014c141c005300190014c15dc0053000b0014c006c005302430014c140c005304fd0014c306c005303590014c0cc4005300090014c0084005304e50014c189c00530c350014c13cc005302970014c143c0053))))
def a18 : List (Nat × Nat) := [(4,0x3cc16c031), (5,0xf305d02b4114031), (7,0x174023c0c105082780bc03b01b808003e00e), (12,0x3b01d40c105d02b815a0a9), (13,0x38a0f305682a8116031), (14,0xf3060828413e095), (16,0xf305d02b4142031), (17,0xf306e82e815a031), (18,0x1920c506082fc16e0b005682a4140099), (20,0xf305d00c405c011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x782be8001e06ae000780008001e1836000785e38001e0a1a000782858001e0a0a000780ad8001e000e000b84608002e0a9a000b85358002e1482000b80b88002e118a000b84648002e068a000b82a48002e131e000b86148002e0a3a000b85868002e0e36000b817181a0a000f05790003c058c000f00010003c306c000f0bc70003c19b4000f05690003c1594000f059d0003c20ac000f03810003c0f64000f03ad0003c156c000f09d10003c2764000f05570003c1d1c000f0a330003c05ac000f016d0003c154c000f0b070003c1614000f00070005c013412c1000580028002e02b6000b80058004e0372001380e48110a001705730005c15e4001701630005c00040017066d0005c002c0027041f0009c209c002708c10009c1534002708b10009c23dc002709d902af4002e0ae6000b82bc8002e02c6000b80058004e0886001382b78004e01620013842a8004e0bd600088005c15cc001705790005c058c001700010005c19b4001700bf0005c00240017000b0009c20ac002709db0009c26cc002709d90009c2da4002701b103a34002e0ae6000b80048002e0bd6000b842a8002e0af2000b82be8002e0002000b84608002e0a9a000b847b8002e0b02000b807e82e9a001305790004c000400130bc70004c159c001309f10004c158c001301710004c14941055000582b9800160af2000580b18001611660005800080016178e000582808001609fa0005827f80016106e000584388001608820005848d800160ada00058213800161182000580e1800160a9a000580598001610aa000585dd80016117e000582f5821da000704ed0001c09a4000700030002c15cc000b06af0002c174c000b0b4d0002c13340bf1000383138000e1476000382ab8000e0ab6000382af8000e0ac6000382b38000e0bd60003842a8000e06ce000382728000e04d2000382768000e1836000385e38000e0cda000382b48000e0aca000382b08000e0aba000382ac8000e0a1e000382868000e0f9a0003857f8000e145a000381318000e04be000383018000e0992000383578000e0a2a000382b88000e016a000380028000e06f2000380018002612660009842c80026042e000983328002610b6000981bb80026121e000985c18002613d60009859a8002614560009816a8002606320009824d8002606e2000981aa800260bda0009818d800260686000981b680026023e0009808882182000b06270002c3004000b05710002c28ec000b05570002c156c000b055f0002c158c000b05670002c17ac000b00010002c2afc000b07d70002c2ffc000b03550002c0bf4000b02f90002c0dc4000b03750002c0ddc000b010d0002c2374000b0bc50002c056c0e8d000383138000e06be000381348000e09da000382878000e0a1a0003860d8000e145a0003812f8000e0d5e000382b88000e016a000386008000e04c6000384088000e0c060003851d8000e0aae000382ad8000e0abe000382b18000e0ace000382f58000e10aa000381ae8000e0cda000382b48000e0aca000382b08000e0aba000382ac8000e06c6000385188000e0aaa000385828000e06ce000382f28000e0002000385e38000e0a0e000381a68000e0a0a000382818000e0e52000381bc8000e1266000381bb8000e0006000581b7800160cce000581a18001605b2000581b8800160f92000580e0800160bda0005846e8001612f200058471800161316000580d080016034a000580d38001612be0005847e80016113a000582398153a000706270001c0ddc000702690001c13b40007050f0001c14340007025f0001c1454000702630001c180c00070c1b0001c1404000704ff0001c17a4000700030002c28ac000b0a7703384000e0c4e000381bb8000e06f2000381af8000e04d2000382768000e0a1e000382868000e04be000383578000e0ae20003851d8000e0aae000382ad8000e0abe000382b18000e0ace000382f58000e10aa000385e38000e0cda000382b48000e0aca000382b08000e0aba000382ac8000e0a020003827f8000e043e0003810d8000e06e2000383e48000e0ce2000384878000e021a000380e08000e0272000382f68000e0e0a0003824d8000e023e0003823d8000e063608608000c306c0003007d0000c189c000300050000c000400070c350001c000c001300090005c002c002706610009c0994002707cd0009c2bfc00270a2d0009c19bc00270bd90009c0d9c002703690009c01b406e5000b80048002e00fa000b80018002e09ca000b83138002e000a000b80008002e186a000b81988002e178e000b83368002e0ad2000b82b28002e0ac2000b82ae8002e0ab2000b82838002e0aee000b82bd8002e0d76000b80098002e06d2000b81b98002e1476000b81b18002e06ba000b81b58002e00da000b802d8002e0aae000b85188002e06ce000b82ad8002e0aaa000b82798002e0032000b80058006e0042001b80118006e0abe001b85828006e00360029814b800a60526002982b1800a613b6002984d9800a613a2002984d1800a6065600298266800a604860029819b800a604e200298137800a606aa002982b3800a60cca002981bc800a606c2002982f5800a606be00298303800a6010a0029842a800a613ae002985cf817b20027007d0009c189c002700050009c000400270c350009c15dc0027057f0009c15ec002703590009c0024002700030009c1394002703310009c306c00270bc70009c1404002704fd0009c13fc002708370009c21c40027050f0009c1424002705070009c1414002705030009c2f64002700130014c13cc00530aef0014c2864005304d10014c00640053000b0014c12f40053001b0014c1334005304cf0014c090c005300210014c0a5c005302930014c0cdc005302710014c09bc005303550014c1ca400530b6b0014c008c005306650014c1e74005300250014c13ec005305350014c2f6c005309c70014c0b1c005303430014c00a4005700750015c10c4005709190015c0ec4005703c70015c275c1215) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x54d0005c072400170a6b0005c156c001704090005c05c400170b5102af4001e0006000780008001e1836000785e38001e145a000783e68001e0ae6000782be8001e0af2000782f48001e09e2000780038002e07fe000b84198002e0816000b84608002e0a9a000b80e48002e14d6000b82ad8002e0812000b80b88002e16a2055e8003c000c000f0c1b0003c28b4000f07cd0003c15cc000f057d0003c15e4000f05e90003c13c4000f03350003c1364000f04d30003c2c3c000f02030003c0814000f031f0003c1434000f050b0003c0014000f02db0003c291c000f02bb0003c001c001704410005c0ddc001708c10005c29040017021d05d44001e0fae000781aa8001e0ae6000782bc8001e02c6) (ReplayFast.packedGroup 2 0x5c306c0017050d0005c13fc001705730005c15f4001705790005c1abc00170b0f0005c17a4001709cf0005c0cd4001704f10005c17e4001704bd0005c004c001700050005c002c08150013816d8004e0ede001383768004e03ea079e8005c15cc001705790005c000400170bc70005c0ffc001708330005c23040017))))
def a19 : List (Nat × Nat) := [(0,0x1e6031), (1,0x3cc1e00c105d82b81580a904f81c405e010), (2,0xfe07e03cc1800b603880f005e02d), (3,0x7983c017c0bb05702b015209f04d81c405e010), (4,0x6ae0e283cc18008003881b80d803e), (5,0x3cc1800be05d82d815c0ac04f82680e202f), (9,0xff06b033c17c0b604f826811c086)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x782878001e0a1a000782858001e069a0007800380086001600218271800860f9a0021857f80086062600218010800a60052003782be800de0af20037835d800de0d5e00378579800de02c6003782f4800de0f96003782a2800de139e00378193800de066a00378278800de06560037801b800e6118200398347800e60b7200398066800e601b20039806d800e602e2003983a7800e613620039800b800e60e8e003983a4800e602b6003981c3800e607be003981da800e60b060039848f800e6029e05c4801bc15e4006f0163001bc0d5c006f0001001bc306c006f0bc7001bc19b4006f0569001bc1594006f059d001bc20ac006f0381001bc0f64006f0397001bc0eb4006f0441001bc156c006f09d1001bc2764006f047b001bc056c006f0557001bc28cc006f0553001bc2c1c006f05cb001bc1d3c006f0061001bc017c006f016f001bc019c006f0937001bc250c006f0761001bc21e4006f048f03c3400a60f9a00298271800a60cda002982b4800a60aca00298286800a60ae2002982ba800a60d1a00298014800de122600378454800de087e0037801b800e600720051810c82eca00730001001cc2f9400730575001cc012c00730571001cc02d400730517001cc019c00730061001cc22a40073043f001cc19b400730569001cc15940073059d001cc156c00730557001cc0f640073068d001cc306c00730aff001cc0c4c00730bc7001cc143400730397001cc00e400a3031b0028c2c9c00a30b350028c257c00a3021501d6400e6000200398025800e6016a0039828b800e600ce003982e7800e6013e003980b7800e600be0039824e800e61056003982b1800e60ace003982f5800e6090e003985e3800e60a0e00398282800e60a0600398479800e6012e003984c5800e602f200398466800e602b200398221800e60926003983eb800e60e86003981aa800e60306074a801bc0e04006f03d9001bc19b4006f0569001bc1594006f059d001bc156c006f0557001bc28cc006f0553001bc2c1c006f049d001bc20ac006f0563001bc159c006f05eb001bc2f94006f04a7001bc121c006f0c1b001bc143c006f050b001bc0d34006f0503001bc0c9c006f003f001bc022c006f0041001bc0964006f054f001bc07c4006f0485001bc0e5c006f047d001bc00dc0073084f001cc173c007304bb02d3400de094e00378000800de178e00378466800de02b20037802c800de02da003782d3800de0e86003780c3800de030a074a8014c15d40053004b0014c129c005305710014c02d400530c1b0014c1f3400530aff0014c0c4c005304e30014c000400530bc70014c19b4005305690014c1594005305610014c1574005305590014c143c0053050b0014c125c005309ef0014c0344005300d90014c036c005305cf0014c201c005300230014c145c005305d70014c0c9c0053008d0014c022c00530a310014c0964005305550014c07c40053003f0014c00a4006f08a9001bc0d74006f0b05001bc243c006f054f001bc11f4006f089f03a0400a60052003781aa800de0386003780e6800de0fae04648014c0004005305710014c2f1c005305750014c02d4005304a70014c27bc005300db0014c012c005300d90014c173c005308070014c008c005305170014c0c9c005305d70014c1414005305030014c1404005304fd0014c13fc005308370014c163c005305910014c06b4005301710014c125c0053068d0014c0c8c005305070014c0d34005308fb0014c11cc0053002b0014c213c005305870014c2f9c005305ad0014c119c005304850014c1db4005307950014c0d1c005300370014c00a40b010037805a800de0a020037827e800de09fe0037841b800de0ade0037850e800de0fce003782b6800de0cd605988015c2334005701590015c0c940057074b0015c0d140bb9002985e3800a60a020029827e800a609fe0029841b800a60bd6002982b3800a60ac6002982af800a60ab6002982ab800a614760029851c800a60f320029808f800a60b32002985d8800a6043a0bac8011c140c004705010011c13f4004704ff0011c20dc0047058f0011c141c0047034d0011c1414004703490011c058c004705d10011c057c004701610011c119c0047084f0011c15bc004705eb0011c2fa4105d0021800580086000200218336800860ad2002182b2800860ac2002182ae800860a1e002182868008607fe002184198008606ce002182d08008617a6002181e8800860ab60021862e800861466002182af800860812002182b180086039a002182b3800860bd60021842a800860036002180108008e0b26002384468008e0d32002385fa8008e04c6002381958008e0046002981a4800a602c2002985f4815ba004700010011c0ffc004706a10011c15c4004704090011c0734004705750011c2004004700db0011c25540047018b0011c1294004708330011c156c0047055f0011c158c004705670011c17ac004708550011c128400470bc70011c141c004705050011c140c00470bb90011c145c0047008d0011c022c004707850011c1e640047098b0011c047c0047096b0011c101400470c0b02b7400860002002181ff800860812002180e6800860016002185e9800861066002182ad800860abe0021800d800860aea002182b8800861002002180c58008601b600218252800860d42002182b1800860ace002182f58008610aa002182508008607a200218336800860ad2002182b2800860ac2002182ae800860b420021851980086178e00218287800860a1a00218285800860a0e00218282800860a06002180b1800860f36002185dc8008609e200218131800860656002184aa800860a2e0021819380086011a002180458008604b2002183c28008603e2002184c5800860d32002184b5800860f32002182b780086023e002185d88101200370001000dc19b40037050f000dc14340037050b000dc15e4003706af000dc2bcc003709d1000dc2d4400370163000dc273c00370327000dc268c0037016f000dc0cac0e9d) (ReplayFast.packedGroup 3 0x7e90014c0974005304f10220400860af2002185b58008606b20021800080086183600218336800860ad2002182b2800860a0e002181a6800860a0a00218281800860042002982ce800a61056002981c0800a607b20029820f800a60886002982ad800a60ac6002984ed800a61366002984e8800a613b2002982ab800a60ace00298519800a60bd600298303800a60aa600298583800a60b960029847e800a602de002983f4800a6088200298278800a60be6002982f2800a606aa0029847a800a612f2002980ac8262a004300010010c2f1c004304ad0010c2304004300050010c1534004304f10010c1944004305e50010c036c0a2d000780018001e00020007860d8001e182e000782b58001e178e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5650014c143c0053050d0014c141c005305050014c140c0053059d0014c20ac005303810014c107c005304430014c156c005305630014c276c005309d10014c27640053003f0014c0104005305570014c159c00530a330014c17ac005305530014c262c00530b070014c013c005305cb0014c153c0053081b0014c12f40053016f0014c17e40053) (ReplayFast.packedGroup 0 0x14c11fc005306af0014c15e4005300010014c306c0053066d0014c15a40053))))
def a20 : List (Nat × Nat) := [(3,0x3cc1e00be05d82b81580a904f81c405e010), (13,0xcba5540e283cc1800be05d82e016e09a04001e40e202f), (16,0x7141fc0f307803001760b605702b013e07101f00bc05a026), (17,0xe203cc13e07103781980c802f), (20,0x7141fc0f306002ec16c0ae05602680e204001f00bc05a027), (21,0xb804b01e00c005c02b81580a905302000e206e03580ec06002d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5582808015609fa0055827f80156106e0055862e80156008200558028801560fae005585d8801560c9a0055839680156068600558029801560b320055822b8015617ee03f08029c000400a70bc70029c143400a705090029c043400a7051f0029c146400a703470029c0d040e290051862e801461836005183008014602c6005185e3801460aea005182b880146016a0051800080146094a005184f780146035a005180b88014601b60051824b801461496005182b98014600a2005384b58014e149a005384bb8014e0d7a005381a18014e02720053807d8014e14560053850d8014e043a05da8028c036c00a300d70028c15d400a305710028c02d400a300010028c0d3400a304650028c0e2400a303f70028c054c00a30a7f0028c00ec00a308cf0028c1d8c00a30777046f4010606aa004180e180106039a004183eb8119200730029001cc15cc00730c1b001cc26ac00730aff001cc07cc00730a4b001cc00e4008303550020c070c008301d10020c1f5c0083045b0020c0de40083083f0556400e6000e00398014800e6178e003982ba800e60ae20039805a800e6000200398252800e613de003980cc800e603160039806d800e601ae00398068800e601a60039824b800e60ae60039860d800e613560039857f800e603e600398187800e6149600398001800e60cda003982b4800e60aca003982b0800e60aba00398280800e609fe0039827e800e60072004182af801060ac6004182b3801060b26004182f58010610aa004180208014618ba0051849780146107e005182c08014616c2005185fb801460b3e005181d18014614ae005186108014607ea005183e4801460e560051816d80146179e0051851c8014608f6005183be801461282005184168165a0083066d0020c15a4008305650020c15840083055d0020c1564008305eb0020c240400830a310020c155400830c130020c15c4008304970020c15d4008300b50020c000400830a3b0020c3004008303650020c2c14008308870020c1ddc00830b470020c1a1c008300370020c120c1135003982b8800e6092e0039860d800e615fe00398187800e60aea0039805a800e60002003982ad800e61112003982ab800e610620039851d800e6168e0039862e800e617f20039801b800e61136003984aa800e6180a00398241800e600a60039860c81612006f0001001bc15d4006f0571001bc02d4006f089d001bc0c8c006f034d001bc008c006f05ad001bc1d9c006f077703b6400a60ae60029860d800a613560029857f800a603e600298003800a61496002982ba800a60ae200298001800a60002002985e3800a60cda002982b4800a60aca0029827f800a60a0a0029827e800a60a06002982ce800a61226002981f5800a6111200298454800a6125e00298372800a6087e00298447800a6129e00298221800a60fae002981aa800a600520037821d800de05b60037841f800de179e003781cb800de0e1e003784ab800de0a920037814d800de164a0037816681be2005305710014c15d40053066d0014c15a4005305650014c244c005308a90014c10fc0053094f0014c110c005301530014c20ac005305630014c159c005304990014c292c00530be50014c15cc005300010014c2f1c0053079b0014c2ec4005308930014c2f440053010d0014c146c00530bb50014c2a540053016b0014c046c00530a870014c124c11ad000785258001e0aea000782b88001e0006000780008001e0c4e000784078001e1476000786008001e06ca000782ab8001e0ab6000782af8001e0ac6000782b38001e0bd60007842a8001e17f6000781a78001e129e000780a98001e0ade0007855f8001e0fae000785ff8001e05f2000781aa8001e1126000782b68001e021a0007828d8001e02de0b388001c306c000700030003c001c005305730014c26ac00530a4b0014c1f3415fd000780018001e09de000782688001e1836000782878001e0a12000782828001e09fa000782818001e06b2000783578001e004200078003800a604d200298272800a6049e002985bc800a6169a0029850c800a6134200298516800a6003a002983ce800a6052e002980ea800a603de00298460800a614520029815382be200430c1b0010c143c0043050d0010c09e4004307cd0010c28b404bd000782bc8001e0afa000783578001e06b2000780018001e09de000780008001e1836000785e38001e0a1e000782868001e000e002181308008604be002182a280086047a0021851680086004200298460800a600520037851d800de0d6e003781ba800de0aae00378058800de039a003782ad800de0a4a003782af800de02e20b508014c306c00530b0f0014c13440053050f0014c1424005304ff0014c13f4005305030014c0944005305e70014c2c4400530c410014c2cc400530bf30014c0844005302190014c07a4005305bd0014c1c3c005304fb0014c137c00530c290014c08d40ee90021818f800860af2002182be8008606b20021860d80086178e00218336800860ad2002182b28008610560021848980086075a002182b18008613b200218128800860bce00218588800860ace002186208008617e6002182f58008611260021818a8008603d20021842a800860cc6002185e68008601e600218097810e2000f057d0003c0d64000f066d0003c15a4000f05650003c09f4000f00070010c2304004309130010c094418c90007819b8001e0af2000780008001e000e0021851d8008606ea002181bc800860aae002185a9800860abe055a8003c0944186d000380008000e178e000380018001e000e0021819b8008614960021813c80086040e0021813e800860af2002180028008607fe0021841980086118200218451800860ab600218204800860a4a002182af8008602e20b508002c15e4000b0b6b0002c0d64000b00010002c0084000b00290002c12b4000b08c10002c0014006f054d001bc13c4006f05f3001bc1794006f0355001bc1cac006f08fb001bc19ac006f09b1001bc0d1c11ed) (ReplayFast.packedGroup 3 0x39851d800e606ce003984438215a005300070014c15d4005305710014c02d4005305730014c000c005300010014c306c00530bc70014c19b4005305690014c1594005305610014c1574005305590014c13bc005309ab0014c2bfc0053030f0014c00a400730497001cc1294007309ef001cc034c007300d7001cc036c00730039002cc058c00b305d7002cc28c400b30555002cc015400b30a3b002cc0d7400b30365002cc2c1400b30887002cc261400b30899002cc222c00b305cb002cc1ddc00b3095d002cc152400b300a1002cc243c00b308a1002cc245406bd005583cd801560c16005585e3801560aea005582b880156016a0055800080156094a005584f78015602e2005580a5801561496))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3982b8800e6016a00398000800e6094a003984f7800e601b600398014800e6149600398001800e602c6003983cd800e600720051862e8014600820051802c8014600a20055802a8016e0fae005b85d88016e09e2072c802cc15d400b30571002cc02d400b3003f002cc005c0ecd0039805a800e6000200398336800e60ad2003982b2800e60ac2) (ReplayFast.packedGroup 0 0xe6000e003985e3800e60aea))))
def a21 : List (Nat × Nat) := [(1,0xf307802ec15c0a904f81c405e010), (2,0x7141fc0f307803001760b605702b013e09a03880f805e02d), (3,0x3880f307803041760ae04f81c405e010), (16,0x3cc1780bb05b82a413e03a), (20,0x3880f307802ec15c0ad04f81c405e010), (27,0x1c409703cc13e071033019009c02f0130088020006), (28,0x7101e60f005d82b813e071027810405e010), (32,0x7c03cc1e00be05702040e2041), (41,0x5c02c00fd07982f0100071030817809e02f), (44,0x71025c06e02780c005e007)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd70014c036c005300dd0014c2fe400530b230014c28cc0aa5000b84608002e0af2000b80008002e178e000b82b18002e0ace000b82f58002e10aa000b82c08002e039a000b82928002e02e20b508002c001c000b05790002c058c000b057d0002c0d64000b00030002c19b4000b05690002c1594000b05610002c1574000b071d0002c005c000b00050005c0fec001708330005c0d9c001705a10005c0ffc001703e30005c156c00170c770005c28d4001708c10005c02c40017055f0005c12bc001704090005c276412c90005800b800160d5e00058014800160016000582a28001604060005819b8001604fa00048014c15e4005300010014c2f1c0053041f0014c209c005308b70014c2304005304ad0014c157c005304250014c0734005305230014c05c416a1001782bc8005e0afa0017813c8005e117200178269817a2001705790005c058c001700010005c306c0017066d0005c15a4001705650005c0d34001706bb0005c00a4001700170005c16740017082b0005c0e04001703d90005c156c001709930005c276c001709d10005c155c00170a330005c154c00170b070005c268c001708fd0005c1d3c001703370005c01340017000b001bc08140b090017835d8005e0af2001781ab8005e0002001785e38005e116e001784608005e0162001782568005e13de0017806b8005e01ba001780b88005e002e00378418800de07e6003782ad800de039a003785a88157a002f0163000bc0004002f05d7000bc0d34002f003b000bc222c002f0899000bc2644002f0921000bc217c002f0777000bc013c002f001702e3400a60002002985e3800a601b600298014800de016200378256827ba005300670014c0194005300010014c19b40053082b0014c0fac005303ad0014c27fc005304b30014c21e40053015d05624001e0006000783368001e0ad2000782b28001e0ae2000782ba8001e14960007805a8001e000e00298014800de006e003982ce800e61226003981ff800e617ca003981f5800e6110a00398454800e611160039821f800e600ca003980a982482006f0029001bc001c006f0575001bc15c4006f00b5001bc000c006f0001001bc2f1c006f04a5001bc27bc006f00db001bc00e4006f0037001fc22a4007f0367001fc3004007f0365001fc012c1115003785e3800de0aea003782b8800de016a00378000800de094a003784f7800de01b60037806c800de092e00378525800de069a00378281800de00820037801b800fe0096003f82e7800fe100e003f8011800fe0bae003f8445800fe0a2e003f847d800fe17c6003f8444800fe007e005182af801460ac6005182b3801460bd6005184278014602b200518466801460df6005182428014608ee0686801bc2f1c006f0575001bc15c4006f00b5001bc0004006f04a5001bc27bc006f00db001bc035c006f0497001bc0f44006f03e3001bc1024006f003b001bc200c006f0153001bc29fc006f09ad001bc008c006f00370028c11ac1131) (ReplayFast.packedGroup 4 0x3d9001dc0fac00770443001dc0cac0077055b001dc158c007709db001dc2744007709d9001dc1f5c00770557001dc159c00770355001dc28cc007705eb001dc154c00770b07001dc268c0077074f001dc05bc00770b51001dc1d1c0077094b001dc1954116900298003800a60d76002982bc800a602c6002982be800a606b200298001800a6000200298336800a60ad2002982b2800a6069a00298281800a60052003b82ce800ee1056003b81c0800ee07b2003b8489800ee07d6003b82ad800ee1326003b82b1800ee13b6003b84e8800ee13b2003b82ab800ee0ace003b8519800ee0bd6003b82a9800ee160e003b84d1800ee0ece003b80b7800ee006e003b801c800ee1296003b83a4800ee109e003b80aa800ee15c60878801cc20ac00730563001cc159c007305eb001cc215400730c1b001cc13f400730503001cc0d5400730547001cc110c007301c1001cc06e40073043d001cc19f400730a8b001cc0b4409f50037835d800de0cda003782b4800de0aca003782ce800de1326003782bc800de02c600378000800de1056003784e8800de0702003781ec800de0ab6003782ab800de1466003782a9800de160e003784d1800de0ece003780b7800de087e003785d0800de16a200378221800de06aa0037813e81f5a005306bb0014c15e4005301630014c0d5c005300010014c306c00530bc70014c22dc005308c10014c002c0053055f0014c156c005305570014c28d4005304af0014c27bc0053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x378277800de000e00378357800de0a1e00378286800de00060037801d800de005200378101800de04ba00378195800de0a8a0037813e800de0af2003780b1800de0afa003781ac800de06ae00378000800de183600378336800de0ad2003782b2800de105600378489800de07d60037801b800e60886003982b1800e613b6003984d9800e613b2003982f3800e6042a00398445800e60072003f82b3800fe175e003f80b7800fe028e003f84cc800fe0bd6003f8303800fe1126003f84a5800fe00a608b4801dc15e400770163001dc1abc00770001001dc19b400770569001dc15940077050f001dc143400770337001dc02c4007700bf001dc011400770261001dc16740077082b001dc0e040077) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x37001cc002c0073055f001cc156c00730993001cc155c00730805001cc28ec007300db001cc179c00730215001cc149400730baf001cc070c007301d1022d400de000a) (ReplayFast.packedGroup 0 0x6f))))))
def a22 : List (Nat × Nat) := [(2,0x1e60f006002ec15c0ac04f81c405e010), (3,0x1c407983c01760ae04f81c405e010), (5,0x32e87141e60c0038810407c02f), (11,0x1c507983001760b705702b015009f), (20,0x7983c01800bb057027c13807101f00dc05e010), (27,0xe283f81e60f006783141800bc05d82d815c0a804f827410807102780f806e03001780a8040010), (29,0xe283cc1e00c005e02ec15c0a803880fc06e02f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1605 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1605 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1605 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1605 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1605 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1605 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1605 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1605 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1605 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1605 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1605 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1605 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1605 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1605 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1605 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1605 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1605 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1605 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1605 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1605 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1605 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1605 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1605 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1605 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1605 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1605 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1605 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1605 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1605 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1605 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1605 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1605 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1605 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1605 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1605 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1605 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1605 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1605 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1605 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1605 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1605 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1605 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1605 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1605 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1605 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1605 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1605 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1605 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1605 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1605 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1605 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1605 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1605 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1605 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1605 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1605 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1605 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1605 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1605 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1605 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1605 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1605 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1605 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1605 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1605 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1605 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1605 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1605 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1605 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1605 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1605 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1605 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1605 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1605 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1605 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1605 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1605 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1605 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1605 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1605 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1605 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1605 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1605 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1605 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1605 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1605 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1605 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1605 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1605 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1605 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1605 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1605 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1605 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1605 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1605 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1605 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1605 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1605 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1605 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1605 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1605 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1605 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1605 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1605 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1605 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1605 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1605 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1605 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1605 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1605 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1605 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1605 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1605 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1605 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1605 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1605 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1605 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1605 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1605 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1605 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1605 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1605 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1605 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1605 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1605 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1605 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1605 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1605 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1605 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1605 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1605 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1605 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1605 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1605 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1605 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1605 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1605 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1605 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1605 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1605 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1605 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1605 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1605 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 29, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1605 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9181) : outRef i%2≠0 → outRef i/2<1605 ∧ newAt (outRef i/2)=i := by
  by_cases he0_72 : i<4608
  · by_cases he0_36 : i<2304
    · by_cases he0_18 : i<1152
      · by_cases he0_9 : i<576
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
              · by_cases he7_8 : i<512
                · have h := routePg7 ⟨i-448,by omega⟩
                  rw [show 448+(i-448)=i by omega] at h
                  exact h
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
        · by_cases he9_13 : i<832
          · by_cases he9_11 : i<704
            · by_cases he9_10 : i<640
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · by_cases he16_17 : i<1088
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
          · by_cases he22_24 : i<1536
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · by_cases he25_26 : i<1664
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
        · by_cases he27_31 : i<1984
          · by_cases he27_29 : i<1856
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · by_cases he34_35 : i<2240
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
    · by_cases he36_54 : i<3456
      · by_cases he36_45 : i<2880
        · by_cases he36_40 : i<2560
          · by_cases he36_38 : i<2432
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
            · by_cases he38_39 : i<2496
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
          · by_cases he40_42 : i<2688
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
            · by_cases he42_43 : i<2752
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
        · by_cases he45_49 : i<3136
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
              · by_cases he52_53 : i<3392
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
      · by_cases he54_63 : i<4032
        · by_cases he54_58 : i<3712
          · by_cases he54_56 : i<3584
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
          · by_cases he58_60 : i<3840
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · by_cases he61_62 : i<3968
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
        · by_cases he63_67 : i<4288
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
          · by_cases he67_69 : i<4416
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · by_cases he70_71 : i<4544
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
  · by_cases he72_108 : i<6912
    · by_cases he72_90 : i<5760
      · by_cases he72_81 : i<5184
        · by_cases he72_76 : i<4864
          · by_cases he72_74 : i<4736
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
          · by_cases he76_78 : i<4992
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · by_cases he79_80 : i<5120
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
        · by_cases he81_85 : i<5440
          · by_cases he81_83 : i<5312
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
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
      · by_cases he90_99 : i<6336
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
              · by_cases he106_107 : i<6848
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
    · by_cases he108_126 : i<8064
      · by_cases he108_117 : i<7488
        · by_cases he108_112 : i<7168
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
          · by_cases he112_114 : i<7296
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
              · by_cases he115_116 : i<7424
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
        · by_cases he117_121 : i<7744
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
          · by_cases he121_123 : i<7872
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · by_cases he124_125 : i<8000
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
      · by_cases he126_135 : i<8640
        · by_cases he126_130 : i<8320
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
          · by_cases he130_132 : i<8448
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · by_cases he133_134 : i<8576
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
        · by_cases he135_139 : i<8896
          · by_cases he135_137 : i<8768
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
          · by_cases he139_141 : i<9024
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · by_cases he142_143 : i<9152
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9181 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9181 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9181 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9181 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9181 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9181 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9181 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9181 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9181 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9181 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9181 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9181 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9181 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9181 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9181 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9181 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9181 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9181 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9181 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9181 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9181 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9181 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9181 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9181 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9181 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 5, newAt (1600+i.val)<9181 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1605) : newAt i<9181 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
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
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_17 : i<1088
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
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
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
