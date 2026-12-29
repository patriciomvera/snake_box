import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x72c44e513bc5317309cb011c44bb2774bd272bc3750dd83790e703851000b420ff89d30ff49d12740a3228c49c8271ca370970a30096025728909ea275c121047c11b046011727243140c583170ce83251f083f919505c11958233193c64d08a422717540fe03d45d317380ef03b80ed else (if page < 2 then 0x3808d7e3d44892359886040188673278ec02190c893220c943ae4b461dc47c11f00b3d1dbc7a21dac7a01ec0b311db4f451ebcb301e70e9b72cc6121888618197865d199465b1990a421968a4116349b416505ee27a05de3b085eb279ceb617a49e53acce33179c9e338c8e2f38d9cc3 else 0x17f5d1472dd1be144451c15205444b39d1373f5cc872d8497129049d13304ca4b15d0373c9ce57361cc772d43c745c43c80f303dc0f451df47682a10a7429b0a5d1d60a511d10a4d1d0468c1444680140467813c04ed18e73edce4735dcc672d114823508e223708d92510fb224f9007)) else (if page < 4 then 0x249c89b52b13ab4ec489a4ed54a64ea93b0548d34e4d0534021cd34a4d2544f21c144c4cfd33e53e934551208131fb47ec204080f4a347eb4a2c80620147e75114804511127d202d2841fa480a5281283200d27c50e5d1672e54a9527863718ac675479dd157329cb8510c5b216b05f5 else (if page < 5 then 0x516545774d1d267481d187425d0073ddcea7334de937acdfb37cce1b38613d958a96545861679586d64e59e8d9b36b0d9859e0daa4f013bb58156413338cbc4d60cbb594ccc94d5d351331d3542e80b6f2db8b924a7cb9174bdd2b7495d1f745dd0873fdce97375ccc72e892224bc929 else 0x57596fc44a5136575113e5bf9d3d74ddd3274a5d23746dd027341cbe54b103740d903541215445515d3c74d9d0b3fcd00f547500d546172e5f19d3974d5d3174b5d197429d0173e1ceb737dcce72f14c63e80f983e50f7452d4f653dccf643db17413dc14b1581cf6e516ced75ca8ee8))) else (if page < 9 then (if page < 7 then 0x2edcbb06b09ae264919226485ade6480a586b7191f6b6c9f863389fc6b318cc27d89fb6b1d8ca6325ac3654070c1c3871d1c5882520988226870679644190e19f1a0c643590c6821a07182060262cc60667b860518119ea18058af62b99e8679d8ad448d12544c15d0449d134574913c else (if page < 8 then 0x6d7da053ca4f3d3cd0f2a3cb9a1b3de5ae86865b566861ae5678ce793a44e8439f0e7f3bc59f467e59f33bcd9f83bd5ad23bc8ef46b419f16b3cef76b39b536d49b5166f0d2834a4d3d34d19c96719ae467219c43134c4e3184c5966a59a8669db0f2fa1b0d6c3195a2af8ace2b18bb4 else 0x4ad1bcd6f31bb56ed1bb347d192e47c992d64b1bd247c592b47d992a6f399296f2dbca6ee91b6634d1b563458d06ed9a7d434d0cf452d155455914c454915440eda696de1a6b6ce1a666de5a686cd1b916cd9b774071a556c910206da1b1e6e3db6668d1af768c8fc96d91a386bd9a37)) else (if page < 10 then 0x53a9a486905a476f99a4470d1be370cdc41521148f522948768814bf687dbd86875bd46879bd76f59c3650c541b509d41c507942467f9a0267f59fc6805a0067ed9ff709d9bd4e213894e653906745bd14c513224c6d9b466c19b26ef9bf56fcdbf248e924148f99686ef12b64ad5bcf else (if page < 11 then 0x584daff6bf9b046fb5afc6c05b006fa5c706c09beb71e1a8156c95ae56b5c1d5799c1c712d53454d953569c5a6d7049a73553d55269c1c447045c4254155266965528696dc046975c0770e5c0670e1c527015a25533d4c953394ca53354cc53b1a4369254ef6fa14f169194ed6f95be4 else 0x5d3db7e6e09c495d45b805c897215c7d7325cd1b6c6db97316dadb6d6dc5c3e71d9b6a6dc1b6f6d156ee5bb16e95c2970f708570b5c35c1f720570e7081c825c41c8059ad66a5a15b3c6d05b42706db3e71ed6897065c895975b2870256605995b2759a1b2e7031c0871cdb2c7029c87)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x6eb9bb07259bb1725dca46135848611d845610dba16e91ba36e95ba67249c936e5d7ff5ff57fc5fed810604d817718181171758166e7dc5f72417c35f21b947159c576e55c587231c9d5eb57a55e917a05e8d7a15ef9c507215c4f7211c9f5cf973d5cf17395ced73a6de9b7f6e05b7c else (if page < 14 then 0x2d38b4d2cd8b292c8cb1b2c64b062bfcafd2bb4a522944a49290c9f427b08171f847e01f7c7de1f747dc1f6c7da1f647d81f5c7d61f547d41f4c7d11f407cf1f387cd1ec87a41e607961e407861dd47741db87621d7866c19a465f17fc5f117885df6ea1ba96eb1baa6eb5c696ebdbab else 0x44d513244c512f4491120447d11d4465116445110644110ff43e90f043b8fb73d78ee53b90ee33b88edf3b74ed33b40ecf3b34ec93a9ce4338f8d86358cd623344ca93244be52f70bd62f54ba82e9cba62df8b602d7cb5e2d74b5c2d6cb5a2d64b582d5cb562d54b542d4cb512d40b4f)) else (if page < 16 then 0x1af86bb1aac6a31a546931a4073a19fd82815a975915a056755d856551ec564504d39d158d326158924c15851703c80d463194ae015699d8266c72c156044f113444c112c44a1124448111c44510f843d11496fb574d5d1551d4de4f1d35e4d412d74aa5295499125d47b91b146b1137 else (if page < 17 then 0x3984e603974e5a394ce503938e493454d133448d0f3418cff33f8cfd33d0cf23370cda30e0c2d30acc25306cc193050c0d3024bfa2fd0bed2a60a952a1ca852a0ca8029f8a7729aca68298582e266177126596ae26555b6265142e4e7d2512644f3a3a2898a1b486ce1b286c21b006bf else 0x5d557545a596935a3d5625585560557546b51a54685195463501d406500d4014ff53fb4de53784ddd3754dbd3694d9d2f94bd92f54bc52ec4b9d2e64b812164851213484920e481920548091fe45b516b45a916945a1167459505a3c60f153c4cf0d3c2cf0a3c1cf033c08f013bf8e63))) else (if page < 21 then (if page < 19 then 0x1d24898196465821a04b417645d85400fe415753e1255093c102c4030ff04ce12d83f514bc4af154853c14b821608484d113044b303580d4034444610fc43c10ec3ff0fe03f703180c303041f807d826308b4214084420f04880fa03cc0d5034c2ac054c28e0948136031c04475cd7cd else (if page < 20 then 0x658d89263d98f463c9925644590f641990464098f563c58cf62d18b262898a0624d891647190863218aa61dd719293d60629349f227c49f046b571b4b3d2d053e53d549d52734cf133b4e993a5499d336458cbd4381cb142c4cc873218af63584d60263898926209431d5c7542168746 else 0x6e49b136d61b576d1daf46bcdab76ad1ab36a11a3068bda4b68a5a6168b1a6c6701a1166f9a6069599a567c19a16e4d9dc6769a7269a99d76971a546759a4a676d9d967559d464d1a856a0d96765959b56699961674d9cb670d9a067299c1641d905640d9ad66919a262958a36285964)) else (if page < 22 then 0x37648f740cc39f67b4aba1ffcae16d69b5d70c5b5c7271b5b70bdc9a6c55b186ff9b177229b166ff1c866ba5aec6f6daeb6f69c7c6ba9bd971e5ad46b59c746b55bc671c5c6f6af1c8b71f5c7a71d5c7271b9bfb70b9c55714dbf97145c1e6f89be10001c016f79c107001b146d65b11 else (if page < 23 then 0x5b7c3de202546c346169c4de95675f996122b645811278c6d16e57e750252fc25cd02556d058043c99485fad5af2b4d03d5e60dab4db44f249010e411f89ba23c84052b2857343992282a30721124d92f2b40f2b4500a991b54f19485cd4c185db051c614285ba16eb52444801cfcde1 else 0x354060e2490a0822ec3b33a508d55730def0cd95c154559360f906553a40c5667897f30d78b255578dcf37988ec1910d040008f7d20455bc1b50ba268c492d1c70f9c362c39a0e64f8f0bdd57a3fb4f435948f9a39d95173a3073e2d20906240d4c23528e8d12145bf0cf5ab95fd82c1))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x592463e16f05bb5c717230c497c2154c55757bc8561ced25a573984e756dd597561d577559d557551d527545d50753dd4e7535d4c752dd497521d477519d457511d430fc57ae61702f92474d8556c4c5e0b18d7c3cf0a0b26ac8c25ac0f920c9032a3cc87ac00449a05b4932e15d1111 else (if page < 26 then 0x55ecf8e69f03600ed17cf2884a535cb1ab858f9249055418a01142ca0b0c2c90b1c2cb0b001a20664196068419e068c1a4066c066018006501640684f353d34f493d14af517f3e00f7f4000fff3e9cdb836dcdb637f8dfd37f15092f08a1d54e08a322889c2270493759c166f592d64a else 0x56e0cee2aa875c0d4194f33087bd1ed86981a886941a90a6c54c13683440f240b494661b449d5666ce743b715942b6187d1ea420916cccb211d0a341b8027866e06451ef8f0e6384c2415b47bf06241fd39b54b8187923c1a6d55f43281542b2d87b1ee0f935638ec6234849f317d59a)) else (if page < 28 then 0x569db4b40bcdc7015493b1060b1008351c329d8ac75ca55b01ab538e4c6472a482d8fb4dfd6140d756f8494091a11f19cc356c8630a0c10640b426f4e157f13d38e7039b82470ce5b0726a84dd1d9d20763087701ef00cc3a4c4a9105130050398c0094010b3fb07474b758a74dc18a8 else (if page < 29 then 0x34a80a05b70ab550d8878084cec76388c4452248a94824a131c892580d892365be436561e063d0bf95755fb50c62250347241176436fd795243c5b616e97722cf06bd6544e102e0c8ee31ad23d4ba08f1439492b2aad7f91ea835b384cad162088fb4db01d943a875506492e343210c5 else 0x103ce20152c1384ef075123f97b6578559231a81ca4f0d0d95fdc7a80e3c09c01201d269781e1070c9142e748ed5e4d1ff0ed59ba50c01585088b863570d5e1008e8b352d6275629ab63e052fa58bcb3a36b43ef57649161b60a5b341c031091194a6110054077183424400be582c049))) else (if page < 33 then (if page < 31 then 0x1edce4a0295b065e7977d5ddd0b13781b443a1d5903d6cf210fc07390714f4d1ee5a77245c9331d844501fb95996bb50bf511d10b3a942ce59d017707503805b002de60c1d740f542a269ed41d63908b322d100501183525bb4df624f45300af94211490b471aa08e06ae90444bec11a else (if page < 32 then 0xec59001a98e66abc2e120d917d6a4986e4acda886ac5aad6ac16916a55aac6aa8980260575745897e045f1aa847291c847191c7636917a46002d962182d83c00272503c3ec51b9ad963a0313332cccc0e94cc32a093214e5c46d0ac883b15ed2e10f250c9438d0e2436c3054489133 else 0x2ab59b925f804301000225bc4c412128aa362796ce2a482bc38308ad3b159bb05a181a2a78e1d4c90183630c7155fd530a4c212ff6a9417d42a529e1b1547c02383c60accd9411c05540b94c6e6a251032c146d31c24a726a640230e3053430b06d624b9327155510c46349011c10038)) else (if page < 34 then 0x981623487d1084f391bc0600c082ad98a94c0944e434827561d06ba6108eef3bb546d57a8c71266516e520122560a922934e403e3c980d84800cf000d003511ed27907c5320053030f26c165056dcc3d1ca43e037e158b13355880baca6300dd8dd20c402800e927716559274daca79 else (if page < 35 then 0x54b8e860519a0351680fd350da2a2fe485459dd7433dc8cba646438424e921b48688ae5fa168154fd94b646008f40e0cfa023092c0528a363420d203a6031a4b9463133d46e71eb91c55b516cf23c18b75aa51ec3d5cf563d7130409dc2761c5c8ff3e10c5c192c3fb063475d0c10a9d else 0x6a293db1bc86f144e54d5524d20c5560d692634e6b39c99df22e4c1f3710c5b2b1188e09213053118c4535390e835b570069e4b0403688e5360cd236ca48a435ccf1463718fc2454c684c68f853640f1c1c68dc836f4e5f12ad8764860b386a58c6f23d83af23d18fe1294e654e3d956)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x31fd11800e40565a9136e161c7e32add94e6454c7833bd69732096a3072cb7d6564908411881200f078060c8e6261e878f081417e09a8f054f70a0955fda8b372854f26b054d151d69a6220ca844786a1130da98142080d09ac6d9492002b4ffd3e04f513de1b74507562514130dc345 else (if page < 38 then 0x1b1d8c461c58d8389ce286c28bc42f1403d5d1c607484129019a10474cc0aea50d54e340b03c40d3c5825f783a7375c8e70f985af40ada745adcab11ac8726457190962016f42b958e526f09be6364a1963785b86f7063a18fd8ac4afd2c14f913e35d59b2006194e2443c2ee1020dd8 else 0x2817432d082c21bc0aa31b017a0604b0f4ab86803948ab03e84a1c10257f256fc40c387891208c8c52190c0a656ac094656036724c40db365809132fc7b358d837d2d9d77526d445756f5aa62e040c863b0a165fe16dd5a95aa32cfc401539811e656d6b520f83fa5289a4f6a44e6c)) else (if page < 40 then 0x186411640b8c5d0d24ad401e553e54e8750203830950ed89f23e490e4828fb11bfc46063fda90032470b168c0e9495db963ec01522a053dd0f483d305340dd133d6de2fc053545c92891b692155134ca405b49342a1000d1c408e307a08a127d4a5f5f88ca744283eb4e780420024005 else (if page < 41 then 0xcb02e36aacb350b682a6326126d50b40e850217530fa49301fc031f02fd2ac5e497694cbc7e60da490d0e8cd745a39112007802e1f90c1a12e14a3234cc75319c12c444c3814c2561f22a817c062140d05ec17239bc18505a89e43ce108c2dc03540f9435805bc18455f802f5360f48 else 0x7765e4b831a0c0828a0c482f20bd82d9f22822a0b27a0e07080ba0405b6cc831d641bc5dfd052077d7a26a389321c903370d90f681d6c08b0bb0a1a0b44464405983d12882db0b984a1565408902f437002290eb514c52354b43ce13d4ad53674df402904770b8873345e057801d0e29))) else (if page < 45 then (if page < 43 then 0x7b860d67de9fda76e1df77d1a0837912088790e09a7ba9e0078c5fd97b9de8e7bf9fa782f9fee75ea0ae81e1fbe7c3202d79760b481dde7381d5e6077b1ddd82960947c19f017c11f21827205382860ab82d5e1b7969fc975f5e417901e3f825a0c383060c982de0b8828e0c875edd87 else (if page < 44 then 0x818dfdb762df787fc1f987e79ff38265f9c7e5dd8f7fd1d8c76edefc7b3e0307e0606677adf1e7d9de3b7d1de327b0dde2778df6181cdf457d49e5c7b65edc81f9f5d7d55dcb7f4e03c813dd9d77d5e507ad9df37665e4e7849e117841f647b49d7f7605e77829e0108249f5e7661dbd else 0x893e2f98a1a2608a722278bde2ec8c8632c84361b387561e3882e0ec83ee186849615784220e3849212683da0f585961d88522116883a102855212a848a12783aa20686561cd85a21ee879e20c87b6159880e0fa84bdfe67fc9faa7bb1e1e827de1d7991da77a75dce7e59d888002029)) else (if page < 47 then (if page < 46 then 0x9ee2757964a57697e67b29806666992643392e2539941650e922e4f3940a4af941a560957e54f95ae479959242a94f244b90b6457929a43c91ba42f92f242791b253a91da384907235b8d4a34090564088eba3688d7e3988fa237a8dee33c8f9e3438f2e40c8bce3308c3a26c8bb624b else 0x9ae6707960a5dc99a2714982259f9d1e5d39d3a7bb9de66a79f0a71f9ade76c972e7ac98725e49eae642980a7d296a65f499da7769f1277b9c626a89a627af97aa5d297965fa9d025dd993a66d96167be9d8e7139cd273599f67a6969e6039c765f59c3e7dc9f466a0985a5ee9cea5e0) else (if page < 48 then 0xa42a8a7a42690ca17680ba3328fca1c2874a3be8f7a34e85fa1228259f968bd9fc68e7a36a8e2a3a28759f927e3a24a841a10a808a0ca84ca1468cea1128a9a4b27eba0567efa2528d1a44a840a4b692fa27e8d0a0029349fe26d09b3a7d598ee7519e0a57d9f6262a9df277a966e5c5 else 0xa4d690ea43690fa42e8f6a2aa8f1a326861a18285ea32286c))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0xdb10700c09415b0c215285909a22e22592a76c02312e1760af1de06101905d2260aa0f50560b04fb0ad09b0051b503b01b0c82485b47bd1c80a70b70871622590d61bb06622100a0b204122908f2220a409f04503508d08a12a69c0c9008006 else 0x8a809918f08302401706c20507d20c1d612604c0fc1f11540851ba1180770391b81081d90bf0a92011db0891720b30de17404019522b22d4fd1810e309524f0550ce14e0530340df01224115c1fe24b0460fe0d004d0cc05b16309e07c021125) else (if page < 3 then 0x7e0f82022001691922371041df39819f05a1f91f50131a11491c12040780631130860310e81f401c0f21750588a001e8c812f0cd18808b89a90e74a0d512b12998a06f2530221640d324c02a12c5c60260d95ec7ba0276b57a803078a064130 else 0xdc0ef0fd06002d1b715111c11d0250290b616501117b0e604e2192471f20360e105720a1fc01d0751c619e2571b112217f0d219913b09013208220f0e90c40ba25d03305c0b501f06719d06a5af0842361d406e1a20ed1281840c61cf15f146)) else (if page < 6 then (if page < 5 then 0x1350180590072180680f12341901910705a05383c509600909103701a0ca0d10930650970696b410d10f0c70cf17809c5a705403869717310e09d0e717e0a11e21e30d41bc19c0b45df5cf1381f04c90a31ab1e14841f61f822717906d0be14c else 0x2803e0c003c0b814807f1e41581192450da23506b0e214b02b0dd0cb1230c322321e22858e0710621c000100e0146c80000100031fa00f1021b61bf14a02c6dc5fd0a08740720f30040154f30501961ac0fb25c21bc0f1d286811518c2500a2) else (if page < 7 then 0x1ee1ed2430431e60736f50e414019317004f24403a24a04b21004810669d6b158d03d21a11605f1ae1f324e0800ec0815f916e16d71224919404916b16012716c14d10c68c1c222a2031ff1fd0d724d60907965e1cc57851907603201608807a else (if page < 8 then 0x1ef1da0c1c0e1e712d4e11b41b91c52060bd0510c51ec04210a8691dd04a1141dc0440b103f0ea13e00d15916f13417105e07b1414fe02e0e50521eb25211f0a632f1e507411e22c14502f0f404702000b3280021b01b21af16608c1a51c7256 else 0x7632552541c421d1e9))))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x79d7e6a57c081b21ad1d4b8eb01c5134d832a083739db3ed565bc8d3d57f2188a3d87b0c891105cb340a0398a507d2d0b13e1e982539612c44f3c95e56d627903d728104c0014f0000894f575c858d5f else (if page < 2 then 0x5e4bf1dc4277980624ac1b184395d26e9515993524cc8408795c8cd49d3a33c124a4812ad650b4fc699df0acd2114b44f4a23a4271551e149d97cd4c6d0ef11c736c1ec665ae7304a021e96f1f00385e else 0x19d017d206818d58197b060f4345101840f7a0260be06092068182919a06065d58180a4294045953024434652008c371fa064a13115c3c4aa064bcdb03206019c326c0518d8105ca91bccb1f0d9681a2)) else (if page < 4 then 0x818493f47252606818be81a060a1cd540a44e6063fa06319a1819e635ca7460f0769b8161713aa06140605b8ff0fd74226066301425d1323cde4ac4848854274465b52c0081e48cc37c8d65ac3a7f57d else (if page < 5 then 0x819e581a06372068190d81a064fde1818da81880278317e88c25804254c565874102065b0e081a06759d13dcf881a065d86d819a750deb2aa0681a064911a49593819ef818690f9ad818b88195a81a06 else 0x37d1781a063c60640d218183028c5f46c62781b57899e67595662062ee06819c43cc901101681997306068184d0ee0678d7781a0681870818393e60681853651005c1572bd7a818c073e0681a06775b7))) else (if page < 9 then (if page < 7 then 0x562068191204c6e7dc6a3e959085f8819c6385c7715a58194a4260681a0681a0670a06818c72c2062d4e33391181a06376068194b1759a6d8ba4d9371f6068194281a068189c81a06818c481a0616606 else (if page < 8 then 0x6384c634e78195c2cd05819062c8a6690ec1c50c7fdbf6f9f176206802067edbb74d7845115422062dc2e7b5ea191fe1a20681875818c98194581a0630a068198781a068181a704e47da02819912b964 else 0x81a0681a0681a0681a062e4ca5cd3881a0681a068183616dd017190035684102a0d6065a80b04606819698060651da83b93b81a0681a0681a06819af3620681876818e881a06819f51e0ad63cbd194bc)) else (if page < 10 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a063514881a0605606389c081203249d781941159a362c8e12db166c1d3b6065d5b36f60613a06 else (if page < 11 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x81a0681a0681a0681a0681a0681a0681a0681a067520681a0681a06819c981a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else (if page < 14 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06818b681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06)) else (if page < 16 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a064ca0681a0681a06 else (if page < 17 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06))) else (if page < 21 then (if page < 19 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a068190781a0681a06 else (if page < 20 then 0x819dc16a060960681a0681a0681a065360681a0681a0681a0681a0681a0681a0681a0681a067e60681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0642e0681a0681a0681a0681a06 else 0x81a0681a0681a068193381a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a066160681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06)) else (if page < 22 then 0x81a0681a0681a068198681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else (if page < 23 then 0x81a0681a0681a0681a0681a068181c81a0681a063320681a0681a0681a0647e0681a0681a068193481a0681a0681a0681a0681a0681a0681a0681a06819676aa0681a0681a0681a0681a0681a0681a06 else 0x81a065520681a0667e0681a0681a0681a0681a0681a068188881a0681a0681a0681a0681a0681a0643e0681a0681a0681a0681a0681a0681a0681a0643a0681a0681a0681a068188b81a0681a0681a06))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0662a0681a0681a0681a0681a06 else (if page < 26 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a068198881a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x81a0681a0681a0681a0681a062152681a066ae0681a0681a0681a0681a0681a0681a0681a0681a0681a066b00381a0681a064720681a0681a0681a0681a068199281a0681a0681a0681a0681a0681a06)) else (if page < 28 then 0x81a0681a0681a0681a0681a066e60681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a068195581a0681a0681a0681a0681a0681a0681a0681a0681a068196081a0681a0681a0681a06 else (if page < 29 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a068199c81a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x81a0681a0681a0681a0681a0681a0681a0681a0681a068183381a0681a0681a0681a068160681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a068189881a0681a0681a0681a0681a06))) else (if page < 33 then (if page < 31 then 0x81a0606e068188781a0681a0681a0681a0681a0681a0681a0681a068188481a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a068188281a0681a0681a0681a0681a06 else (if page < 32 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06)) else (if page < 34 then 0x81a0681a0681a0681a0681a068195281a0681a0681a0681a0681a067b94481a0681a0681a0681a0681a0681a0681a060e20681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else (if page < 35 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a068187f81a0681a0681a06818a181a0681a068189a81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a068189f81a0681a0681a0681a06)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a068183481a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a068189981a0681a0681a0681a0681a0681a0681a06 else (if page < 38 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a068189481a0681a0681a0681a0681a06)) else (if page < 40 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else (if page < 41 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06))) else (if page < 45 then (if page < 43 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else (if page < 44 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06)) else (if page < 47 then (if page < 46 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06) else (if page < 48 then 0x81a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a06 else 0x206519fc81a0681a0681a0681a0681a0681a0681a06))))))
  (v >>> (10*(i%64))) &&& 1023
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x12f08ccb815c06e01800bc0540260074b815c06e01f00c005e0260075e02b013803e5a129968466580ac03600f006002d0120033680b404a00dda03d0168096ac0d602f015ca42332803400e006002901300900112805400e006002901300900112805401a006002901300900112805401a007003001480980112805401a00700300148090011520690148026a40d2039014d480e4052009a903480a404b520290128026a4072029012e901c80a404b52039014809f480e4052027a9014809c04ba4052027012d4829c052027dc05e027003d380dc052027dc052027003de029013801f701780a404f6a0a501a8096a414a029012d280d404a005a5016809400b4a02901280175014809400b680a404a005d405a029012c600b0038010006402c014004460130038010006402c014004460130058010006402c01400446013005801c008003201600446013005801c00800320140044c81640720199902c80640133205900c805e100c805c02b3209700c805e5c06e017003cb80dc032017ae03700c805eb806402e007dc032017003cc82540320159502a805400b5406a015002ca8154032015aa03500c805654032015002d500c805400ba806402a005,0xded0dd70d730d0f0ce20ccc0cb60c520c240bf60bc70bb10b4d0ae90a850a2109bd098e095f0930090108d208a308750846081807e907bb078c075f0730070306d606a9067a064b061c05ed05be05910564053704d3046f040b03a70343031402e502b60289025a022b01fc01ce01a001730144011500e700b8008a005b002d0000) else (if page < 2 then (0x18204101f80c7f810407e02ffe04101f80de080fc06e01f8203f01b80bfd01a80b403b7a07d02080f7e810407a01dfa04101e80b7e810407a0358203d01a8076080f406a02df4076035016c101e80ec05b0407a03b01adc81e4072029f20390148066e408203900cf902080e4033e4082039014c101c80a4033e407203500cf20350148066080e406a019f203901b8067c80e406e029e406e02900cf902080e406f0407203700cc101c80dc053c80dc06a0198203901b80d66e1199b02d807c03801b80c804c0169b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016b701b809c02fdc06e02700bf701f80dc02ff80dc04e017ee037019805fb80dc066027dc06602700bfe037019809e680b401e00e006a0320120052680b403a00f00700350190092680b403a00f00700350120052d40ea03500ada81d406a025b501a809402b6a07501e80d6d407a03500ada80f406a025b503a80e406b6a03901a8056d4072035012da80f4072035b503a80d40676a0350198056d406a033012da80f406a033b501c80d40676603b01b80ce5e129,0xca10c720c440c160be80bba0b8d0b5e0b300b020ad40aa60a780a4b0a1d09ef09c0099209630935090708d908ab087e0850082207f407c70799076b073d071006e206cc0668060405a005710543051504e804ba048c045f043203ce036a030602d702a80279024a021b01ec01bd018e015f0130010100d200a30074004500160000) else (0x7502e815402b4f0a4d3c2334e06701b80bc050027812808d4e06701b80a004f025011801d4e06701b80bc050027811801dbc0be04f007df027812c01fbc0be04f025d342934d09bd342534d08cd3019806c028013409404400653019806c02e014009a04a00653019806c02e014009a0440066d02e813401b7409a04b006e5813c09a04ba4850692135a484be9212da484a692119a401a00b00500248118088008a403200d0058028012408c044a403200b00500248118088008a403200d00500248118088008a403200d0058028012408c008a403200d00580280124088008be057027811f2418e049023e3815c08e007c7027811c00f5c09e047003e3812408e007c702b812408f5c092047003e3813c0920479e049023801eb813c092047cd062813408b940aa045002e2815409a045aa04d02280172815409a045aa04902280166812408a005aa04d024811682137a084be8212da084a682119808304102041a0020008203e01e00e0060020a0030010004101f00f0060020a0030010004101f00e0060020a0030010004101e00e0060020c104081040438208102080e704082039010e0820408203d,0xd570d290d130cfd0c990c350bd10ba30b750b470b310b1b0b050aef0a8b0a2709c30995096709380922090c08f608e008ca08b4085007ec0788072406c0065c062e05ff05d005a105730544051504e704b8048a045c042d03ff03d003a203740346031802ea02d402be02a80292027c024c01e80184012000bc008d005e002f0000))) else (if page < 4 then (0x5801c008003081700b00500107f02f813c03fbe07f02f815ff817c0ae04ffe05f02d813f0817c09e01ffe06102f813ff81840be057c205f02b813f0817c0b604ffd06e81f40bbba07d02e8137740ba055026fd02e815409bf40c205d00eee81840ba04dfa06102e8137740c205d02ae102e815403bf40c205d02ae102e815409b740b6055026fd03081740b7840ba05b026e102e816c0abb207902c8067640b204900cf902c8124033b206102c8067c81840b2019d90308164093840b204900cf90308164093b205902a8067c81640aa019b20550248067640c205902ae102c8154033e40c205902ae102c8154093e40b205700cec81640ae049b20570248067081640ae019f206102c815f081640ae049b205702a8066c815c0aa049c205902b8156ae149ab8467f81dc0be057c205f02c815eac0d603b01780b0057029005aac0d603b01600ae052023005bb817c0ae017ee05f02b811eaa149aa84a6aa119c205d02c8156a80d403a01700b00550290052a80d403a01700b00550220053a815408a015,0xc230bbf0b910b620b340b060ad80aaa0a7c0a4e0a2009f109c2099309650937090808da08ab087d084f082107f307c507970769073a070b06dd06ae06800651062305f505c60598056a053b050d04df04b104830454042603f803ca039c036e0340031202fc02e602b8028a022601c2019401660150013a012400f60092002e0000) else (if page < 5 then (0x7d03c81d40abe40ea07302adc42c3710a7dc429b710a4dc42837109bdc426b71097dc42537004001c40dc06c03401400617007801c40dc06c03401400617007802000e206e03601400617007802000e206e0340140061e208103880c7c40e2069018f881c40d2051f104081c40d3e208103881b7c40e206d034f882040e206ff103881bc0d3e207103781b7c41de071037f781bc09e02fef03881bc05fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f033813ff81c40de067fe07103781afb40fa06d016fd036813405bda0710368137881b409a02ded03e81c40dbf40e206d016fd03881b409bc40da065026f103681ac05bc40da06b026f481e40d2029f206902480a7881a4092029f207103480a7c81c40d2049f206903380a6c2157b08556c214fb08536c2149b08506c2137b084bec212db084a6c2119b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020,0xb2b0afd0acf0ab90aa30a8d0a770a610a4b0a350a1f0a0909a5094108dd0879084a081b07ec07bd078e075f0730070106d206a306740645061705e805ba058c055e0530050204d304a504760448041903eb03bd038f03610333030402d602a8027a024c021e020801f201dc01c601b0019a0184016e01580142012c00c800640000) else (0x4081f40f20618103e81e40e30207f0308106040fe071020c081fc0e20618103f81e40830207f03c81c6fe179bf8586fe157bf853efe14dbf8526fe137bf84a6fe119bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03efe07702f80fff81dc0de05ffe07b037817efa179be8586fa141be03f010007d03a01b00b803cfd03e817407bfa07d03a8177e81d40ba03dfa0750368177f40fa07b03afe83ec0fa07bbc85c6f2161bc855ef2155bc8526f2141bc84def2135bc84bef212dbc84a6f2119bc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f703f81dc06fee07f03b815ff81dc0ae037f703c81dc06fe40ee05701bf903b819c06fee07f03c81dff81e40ee037fe07903b815ff81e40ee067f207703980dfd40f207502af903a815406bea07d03c81d7e81e40ea035,0xb370b080ad90aaa0a7b0a4c0a1d09ee09d809c209ac09960980096a0954093e092808c4086007fc0798076a073c070e06f806e206cc06680639060a05dc05ae057f0550053a0524050e04f804e204cc04b604a0048a0474045e044803e40380031c02b80289025a022c01fd01cf01a101720144011600e800ba008b005d002e0000)))) else (if page < 9 then (if page < 7 then (0x7482a414e029a90538294053d20a90538296fc16e0af053f382dc14e087b7057829c10fce0a9053821f9c16e0a9053db82a414e087af054829c04fce0af054829ebc1520a7043db82bc1520a7b5052821404bca0b50528216d415a0a5012f282d415a0a5b5056829410b520a50428096d41520a5012f282d41520a5b5054829410b5a0a90528216d415a0a9052ec02e014009904b0250111700a004c825812808800c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031b209904a80668413209700ccc825c12a019f706b82dc12f6e097043805f5c16e097043eb827c12e087d704c825c02fae0b704c825f5c132097043db826412e087d704f826412f6e09f04c825f5416a09500ada825410a015d505a825410b6a09d04a80575416a09d04aea826412a015b504c825402baa0b504c82566412a08500aea826412a085b504c825410baa09d04c8256d413a09904ace826412a085810388184083020790308106040f2071020c081e40e20618103e81840830207d0388106040fa071030c081f40f2041,0xc830c540c250bf60bc70b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07c5076f071906c3066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x6082e416e0b5f605f02e016e0b2053025af81700b7059029812c036f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f705f82dc12f7e0b705380dfdc17e0b7053fb82dc166097f705f82dc1677e0b7059825efc16e0b3053fa02f01700b50590290129780b805a82c814809401a7a02f01700b50590290069e80bc05c02d416409401a7a02f016a0b20520250069e80bc05c02d414809401a5a829412a035f505a829412bea0bd05a8256f416a0a504adc82d412a035f505c82d412b720b505280d7d41720b5052da82cc12a035b5059829406bea0b50598296d41660a504ade82d41660a5b905a82cc06b720b50598297cc1760b5059f982dc16a0b3bb05b82d4167dc0be05802bc1540a60475f02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177782fc15e08fef057829c11fde0bf057829fbc15e0ab047d782ac14e08fbc05802b41540a404600b3b01600ad055029011802cec05e02c015a0aa04600b3b01780b0056829011802ced056829411b7a0ad0528236b41560a5046f582ec15e0abeb05682ac057d60bb05682afac15e0ad055f402e01600a90530290111700b005482981480880147402e01600a90530220051d00b805802a41480880147482a414a029,0xf8f0f600f0a0eb40e5e0e080db20d5c0d2d0cfe0ccf0ca00c710c420c130bbd0b670b110abb0a650a0f09e009b109820953092408f508c6089708680839080a07db07ac077d074e071f06f006c1066b061505bf0569051304e404b504860457042803d2037c032602d002a102720243021401e501b60187013100db0085002f0000) else (0x1a20c90638127a41a20c9063ec83441920c7e9064831c18bb20c90638317441920c7062f3831c10e047e706b831c10f9e0c7043811f9c19e0c7043eb833c18e087e706b833c18f920c7043811f9c1920c7043eb832418e047d7064831c10fce0d7064831f3c1920c7043f3833c1920c7d7067832418fb20d506483173418a085022ea833418a085c9062821408baa0c90628217341920c5042ea83341920c580030417c0bc05c02c01410006082f81780b00500102000c105e02e01600a00206082e414204180830417a04180830417e041c105f8284083820bf05c81070417e0bd020ff02fc1740b6057027807dfe0bf05b827ffc17e0bb05bff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb057e082fc1760b7bd05a82b407bfa0c105e8277f41820bd056e082f416a03dfd06082f416b820bd05a82b7f41820bd05de082f41760b5c105c82a4133f20b905a82a6e416a0a904ce082e416a039f906082e416b820b905a8267041720b5054dc82dc16a099,0xc610c320c030bd40ba50b760b470b180ae90aba0a8b0a5c0a2d09fe09cf09a009710942091308e408b508860857082807f907ca079b076c071506be06670638060805d805a9057a054b04f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 10 then (0x6c835c132059f906c835c133b20d70648267841b20d704cf083641ae0c9d906b8354133f20d906b8357641ae0d5064f083641ae0d5f907b83641afbc0d806b834818c09602b7b03781b00d706902580adec0de06c035c18c09602b7b03781ae0d206302580adee0d7063825f7c1ae0c702bef835c18e097f706f835c18fae0d3063825f7c1ae0d3063ec835c18e097f706c835c18fbe0d906b831fe41ea0d906afa03701b00d506903100a9b80d806a834818809402a7a03701b00d506902500a9e80d806a834818809402a7a03701aa0d206202500a9e80dc06c035418809402a7a835418a095f506e835412bba0d50628257641aa0c504aee83641aa095f506a834c12baa0d30628257741aa0d304aed835c1aa0d3ee06f034019e0ca063023b781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bbc19e0cb047f7833c1960c7ec06803341940c40460133b01b80d0066832811804cec06e034019a0c40460133b41ba0cd046ee833418a08ddd066832c11bda0cd0658317ac1b60cd065f5833c19a0cbdb0678334197d00d006483181880880247403601a00c90630220091d00d806803241880880246c832418a089e906c832418bd20c90638127641920c7024f483641920c7,0xef30ec40e950e660e370e080dd90daa0d7b0d4c0d1d0cc70c710c1b0bc50b960b670b380b090ada0aab0a7c0a4d0a1e09ef0999094308ed0897084107eb07bc078d075e072f070006d106a20673064405ee0598054204ec04960467043803e2038c0336030702d802a9027a024b021c01ed0197014100eb00bc008d005e002f0000) else (if page < 11 then (0x1f00f007483981c80c80347c83a41920a9f10748324153f20f107482a7e41e20e9064f483941920a9f90748394153e20e907282a7c41d20e5064fc83c41d20e5f1074839c153e20e90738327e41e20e9073c001c20de06e03601a00a08003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00304041c20d9068f0837c1b2061e106f83641a3c20df06e8367801be0da06b033813c05efe070037c1b40ce04f017bf81be0da06b033813c05eff06f835c13fbe0d7067827ffc1be0d7067ff83841be09fe106f833c0bfc20df06b817f841be0d704fff83841be0d7e106f835c19fc20df06d835f801ba0da06a033013805cfd06e83340bbfa0dd0668277f41ba0d502efe83741aa09dfd06e835419bfa0e106e8277f41c20dd066fe83841ba0d5fd06e836c19bfa0dd06d8357f41c20dd06df083741b60cdf807003641ac0d40640263e01c00d906b0350190058e006c83581a80c804c0163e01c00d906b0350130058f806c83581a80c804c0163e01c00d906b0320130058f807003641a80c804c0163e41b209902cfc8364192099f90708364133c20d90648167e41c20d9064fc83641aa059f906c8354133b20d50648167e41b20d5064f083641aa0c9,0xe350ddf0db00d810d520d230cf40cc50c960c670c380c090bda0bab0b540afd0aa60a4f0a1f09f009c10992093c08e6089008610832080307d407a507760747071806e906ba06640635060605d705a80579054a051b04ec04bd048e045f043003da0384032e02d80282022c01d601a701780149011a00eb00bc008d005e002f0000) else (0x7c83dc1ce077f907b839c16ffe0f907b82dffc1f20f706bfc83dc1e6077f907b83cc16ff80f807a83c81c80d403a7e03e01ea0f207202d00e9f80f507903901a80b403a7e83d416a075fd07a83540ebfa0f506a82d7f41ea0e505afc83d416a075f907a835416bf20f507282d7f41f20f505afe83e41ea0d5fd07c83d41cbea0f306a82d7f41ea0f305afc83d41e60b58003c41dc0ec07403401610007883b81d80d005801c2000f107703a01a00b00384001e20ec0740340160070f107483440e30107883a40e30107883a41a3e20ed06881c7c41da0e9038f883b41d20d18083c41da0e9f107783a40e3e20ef0748346020f107783a7c41de0ed038f883bc1da0e9fe07803bc1cc0ce05701bbf81de0ea073033815c06eff07782bc0dffe0ef06782bffc1de0eb057ff83c41de0afff07883bc19fe20ef07382bffc1e20ef073f883bc1d606ff107783ac19ffe0f107783afb419a0ad036fe83b419a0adfd076839419be20ed05681b7c41da0cd036f883b419a0adfd07883b40dbfa0f107682b7f41e20ed066f883b41ca0cdfd07883b41cbe20ed07582b7c41da0eb066fe83c41da0eb,0xd270cf80cc90c9a0c6b0c3c0c0d0bb70b610b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a8085107fa07a3074c071d06ed06bd068e065f0630060005d105a205720543051404be04680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x4041fe0f1060c041fe0f9060c041fe0f9078c041fe0fd060c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fdfe0ef06f82fffc1ee0ef05fff83ec1be0bfff07d83bc17ffe0fb07b82fffc1f60f7077c041fe0f7077c001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfd07a83740fbfa0f507681f6020fd07a81f6020fd07a8377f41f60dd03efe83ec1da0ddfd07d83d40fbfa0fb07a82f7f41f60f506efe83ec1ea0edfe07d83c81d40da05d01ebf41f60db03dfe83ec1d60bbfd07d83ac1b7fa0fb079836ffc1fa0fb05dff83f41f60dbff07e83ec1d7fe0fd07d83ce000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20f507481e6020f907a8366020f907a83a7e41ee0f506cfc83dc1ea0e98083e41ee0f5fe07c03dc1e40e606b01dbf81f00f7079039816c076fe07c03dc1e40d605b01dbe01ee0f2073035816c076fe07c03dc1cc0d605b01dbf81ee0f2073035816c076f7073835c16ffe0f707382dffc1ee0f305bfc83dc1ae0b7,0xf5b0f2b0efb0ecb0e9b0e6b0e3b0de40d8d0d360cdf0c890c5a0c2b0bfc0bcd0b9e0b6f0b3f0ae80a910a3a09e3098c095d092e08fe08ce089f08700841081207e307b4075e072f070006d106a206730644061505e6058f053804e1048b043403dd03ae037e034e031f02f002c0026a021401be0168011200bc008d005e002f0000) else (if page < 14 then (0xc906082a4092041014e3830415204702080a70416e0a902080dc053e20b505481c406a029c105a82a4082035014f882cc15207101980a7041660a902080cc053820af054810405e029f105682a40e202d014e082b415204101680a7041560a902080ac053fa0f105381f40e2027fb078829c0f6071013f8830414e071020809fc416a0a703880d404ffa0f105281f40e2025f106082940e2041012f883841320710308067fc18209903f8104033fa0c104c81f4082019f906082640f204100cfb83041320770208067d418209903a8104033e20c104c81c4082019ef06082640de04100cf6830413206d0208067a41820990348104033c20c104c8184082019df06082640be04100cee830413205d02080675c18209902b8104033aa0c104c8154082019d306082640a604100ce6830413204d02080672c1820990258104033920c104c8124082019c7060826408e04100ce2830413204502080670416e09902080dc033820b504c810406a019c1059826408203300ce082bc13204101780670415a09902080b4033f20a904c81e4052019c5054826408a02900ce082a41320410148066dc15209901b80a4033820a704c810404e019c1052826408202500cf8830412e071020805f1c182097023810402f820a904b8104052017fd07882540fa07100af8830412a0710208057c415209503880a402b820a904a81040520158083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083f41e20e18083f41f20c18083fc1c20c1,0x1178112f10e6109d1054100b0fc20f790f300ee70e9e0e550e0c0dc30d7a0d310ce80c9f0c560c0d0bc40b7b0b320ae90aa00a570a0e09c5097c093308ea08a10858080f07c6077d073406eb06a20659061005c7057e053504ec04a3045a041103c8037f033602ed02a4025b021201c901800150012000f000c00090006000300000) else (0xfd07883040fa071020fd83c418207b0388107e41e20c103c81c4083ee0f106081dc0e2041f107083040e2061020f8837c18207102f8107c41ba0c10388174083e20d906081c40b2041f106b83040e2057020f8835418207102a8107c41a60c1038814c083e20cf06081c409e041f106683040e204d020f8832c1820710258107c41920c10388124083e20c706081c408e041f106283040e2045020fe83c417207d03880e7c41820b7038810406ffa0f105a81f40e2035fb07882d40f607101afc83c416a07903880d7dc1e20b503b81c406be20e105a81c40c2035f106e82d40e205d01af8833c16a07102780d7c41920b5038812406be20c705a81c408e035f106282d40e204501af8830416a07102080d7c416e0b503880dc06bfa0f105981f40e2033f106082cc0e2041019f8830415e07102080bfc416a0af03880d405fe20b305781c406602ffd07882b40fa071016f8830415a07102080b7c416a0ad03880d405bfa0f105581f40e202bf106082ac0e2041015f882d415607101a80afc41660ab03880cc057fa0f105481f40e2029fb07882a40f6071014fc83c415207903880a7c419a0a90388134053e20c505481c408a029ff06082a40fe041014fe830415207d02080a7ec1820a903d8104053f20c105481e4082029f706082a40ee041014fa830415207502080a7c41820a90388104053de0c105481bc082029ed06082a40da041014f0830415206102080a77c1820a902f8104053ba0c10548174082029d906082a40b2041014e9830415205302080a7341820a90268104053960c1054812c082029,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 16 then (0x19809802600632013004800c4c010c0316c09801b0062b813002e00c560260058018a804c00a00314609800c4c008c031fc09303f7f01f8027f009303c7c01e0027e0070009f0024c0c1c0060009eb024c0adac056009ea024c0a99c093027670138027980930266601300279009302464012002726043b604980dab812602eac04980b2a0126028a8014004e8c1272602398049806260030013fe03f002fe00f000bf0038002f800c000bd602b002f500a800bce027002f3009800bc8024002ea005000b9800c002e4c017fa0f707881f40ee071fd07883840fa071030fd83c41c207b0388187f41e20df03e81c40bffa0f106c81f40e2059fd078833c0fa071027fe83c419a07d0388137c41c20cd038818409bfa0f106581f40e204bfd07883240fa071024f883841920710308127c419a0c90388134093e20cb06481c4096049fd078831c0fa071023fe83c418a07d0388117c41c20c5038818408bfe0f106081fc0e2041,0xb310b020ad30ab10a820a530a2409f509d309b1098f096d094b0929090708e508c308a1087f085d083b081907f707d507b30791077c075a0738071606f406d206bd06a8068606640642062005fe05dc05ba0598057605540532051004ee04d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 17 then (0x1f80b403e00d3e016807801a7802d00e0034e005a01800699c0b402700d33016804c01a6402d0090034b605a00d8069fc0ae03f00bbf015c07c0177c02b80f002ef005701c005dc00ae03000bb5815c0560176a02b80a802ece057013805d980ae02600bb2015c0480175b02b806c02eb405700d005dfc0ac03f00b3e01580780167802b00e002ce00560180059ac0ac02b00b3501580540166702b009c02ccc0560130059900ac02400b2d81580360165a02b006802cae05600b8059fc0a803f00a3e01500780147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028c805401200516c0a801b00a2b815002e0145602a0058028fe05181fbf80fc023f805181e3e00f0023f005181c3c00e0023e00518183800c0023d405181533814604ec8051812320090023b605180dad0146034a8014008ff813007e00c7c02600f0018e004c0180031ac09802b00635013005400c67026009c018,0xafd0ace0a9f0a700a410a1209e309b409850956092708f808c9089a086b083c080d07de07af07800751072206f306c4069506660637060805d905aa057b054c051d04ee04bf049004610432040303d403a503760347031802f602d402b20290026e024c022a020801e601c401a20180015e013c011a00eb00bc008d005e002f0000) else (0xfe07c01f80f1f80f803e01e3f81e007e0387e03c00f8070f807801e00e1fc0e003f0183f01c007c0307c03800f0060f007001c00c1fc0d603f015bf01ac07c02b7c03580f0056f006b01c00adc00d6030015bf81a807e02a7e03500f8054f806a01e00a9e00d40380153801a806002a6b03500ac054fe06701f809df80ce03e013be019c0780277803380e004ee0067018009dac0ce02b013b5019c0540277f03300fc04cfc06601f0099f00cc03c0133c01980700267003300c004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700247003200c0048d60640158091a80c802a01233819004e024660320098048fe03f010fe00f0043f0038010f800c0043d602b010f3809c043c8024010f201800480207f02d80fc036fc05b01f006df00b603c00dbc016c07001b7002d80c0036d605b015806da80b602a00db3816c04e01b6602d8098036c805b012006d6c04301b7f02d00fc034,0xb580b290afa0acb0a9c0a6d0a3e0a0f09e009b109820953092408f508c6089708680839080a07db07ac077d074e071f06f006c1069206630634060505d605a705780549051a04eb04bc048d045e042f040003d103a2037303440322030002de02bc029a02780256022701f801c9019a016b013c010d00de00af00800051002f0000)))) else (if page < 21 then (if page < 19 then (0x4201f00cdf01f807ef807c02ff807c02f7407a01dba01d006dd00e8057d00e80576c0b77603bcc027a2051a1010e2021a2009c401308026880361006e80261007f80363c01f3c05e00f9e01f007cf007801ef007801e3401b3405a00d9a01d006cd0068016d0068017a00d002cb005d600bf005e802e480a401324032009a403200992009002d2009002e4012005a4012007c802400f1c04e0079c02e0078e00f003ce00f003dc01e0078a025002c500a8016500a80162803400b2803400b0e00785002c3003c600786005b002f002f02377ff03f00fc07c,0x6bf069f067e065d063d061c05fb05da05ba05a50590057d056805530540052c0519050604f204df04ce04bb04aa0495047404530432041203fd03dc03bb039a037a035b034703340323031202f102d002b0028f026f02500230021101f001d001af018f0170014f012e010e00ed00cd00b800a3008f007c006800570047002f0000) else (if page < 20 then (0x2a413208999044821724112087a9044821e64112087c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c7044821e5c112087c505282171412a085a504a82169411a085950468216941120859504482168c10f26087a3042c982161c10bec0ee073ee067013f7037819f4819c04fd40ca025da065012e903280974819408be6073b6053025dd02d812ef81740b7c40c2051e2051024e102881278814409b840a204de2051027e1028813e8813c0934409e04d8a043ec06602be2041018f101880a6080c4053c406202d82031016e202d014f101880be080c405f9808e7011ca023c2041010e10108066080840330404201d8403a019,0x7d207b0078e076c074a0728070606e406c206a0067e065c063a061805f605d405b20590056e054c052a0515050004eb04d604c104a0047f045e043d041c03fb03da03b903a4038303620341032002ff02de02bd029c027b025a02390218020401e401c301a201810160013f011f00fe00dd00ca00b700a400830062004100200000) else (0x7d82fc1777e0bb055df82ec1677a0bb059f88304163e20b1054e082c4153560a3a7051d2828f841820a1e1050826704142099c105082768413a099c1050827e8413e099df05f827efc13e08fbf04f825e7c12e08fbf050827f7417a09ddd04e82377413a0959d04a82376c177b6093bb049ed827eec13f3e093db04edd8276741273e09dd3049d9824e5c1272a093d0058028011c08c044688286c414362089a1044e882368411b1a089d1047d8823e8411f1e08dcf057823f3c13e08fcf047821ebc11e0879f047821f3415a08dcd04e8236b413a08dcd0468216b411a0859d046821724132089,0x73b071906f706d506b30691066f064d06380623060e05ec05ca05a8058605640542052004fe04dc04ba0498047604540432041003ee03d903c403af039a03850370035b03460331031c030702f202dd02c8027f026a02550240022b0216020101ec01d701c201ad0198017601540132011000ee00cc00aa00880066004400220000))) else (if page < 22 then (0x17007802000fa0710340134061fc0e004001fc0ec06e03081780b805801f0082c20fe04001fc0ec06e02f00fa500f907883a40700300148098011a80b4051827012b700b005182200516007002000c205c02c0140033700b00518264051e60d3059fd83cc167f60f3069fb83cc167f60f7079fa83cc167ea0f3069fd83d41e7d60cb055fd83ac157f60eb065f783ac157f60ef075f683ac157da0eb065f783b41d7ce0c7053fb839c14fee0e7063f7839c14fde0e7063fb83bc1cfd20e7053f4839c18fee0e9073f2831414bda0e5052fa83b41cbd20e5052f4839418bea0e9072f683a41cbe60a3f3075f9839fac1cfe60e5eb072f38397ec1b60cbfb06d834fec1be0dbfb06e836f741b60cbdf06e836fc41c20d1f10688327841a20c9f10688337841a20cdd10668327c41a20cfd10678337ec1760abfb05d82ceec1660ab,0x9fd09990902089e082d07f107b50751071506f306d106af068d066b06490627060505e305c1059f057d055b0539051704f504d304b1048f046d044b0429040703e503c303a1037f035d033b031902f702d502c002ab02960281026c02570242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 23 then (0x2000fd07883b81a00cd05801c2900f106402040e2058028012408c008d404e026012a0920420154033ac086042015ab810c084017780218108070ce043021009dc00860420182000fd07d03d01e00ea07202f015807cf807803a41c80c806381a3c41ca0b805a82a4110028e006a02000fa07403081600aa05002200800294c06601f40e205c028013408800cfd06682f01600ad05200b35016809c04a82100290007e83d01e20dc05e02b40f9a808604201533010c08402654c0e406a0330190084022bf03f81c008003b01c40c005702780fbf41e20e106c0354140060e006a02000e806102e01600aa0500220080029e00e00640204090041cd06482c015a0a00470222000ff07e83b01b80bb05a81f2000ff07083701b60d00500183a01700b505682a4110028c805b02b809004101ffe83e41e80f106c0324170078fe06f034018c08e03881bc05ffc0ee07003581a00cf06302fc11c05e02758415c06e01f00c005e0260077403541a00c90630220091fa0e106082e016a0b00205301980a803601700a00440140033f41e20ed05a02941440840127c038010007903b01a00c205e02c0140070020f807002000f207603401840b805801c0026e016a0ad0548298110028b805a028013809904b022010801800a7e83841820bc05c02c0081b00d706803241880880438123c41700a905302200d2028f907082e01320960440062980cc06401b00b80500240110019fe0fd07d83981c8087f907882e01520a604400a3fc1700b7059029812c036f007002040f2041a80430210051300860420062d810c08401b640218108048ff078830414602efe05b02000fe076037017807c03801b809802df40be05e02ec1640aad806b82dc16a09904a0220031fa0f406d83601ae0d504a0153fc1e20ec0740340160070fd07883b81d00d005801c3fc1ec0db06c035c1aa09602b4b015806c01e00d406002d0148033601ae0b70548280132018b803c010007f03881a009e030,0x1692162e15b0154d151e14ef14c01491146213e4138e133812a1123011da1191112d10fe10cf10780ffa0fa40f0d0ec40e6e0e0a0da60d500d070ca40c410bb70b530afd0aa70a3609d3093c08b2085c07df0789072606d0067a060905c0056a051404d804a9047a044b041c03e003490300029d023a01e4018e012b00ba00640000) else (0xff06783041600af05300bb801ac08003b01840bc05802b814008c02000b4641c008003081700b00500104b815c07102780f805e026a0030010007d02080e005a0209402a00d003801b80bc052008f405f82f01760b805a829006979040010407c03c01c00c00410007083781b80d80305f41e008003881b00d00500185b02600ec05801f00e006e026010006402c008f107083781b00c10306e83540c205dd006082bc13e08c04452019006802c015409a0490044b821c032017d505e02e016a0b205200d3b01760b0056829011802cdc06682f014009d04a4001fa0fa076037016a07c8c02600c205701c00dc032008bc03e010007903401600aa035014f0026412a08503c81d40c17007801fc0e206e0340140082030b803c010007103581a00a0030a001fc0e204101f00f0070020f906b82e0140099044006002fc00be05802a814c08e03000bad010807402200f007002400a0030012800c0040010407c03c01c7e830414408604201e40b2019fd07083601aa0d00608182e012c0940468218108018f807483200d2029e806082a414c0a404cd801fe0df06782000c20580280083541700a004c8258110018bc03fc1ee0d704001e40d005801c53819c07102f014009e046017fc02a010007903b01a00b003801800a404c008f805402000f2074034016007003001480980112907c02000f20740340160071980c803601a00b805802801340920440060022000e106f03401920a004c8182f80fc04001f40f206c03081540797807c02000f2068030815c070037b005181f40e206dbc03f41ea0b504001e40d005801c7e82e014609401a7e83740c205df405e02e0146034d706482dc1520a004c806280079030810407c03c014d801c008003e81840b004d0105801c008003081700b004d0105801c008003081780b8058f106782c014602efd07c83041460349602b00d803501800b405400c9b02d807c03801b80d404c02500b0056c209802c00e004001900b00235819c0c7051c001fa0fa078836c19a0bc03e4a40a00300100038018008,0x1780172a1693162f15d81574151014ad144913ff139b130412bb128c124311df11b0115a110410bb106410000f8f0f390ec80e640e000d9d0d3a0cbe0c670c040bae0b580b1c0ad30a620a0c099b093708a0080907a5070e06aa063905c8058c051b04df04b00474041e03c7036302ff02a8026c023001cc014e00ea00bb00570000)))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then (0x25f12541d806cc485aa09600b6242d504a00531016982500293a897e0f607a01d80e93a89820f403a5a808e04400380113042000fa04001eaca15a413009200c004ac915a4124012e060ea07303900d40660325a62be8270039648afa09800c67706401237783800c1dac1fc07e9d44c393045d92c45b9284598b84358b44338b04318143e38103e180c3dff88777f00ee7de1dbf70391ed871fb20cf76219dec0339ce86279c0c471016ae1c2d3b48110008ed60f803c4eb0800202d40460220018008b003800fe079030815c0a0020b803c00fe071034014008202fff07e83841b60d00500183b01820b505802b415208c0165240a00300100038018008fe06702000fe07602f014009e04601f00bf5c17c0b805b82c814c0369702b80fe04f02080bc04d2c05601f409a03c01800b40494006002000fe04101e00bc0410007c83c41d80d005802a40e16107c02000f20740340160071f009804001e40e806802c00e004001900a0022f209802c00e004001900a0023d81820b705782a412c036bc03e010007d03c81a00b003500cc601c80d4066032013008402c011007001a00a0024a015007102480e00520248003fc1e20e806802bc0e1d80dc066832818804cc105a02a413809904b0210030014b803c010007103601a00a0041,0xeea0eb80e870e560e250dd90da70d690d2a0cde0cac0c530c210bef0bca0ba50b800b680b500b380b200b080af00ad80ac00aa80a900a790a620a4b0a340a1d0a0609ef09d809c109aa0993097c09580933090e08d0086c080807b2074f06f8066e061805c1055d04f904950431039a033602e0026f01cb0174011d00d400640000) else (if page < 26 then (0x4001c20dc06482801320608c83e010007903a01a00b00388003fc1820bc05c02dc1600a08c02600b005702080dc0320089402a00d004101b80bc052008fc04302100f94e084014009ea414e084013fa82d40f2075ce064031c147e20e9034cc82240911c05a02700e805c01e00e004801e00a00343014008c030013008002c00e006002000f0805002200c004802000a0038018008002dc40a0030010003801800897814006002000700300116102800c004000e00600229a050018008001c00c0045e40a003001000380180088c8140060020007003001171043011804c016007002000f35043011804c016007002000f29043011804c016007002000f61043011804c016007002000f4f043011804c016007002000f79043011804c016007002000f7d043011804c016007002000f41043011804c016007002000f710420110048014006002000b490420110048014006002000b610420110048014006002000b190420110048014006002000b7f0420110048014006002000b0d08120d206801480a10d08160d002843220483400a10c080e0d002840a1f08328095f10ee4188044ee871e0bc05c00f0071dc0e341780b801e00e3ba1c882f0079dc0e3c17803cee071e0b801c72036505902c0064030e386c60b205800c8061c60d841640b001900c3901b382c0061c70d94160030e306c60b001845c21983700b9b30cf415402ad9867a0a601349622c83780bd9e0c441480a001200833a187829014002401067831305200933a18882900499d0c4414002098449907701ba60125c1dc06e98449907601b260125c1d806c,0x126b121411b0114c10e81084105510260ff70fc80f990f770f550ecb0e410db70d600d090cb20c5b0c040bad0b490ae50a810a1d09b9095508f1088d082907c5076106fd0699064d061b05e905b705850554050904be048d045c042b03e00395034a031902e802b702850254022301f101a6015b012a00f900c80096006400320000) else (0x1fa0e106c034019a0c103064023c09c0480175c02c015e0a9052022010e0289a02d00f207402a80f006a02400cfc0260100079034015c06e02000c8023601700a004c824c1117007802000fa071034014005b7807c01f40f20710340154070019bc03e0100079034015c06e019d606082e40ac03400c6b832414c08e04380d8031820b905700d005c018c105c82d406c018c105c82d406c028fe06f83681ac08f043817bb81ac0d0065031811c0560277f03c01cc0ce05f02c015e0a604701fc0e202ef607a82e016e0b5053029412c036b8814009e03000f8064018008fe07c03981bc0d806b831816c09603b015bf81b00c105a828011008503f0062d414a08604200a404bc20d505e02d414009d0467a02f01700b504980d2f00f804001e40ec06802c00d7f41c20d506803241820a003074039c18e0b805802a4110028d0058028012a08e0440216f00f804001e40d005501a8066e20a7043011806e019007001ea80d403e81d00b605802b81540294c06e83300fa06c028013408802d9602b00fa07101e00c005a0240067c02dc14e078014809f601820b5050026411008500c4a015006801c00dc060029003ef02f814009f04b023b841ae0c905c026411001800bde01f008003e81e40d005501c0067f016c0b403c81d406dae0c905b829811c088043fe838019a0bc05802900c002c8c02600b003800c80580297807c02000fe079034015c070019d7063029813e088043801ae20860230098032016007001fd018a0bc05c02d414808501a7f03801be0da06b02780fe0579b02d80fe07601c00dc05e02900b6c035c19e0c90620220091e80bf05e02e016e0b5050026412808801a00638016c07f03c81dc0c10006082f016e0b00500102900c804d02100d004a0220090034014006c105a82b41520a604400a3541920b50520230110085bc03e010007f03c81a00b003700cdc41f008003c81d00d005801c4001fe0e106e035c132060bc03e010007903401600aa04101ad0018008002080f006e0300105301fa0e106e81b00a004d0220033f41d80b505802b415208c0164001f20e106e0324140060,0x183d17e717ab174816d7165a161115ad153c14d8148f143913f013b41378132212bf122811b8115410ca105a10110fbb0f720f0e0eab0e480df20d8e0d2a0cb90c480bd70b8e0b2b0ac70a7e0a1b09aa0961090b08a8085107e0078a072606c3066005ef0599050204b9046203d80382032c02bb02570200018f012b00ba00570000))) else (if page < 28 then (0x10007083701b60cf0500183e81ec0f407983481657e07f02000fe076037016c07df00f004001e40ec07103701a00b005001c00c32010806802c01400920440120050018008002d702a00fe06e01c00dc05e0290120087d81c80d4066032014c08403a01100780380120055c01e007f03c81c409e030014d8410c05702300dc05200e003f3037c18e097047821408dd00c806082e014808802400a3a01820b80548290110028d405a01f40f20758003ec1c20db06802800c19e0c704c012408e018ee06d834019e0c6047013bb01b60d0066831011804ca904480637c19006102f8123401600a7050023010fdc0de06b834019e0870277c03c01d60e906401a380130080030815c09e03801b80640110007883b81d80e80385a706d032017409e0245801c008003e81e40c20550280083c015808003e81c40d005002080b404800c80030417c0bc05c023ee007f03881b00d005002080c005f40040010407c03801a80c003b3605b01d80ae03e01c00dc05e0078c02600ae0350148080032005bf03f810007f03d01b80ae03e9702b80dc03e01800bc052007ee07383781a00cf053823809d0007e83e41d80dc06082d40f97e07f02000fe06e02f015c07c037f405f82f01760b805a8214069e80bc05c02d416408501a4a015006801b80c0052019003c6013005501c00800320160047d03b81d80eb06502aa580ac03881340780300168092b815007f03701a006e03001780a403200e9402a00d003701780a4033f20e106c8158091fa0dc05a828013a085f805b01e007202900cdc41f007d03c81c40d005501c0066e208402200d405a0190060017f41e80bb05c02dc16a0a401a53019807503601540a60500268033901980c805a025810807402b01100780380120057603701a00cd0648214099e80dc06c03541920b50428153701780b5050027410b5606b01d80bc05802b813c032007aa03500e805c02c015409a019002df01f808003f81f40e805b02a80f2f207d02a80b403a019ee06f03401980ca0470138099a00c905802b414008e042fe0338198071036813b4019a0c9058028011c085,0x181917c217791715167e15e7156a14c7146313ff13a9134612f012b4125d121411be11681146110a10c1106b10220fa50f5b0f0f0e9e0e140dca0d590cf50c840c200bbc0b580af50a910a2009bd09670903089f085607f20768071106d5068c064305d2056e050b049a03f703a1033e02f50284021301a2015800f5009f00560000) else (if page < 29 then (0x1fe0b005782a814c08e01746013005801c00d40400190040016000fd07883a01a00cd05801c2dc15e0a90520264110028b260d402a64c2be836c14404101e80b404401e9b02d80ec03e01c00dc01e007bc03e01ea08003c81a00b004101aeb833c16e0a6047022010fd80bc05a82c015a0850167b03781ae0d506302580adf00e003f81e40e206102b80e0052020f807403801ac0d0064831813008802c0123bc17e0b6053828810c026b2457d06c02e01400960440062c983200911804c01e40ae04101b8064011e20d8064831015208802470307801c2900e906401e40a00490230064011880a404a0230110085d605b025c12408f00b5840a004d01680a404000e0047f83841b80db06082340c1fa0f9076036c1820bc05a81f3f41f20c105c02d41600a00205581ac07602c015c09e04601b807f5819007603401840b0057027812402c008b003800fa071030816009a020ff07c83a01ae0c105c02640f1c008003081600ae04f02080f80780380187f83e41e20d706482e00f16007002000c205802b813c041ba0d405a025412408400a6a02f414a0950490052000fd07c83a01b00b505481e2f00f803f81e40ec07102c00e0053b00cc06082e012c0880260063601820b804c8258128088cc02600c6f00f804001fc0fa07902c015c0aa029f807002000fa07903b01840b005502800e0041de0ec06082fc1720b005782b414802ce806b83401920c40440123301820a103c8164099f00e004001e40e806803081700b005001c0083e41c20c105e02e0160040bf838010006102f01600a0020b805b82d415a0a9044021c0510007e83e81d80d505e01f2f00f803e81e40d006102c00d40331804c01e40c205501a80640116007001f40f206102a80c6dc16a0af05682a4110028c405682a4128088042d801f80e006602000f206102a8140098020fe07703801ac0d0067831813c08e02f013a3009803c816006e02000c802000f0007e83e41a20c105a81033009802100cdb02180ec04601f00e006e02600b0038010007cc06082fc0e206f0278132000c105f02d41600a00204001fe0c105e02bc140040,0x183d17e71776171216bc1697162415c0154f14f914a3144d13d0134612f0128a1265120111ab1186111510cc1083101f0fc90f660f030e920e080da40d410cb70c610bfd0ba70b5e0afa0a890a2609d009ae09300899081c07c6077d06e60690062c05c905720501049d044603f003a7031c0292022101ca019b010400ae00570000) else (0xf10518026e0146031ff058028c09e00fa603300d805c0280134088005b803c01820a304001a009f6007002000c205e02480800336007002000fe07d030813c09a020f906082a414609903cf083041520a304c8187f41e20e106c02740c1d80bc05682a814802ca082180ae04f01780a402c008003e0828c0e206f027d18102000fd07a03c41b80cd05e01f2f00f803f81e40d005501a80665006801c00d405a02901300226010805802a813407002d014806402c008002cc02100b005502680e004801900b0050018008002c6013005801c009c040019004001eca828c13d6c0a803b00f806e0300148090032008003e702180dc05e028013c08c02600b002000f6007002000fe06102c013c041fe0f1076034016007903480a7e01c008003e81e40e8068030816009a0380104001fa0f907403541920b803c5301d00d806a833019208d03601700a004d0247c02a00fa07903b01a00b003701780a4011bc0d705f028013e0990477b83d01b80d806b835418e0c402a72035019809a0490228108044012005001bd01b60d806a8310128054bc03e010007903b01d00b0029b801fc0e206c03401840a0030017dc01e007f03881b00c205001800beca028c052009fd07a03041700b505180d3b817c0a301778828c0f2071034c001c20de06b8340132060f906483041520a3fe07c02000fe07903b01b80d005e02c00f8071b80d006503101180860420133e41d2071034de01f008003c81d80c204901c00a6000e8060821810807f03780be900c8062828c10c08403401840b0008b8051821810808103c8186c00e004001fc0c205c0278082fc1700a705002641280880420063a01700b0054828811003401700b0051f80f805702040c202ee005102100c004200246416c03e01c00dc06402600c801f8419a0b0056828011c088ff07e83d81dc0de05f01fb20108058028012408c0440120050018008002d202300c804c01a00b005002480e0040019004001e000ff07d03d81bc0af03f5801e00e004001c00b00570278082900c803401600a004d024802000bf00f007483981aa0ad05482641100850344c02100b004401c009004001900a0030010005,0x18c418a21880184417e01789172516b4166b162215d91590151f14e314ce146a140613a2130b126711f611d1114710bd10590ff60f5f0efb0e630dd90d830d130c8a0c340bd00b5f0aee0abc0a660a3709fb09a4096808d1086e083f07ce076a06ec0696063205c2054504fc04b3044203ec039602ff025a02030192012100970000)))) else (if page < 33 then (if page < 31 then (0x14107c02000fe079034016006e019fc07c03901a80b805a829012807d03a010407a0348c02600b005501c0080032008002fd02f81780bb05b82d41550007c83d01d00d705c01e2000f907a03a01ae0b705a81e2000f907a03a017e0b805b82cc0f1fa0f106082d41520a00205841e008003f81c40d004f0184001fe0f107603a019e0b0fd07a02e016a0a404e8264069fe0f1070835c132060bc03e00fe07903a0160082037f607a82f81700b705a825812a036b5011c08c0440023841920b804c825803161043013c08c02600b002000f7e07f01fc0fa06e02f015c07c037b083e010007f03c81d00b003700cc001820bc05c02dc15e0a0f803f81f40f206803081600ae0550280082c00e003f81c40c205802b80826c0b603c815c07c03801b80980330c084005fc03800b204900cc001fe0e106b8324140060f807483981c80c80547f83c41820b505802bc140040f906c81640ab6007001e40c205c02c01400837807c02000f206802c015406e035a481840a00410148038018008fe047821c0fc071037eb829813208e044021c08e006a804c01a00b003801b80c005202000c802000f28054010406e02f0148090011e20ee074033415a070ce03881780a004f02300c005e0200060023f81de0ea073033815c07eed4703a4035c18e087034014009204400452019006802c013c092007ff07e83041780b805b82c0141fa0d806a834818809402a6b83541700a004c8250110087a002000fe04101e00e006e02d01050010004101f00f007002d0107802a414a085038010407b3004401c009004001900b0050018008002c6013006102a80d40520190047c83c41dc0ec06802c00e17007e83b419a08003881a00a0030f806402000f2076034016009204401c00872015006802c0124088038014809001f9c06e02f014009e046018008001c00c0047a03701ae0d506202500a94e06701fc0dc057027812401dae0b005180e4053b00d705182800f203900c5002020bd04001f408203801800837c1470007e830416e0b5058028008203fec06e034019408c0430210099fa0f105180a404a005,0x181117a016fc168b163515de157a150914b3144f13f81395134c12e81278123a11f1118d111c10ab10540fca0f660ef50ed30e970e400df70d940d650d010c900c2c0be30b800ae90a850a3c09b2095c094408d3087c081907c3076006ef068b063505ab054704f1048003f6037902ef0299023501f901a30132011d00ac00490000) else (if page < 32 then (0x6a021c0a80049a02d008203b01c00dc06a02400a6402100b0055028012408c02400a0030010005c605782a412c088043fe83c81e20ed073028b8010006102c015c0a004f01800bc04000c0046ee2be82880b404201d008803c01cd4064031415a0a90528113f41ea0ea07302d4145c80d4064031410c084e606b03381900c7024f5039016e0b505982bc14e0a2ff07e83ec1f20f1074828bfc1e40f10778390145f20f207883a81d20a28003f41e20ec07203701a00bc05802880f8070ff07b83a81c80b70517f83e41ee0ea072028bfc1fa0fb0730390145bb8b260a2021008aca8288084022f8073035819c0c704301e33b19340850007e83e81cc0e406d83341780b505101f3901a80c80628210089e40ea0730390145cc0d6067032018e046e606b033818e0860237303381900c7043011b981ac0c8063821808dcc0d6067032018e086d4066032018a0840227203501980c806281129205002780bc05a02000600235c1aa0b8050026412c088042c640a004f01780a404000c0046b832015208804381380900369402a00d003801780a400fe80dc06b835419a0b50428152900d7063821c0d00580280124011ec0de06b835418c0a704b021c0adec0ee074039c18c0a6d706a83041700b504c822010f1802c00e00400190098023c41dc0e806802c00fa06d016c001e20e806802c00fa06d016d201900a803401600a00460140022f80fc04001f40f407402e00b6d41500950428150051d80d5068033419408c02677035c1a00cf065023809d2c05601f407603001780b404800cb0814006002000580237715f414407f03e81ec08402200f0072c207d03080b404001d00a78834409c04cab83200b00500248118088008fd07c830416a0b00500102000ff07e830416e0b50580102000fd06082f816e0b50580102000ff06082f016e0b005481023205002680c005a0200070022e00f004001c40d80680308107f81fa0fb07c83c81e20ec07503041780ba05a81f00e2041,0x16a7167816071570152714de144713d4137e133512ec12a3124011ea11a1115810c01077102e0fe50fa60f740f1e0ef90e6e0e250de90da00d570d0e0cc50c7c0c330bea0b860b230abf0a5c0a0509a2093108c10878081507be075b06f70686062205d90583052d04bc047203f2039b036c030802b2024e01ea0186012200be0000) else (0x78839c1700a9044021c051fe0fb077828013e09604759306d02e814409e04e0108045fc08403f0013c01080700024c0210030004fd07883b81d80e105801c3b01780ad0548214059bb8afa0a2030817c09e04201d0088039d00b505802a41320850146a83101480990460216000f1074033c15e070d605b02a00f20770147802000e2068028013406002d0100038018008f0056010406340040010407c03801a80c005a020b883e010007903401600aa04101aff835c18209f04c823aa010a0280034001fe0fd07703a81c80d7057827813808503f5c02b41520a604402140515c0ac03880c7f41d80db067833411804cf004281c000dfa0d505e028013a085d705c02801320940440062000fd07a03b01aa0cd05e01f3f41e20d50668214099fa0ec06a834019a0850267603941b80d0066823010a04cff07e83dc1e20ed06b828b5010a0540037e83c41820b504c8103e01e00e9072031c0d0049f807003501900b8050026412808802c0063d81bc0d806b824c0ad71042013409202400a002000b4803401600a00490218022f20500180080016008b803c0100071034014009e02f9602b00d603c01800b404800cddc56905102480840220097802000e2068028013c06002f0100030011fa0cd06082c015a0a40167f83f41f60f107482a41456007001e40c205802a814009a0419702b80e204f02080dc05e029d005c02c01440a004c822010c08400c5c028013209304400635819c0a8024811c051fe0fd07d83c41d20c90514c021c030004f807002a010007903a01a00c205c02c00e00520240045702a009e028007eb02d815807903b80b35417e0b8053828013208804382100316007f837c1ae08003081600a0020fd076034019a0c404e81338115a414409202100880256007e837419a07903081600a0041d4066021c098049022d801fa0dd06a82000c20580280134041ae0d505c028013208700c66021c098004,0x160315ad155714f114c214931464140e13c5134512ef12a6125c1213117c114d10dc106b10220ff30f5b0f050ed60e800e510e080db20d4e0d050caf0c4c0bf60bc70b7e0b280a9e0a5509f1099a095008ec0888082f07a5074f06f90688062405a7055e051504bf049003df03a3035a02dd026c021601bd014c01030085002f0000))) else (if page < 34 then (0x1700b00548290110037013801f241820b8054829011007903881a7a01ae0cd064822010a048b0038019c0cc04001e40c205802b81540a0041b0038010006102d81600ae0550286c03581a00ce0648310110086024011b8010a0600037e83c41900c1052023009002ce806082a414809904400a33815c09e0478217f41e20db066832410a04c8003f41f40ec06e02f00c205d02aff83f41820bb0580280081f00a804001e40d006102b80e006e030014801f901a80cc0628213a01aa0d006482e014009904381200310007f83e81ce0de05f01fbf41c20dd05a0254108035d405a027012a08401afb03a81c80de06c035c1aa09904b021c0adc0c0e406a0330193b019a0bc05802b415402c86042008e18108043f607983781ae0d504c82580add00d5064823c1100870244001fe0fd07b03901bc0be05382880fdd00d506783241100870247f83b81820af053023805d5008403c81c40d2004ff07b030416e0a9053025806d980ac00680175019006102e8134091fe0f1064030415208702400bba01c80d006603181100840240013201080480027802b010007d03881a00a003c0168090019e00e00288127e015008003c81d00d005801c00dc060029004001ff41d80d5066832411804ca603300d805c0280134092005e004001f40c2058028013408202d0070022580ac03e81340820350168092000fd07883a01a00b003801b7f41c20d506483040c1fa0ec06082c015a0a404280b3841ae0c105b8264110018a403b01b80d006682140d005802a81400980490045c01fe0f007782000e206802800c2000ff070835c1a00990307f02b00fc04d006c001fa0e106a8340132060a4814009e0410178080018008e807202c01580a9053028811008401a80b40519808402600134018e0b00500230110087ddc57d051016808403701a80cc04401e00e540210050004d404201500099c0cc0288126f20b403a00f00700350120053fc1dc0e8073835c152087ce05b01e40ee0570277c03c01d20c705c02c01520a604401a0092028,0x174116de166e16181580150f14921463140013aa136e131812a7125111ba117e110110aa1054100b0f810f420eec0eca0ea80e450def0d710d1b0cc50c7c0c190bea0ba10b3e0ace0a9f0a1509e6094208ec088807fe079a073606ed068a0634058f051e04c7048b043403d00339030a02b4022701f801c9019a013600e000970000) else (if page < 35 then (0xfe07003581a00cf06302fc11c07f03881bc0bdfa0e506282f01700b504a00d3a01a00c906302200d20550228017541920b805a82801320968003f41f40cd05e02d40f207502adc02d414009904b02200aa015002f702f81760af056823805dfa0cd05a8274133fa0cd05b02d41520360167e837019a0b504e8264039bc0d0067831815e08e03f81c40dffc0d605b01e40effc0d603c81dc06f7007802000e206802680b7fc1be0cf05d027010ff00a804001e40ec06802c00e006002901200237715f414405a0210104074022010f403901a80d0066032418c0880420123c41b00d406803301920c604402100914004001fc08203801b80d405a020fd07d03c41aa0c105681f3c41de07f037f703581a00c604701fc0c205fcd064830415a0a00470223f41f60f304f027010f61042015409a02400a002000bfc0bf05b02b813a03eee06702f81600a6043813805d29042013409202400a002000b60070035819c08003f81e40c205802800832418a045002d3821c052027fe07702f815208703f01c40de02eee05f02bc1520870175e01f00d405b02000f206802c010406c035d603c81780b005702300e006e02000c8050011e80ec06e03601920a204302100a804cf806b02000f207603a01a00bc05802b811802da80c9054828011808802a013805daa0c905c028013208500c7f830416e0a9053026412c07702080d8033ac0ce063829c10c0468003fc1e20ec06802bc0e10007883b019e0af0387c038010007f03c81d00c205802b81400700208003681820bc05b82c0138099042c001fa0f207883981c80d006782c0144070e806c035c1a00c904401a408ffc0ef07001fc0f206102c013c082037fe07001fc0f206e030816009e04101bdf81fc08003f81e40dc05e02080dff41e20dc066832410a04cf805402000fe079034016007003701800a400ff00a803f81e40e206802c00e006e030014801f601ae0b7054826412808800c5801c008003081600aa0500268082800ff06002fc1000710308104071fa0f105e02b414808c0165b02a010a02800c805ea010a019004c3016008c038013008003201600a00380100079a02d00f205501e00d4048019f004001c40d005002680c005a0200070023a01b00d705b82c01520a004c822010a028,0x19f0195918f61886183017bf174f16f916bd1667161115a11565152914d2148913f2137f13021285121411be118f112c10d6108d10290fe00f7d0f190e8e0e5f0e300dc00d770cec0c550bd80b410ad10a7b09f109a809510907087007ff077407110694061705a6055004b9042203bf034e02dd0287023e020f01780114008a0000) else (0xf2073039015e0ad055828b38198071028ec02dc16a09904a022010e018d805b82a4132094044021c031e20ee06082f81600af05302380e2041e006b03500f206002cd9306b02700adfa0e106c032418c0c104c82100c0048e005401e40e2069030500180079030810406e02f9402a00d0038018008fd01780b5054826410a034fd05c02d414809301a6b83241700b705002641294006001f40f204101c00b4041fa0f107002d410a0600167c03c010007f03c81c40d005802b813c070030fd07882d415a0a404600b2e016e0af0548290110028e805c02dc16a0b005782a41100859b02d80ec03e01c00dc052019003fe83c41c20cd0648214099fa0f105a82c015a0850167e83b016a0b00568214059dc0be05782a814c02eff07e830416e0b50205f81fc08003f81d80c204f01b80bff81c008103c81c6000ff06082f01700af0507802b8100071034014009e03e01b80bc0531803c815c0700370100064028005f007002000fe07103401840b004f0180083f81c007f03c81840ae04f02080bfb81820b7057821c05d0007883b81d80e806802b6c00fe07003381500800308160050020ce06002000fe0610278118082038017ff03e01cc0d605f02e016e0a604b01e406de20d00578280118088043e602b013808d043d801fc0e006b02000c20580278083b01780ad0520284059fa0eb06e034019a0c40460132f015607c035810007903b01780b005702a811808a038f006702000e206802f013c08c02fff05d82e016e0b5054826410e036d805a82801320960440063f81f00f006b02d810007903881b80d005802800e0061f00f004001fc0f207103401600a004f01c00dc061ac0b605a01e40ee034dd06602b011a0870067e83c41da0d40628213a01c80d0066032418c0c504402100917807c02000fe079034016006e029fd07d83981c80bb0517e83c419a0b50568290059fc0e004001fc0ec06e03081780b005001f0083e015008003f81e40d005801c00dc06002f0148023f81c008003f81e40dc06102b814007c020dd06582b011a087a603300fa06c030814009a04a0067e83501980c505e02e016a09404200d3bc1d60de068033c18c08e0276c02e016a0a004e826412c088,0x193818e218b3185017ed1770172716f51678162f15d8158e153814ef1499143513df134812f2129c122c11bb1165110f10b9107010270fb60f7a0f230e990e280d9e0d2e0ce50c8e0c100b930b090ab30a770a0609bd095a08a8083807c8077206c1061d05d4058b054204c50454040b03b5031e027a01f001b4014300c600630000))))) else (if page < 42 then (if page < 39 then (if page < 37 then (0x12c054829410a071026810406a030016f083601aa0a004081e40c0056020ed033814409e04e021c09c004d7063821c108068028012408802400a00300100058003fc1fa0f207883401520a20387f83c41c00d7043818009d3405a01f40f204101a80a4048014d406401e40b204800cfc83c41520a404c8220051e20cd056828011c088ff06b830413e099043d0010006102080e006e03501800bc05bdc0c805f02a410e0480177e03e01e20ec07403401800a104c82000e12c054829410a07102680f006002dff07e83c81e20ed06802c01520a20385e410c04f02300dc052016004001ee00f004001f40e206802680a75c1aa0c105a826412c088b0038010007d030817809a020fe05b02b808203fd606a01e40b2019d604e021c1080560024a01c00b605702a00d00600148067fc1f40f607703781820af03f4001f40f606f02d015e07e01a6202d4152099046022010b7c07e037418209904001f40e807102080b403350086034011807003701800a402c00e003eb027010a0560035702a00dc06801f00e006002f014801fc019c0b602880dbf81e00ce03f0147c015c08003f81c40d0050027810405e026ff070835c1a00c104c8183d81e80e607203481760af055828bf01e008003e81d00e206802a8134078030fc06702140f800ffc05602000fa07402e013408203001680935019c08502a003f38198085026003ff01f00f107603a01c00d006002c0100070cd06482d41520990440216f80fc04001f40e807102e010405b7c07e02f410007d03a01b00b8041d706482e01520a004c821006c018cc05702b005c00dff07e83d81e20ee07303901bc0be0517803380fe07903881a00c204f02300c001dc00d403c81800b2019ae05401fc0e206801f00e006002f014801f601a00b7058028013208e0440214031e20e706c035c19208802457027813808704200b8009a80a803c81c40d2054f006703300a3e00d406701500a3e00ce04302100a3ae0b505482801320880428063c019c07f03c81c40d005e027811806000efd07083781b00d706802640c1fc0f004081e4083fc0fd06682f01600a403f00b2d815007603400f807003701780a402c008,0x18cd184f17df177c16d81667161115a01557150114b8146f13f1139b131112a0122311b2114e10f810941058101c0fd30f620eff0e9b0e450dad0d230ce70c6a0c2e0bf20b680b120aa20a1809dc0952091608da085007fa0789071806a8066c05ef0565051c0492041503bf0369032002f102b502790216018c012900ed008a0000) else (if page < 38 then (0xb260d903c8164031c20dc05e02d413a085cc056027011a084ce057027811e086f205d02d0166032f205d02d8166032ea05d02b81580abea05702b015602aea05d02b015602ae00420180009fc0f703c81ded414609500af482a40d2048e003c81640932e08701b805efc08203fad20cc02659305400a2b483500a94607902cdf82000fe07083701a00a004001fc0f206e02b80fbe41e00e905481c40dc06c02c012408c0300047c026010007903401600ae0370100064011c00d403e81e40c205502801100400148003f41e80ec05e02ac13c09c04901f25006801c00dc06a02f01680a40117003f81f40e206e03401340614003f81f40e204101b80d40414806401a00c205502681240115406a01f40f206102a81100297e07f01fc0f206e030815c07d0006082f816a0ad0548283fc1f20f10770340152070e706482e01600a904380a38417009904b01e0090018d806a830416a0990440062a40d203901680ac05302164831815e0a604b021f341880a404a022010be20ee0740384182070f807802e01600a301467832414c096044021f901580a80528210049c80b40560294108024e605b02b81500a70437302d815c0a7043009b1814c096047022010fa809c04c0254108014f0070034419c0cc0645b0278130097043005b5816c09e04c025c02d9a0c9052025010bd40da066032c095d40da067032c095e40da06a034c0a5b40d606a034c0a5f008604201e3b01d00e506a831016a0adfc04281f000d3207902cdc01e007903881b00d0050020f802000e2068028013c05e02000600228813c09c0430210092009b803c00fa07903881a009a030,0x12c01281123811fc11c011841148110c10d010941065103610070fd80fa90f7a0f580f330f0e0ee90ec70e220d8b0d010c840c060b950b310acd0a690a0509a1094a08f4089e084807f2079b0752070906c00677062e05e5059c0553050a04c10478042f03e6039d0361032502e902ad0271024201ec01bd019b013700ba00640000) else (0x15002800300135019804c024811400d7007803500fa07902a014009202da8051016807402801100780396007002000c205802a814003b2808c02a013007903401840b003001480640100058003f41e20ee07402d41600ad05200b33010c04c0037002180c000694038015c0ac05402880d006001c00c0053ac0ce064031c10c049ac04c021c05202500c6702a414a08602700d3a018e0b805802a410e0289402b81580a805181a0071fe0e606082fc14e0860137402e01600a604402100920098003f41f40f906e030416a07cff07083781b00d00608182a0130085004fe02640f8031b003800fe071030816009e020d805c028013208801b805c00f760b505782b414808c0166c02dc16a09904a02200300178c02600f205501c0080032008002c001c20de06a83401400608c815409a0350148050010005e106a82e016a09904b0222b010007103601a009a03801780b40520240100022c00e003e81c40c205802a8082a00d004401c00c0052024010805000b7007802000e206802780bf5010807402e01600aa04401680a4028008002dc01e007d03c81c40d0050016d581ac07602f015c09204601b8067a4152079034ca015007102480a404c0240045c01e008003881b80a0049014c001fe0f907983601aa0a903c7a03901780b805a82b015009404200d00494c06603240d805002781340920470078033c41c20dc06c0340182060fd07d83981c80db0515c00f207103701b00c2050014cbc0c2050018006401c00c002e6832415e0ad050022010f8e0b6054029c10c026fd07a03c41c20cd05e01f3e41e20ee075834019a0b00384001f20f207883a01cc0d005682880e1f20f707503901ae0a2b605a0104072029a20430210052009f106001e40b3700b0054829811002d0128017a016e0b505802bc1520a40447883b01ce0d006782a40e1900a204f016809003a00f0072881260860420064013a807902c815f841aa0b50568277fc1d40e6072035c1aa0bb05a828bd016e0b5056827410a034,0x16f516c6167d160c15a9154514a0142213f313c4133912f012a7125e120811b1115b10f81094103e100f0fe00f7c0f190ec30e600def0d980d340cde0c3a0bd60b590b020a6b0a07099609670903089f083b07b1072606d00687062305bf0569052004ca046703e903a00364032802f90296023301dd017a0131010200c600560000))) else (if page < 40 then (0x7c02d80fe079034016008203801b809802d700b005482981100280128017f81c00df06b02fc16c0ae03f815c07de20cd05e02d41600ad05482300591804c016007003700f8064011d00c105a82b41520880145402100d004401c00d406002900c8030010005f1077033c18c08e03f81840bff00f1077023810e07f03c01840bf6007c038010006102e0124040019f8066832411008703c01840b2019b0814009a041016808001c008b0038010007f03081700ae055dc06a82f014009d0460216c00e004001f40c20550248082c00e004001fc0c20550278083200f206102c8123c40f204101cf0835c170099044021c031f80d4064021c10807c03401600920460120050019fa0e106e82b011a087fd07d83c41da0e6059828b2010806802c012408c0440120050018005b8050024c110018aa03500fa07902c015409a04400a6402e01600a9053022010806802c01540a0049016805000bcc0d6067032018e048fd07d03d01e20e106682f3c41c007902080e7901a80c8062821000bc00c80540144051c00c804302100a36106401a00b005002481100114806401e40e20580280124088008a4032018e08703401600a0049002e402100d005802a814009202d012005000bfc0ac04201f801b0007883b81d60d006682c00e1e20e607202f01700b705a82c015a0a4051025010a0340167882a014008c044021405000fa403200d00580248118089cc0d6064031c10c057024dc02d814009e04c825011008500c7d03d81e20de06402f80fc048ec068033419408c03081740abf80e004001f40e806102c013408202dba057028813c09c04280b800d6007f038019808003f01f40c20580107883b415006102e8154051900480030012fc17009f04c8250110018a003f417a0b5040010407c03001058419005802a814009a04901800b4040008003fe038015808003e81e40d806102a80f006002d01200831016a094046022010a025fd07882d415008501600a2000fd07603981c80db06682d414407cfc07002000fa07403881840b005502080b6920e003c81840b80580280106900c8063821c0d0058028012401164c19c09e04e013bf010e07c0024c006000c004c8024002800c004,0x19231899183617b9174916e5168f15f81595152514b4144413e0137c132612c2125e122211f3119d10f910b0105a0fd00f940f230e650e1c0dc60d8a0d410d050cc90c650bf40b830af90abd0a59099b093808e1088b081b07b8075506d8067505f705a10572051c04ab04130362030c02b6023801ae014a00d9009a006b003c0000) else (if page < 41 then (0x8c02600f20580208064028008e004001fc0c205c028013c06002f0100030011ee0f507783a81c80a2bc03e00fe0790340160082037014d840a004f01780b404000c004520190068030815c0a0049003df01f808003e81d00aa04d01e00b79819c0c8063821809e049fd07503981c80dc06c035c1aa0c405101532010806802c01540a004901a80b4028005fd06e833410c08402a4001fa0f907a03701b00bc05c02880f8078a403541900c504201a00b00500248022c00e003e81c40c205702a8082c00e004001840bc04900cc6013005801b808003201400452019006803081540a00490040017901980c80628210093fe0f907a03601ae0c105c01e3fc1f20f406c035c18209903c7483941b80cd0650132c00e004001840b80500248066000e2068027813405e02d01480800116007002000c205702a813c0412807882a00f207102080a404c008a003000fe06102080e005f0007c83c41d00d806802e016e0b005101e00e17007801e40e206e0340140083f008403c0108024004b604200d80094806401a00c205502681240335807902c81540592805602a00d0038016009001b648afa07902c815e800c0040010407603801800837702b00595a41740ac04f0270059d807c03b81d40da06a0330130058005b803b419a0ad04001c40d0050020fc02a010007903401600aa03501800a4048008ec070835419a08502670835419208503c81c40d3e00e003f81e40e206102c013c052020ce04e021409c0068083f41820850037e83701ae0d506202d410a054ce04f027010a04e0035e01f00d405a02141000790340160082006fd07a03041780bb05b82d410a034f804281e000d58085016001bd01780b805a825010a034012d9305d02d814409c01b4001a00c105c02c013e08c0440102000f1076034016006902480a750130079030815409a04401c00d4032008a403e41e20e902c015409a04900446013005802a810406a0190045a0214068006f804e02140f0006f907883841bc0a004c8182d810e0360026a01e40c2059a804c01e4072037,0x17881724168d164415d3156f150b149a144413ba133012e7125c11de117a112310bf104e10050fa20f3f0ef60e920e150db10d400ce90c510bed0ba40b750b110ad50a710a3209ce09a9095d08e0086f07d8078f073906bc0680064305e00597050c049c046d043e03db038f031e02ba023001bf015b012c00f0009a006b003c0000) else (0x568043002800d5f01240120057402e01600a90530290144092da06082f416a09e049548288124089da06082e8142092ff06d030417e09c0497d837c17e09c0497f83f41b40c105c02d41600a004e024ba81740ae05580aa881240860426d02e813c09c0494d016807402080ec07003701a8052000f907a035c1aa0b805b81e3f01ac06102e81580abf80f006a01c00c205d8003c41d60e806803341600709602d41520a503e8134078030016c001820be05e02c014002100cc6013005801c008003200f004001e000f907983a016e0b503c6082fc07f1804c01e40ae0380100064010007fd07c83d81d00d805c01e3fc1fa0f907b83c41d00e406b034016c0b00515241c007f03881840b00570107c835416a0a004c82200311804c016006a02000c80580114806401e40e20500248118032008bf03f810007f03d01b80bc0379a02d00fa05501e00e006a02400ce602100d805c028013408802400a002000b61028013c08202f0100030011fe0f706b82b814e0860134c017c0b005001c00c004001f00c80300114009602b010004101d80e006002d01200800190007e83e81b80d505a81f007b0007f839c1bc0c705f01fa980cc03e81c40c204d0220032c206102780bc05a0200060022c206102780c005e0200060022980fd07883b41c20dd028013408800cf107083701ae0c105001838010806102f015c0aa05002680900400140040016900c802c014009a049023002000bc00c804001840b005702781240880200045602100d804401e00c005a02400a002000b0006082f81780b80207e03801ba0da06a02700c2055a703380dc06102b813c09200ebf03f81820bf04001fc0ec06e02f52019005802b813c0920440044b815c07f038810406002f013003be41d00b505682a4110028b803c00fe07103401840a002fb803c01da07d03c81c40d00500187002600fa07903881840b005501c0080032008002cb02000c105c02c01580a003e81b006002d01200338010007f03081600a004f01800bc04000c0047c832418209904a0062000fd07a03c41b80d706a83301900bc04a02100f805402246013007902c015c06e01900a4c02100f205802200d404802000c8030010005f705f82e8166032,0x195b192918f71894184b181c17e01797175b16de16a21673163715c61562151914d0146c13fb1397132612cf12ad123c11e6114f10eb109510310fc00f5c0eeb0e610dfd0da70d1d0c850c210bca0b660b020a9e0a2009ca092608b5082b07a1075706f40690061f05bb054a04f40490041f037b02d6023f01f6013700d3003c0000)))) else (if page < 45 then (if page < 43 then (0x3e01c00d405a02000fa07903401840b005502800e0041fa0f907a83a81cc0a2f106202d011806102e8154098034b003800fe06102c015c0a0041c804c01e40c205502480a4032005b2457d08c02600f205701c0080010007a603b419805c028013408802d8003fc1ec0ee06f037413c09c04901fbc41b00c604400640130007f83d81dc0de05d81fb20108019004eb832416e0a6051024811c087d705c02641280880208087801ac08003b01840bc05802b81240320079402a00d003701800a4048008b003800fa06102a81240836007001fc0c205c02c0140041ac0bf04c025c06e016f107403401820b5054828814009204602200d2028f1068033c18c0bf05d02d813c09c049023809c03eda06082f415a09e04974035c1aa0d006482881240880244302100140060024001b40c105c02dc16a0b00500278138092ff07e83c41d80d505e027813809203e4001fa0f407603541820bc057828013809203e0102c904a015008604201a007003701a80c0053ba0d806b835419a0c405d027812809202a5680a704a019c0a804301b80d005e028013c070030014802bfc1fa0f407603701820bc04f0270125fe0fd07a03701820bc04f027012407ce806803381700b705802a414009e046022010c0280074001fa0fa07a03541980ac04682100f95a02900c803401600a004f0268124015fc0a204301f800d440980490218030006d006082c01440990490238119aa0cd05a82a4144085e805c02dc16a0b005482881240880147402e016a0b0054828810a028e805c02bc1520a2049021c051de0bf0558288055d00d706a83341920a2049021fe01b00b80490218108071034d10264124089da05d0284132092ff07e83ec13c09c0495680a403200d005802b81540a00490050022b404a01500a503400e006e030014802a000da06082f015e0a004e02480815a001400600256802480280135a005200a004d6800c80280139c0bf053823c10dfa0da06082f413c092fd070837417409e04970837c1ae0c105e82d4125b40c105f82bc138092da06082fc16e09c049648288124089e106e83541820bf057824ac9021810800a0030012b40210014004,0x18ae17fd17b4174416e0167015f0158c150e14c5146e143f13dc138612fc1298124111dd119410f0104c10030f930f570ecc0e4f0daa0d1d0c930bd20b550ad80a2709a9092908ed08a4084107f8077b071806b50679061605b30584054804ff047203f20381034f031d02eb02b9027d023401eb0195014c010300d4007e00320000) else (if page < 44 then (0x1fa0f1074034019a0c10384a41c007903081700b0050020ca01900b605401a009004101480135c1880b404c8138090034f1074035c1920c40440123e01c007d03c81a00c205802a8124082038bc03e01a80b404001f40f206802c00e2900d4066032010e06802c0140098049d706302bc152099044021ef00fd07c02000fa07903401740b0038a002000a204101f00f00716007002100fa0550248104009c00ad054828011c0880288126d01080340025201900790388160092025002ef03281920a804381380516007002a00fa07102c01540500208003e41d00d505c02540f0055f406282f016e0b504280d2000fe07d83e41e20ed07402e016e0b505101e80f1d609504281c40da006f006002b810007f03881a008203801800bc055cc0b6057029c10c037017f803200fe07103401600aa04d02480b40114c06601c40b804d02200b7e01c00a803e81e40d006102c01540700290120023e01a806102c8066b810a02e0035b021406c006fd07c032415c09904380bbf41f00c904c821c0f37007801f40e2068028010405b6007002b80f205c02c014008202ead012805401c409204702280e00600290055002000fd07c83b01b80b504001f00820380180082800fd06002f416a08002080e00600208003f41f40f407882d415a07ca4035819c0c805701a00c202ea4032015c05802b813c08802ef906c82b809a0450170016000c105e02c01520990207e83e01c20d406683201820980300162000e106e03541920a00305e415009803c81a00b005701b80a4032008002de415009803c81a00b00370148064010007ad012805401a006e02d01480640152805702b015006801b80b80334806402a013006802c014009203801800a4040019004001e600b005502200e005a0290100064010005ad014905402600d005801c00c005202000c802ab404a02300a804c01a00b003801800a404001900a80280115a02500a803400e006002900b8054014008ad012805401a0070030014809c02e0150050022c982b805d6007002b010005c02c0140058020e005101800840220030013c00e000600253819c07f038818409e0460077e83ec1ea0d0066832818808cfd07a834019a0c404601f4099d00b805a82c01520a6051024810bd60af056829811c06f0176402600d0058028012407002501000640100059402a00d003701800b4052005,0x1af91aa31a3f19ce197819221898181a179c174616c81671160d15aa157b151714c1145013ec139612f112a8121111bb113110da10360ffa0fcb0f9c0f460efd0e990e280d9b0cf60c780c140bb00b4c0af60a9f0a2209cb093308a8083507d10712068805ee052d04a0040603e10370031a02eb0287022401c1015100fb00640000) else (0xb2457d08c02600f20580208050011700b005482901100710348127841920c706082d41440990490062b402a010007103601a00a004f01c00bc0520200057f03240fc021d8068032418c088026811400bd00dd06c034019a0c905802881400920247e83841820b50548103f81fa0f8064826410e07ee106f835c17409e04e024ba01a00c906202200ae047003ff03f01e00e4068032415808503f01e40d005002600d7f81f00f006082040fc0680280123f81820b005202140fc071036813694144095049021bd01780b805a82c806801900a8016a013006802c014009a04601c00c005a0290100064010007f907403041520a404400a2b4046013005802b815407002000c802bf81f20f105a81f808203900ce402000e206c03401600a004f02480c005e007c804c01e40e20580280124070030010006401c008002d680bc832013006802c014009203801000640155a023009803c815c0aa03801000640155009803401600a004601c00c005202000c8030010007a80340140070030014808002e00c004001e800c003e81840820380168083a01c20d706803241440870245e01fc0f8070826410a08003f01e40d004101c00d403149028013408202d00c8038011fe0fb073039014409e04e024b2015009803c81c40d0058028012405202000c801fe019c08503f81e00e20570280098033f00b50568294108078034011008203000c80500194807c03200f006802c015409a008b2457d2b4046013005802b810406e00aae03881840a004f01f00c005e02600c803000b4d07c03440f1f00c1058029010a07803881b409a02cb003800e206102c015c09e041b003800c205702a814009e04d0107c03c41b20d606a03440b1f00d106082980f0071037813f1816e0a904b0238110087a403e01e20d106401e00d0058b0038010006102b813c0330007c03041780b805782800fc0788c026006e0350100064028008003d301f00cc03e81e00e20610220033381900c7043813c08f5a4190048fb06f82fc16c0ae01f5c02d01600ac05482981100840140093f41580a803e81d40d003801680a404800c0046803341820ad0500238111fa0f805602a00fa07903a01a00b003801680a404800c0044a41fa0f805601f40f207403401600700300168090019f00c803e81e40d006102c015409203800400175c1700b4050026410805401a00635019004d024011400baa0c806082fc13809904381e40ee04801bca01fa0f8070030415009904202000f2068030814009004101c00a4030004ef075037c1b40cb0256703200e2051,0x1d341cc11c5e1bee1b471b181ab51a2b19e2198c193618d3182217b217421706169615d815821502149f1408135712bd123d118c1102109e103b0f890f250ec20e1e0da10cfd0c8c0c0c0b750b450ac80a6409f3099d093a08e40880082907b8074706d6068d0668061f05a2050b04b503f7034502ae023e01f5016b0078002f0000))) else (if page < 47 then (if page < 46 then (0xe1067830416008e0460222000f607883801980be05402600fc07903881a00ae04caa03500e805c02c015404a0059804201600880370120080032014006002000bf00c804c81e40ec071034012408c04101c00235c19e0a604c8238110087a4033c1980c704381a00b00500260022800ff07702bc15a0a6047020008203801800b80417807c01fc0f206802b81040520198c015c0aa038010006402c008002d801be0d704001840be0580280082000e106c035c1a009f0305801c00cc03f816009e04c020d801c007f030816009e0419a03e41ea0d506602d009804101c00900297e07f02000fe07102f015c09e04101bd801c007f030815c092041b00380132079030815c09e0410105c01e00cc03f81a009e04c020e2828812a0920435a8288132095049021a000fd07a03b01c20bc05d027812407cfd078830417c0bc05c0282b4046013005502480e006e02000c802bc41c20b004c8238118088ad011804c01e40b003701000640140080027f83f41c20d706a81826c0b603f81d8070037017806400f5a006e01900b8028009dc0de06b833c194049023801fa01820b805802a414c0990440104033700b405802b01520a60440210050005a403200f206102c012408c0290047c02100f0004a8052821006a025d505a8150084034011007002a012005001800928054029410a06801c00c0052008d10648182b4021806e01900b802b8016a095030006402b0007e83041700b705782b41415c0a004f02080dc06001f00b00300114e06701fc0e2057028013c04e007ddc57d0a604b01980ac05101c40a004d0220108082029011007800bfe0df06b82e81380928003fc1fa0fa07b035c17c0ba04e02140fd7007801e40e206e02801040534e0a6033819806e02d814009e04d0220038019bb81580710280134082035014808001c008a002000fa04101d80e006e0300107003441820a904381c40de060027fe02d00fa07403881b00b804101c00d4048014fc05a02000fa074036017008203801a809002958084036015409a03c01800b40480190040017801be06002f813e980cc03e81c40aa0500268017e01e00e003c81c40dc06802c01540a004101ac001fe0fd07b035c1820bd057827812407efd07c83a01b00d7064831017009703c0123fc1e40ef07202bc145fa0f8070032413208703053019807d03881540a004d0220032e00f003f81c40d004f020eee054829410a0710280134082035018008001c008,0x1bf01b9a1ae81a8419ed19561900188217dd176c16fb168a163315cf157814ed146f141813a71343130712be124011ea116a11141087103e0fcd0f810f1e0ea10e240db30d840d480cb10c400c1e0bd20b890b250aa90a38095d091408890825078d0700068f061f058804f1045a041e03ba03230298020e01c5016f00fe00a70000) else (0x3f41f00f105a829010a0780167983541780b805b82d4128034a804c01a00c204901a80c005201900400163009802c010405201900a00228008003e810407c03701a80c00417e07f02000fe07a02f015c082037ad014806401a00b0057026812404200aad014806401a00b005002681240140080037c03a01aa0d006301e0091f00d406881e00c205002680c004000e0060023381900c7053813c093c20d006682c013a08e0447c03841be07802fd0018007d030810406a029e106f02f813e0960477e83c41820b805a82c014004101fd801f80e005601540920410167f033819007e028e703200ae047003e803141600a00470216d813007902c015c07c03801b8098032014b605401fc0d005701f00e006e02f0148064011f00e907303901120859403e41d20a803400d40600290120067e41d2019004fc83c81d40e9054828aa013005801c00dc0600290120080032008003d200f207102c012408c0440148022c00e003e81840bc0580280083b819e0c605081840be057fd07d83981c80a204f0270125fe0fd07883a01c20d006682d416009203e0182f00f803e81e40ec07102c01540717807c01fc0f207102c00dc053f20e805a82c01520a204280a3f41c20da05d02d414009e042f88380190071030815c0a004f02480c4040008e006703200c205e02c014009e04d02481180600200070030011c009804001840ae04f01b80a4032008f806402000f207603881600a004902200e0011dc0e6068033c1940c8047021809c0468c02600c204901c0064028008f807402c014808801c80d4033f00e003f81e40d006102c015c0a00380105502500d405401d00d005c02c0154070030014802000bd00b505682a414c0990447883ac1d00d0067831816008e038013bf81e008003f81d80e206802b813c082037b0038019007f02c013c090041c8054826410207d0240106580c805602100fa07102401040496e0a204c825c10941043013c08c0370148058010007c80148026f80fc04001f40e8071030813407948070033819009903c812408c0290047b02e014c09301b4001fa0f107703a019a0b08003c41dc0ec0740287e41e20a905302640512e05701b808203701780a401d2805401e40e204101800a4048008f107503681980cb06081c40831806803301820b004702301100790260104028008,0x1a961a3319d0194618e218711800178016f3169d160615bd1567152b14d4148b141b13b7137b133f12f6126c11d5118c110e10df10960fff0f8e0f2a0ed40e710dda0d690d050ca20c3f0ba80add0a6009c9094c08e8088507fb074906f3067605ec0588053204c10485041403f20381030302c70270022601dd0179010800a50000)) else (if page < 48 then (0x3f41f40f4078835019a0c105c02d414a0a104c021c0e3fa0f407883501780b805a82c813809804201f40e20348003f41f40f907883b01780b503c81c6000fd07d03c41b80cd06502f0118071fe07c038019c0cd06482b8158098044021c10007802800c00411907c03380f005001780a404000c0047e83c41cc0d5064830416a0a904381c40d2048fd078830416c0b5054828810c07903881a6d815009803c80e4051d00e706082d41600a905102480517807e83d41e20b805a828c1000790388163f41e20e106082f0170071030ff83f41e20dc06683041700b505102480fa0710267e83d41c00b504001e40d006102e01600a00380105f82e016c0a004c825011008500c5b00d8032009b601b00180090007d837c19a0c105a828012408d0206402a013006803081240700300148064028005d806b834818c09603c81dc0adf00ee06482380fc07802b013be019c0c904c82100f80790277c035819209904201f00f2056e805a82b41520990145600b000c004ac04f00b000c004ff07e83d81e80de06e03341820b5057829810e07e03e00bbc01c00db06b82a413208403c81c009202900c7c03c01c00db06b82a413207903800a4031bb82c20a204f0270124086028013c084030011008002400c0050023e01e00e006c035c1820a904c82000f207002400a403000ed706082a41320940440063e01c008003e81e40d006102a8140052019f006701c00a2049fd07c03c010e07e03800d40314006001fc0fa04101b80d6000da06082dc16a0b00500278138092a40320150098034018409203801800a4032008002d402600d005801c00c00520240100064028008f005602000fa071028012408202d014803000bf60ee05d82c015e08e0177c02a00f00710348127e01b20d5067030413208703c6a82e0140099044021c0ae03700bff83f41b40c105c02c014009e04e024a000ff06d03041780b80580280138092b803c00fa071034018409a030f806082e014c08803c01c40d2049f807882c014008c04401e001e0078003f41e20ee074034015b4907c03c41dc0e0068033018207d03c016009a0490100017f81f00d605c02c012c08e04381e008203f0177f03e01ac0be05c02c014c09604701e006c02ef207883bc1c80cf0516c03541a00b805802881400990490230110018b803e01e00b0054829814809904001e00dc068024fc02bc1520a004c82040f0071030c2013c09a04401800bc04802000a002000be80f107603941880b5054fc031c15008603c01a009e03801b80c00520168003f41c20d806802b014008d0438182000fd07c034019a0c904c81e00c1f00e80680318110078026811400b2e07c02b80f006e01f00c0052007,0x1eaa1df91d481cca1c4c1b811b031a6c19e219991929189e183b179716f316831654162515a7151014ad144a13e71384133b130c12d01212117b10f110160f580f020e780e3c0dd90d820d040c5f0bc80b310adb0a920a2f09bf094208c4086007f007800729066a05d3053c04f3045c03b7034702bd026701d0015200e100710000) else (0x10007e83e81e20ec07003681a80d006683201820bc05c02d41600a904e021810a07102e7e83e81e20cd064830416a0a9038c001fa0fa07a03c41d80bc05c02d4164094038fe83e81e20dc066830416a0a9038fe83e81e20cd06082d4152087038c001fc0fd07d03b01780b504081c40c3a80b6042012408a0368003e41e80e807003581a80c805c02600f0058f806a021c0f0049022810bf41ea0f107002d410007903401840b80580280104041fa0f5070035016a08003c81c40d006102e00e0041fa0f507002d40f207103401840b805802800e0041f00f107003501900c105c02641280880388107e01c00ce05702b013008403c01c407c026,0x7d106b7064705af053f04cf045104080370031a026901c50121008a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<3086 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (10550+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 10550 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 10550 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 10550 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 10550 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 10550 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 10550 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 10550 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 10550 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 10550 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 10550 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 10550 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 10550 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 10550 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 10550 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 10550 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 10550 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 10550 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 10550 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 10550 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 10550 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 10550 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 10550 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 10550 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 10550 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 10550 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 10550 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 10550 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 10550 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 10550 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 10550 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 10550 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 10550 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 10550 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 10550 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 10550 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 10550 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 10550 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 10550 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 10550 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 10550 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 10550 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val) < 10550 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val) < 10550 ∧ rawSeed (2688+i.val) = rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val) < 10550 ∧ rawSeed (2752+i.val) = rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 64, refAt (2816+i.val) < 10550 ∧ rawSeed (2816+i.val) = rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg45 : ∀ i : Fin 64, refAt (2880+i.val) < 10550 ∧ rawSeed (2880+i.val) = rootMask (refAt (2880+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg46 : ∀ i : Fin 64, refAt (2944+i.val) < 10550 ∧ rawSeed (2944+i.val) = rootMask (refAt (2944+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg47 : ∀ i : Fin 64, refAt (3008+i.val) < 10550 ∧ rawSeed (3008+i.val) = rootMask (refAt (3008+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg48 : ∀ i : Fin 14, refAt (3072+i.val) < 10550 ∧ rawSeed (3072+i.val) = rootMask (refAt (3072+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 3086) : refAt (i) < 10550 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_24 : i < 1536
  · by_cases hp0_12 : i < 768
    · by_cases hp0_6 : i < 384
      · by_cases hp0_3 : i < 192
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hp1_2 : i < 128
            · have h := seedPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := seedPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hp3_4 : i < 256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hp4_5 : i < 320
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := seedPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hp6_9 : i < 576
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hp9_10 : i < 640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases hp10_11 : i < 704
            · have h := seedPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := seedPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases hp12_18 : i < 1152
      · by_cases hp12_15 : i < 960
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
      · by_cases hp18_21 : i < 1344
        · by_cases hp18_19 : i < 1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases hp19_20 : i < 1280
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := seedPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hp22_23 : i < 1472
            · have h := seedPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
  · by_cases hp24_36 : i < 2304
    · by_cases hp24_30 : i < 1920
      · by_cases hp24_27 : i < 1728
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hp28_29 : i < 1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
      · by_cases hp30_33 : i < 2112
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
    · by_cases hp36_42 : i < 2688
      · by_cases hp36_39 : i < 2496
        · by_cases hp36_37 : i < 2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases hp39_40 : i < 2560
          · have h := seedPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases hp42_45 : i < 2880
        · by_cases hp42_43 : i < 2752
          · have h := seedPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases hp43_44 : i < 2816
            · have h := seedPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := seedPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases hp45_47 : i < 3008
          · by_cases hp45_46 : i < 2944
            · have h := seedPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := seedPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases hp47_48 : i < 3072
            · have h := seedPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := seedPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10550, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<3086) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10550, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<3086
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1890b9344a0e107608f10110826741c06151d0a798219c11ea11c908c6448760b160ec7090e82594130e08a103d981f8410360e95041d8318c11b608f1044783f6403761177017e8088418da029f0154856042a3e0d6d86b682142243b0ec70991826d42b960303094184d0c03fe08df041b82e740442099d032d82e84054e02a9090e44a0e060615cb04da8081c23220f7b084684a0c2d790f7b849583dea232302090103820dc133a11908991c22841d2a083b046d823c4125601bb08bb80bf4269a0221067e446462b96121d046f41cc6108e08550be682144109a15770415419460e6e039a8164c2a8c154a0ab70b868093c0b6100e180328405c14e209d5020b81a1c0b160ec7053b85284088a0a5504b38288c144e0a650070819640cb617ff03ac814a407be0183853d853d201c30065080b81d7414e2091104ea8275c082e068702c583b1c019e0a8f053b8177c0bce05ed007081e540ca215890bf385fe40f0a0fcf0398846440e6e0183047885af411be13eb04da8604416d101838118826642392114100c180b24262a01d903d784b6c211608370a8b800c412820221006f85842262b08a1074a820ec22a2092b00188528a0307114104cc8060c11420e95041d8236c22a2092b099e4060e228209b500ff8081c04320209090e8060c0006108d0941c08842f7d121d83d784b6c211608370a8b8088426e9119181cd821542f9a0851042685104239209b505b4c000c16d10731839882b7c2a5a0fef02b485c3201c305ed02ef80194202e075d053882754082e068702c583b1c019e0bd905c1814e42a1615090a798264c232208f10b5e8237c107a086b0449826d4302215cb00018032c007e00e088c8c17b40bbe11c9089a845042322022105d08601c0552125088c8c47241076082f041f826d41eb601fe84c9c264c133a082c88a8c22841d2a0003046d445062806121c889ac037c2fdd10178368840fa00cb075d05388105c0d0e058b07638033c00ca09f70533840fc080a077f032c8177c0bce1017036f80f542556034d0c018434e13d61150880bc0194207e0405053b8105c0d0e0a6702248162c0efe065902eb829c413aa117105c18542421d214ef0a85817b40bbe0bd9029c81d140eba0ec700678434c07c2031f080b443a614f6073f097a4434e0bbe103f04cf8101413ee09d70ae184a2427ba030b06f582e84057610d1045083a54107608670447823d4125a118c8868c26d420110deb86758087c04420dea880bc267c14ce09f704ea8275c11e208a5061885af40fce0823046f81edc107a086b0449826d41312030f0798853f4018a003f048183f6401c2077100cf8398c17e70333047440386125a01ff05aa803360412091b00334019614e209d5020b81a1c0b160ec7053b80194080e05df032c8196c0eb2077f029483934294214f50bff82fca00cb041703438162c1d8e080305388033c0fe60b5f04ce84064125a075d0403826d413aa09d70547829dc1012030901108500c22ee10d302f38405c0caa079503bf8573403b200e10066811142fce0967050d8288c101601ff0ac483d5c041213c50402801941ad7114106b54405e101207f3040381a1c0a6e053902948405c01c213dd08684434e0fe6080901108201c0b160687032c8196c0efe15cd029b814a401c210d18066852841eeb150903fc43b1e0bd20531032d435b6141a073708ee435a60cb20e1d0a0182e8216bf1019001a84da40062119083aec29c4019e0a8f02c581a1c14ee04170535814b42792065502ef8179c0bae05ed02f481d640efe079f059e8380c207e0d170a55835fc0ac6075d01e480f340f32079b052e82f6c2b5a09fb05af840640fe607f90404835b4125a099d011080bf4052a0ec708b0835a41ea3132309b442d7e29aa075d03bf840fc13aa09d70343829dc082e0b5f0452830c42d7a07e704118237c0f6e083d0449823a41e620003000a8240c1a560fd90170801ac18da0f510ad283d7616ca085487a8c33ac04a6170d07f283d7411fd0b5f817e82d7c0442083708468359420ce0839000185cfc054e148485afc105c053e02a705af820dc211a0d65041c8000c29090b5f814f80aa4054e099d049882ebc00c20b5f00188245c16ca0d2b078ac2114002a084e85afc4504280a1253001f80a54002a1135090a85574163b0467095a429c6019e058b0343829dc082e0b1d07a8829c4251e022107ba82d7c0a5a13c9032a817a40efe02fd03cf83b94167a103f068b852ac262a00e1058d82c6416f2125505d08569c2b52155285afc2dc416be098904c3840fc16350b5f806782c740b160a710947808840d0e0417078a82c6c207e077f006c82d7c0cb10f15894782dc4061209b5011083c521eeb128f01108105c12ce0a6b053382dc4163609b5018483c5601be0b5f032c8196c2f7e146a85afc2dc4061205e90c0382d7c1c4b0b9d087442dde163a0b1b006f826d4133a0f51058b8088c038216410aa9859542b0617db048c83c5214e30687020b8101c0bbe065903ac82e6c1aa214ea8067c162c0d0e0a77020b8100c302618150296814c40a7218190c0d82d7c27820b1705bb83b94088a103f0a758259c14e20b1b0518828d4019e05df0c0b4033e16e201b1094780c2422ee021f00678389216ef0b7103438105c0efe09890187819640bbe128f09ee8087c300d0a718c098606430360b170c0a814dc082e0a7703438100c0a520b19053881f041482128308688434c148e107b051a828cc0a5a0b71029882d7c036213c1029c8162c12ce0a670c10853540856042703f68604416ee02450aaf80aec0426150302bc8177c2ff60f750c064540e0fda0b1b0519828dc16e20b1705af806c427820f5109478145422ee021f08c58531c054a145f03ef85f64026e15028c10c2c6416e20687020b8528407ee077f018781de40cb201ff02ef817b40576128f0c0fc4f7405450a718a758542414e204490c0ec3de429e9181b8c0c860540a520539029b814c40a5a1813020182a3c0b160687053b8105c3035) (ReplayFast.packedGroup 3 0x58b07638033c14e209d703ae80194202e00e103bf8261417b20659029c8177c0bda018904da80c3c2b9601ff0103846441826121d89ee83a5601ae083c8609c177c1ef6108d099e85af203130985045083a54107608db047884544125600d900dd80c2c04420c128070c0194202e075d05388275413ae041703438162c1d8e00cf053b8038407fe040902038487417b2065905c1814dc0a7205ed09918261c031208df041b808840612180680c4c572c130e09b500c4820f4211a030905fd83dea031315cb04c3826d40bda099d049884cf42d7a089307bd801ac031202070b7d807fc04b61562899ec26d4044218048991c22841d2a083b046d823c4111e092b04ce806ec0442128304b384d3400d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1509047f821ac1706004101228252c168213428070c281c13a20a8f02c581a1c107a08370bf7854241706052903ca8577c093e1119010981e14277a08308032c105c0d0e) (ReplayFast.packedGroup 0 0x106294204450a6a8299401c2099d006f8032c283a08df044984734084e))))
def a0 : List (Nat × Nat) := [(32,0x2000fd07d03e01e20e006a03341820bc05c02d41600a804c024810a07103081600a004001c8080032008), (50,0x7e83e81e20cd06082d4108071), (102,0x16105401140700300148098010005), (103,0x7e83e81e20cd06082d4152071), (193,0x1b40c105f82cc142092), (196,0x7c03801a80a805102601080740388180082019), (356,0x4001fc0fd078839419c0cd05802b814a071), (808,0x1fa0f107602f01600ad05502300fa071), (920,0x3e01c00d406402b015009e04c00b0032006), (1225,0x5702a00e2031), (1422,0x1920af053025810e047), (1455,0xfd078833416a09804380a404a018), (1460,0xe006a02000fa07403081600aa0500220080032005), (1467,0x1900a804c02181080790388184040008), (1529,0x1f009904b821c0f0056), (1716,0x17808003f41f40ec05e02d410007c03c81a00c2038), (1717,0x6b832411c08701b00a404e018), (1718,0x1fa0f1070033416a0a403e81c40c002c), (1781,0xf106403041700a404401e40e2069), (1810,0x8003f41f40ec05e01840ba055), (1866,0x1f00a803c0104072019), (1891,0x8003f41f40ec06a83341780b5), (1930,0x1ac0b605600b0032017), (1960,0x19a0c9057828013008804380a404a018), (1966,0x7e83e019a0bc05802900f002c), (1978,0x6d030417e09c04c024806c018), (1981,0x8c02600b005501c0080032005), (2059,0x3f41e20c105a82640e2019), (2152,0x16007e837419a07903881840b0041), (2153,0x6683241820ad050025c110087), (2164,0x7903c41820bf05b02cc0e2041), (2202,0x16c0a804c01e4072019), (2208,0xe006a01e40b2019), (2216,0x3801a80a20420180032015), (2248,0x2c20f806a02a013008403881840a8019), (2318,0x1f00f10540104072019), (2369,0x4001f00e006d03041780b505802a014009c04901c40c005802000e006e008), (2442,0xe006a02b01500a204201b00c004401e00c005a019), (2462,0x7e83d41c00b503c81c40c205c02c00e0052020), (3086,0x1f40da06082f81780b705a82a8142092), (3087,0x17807c03c410007903b01d00b0041)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18b83dd81ef40fe207fb03f783f5c18de07a503ae8033c136a004105478162c0d0e0a77020b820240612078b03ca829540812040306b381fcc133a02210a8b82d7c00c202e300c580aa404120ba50402834641c060f03075282f6c201a0325019181e14258a08028781c1eec0f7a07f103fd81fbc1fae0c6f03d281fcc2a2e00610404853f418ce0c05025082524141a07f50b0a8583c037e14030225839821d4b07bd0a7885354057e0adb055081e44252a14f303cb8375c1016024f0697c0a3c05b90d19840481eec0f7a07a50a7e8319c12ce0a230532829841b9a1523073b8202c2162028f075281ff214ab14a102228295414fe0a230532832f629d20c138550812820f170809080c8273c0fe207bd03ae8033c00820a8f02c581a1c14ee041704fe8194c280605e705ec85284088a14d5052a829fc14360a230513829942a4614e90ba182a842b1604a109e281e2c08ca05690b868399c0b4a0ac90697810da17b300cf018481eec0f7a07f103fd81fbc1fae0c6f03d28102408060d6703f9826740442151705af82e8413f702a90ab141d76019e058b03438105c0a5a17e903bb81e7c17b2040502048100c1ace0ee504fe84c7c101207bd03fd81eec0fde07a503f9817b42806030907eb8267404420c6f05d08545c055210b30ab182d7c29fd00cf802082a3c0b160687053b8105c019e075d058d81ef40fe207fb03dd81fbc0f4a080707eb853f414d6052d06f2852ac1afe056306378319c100a0bd9040484bfc197a09fd028c827ec1a32099f03ba84f7406160d6302248100c1ace07f3014a8304a1ac714f10332834ee1ac61768868cc2a3c14ee0e03068b85f7429aa11b30b0c432f6151e075d0403835fc0f7607bd03d2853f418ce058b029682f64101212ff03f881fec0fde0fd7063781a1c14d605630a558033c16360041053b8105c0efe02fd0b3882cbc1c060d1703f9810240cca116904ce8304e16be02210a8b8458217b30687053b8105c080e0e2303bf836e20ebb00cf002082a3c0b160687053b8105c14ce103f08b8810140efe077d022485d8414fe09fd05ec82dc425da0c6303f182074114207b303f08206c11b609f707ec853c40eba0c6d06dc8393c29de150b0a74823d410ce139b052d8296405f20245018f828bc2c2611a304a48126410a20513027e8144411ca08b106df826cc125e01210173832f42a4201490a4c800dc0062167d03b0812bc2039075d847884a240eb90bd980208299c14ee041703438101408920a7f081f81df40ece077f08b88033c151e058b02968379429560563098f853c414ba077503328175c14620a3304ea815440c7a0bbf024983c0a0ebb041703438162c207e077f04fe82dc425da08db0b43822c4125e012103ae427f60bd2104a83aec23c41162021f04d9840fc061613dd03f18299c14ee04170343810140892077f08b8801040b1601430b9880ad417420653054d853bc2a120421868c823d2019f004105478162c0d0e0a77020b8033c13fa0a67081f845c4062e0405069d81dfc0ece077105fd8413420920de50727843ac0a3d00cf84e880104151e058b0343829dc082e08070535814b425fa0d7f02b1853c4088e044903b381dc4080e142f0032c47542b59004185478162c0d0e04170763801940eba004105ec81e540efe103f00678201c14d6052d0a55835fc23aa0799028c4033e17b2004103ae81dfc207e0809017e8105c0d0e058b07638200c22ee00cf03f980884133a006509ac8243c2706079505038274414ee0c1300d9842cc1ace07f90a5081114084209670a7a84d0c20a610eb0109820041e5a07fc85ecc01040eba006504e88243c082e068702c583b1c019e0a7705ec819641706052d029b814e40bda0bfb040381fcc2706080309ac82024136a099d0110806cc061210b303fc82d04131218088859c500421650bfb84fe8299c062e0405089285f8c0891004183ae80194139e09d1020b81a1c0b160ec70067829dc202e1109002082fec17b2065905c1814b40a6e05ed09b784784107608f108a082664044200df087d83cec111e0b41018580a7c24ab0baf076cc0a9c1db110fb8478820ec01be096704c28345c2506088e85fdc1d740082101700328105c0d0e058b07638033c0f2a0bfb088c836bc11e208df045a806e42b590daf83ca8446422120a8f02c5839341b5e083a8726c29ac295612550ad6436be01be0221046d822c422820d7104d980ad421410bfb83bf81d7400820065006784424139e09d1020b81a1c0b160ec70296814dc0a52136f08f0820ec11b608f105a082664044201bb08bb8037c05fa10b3044741d7600ca09d102c581a1c14ee041702038177c0cb2065b03ac81dfc0a520db3072680386030614a08020c105c0d0e0c1304c3826d400ca00cf08848405c0b160ec705478572c008200e103ae81e5417f6065b088c817b41b5e08370aef820c40426021f0850436be061215cb04c3826d4044217bf014f81ebc25b61653045642fee082e0687006780194202e058b07638572c008200e103ae81dfc06120c1304c3826d4221209d1029b814e40a520b4100ff8081c0576020900138442c133a02210bdf80a8400c600b5044541d7606120c1304c3826d4221209d104878274c0b160ec705ec819640a72133d0c03807fc26fe0ceb010f8081c29a60831041c8541c21f500e180208105c0d0e058b07638572c1826098704da80194019e1109080b82a3c14ee141d046f820f40eba099d05fd82f64061e053900ff8081c041200270bbc8248c06520067003181b7c01c10c1382c5814b40f3e065485fdc105c0d0e058b07638237c00ca141d04ce801042b96098704da8033c2212101704e8829dc0eba0bd905c1814dc0a720b41044983cec0022025b05fd836ba16830687053b829c62a120f8883aec5074133a0987088482a3c0b161343010380824004e0025049180ca400ce006303708038628261299045a40106082e068702c583b1c2b96098704da80194019e1109080b8274414ee04090bf4848740081) (ReplayFast.packedGroup 3 0xd9c08841a720309015484394100a01b305d080a7c0ca6027f07d9839da0367140300d98114c28490d1983de81fc40316153903ae8033c136a00410343829dc082e0531054d814dc0a720b41019181fe408120403020381fcc1012099d0110834e406121403088b808241a31018b83dd81ef40fe207fb03f783f5c18de07a503ae8033c136a00410343829dc082e018b029882a6c0a6e053905a081fe40646040902018101c0fe6080904ce808842a2e0b5f003080c24280602a90104846541a3301ff04058259c0f1714f3070140c8e29420445053f853d2031707bd002082a3c0b160687053b8105c0316040706dc81e5414a9))
def a1 : List (Nat × Nat) := [(32,0x3f41f40f1066830416a071), (50,0x7e83e01e20e106a033418209804281800b004c), (103,0x7e83c419a0c105a81c40c0018), (112,0x10006d03041780b80598284124040), (197,0x1fa0f1066830416a09804381c4080018), (217,0x59308003f41f00ec06e03341780b5054026010a079038818407003701800a4030007), (401,0x10007d83681820bc05c02c0124040), (528,0x1fc0e005b01e40ee060), (942,0x7e83c41c20cd06082d40e2018), (965,0x2000ff06d030416a0b00500270124040), (1277,0xbc82a00d003701800a4048008), (1278,0x8003f41d80d506682f016a07c), (1322,0x10007d83b01b80d006683041780b80580248098040), (1336,0x2000fd06d030416e0b50580270124040), (1440,0xfd07883681820b705a8270124040), (1516,0xfd07a83c419a0c105c82d413008703c81c40b0018), (1533,0x2000da06082f016a0b004e026410a018), (1545,0x7d83b01b80db068033411804c), (1630,0x3ec1d80dc068033417409e04e024811804c), (1676,0x1fa0f106e83341820b504c01c4080018), (1687,0x17e07f02000fe07a03c81b807c037), (1693,0x7f03841be0da06b034019a0b004e822010e05e), (1713,0xfb070837c1b40d6068033417e0b0049022010e05e), (1751,0x3f41f00f106e035019a0c1054026010a07d03c81c40c0019), (1830,0xfd07c03c41c20dc06a03341900c104c01e40c0019), (1900,0x17904c01600700270100064010007), (2137,0xf8054026010007903a01a00b003701800a4010007), (2173,0x10007c03801b40c105e02d41600a804e02480e206002c0084032008), (2346,0xbc83e015009804001e40e806802c00e00600290100064010007)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170d02b48280413c609e501f0408ae0082064102eb8179c082e068702c581dfc13fa077d03b382a3c14ee044903ae82bc40ebe022b050042bc6201a0a33832f830121403075f07e741d76140e0d91032f8128204570a77020b81a1c089200cf080b81d140b16077f04fe8062c0082064102eb8177c0efa098503b382a3c1b2a15070a75808ac1402121d0a788197c09420a0d050581d7411be16bd041e821541256159f03b8806d40aca08f08505c1a5425410a0183b382a3c14ee0a3f050581284145e0adb03b28284c2529075d89ee82a3c0082064102c581d9c1b2a00cf080b81d14082e068703bf827f4031614eb0115829dc089205d702f381df4130a099f05ed853c40cbe04a104a4828040eba0ceb012e808842e1a15e10846820dc15ae092b07bd83f3419ae05a5080a428060ee2056508a041d76019e101704c28105c0d0e058b03bf827f40bbe05ed0547801040c82076706ca81d14031614eb011584f740616049904988175c0efa065f0250828642a0e05e704cf80a7c175e02a7015481b94004e0061034e81b7c254603e10232843a426521508824cc4234106e01bb067e83dea045700cf080b81d14082e068702c581dfc13fa018b0020829dc0e26057b095e85c3415ae0fee80c5c177c130a0eff040c82e7c104a01bb097484f7406160c110bf54033e00820a8f02c581a1c14ee04170067826d40eba018b0533840fc22e2040502248267c0efe074503b380c3c0efa09fd011581dec251213dd05008126413a609d7055783bfc1d620b9b0bf582bc40cbe0641015480ad40e260c050b8283a841e0207630b024280614620a3304e882754203e0d5105df828040bce064107f68127a0933018b011584a24207e077b020b81a1c0b16077f04fe801040efa07670202829dc14ce044908b881d74151e1527024c8194c0bce05d7032f830140942075f05c68281c2b8614ea85c6c40ec062e0fce832fc29fc15b60aa10a79818f20933018b0a93840fc045613dd094481dec082e068702c581dfc13fa00410202829dc14ce0449053f81df4019e030f0bb0845c4136a0a9b080482fec29e615090a7480bbc057602130a7584e6c2b86031f024c8094c043e08b9069782212093309b50150812640cbe028f083c8238c117209f784978517a0cbf088b0a22845bc110a15e309dc412661a32028f04178222c288a088504968517a0457041703438162c0316103f03bf827f400820405053b8299c08920a7f03be8033c061e098903a285d8422e2075d0547808ac2e1a0ceb032f82fec13ee05df06dc82e340af2057707f3814e41aa2150b0a93829fc080a0a6704da84f4429e214e9052d829642a6e11a3024c8144c09fa01ff01778084c1a320cf701228090c095615b4868cc41e4107e08b904968517c11c50cf7816c836fc03e604ab0466427de14ce09b5041281fa411be128f0a93853cc29d2150b047f8296c14b2086b09f78468c048a02d900db838820cbf041703438162c0efe09fd03b380104151e0aa102948393c180a04a10a2b820940ebe0a0709c7815a41f9d022b80208062c080a0a77020b81a1c14ce0449053f840fc0ece077f0bb082a3c0b160ad70331808ac148a0aa102948393c0942065304128288414320a0707f7840840b4a0ac70564810dc04fb17190951408ae0082018b0202829dc082e06870533811240cc60ad702de8093c14fe103f03be81d140efe117105478162c17f6063d055782a9c155605d7057382bb40ca6062901ef84a3c0fd206df04fb8453c29e2150b052d816c42a6e161303b481264255604af00d9c1c4c26c9018b83ae8033c136a004102c581a1c14ee041700c581dfc1312030f03be827f4100601b3054d814dc0c820539011582024080e027d0b86818a41eee062101278197c0ef2080507a38202c16bf0f5500f882c6e05de02de813ec26240f7607bd03f881fec0fde0fd7063781e940d0e0a770675815e40ace056d02bb81fcc232607fd0a8b853d40362044900ff8542c2a12020903fb833dc0ff1022b80d9814e40a6e0041054d8105c0d0e058b00c581dfc13fa00cf018781fc40f7a075d04da829dc0ef613dd0a0183d140576022b0b86833ac0542027d02018409c1bba071302b582dac101611930147853d40ff209c38a848112204fb0a770343808ac2e1a0ceb03ae8033c082e058b00c581dfc13fa140300d9814e4136a0f45010484f740a6e0041054d8267c0f7607bd03d2853f418ce07f103fd81fbc1fae0c6f03f98545c2e0a144f05af81b942a720d3907da8359c0ff215950a84837240755022b83ae8033c082e068702c58062c0efe09fd0a01806cc0a7209b507a2809ec041202bb017784f740ef60803002081df4061e099f03fd81fbc0fe207bb03de81e9429fa0c6707ec8240c1fae0c6f053b8093c0b7a0d190389808842a2e17050a2784c9c053e02a105af81b7c139609c3013e82c6c21ae022b085281fd21a3307bb03de81e9429fa0c6703f8829dc25ba040306ee85fb42a660b6b07ed81fe417b3080b014782d3e01f602dc80d9c062c0efe07bb03de81e9429fa0c6703f8801040b160687053b8105c0ca60db90404806cc19d602210b8684b7415ae17ed07f7406ce019e041703438162c0316077f04fe836e41012140309ee8194c0bda05d702f38200c061e098903b381fc40f7a075d04da80104151e0a7705d080ad40576020103ba806cc1636107505ec8346410160b4f031883f9429ea170d0a778406c278a100c868cc202427ba098903f885b94224e08010402811562f2a0dd68229c517c0ff901b383dd81ef40fe207fb03f783f5c18de07a505478162c223207fd0a8c84282031707bb03de81fc40ff607ef07eb831bc0f4a075d0067826d400820a8f02c581a1c14ee041700c582c6c2a720a07068c806cc088a0a5501918259c144e0795031882a841c9e09fd03298202c2b16080904018500c05ee044d022a82794274e07fd06f5807fc2a3213be80d9c1eec0f7a07a50a7e8319c082e040902018101c1ace07f30404826740365) (ReplayFast.packedGroup 3 0x2b831e85c341eda107d0b008279c0d3a0a2f00158252400d60207069c824241e3e0d6706c8c602c11690d6784cf845042e0a0f45041d434e6133e16bd0b828423219fb0a0f03be81d9c151e0a0d0b098128c13ce0adb03b2834dc0c7a1163094a43046157a0a0085fdc1cfc177f0a8305cfc2bb425e9018b820b81a1c0b16077f04fe8033c202e0041053b8062c0ca60a9b029b808ac0e7e0a83057680f8625ea14f504e1408ae0e8a03dd06d98282a0317041703438162c0efe09fd002081df40ece074500678405c151e0a7702f38175c0c82018b01158288c14ca0a61024f812842a461743056d81d941542063d094a82a0c2f2a))
def a2 : List (Nat × Nat) := [(21,0x4001fa0fb07c03c81e20ec07503a01c00da06a034019a0c806082e81600a8050027c13008e04382100f407102e01040700240100064028008), (103,0x3f41e20cd06082d40e2018), (197,0xfd07883341820b805a82480e2041), (217,0x1e20e806383041700b0054821c0e2041), (277,0x7a03c41a80c105e02e016a0b204e02600e2041), (318,0xc605b8298144099047022010e084), (496,0x8003c81b40c105e02e81700b30580270124032), (553,0x2900c804c01a00c20550280060010005), (554,0x1e40f107203781ae0d0067828810e04e), (588,0xf806a02a013008404001e40e806801c00a0040019), (815,0x7d83c81960c105f827012407a), (942,0x3ec1e40ec06e034019a0c105f82f016a0a004902140f404c), (1249,0x2000da06082f01700b70580280138092), (1275,0xa403200d006102a8140092005), (1280,0xf107203501900c506082100e2041), (1285,0xf106a030413809804a82100e2041), (1305,0x7d83c81d80dc06683101820bf04e02480f404c), (1400,0xfd07d83c81d80dc06803341880c105f82480f404c), (1421,0xb083f810007f03d01d80dc05e), (1447,0x17e07f02000fe07a03b01b8082037), (1455,0x7f038010007f03d01d80e206e03081600ae020), (1478,0x1f00e407003501900c505c02d41400990440160088018), (1487,0xfb05d02d8166032), (1503,0x7d82d8166032), (1516,0x2fc0fe04c02000f4079037010406e018), (1533,0x3ec1e20c105b02cc0e2041), (1544,0xf106a032018a0c105282100e2041), (1659,0x2fc0fe07703781ac0d0065023810007f03d01b80c203e), (1662,0xfb07903c41d80da06683101820be05d02b414009f04e021c0e2041), (1676,0x2900fe06a032015008403f01a00c2050), (1692,0x12807c02a01080710208090010004), (1715,0x16009403801a80a803c81c40b80500208090032008), (1736,0x3e01a80c804381e008a042)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e107ec831b42a2a0081029882a6c0a6e08db05a080c8c111e040902018101c107608f100588267404421283087d829841e7615230ac8823d42392134d015384652010300dd001583b94019e004105478162c0d0e0a77020b8194c0f2a02bf052a80ffc080604070447820ec11e2022100e680a54051e08e5047a818b40c6606310a7a8380c1e92075d0a6a8219c24a214eb001f8020417f2127480e6c0374082e0a7703438162c151e0041001581e5414aa0407047880bf40806083b011082674081207b3006781f841142081b07728318c1fb20c6d0a8a853f4088610470a7584bb406c6116107a780734287a08b104728112c2a0e0b2c8221c23c405fa083b011082674019e101706d7802c425da116101b1c1b8400620d6c806ec00ac019e1017002082a3c0b160687053b8105c14d6052d07c68380c1a2e14d5006e84c7c0f2a079f02b18157c1bca14ab0bee853c414ba066503cd858640f320d53024f815442b5a048900c5c285c2dfd00dd802081a1c00560a7705358380c14fe14d5020b8345c165e052d077282a3c0b1605e702eb817a4079a0bdb0a788158c0aca079303ce81d7415e2078307e78121c2e1a0ad7033183fbc0c7a05a50037c2914086d002b80678405c00820a8f02c581a1c14ee041703bf81d9c0efa09fd00c58101c0886002b03298179c0bae006f03bb852ac1afe056306f281dc40a320f0703ba8126c180a04870b8685d0415ae1795031e8290c0aa1006f80c581a1c0efe041702c5800ac0ca603c902368175c0bce04070201827f4019e098503b38405c00820a770058801bc19d602530b8682b5c01ba02210758820ec1aca179507f2820d40313111d041f4037619d6170d02eb8179c133e0a8f02c582094107a08f104da80c3c282608b50bca83f941b2a150707f7853ac0b4a17f68037c033c082e068702c581dfc13fa018b0203802c40056065301e4811b4088603cd05ed810ec080603ff006e801bc06c500b18ae58450411e1006f839e8128c0bda041703438162c0efe09fd006782614133e10170058801bc114a07e7046f820f410aa089301648511c1ef6006b0ac0402c6130a099f00c4820ec21e6088f09ac83cea00df05ed018580a7c0576073d02518175c0bce041703438162c0efe09fd006782614202e00410547826d4300e020103ba802c40c72006f044b84d5411110639839e829dc0ed20a170bca812ac075a17af056d803960e5e12ee8058c1a1c14ee078107ed83f940cda0abf0b86401be136a030b014f80aec130a020104db8267c055211eb015e80a9c056611b9049882ebc2ef213750b8283cec004e0fa9081984fdc12e617cf00588043c01ca006f05e384c9c113a024304534128e14ee0825040882074162a0b8f075984b641052111f040b40d8e0316068703bf8105c0b16002b032980f2408da05ed02038100c019e00dd01b18209426c6030b096c82eb208db0a0d039a8477206c7018b02218105c0056068703bf8162c0ca603cd05ed817b4080e040301ff8033c01ba09fd04c281d9c133e101701b18062429d615cb0187811b409360c0503af8128c1256093108464128e2b9604a3014f81264054e02a909ba85014094f0da70ad14128e11be16bd041e8567c10a9049b82eb8179c00820687053b82b6c0eca0aa107f784a540ad217950b86411b6061e09b5034381dfc082e058b03298175c0bce09fd0067826140ece1017002082a3c14ee156b05008127c180a0a21050c82b6c0eca0aa107f784a540ed2046d0bca85c3409520ac303ba84a8c0402069d05c340d8e130a076704cf82a3c0b16090f05038446426b2049f060881d7c0592030b014f80a9c055202b500138126c221613bd0afd40b2626b2083d0a0483cec1125002b80208062c07fe0bfb02218101c080600cf006e8105c0d0e058b03bf827f40ece0745080b82a3c14ee052d054d819040a72002b0542818e4059209d3050384d6413ce036301ed8276413c6032905178128c0eca1295050b8129c2e1a0ceb0557815a40ade11928557c2614133e0c110012801ac040e049b03988242626da083a8398c0c3c03fd049b84da84db42785036380c58100c019e1017016484d64140e09d30020800ac0c7206330521814e40a6e0a9b02968110c080e03ff006e8105c0d0e058b03bf827f4130a076704cf82a3c14ee09db01b180d9413ca0a2f0ba18128c12a60765094a8285c094e170d0675815a41822049b00138442c2d6e020900a881cc4136a09b3045841cc626b2098500138442c0a6e0731045a83a2c28110731829c814b4133e10090adf823d4111e024506d44126e133e006b010380184155e083c8164c010400560a8503198290c0a720641029b814b4031603ff05fd8110c080e0403006780374082e068702c581dfc13fa0745080b829dc141603db053681b7c29d60731024d8286414220a1304f380b2425550731848882d44121210d5039842d461822156b04c284544136a0b508484c30442ad6098504848009218230f4f0ae5822c21213156b04cf801ac040e0d39048482504197e0d910b8282abe27860d6684f3c29dc0e6a039a8015c01040c820537054d814b4031603ff05fd810ec0886040702018105c0d0e058b03bf827f40ece074500678405c151e0a770a74836fc1416002b01ed82abc154e0aab055681b7c29d612ab05078283409360a2f060883d2c13ce04a30b86834dc0eca160286dfc1d9c0e8a0a8f053b8281c1bba03db04ec8278c1b7d0ddd850381d9c151e0a7704ed827941b7f0a2f02518285415b60db983b284a5200570041054d814dc29d205390320814b4031603ff05fd810ec0886040702018033c01ba041703438162c0efe09fd04c281d14202e0a0b01ed829b40dbe14eb05078126c2ad6002b08a8826d42b960b518187807fc041211910001834e2093706df053682a3c14ee07630a8382d44145e12ab024d82adc19fb048b0afb81dc40a35002b850781b7c0a720537054d814b40efa098505478162c0d0e0a770ab58304419fa12ab055282adc0055) (ReplayFast.packedGroup 3 0xd8e1c1a0831041b80afe040e13e280e6c033c130e09b5006e800ac1dca1017002081a1c14ee0417029882a6c0a6e053905a080c8c081204030203802c4057e025b00ff8081c0592022100e640b2611be083d044983dec126216bd001380044281102bf8203802c40806040904c38105c057e0c31045281f9c104608df03db820f411260f3104ce8240c05920fd90a23831b41ef6006b0a8f856041eb902bf8203802c40806040904c3826d4061201ff010380aec041202a1005a8073625ba07a7041b81f0c1aca0c6d07bd854542d9900b584c3826741262006309ba8009c124600b50bef4020601ba002b07728033c202e00410343829dc082e0c63045081ecc1036))
def a3 : List (Nat × Nat) := [(21,0x7e83c419a0c105a82480e2041), (55,0x3f81b60bf05d02d815c03e), (64,0xfd07a03c419a0c105a82480e2060), (88,0xf807003500b2019), (90,0x25011805b02a013007903b81c40d006102c00e0052019), (110,0x7e83c41c20cd06082d4124071), (114,0x7883a81820ba05602ac0e2041), (196,0x3f81c00a803c81b80c2058027810406e028), (197,0x38419e0c105802bc118088), (230,0xfd078837419a0c105a82480e2061), (351,0x8c838010007d0308154092020), (356,0x8c03e01a80b6054027013007802c00e0040019), (433,0x7003501900a804c02000fa079030816006e0280100064010007), (595,0x9402b81580a803400dc052019), (920,0x16007001c40c205c02c0140082020), (1156,0x2500e005702b01500a20340180070030), (1267,0xf107603041780ad05502300e2041), (1662,0x1f00f107403801a80d0064831018209804401c4090041), (1756,0x7883a81b40ce06583040e2041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8103e28033c01be022103e08274413aa0bc30095826742612101700208162c0d0e041700308458400d602a9010480a7c03b60d5101ff81f2c052a07df0055809fc263e065303f1814e4136a0af28055c1f1401be09d1051b828c40b1607db0298827f4099604ef005581f8a03b707c50110826740b1607590a18827f40fb5012b800b802040f8a099d03e082754019e09d109848405c00820687053b8105c0bbe05ed02f4819040fd207db00dd8088401be012b0b868076c203607ed017980f24053e02a900308355423ce03cd801780732079305df03f480bcc0f8a022104ce81e8c13aa09d1020b80ffc079207cb00e680a3c222a116100188554a03b707e903e08275413a2130900ed8261c16ed01db83f4839340fc501cd85b281f1a02570017004081f14019e05df03f48037c044205e903ed806ec0bae05e704ce81f0413aa09d109848010415ae147b07f283fbc0fda05a5056480bcc0f92118d03e580ffc2e1d0081800b82924148e00410343829dc082e0403004081be40e26072706a88479c294205d701c085c3415ae0663031e402060806001703e082754019e09d10984828d41462101700208162c0d0e0a77020b802041aa203e303a281d6406a203570b3883dc4294209fd032981f1c0fc60967051381f6c0a7209b500da804ac2e1a1095056b8198c19e20ac907e681fb41cca155f01038386429ae07e88095c1f8c036a07c106758409c0af207ed03f483b8401bb02bb0aaf40206002e09d504e881f0400820a8f02c58179c0bd206410040815ec0ad60fed07f782b6c180a158b03b38288c1ee1008182eb8179c0806001705248291c0f8200410343829dc2e1a0ad707f283fbc0c7a0ac903be80e14144e0f70800bc0104151e058b0343829dc082e002b0772802040bce064503208005c08060a55019181c8c271e056b0bf64005e019e008102ef803740bd200b102f68175c0bce002b07728405c0d0e0a77020b8073402561135000b8076c079a09b5018480c940f4e082f0a8a8127c19d6170d07f285e54107e0f5b08dc4127e0932029f082d8112e054e0e0c8192c2674064903cd889a81ecc11b6083b044785454133a0221079d8546c269a006b0a8f856941a5901db800b8033c202e01cd0095844d4010205df006e817a4016200410320819140bda05e7001583b940b160687053b8105c12ce095f04b28261c088a0e0303d9820ec111e03cd0a6a829fc04420bdb087d829140c62138f021b8472411ea05a5085980a3c2e1a151b08b0815a412360f1704584005e01ba002b07728033c0912098700678405c039a012b089a802040bda05df006e817a4016203630110800ac1dca0489018480a7c056a02a901538267412620baf04da84b6c0082064105478162c0d0e0a77020b8112c14aa03c901e683ea4004e0c6d00ed840d41106089b05fa84b4c008a0017094c85654113e14eb023084ad203b700cf01b1824c4010205df006e817a40162101700e6804ac226a05ed0110800ac1dca0489018480a7c054e002704da80aec0402097b04ce82ebc12460fa9063684b6c269a0417053b81a1c0b160a8f00208190408960a5501e6840cc267a01db00e780aa4131a064502f383f64178e090304b683cc409360e0305ed853c4282e0bf50aca810bc2a16042d063082a84271e1355025081694270e0a1902554126e14460c130a7a4122618c608a1040d81f842059012b80e68033c010205df006e817a4016200410320817b400560ee5080b82a3c0b160687053b8105c07fe11cd07c48345c084e0a5501918472412ce0a2304c982a842b16012b096d80d8c12620221006f82ebc053e02a700128009c1246044b0226c43cc22a1044b80eb84cf206c712dd03e1831b20257012b04d78177c0bd200b102f680c940f4e083b041b8545403ae01ff05aa8000c211a137f09c881134272e08308192c17b40bbe093101108037c175e0ba1015380aa4206600250acb8009a039b00cf00408177c01ba05e90058801040c8205ed001583b94151e058b0343829dc082e0c31045281f9c104607b7041e823c411be0f3104ce826d4130e090307ec831b4039a03ff08e683e24084e0a55047f8535410d601d70aaf809140432020d06c685e042a3501cd80408177c0fce08a50411800ac1dca0c3107988240c1fb20c6d00678037411e20987041e824c40bd200b10020819040bae05e7080b81a1c14ee041704498032c039a0025016482994064a0bda80e6c20f4019608f104c3826d4133a006b01038122419d6025b0b86808041fca1795047f807cc11a50081806e800ac1dca00cf080b80104151e058b0343829dc082e008100e68194c0f2a0a5501ff810240806040701b18224c08960f4f00e38572c036a08b506c9844dc2a0e13ea8225c1f9c114a0823061883cc412060fd90636820f41262099d02c58194c0606079504c382a3c0896006b010384d0c11be10470a758122419d614130bb7822d408ba152b046985ccc11d10489841e81edc2b4a151f07ae4112e107a093104ce81edc130e0025001382f5c0d2e001104748546c122e0f7b046f83c44089608b506048088c088701510bda40d8e082e0a7703438162c151e0041001580204039a065303ca82954080e0403020480ffc060600cf04c3826d401ba101700e280d8c044217bf0221802ac223210490243c22b42c8210408221c081c054e00b58af6807fa0157022100e280c0c130e09b5005580b1c03fe02bb0104802d4054100ab84c38071412620025034b8009c0442099d018181d64053e0baf01548018426ea06e10a2280f6c01560bbe81b1c0204019e01c5020b829dc0d0e058b054780104005601cd032981e5414aa040702018102407fe030304c3826d401ba0ee5080b84b740f4e07c306b2831b42a2a036304828243c291e14ff041b8110c004a0bd7034b820e41e22044b04188087c28ce1653014f8084c08db02c700ff4110e060609b5010380a9c03fe02c7014f80a8c19d6021f0833854ac1061036380e28261c211a137f088c8412406c5) (ReplayFast.packedGroup 2 0xcf080b8005c0f8209d104ea84c24010207c504ce804ac0156004103f48101c1aa2074503ac8034c1c460f8d04fe8194c0fc6096703ed814e4136a01b5078e801ac040e0061012d807fa00830417053b8005c010207c50095802ac01be004100edc101c0eaa0d50806fc0c2405fa131f03f1402ae13aa09d1051a828c41aaa03cd01ed40106002e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7cb0040815e406ae0f770a67818a2010307bd006181f240f8209d504e884c240fd207a303e28558c2486006b0aa982f5c2ef607df072081f4200830687053b8105c0b16) (ReplayFast.packedGroup 0 0x40c0f8c007a07c1012d8095404c202f703f684734085e))))
def a4 : List (Nat × Nat) := [(11,0x3f41e20cd06082d4124071), (32,0x1fa0f1066830416a071), (64,0x4001fa0f907a03c41a00c105f82f01700b505902c013009404982040f0071030810007c035), (90,0x2f016007e83e01c008003e81e40d006102c0140070020), (110,0xbc83800fe06102e01600a0020), (230,0x3f419a0bc058029012602c), (237,0xf907a03c41820bc05a824c0f2071), (402,0xad00fd07a82d415009804001e40e205802800a4040019), (433,0x2b482a0124028), (545,0x12906402a013006803081240700300148064010005), (549,0x17904c01e40b00370100064010007), (550,0x3801a80a2030006402a006), (566,0x2c00fd07002000fa07503081600a0020), (579,0x1a80c8054026010a07903881a00b005402800a4040019), (580,0x5690700288124060), (589,0x1f60ec06e034019a0c105d028412404c), (591,0x3e01a80a804c02000f207403401600700370140080032008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b01eb80f1c19160c3f00428023c010e0ca706514021619360ca90656802141945008b8061802641952008b06568024c010a05008045c30dc18720c3d06508326c011604a2804cc023c0132008706538140618f60ca3061f830ea01870c3701e28322c187e0c9b00618329c195a0c9d004c8310401ab0c8d063d4030e01a600d5006185cac1ee6082e8048c30dc18720c3d012e8097c0122009f004e8025c01120c7501e68316c18aa0cb7062783124195a0ca1064d80f1c09470c3f061d831ea079b0253012b80f3208a304cb050d829dc007a0745006f8076c14460f63051681a1c04b60c2f012e8094c04ae025f020b80f3c077a0451004f80274012e0089063a831ec09460c3a8228c037c080e00e701e780f2c081203ff0265829ac14460a77001e81d1403b60ceb012a8097c202e0041003c814c41a220e570110820dc08a208330a08820ea09970a77001e81d1401be01db0619833ac04aa075903438096c185e025d01298095c04be101700208105c1f1a0445068b8380c01ce040901e580f3c077a14d505498132c00f2090f0280816dc0cb206630298808841066137f041583594107e0e0d04a380a3c017e0e73066b414c6107a08930ba5850720a030c350647830fc09de0c410648831e40142008b004c831d419460ca906428140209df04ef004d8021c18ea0ca50642831140a030c5b062483154196e0c4e8277c327418be0c87062e8315c19720c510625832ac19520ca5062480234189e0c75065b8321418b60c548265c027c013a00970044831d418f20c890251c30fc19460ca906248313c196e0c55062d80f36190a05b70640409560e8a0ee503ac800f40d0e0a77020b816340e6615b7032982a6c064603cb08d683bac26e60e030396854b203b70ee505138541c1f1a00e78073803d6043e17ac8073c20c4044208b4803cc1a1c00820ceb012f8095c01be01db03a283b94007a14eb080b8095404420223003c80004000e16bd085c83ffc080e0eca803cc0104007a101703a283b9401be068706758097c04ae01db012a8088c044214eb04888096c04ba0a77020b8009400d6007501038019c079a07ab04628424c115207d304248101c1eee0e2307c683b2c21820b0505c5822fc11820a1b045e8335c01ce00f5003c838fc040210f70a5d8339a079b101703438010419d6025f012b8037c03b600250103800f40e8a0ee5012a8088c0442025b012e829dc082e03cd0b5e842e4080e0e23076584bb42222108a81e6c405c0d0e004106758097c04ae00df00ed80094040e003d03a283b9404aa02230110853ac0eb2025b012e829dc082e10c1065f84d240e8e0309045a822b4080e0f77071183e34115e08b1053282984200a0f5501e4c550c11710309853b82a4c2bee048f02458117405e608df046c8232c080e0e230b128236a05e705030280823c411d20e3f04694095629d6025b06758423410660001086080094197e0207008f81d1c024a0831041b82a4c2aaa048b0864820e40a0208350b12820ea03b70409006980354011e00930846820cc1056083d0b4a8528c106e011f0765820c201bf0745077281d6404b6025d012f833ac202e003d002081a1c14ee04170201853dc0df2167107b884fd42a6614a101c182dac165615310bf6828b414ca0a610a6a80d6419e214eb0ba184d940cae074f006f8076c03fe0207010580954004a146100478221c1b560844812ac2444000200990800836ac2f9d01db84788223c1eee06290061823940ea600aa806fc096c04ba0ceb010f803542176000108608520c004a074701038123c03fe08b0801ec01040d0e0a77020b81f0414620a3504e8827540f4607d504d7800f403b600df03a2840fc0f7a130905e180954130e0751018480bcc08060f7101f185284144e0a2d01ac80d4406ae14d503e382664128e03cd03e583e1c084e07ed03e4809142916118b03ec81f7c07920ceb010f81f4408b211970afb40f26046a099901848261c01aa09af01e483aec004a02bd005080a7a079b00d505e181d14207e07430bf880f241c1a002500008554a07930999003a80a9c1b5602fd804d80a7a05e700df03a2840fc0f7a003d020b8076c04aa0987006a81f0413a209d505e184c24008207d504d781e8c0f8a099d011080bcc0f96003f079d800cc2aa502f3801e81f140442099d006f81d14207e07bd020b8076c04aa0987006a81f0413a209d505e184c240f460a35051881a1c14ee03ff07c583e24084e03e303f6853540f9216bb01228490c00c215530035839f204ab0745081f81ef401aa07c104e882754178613090524828ec0f7e0a4703e68290420f6004103ea81a1c14ee041703f1829ac2ce20d17070181f140f9614d504ce808842a9602a900a885cf40fda0081070081f7c0f9202950095c0054240100df820b800f403b6004103ea826bc13aa09d1051a828c40f820687053b8354407b603ff020281024080607cb03de81f1426120bc304ce808841aaa0061003580aa402a2173d03f6800fc0fc60a6b004081f7c19f20295000a8380c1c0214d5090081f22010307e30b6583d340fb60be303e8400fe0f8a07c104ea827440f7a130904ce8088400c202a90b9e81fb40412006b03d18261c06120bd705bb85d2c004a116103ef8554c00060297080781f6c09e21038801ec01040faa09af04ea82744146a0a310343829dc082e07e902038354407c6074503ac800f4207e0e2307c6852840f7a07e304b38289c29aa0081006f804ac1eee0621031481f7c038e0753001f81f2c1f16042703f681f241eaa01f1075182bea025707c504ce81f8c19d605c302bb85d440ca607d1010482e7428a9003f83de81f1401a6099d03e08275413a2130903f1829dc03520bd706e9801ac040e07d9003383d540dc6003f03f682ffc0f9100df83e08275413a207bd098481fa40af20e39037c80e141eee062900e3833c40fbe075301f681f2c018600ab800a82faa0103041703f48101c0d0e0d5103a28528429aa0a77071181f8c1c16103f051a828c40101) (ReplayFast.packedGroup 3 0x8d864f8329418920cb1064b8325412d6098f0627832cc134609bf049d82684138e0cbb04dd8365a003b0c7b00008001c003a0c7d052c84a6c253a155507ff4022e0eb2025b06178097404a6025f052d8021409de0c410646831ec003a0c7d04f584a72010b0a5b02db80ea40cb20a7f0331810da00f30ceb012a81d1404ae025303438096c185e0c5f00438317418ae025d012f800f414ee0417006f8076c09960a1b0511828b41ec604510a508024400f2008506248313c196e0c55062d80f3418ea0095004d8023401420cb906288312c195e008b064e830fc18820ca301e380f1401a9008b861b830ec191609e1063d4021e190605b7064340216186e))
def a5 : List (Nat × Nat) := [(14,0x1890b541d00d006482fc16c0a204c025012408802400d4042019), (30,0x3f41e80f106082d4126071), (31,0x7c02a013009303c81c40c205802800e006e024), (60,0x7e83d01e20c105a81c40d205801a8080032008), (64,0xa404001fe0fd06b8280126068030016009a008), (66,0x8003f41e80f107782fc1780b604781f00e203e), (67,0x98449907881c40dc06c), (69,0xb542000fd07a03c41a00bf05e02d816a0b2058029013009404781c40d203e01a8090042019), (70,0x4342050f887723901b28cf41a40d006503101640b005502980e406902800c003c01c), (85,0x5b02600ec05802b80f80700370130080032008), (115,0xf806402a00e2069), (122,0xf805401c40d2049), (149,0x5b02a00ec06802b80f807003701780a4032008), (237,0x1fa0c105a82c015009204481c40d2040), (298,0xfd07a03c41d00c105a82b40e2035), (377,0x2c00d906b035419c0c904001e00b0020), (382,0x2f00f805a82000f206802c00f4070035), (388,0x2c00f107403241880c105e02d411008704001e00b00540240100040019), (484,0x7e83d01b80c806082f013c09c04901f80f8048), (486,0x4c024b83c40e2069), (631,0x4ea1b283d01dc0d005e02d41640b0037014006a030), (664,0xf805b02a013008503c01600700300120080032008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65280c9c026c13160009000e8097404a6025f06758405c007a00410343829dc082e0b9b0222811242ec2077f036f80f7c07b2069500c983d64030203e701f28039c107a08c5045281f9c186215070bbc83cc42016019480c9c0074082e06df01ec81a5407be073f03bf8002404ba025f06758405c0082068700a082fec0c5215b7041e823141126121d042a8012c2ef209470018802fc19ae16bd005e824742839009b80048007419d61017001e801040d0e0a77020b8026c1066083d020383ddc0c42062907c6811241072077f00c0820bc028200c7000a836cc07ba108d034a8250c01060f1f041b8047c0a060830804dc0024003a025d01298097c19d61017001e801040d0e0a77020b8088c01be009b01ff83cac1a2e0f0507ac82e6c0892077f00c08039c118a08a503f38208c0f6e0c31047f821ac1526150707988240c1fb20c6d00c980f9c07ca01950013806642d7a151b0aed8004c033715f70474406660fce08a50411830c41e62090307ec831b42a0e07b704828243c128600830a7f8237c255a0b3f0aaa8234c08ce08e900fc83cd2032b086b03db801fc1b7a14ff0a8d84ab4128617f480c9c2e6c01ce150701118097419d60db301ee853ac0116069504a18020c2ef208df07dc8432411a50181820b80ffc1736068703148535c07d205fd01ee83fdc1c9e065300bdc293c2a1100df82048035c0889009b811180024003a0ceb080b801040d0e0a77020b8026c110e089304428101c0c520f8d0765811241116014106d98020c2889009b811180024003a025b012f833ac202e003d002081a1c14ee0417004d81dfc01be0407031481124028203dd01ef81a542ef20113003583ce41b66017100bd8577404560a3d051f8293c26ba15bb03be819840b02063c80bdc101c0d0e0629031083ddc0082018100bd822a41d9608bc80bdc250c02f50181885c83b2c2115017b83bc829dc082e06870203811240efe1017048783a042b6211c70211805c40c120aa3055484aac0b1a0f810adb405c6154e0ae700b5c56dc255501418574843a201bf077f01118096c04ba0257012f833ac0d0e0a77007382094118a08a503f38208c0f6e0c31029882a4c2a0e14fd0798853ac0116090304a18020c11be10c908668555411a60a2f0474833e4002a007500b38081c2d5a02f307648122c0ee6075f0329816342d51009b81118096c04ba0253012b8097c19d61017002081a1c14ee041707728076c1f1a0e030073823140a6214d50549853ac0116094300418237c219215550469823a4002a002701708059c040e0cd707dc80c2410d6114307a48059411fe017106db4020e12860003009283a0200130253012f8405c007a00410343829dc082e096704ad83824130a098707b883e34088a0d17070183b9401ce04090a6a82a4c012210a70049800240136083d045281f9c10460c31044983cc412060fd906368037c014208e9000a8020c120a0ed50b5e80a64012e08fe8041c1edc283a00830a8d4037e107a096708738108c2cee00d586fa821aa0137098504b383dc414ee0f8d00738261c012210a7004981a1c1c0614d5020b8111408120ee5068b825fc1302004107048256c04b6025d01298095c0442080d06b28026c12da10e7021184de42cee082d00ea80a3c1bf602e5017485b24167600c3809284dfa0137098503438105c14ee09670222808841aca0f7107c68039c130e009108538024c15260e030a6a810241a2e004107048256c04b6025d01298095c202e00a1041c8419c002a00c3006a8243c01070003076d40026130a096707b8829dc1f1a00e704c380244214e0093054981a1c1c0614d5020b811140812003d00ed83b941a2e097f04c0801041c12095704ad8007404b6025d01298095c04be0ceb080b8262c00120a7b00508026c044207a701b18359410721067000a85574018600d504828243c122e091b0a7f833cc1a5612ad005f8059c02f60835005d85a8401061378806ac0d8c0f4e14d504b3842342a3600970023859dc105a042d0a8785ce425ae0dff017585aac106900c387a985d5c0562016b0151805fc03020b3a804dc262c01ce098700488429c012609850772820f4114a07e70618823a400960f3108058026a01430a930343813dc2956009f8b748543a0137089303db85354130e098504ab8256c12ce0417000a8026c1a5609170b5e8546c139e00970b3b80a642c7e11d705898381c0a8e016b0b358158c024e0d04804bc309c012b04310b9c4002614ee0e030a6a81114081200e707728345c04a6025f06758025c107a089301118012c012a08e9000a8026c1a560009048b80f6c06ca16bc804dc224c00fe00bf005c80a6411fe0e01004cc01ec10d500978a6a8102401ce025b012e8095c19d60221010f81e9c06c60d65004a820e420ce00150aae8025c07b60009069585d5c02ce019b015380a8c1b32019500c9824940282105b0a7f820d419e612ac804bc0d9406c2008b001bc00dc10550095854985924012a14eb01b280f6a012b0a930afb859242db1009389098237a012311ef04784023e058202c70638819241931008b886285af20113045708cc401e613de10cd08ae400760d0e025b06178097404be0ceb080b800f414ee041703a283b9400f2096704ad8255c1ee20f8d02228345c1c0601db007380f3c077a0a9303a580234003a008b004f8025c01120c7501e68316c18aa0cb7061d8313c187e0c4906548328a011b0c2d050c831ca0117074504b383dc414ee0f8d007381d2c15260687070185354082e044501de80f3c0796003d00ed8345c12fe098104ad833ac04aa0ee503ac8095c04a6025b06178317c010e0c5d062b8097404be101700208022c145e001d064683104193a04ef0621816dc188e06590329831340eae0a7f056b8198c15360a5108cd832d42cee150b031e84bec29e20c530979826f415560ae7057585d6418b212a702d88123c2bee0c7f02528023401360c75063b80f3422d20c9300cc823a2011b0c41064e832e418a20c4b0655802341951) (ReplayFast.packedGroup 3 0x19b8a8382a4c07fe089303db80104118a0409012e833ac29aa007f03a0802f4002200150a8d823a42d221555046f40666004a0027048b85b1a00ff043b0a6a8101c0fce003d04528262c104a0c3107988240c1fb20c6d041e8088c01ce1507054980ffc112607b70020823140812025d012f833ac0d0e0a77020b802fc00fe0f49047f80654128e0031066b85af42a360953073985d640532019a80cac1a1c14ee143909b9816341c55007f80b3801fc18620f310481820f40096022303db81f9c114a08c50073827041316025d01298095c04be0ceb043585e0417f214ff0a8d8345411a6091b00188432402c2143900498163403ce))
def a6 : List (Nat × Nat) := [(4,0x3f41e80f106082d40e206902c0084032008), (14,0x3f41e80f106082d40e206902c00d4032008), (27,0x1580a805280a004a005), (60,0x1d00e4068033019208f044021c108048), (63,0x4641fa0f4078830417e0b905a82a01480a003e01e00e206901a0094040008), (65,0x26010805802a81340700240100064010005), (68,0x3f41e20ed06c832418a084), (69,0x1f00a804201c40d2004), (70,0x2d40440038018008), (71,0x260917086610007e82000fa075), (72,0x1f00e005401c40d2060), (73,0x1f00d405401c40d2054), (74,0x1fe0fd07083681820bf05d02d4140085), (75,0x3fc1fa0e1068030417e0ba05a828010a060), (76,0x12e07c02b80f006e01f00c004c00e), (77,0x1fa0f4078830416a0a805001e00e206902c0090032008), (79,0x2000fd07083741b00d706802e8124060), (80,0x1fa0f1070835c1920c105d0280124060), (97,0x1500550268114050006), (106,0x3e015c0a803f81e00dc03801b80a4048021), (111,0x10006082f016a0b005000e4052019), (160,0x7b83c41820bf05b02cc0e2041), (181,0x8003f41f40f4078839016a0a805282100f8024), (184,0x8003f41ee0f407983c416a0a805282100f8024), (189,0x3741b40c105f82dc12a092), (192,0xfd07c83d01e20e806082fc16e0b504901f00f0034), (201,0x1fa0f407883041700b505402800f00710348160032008), (202,0x1bb81fa0f1074030417e0b905a82bc14802c), (204,0x15a023009802c00e006e0250100064014008), (205,0x5680a604d82320fd07c03d01e20c906082fc1720b505982a01480a205002480f007103481200680260128080032008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9670535809461c8e08f080cac0104118a09af040480944032a0967053580b2411e203030802406560efe0041046281a1c14ee041700ca8380a04a3053302978237c05d208f080cac20f4133a025104358065429e608ff0179c09142595019584048149c0a4a01948128c2024085a04230a8e8543c0a4e019584788261c0591004580b28101c104a003d00e58541c037a000903f38229410460c3107988240c1fb20c6d002082314135e040504048100c107a093104ce80ffc112607b7020481a1c14ee041700308018c17ea151f0ad2836c4008a086b0bbf850e429fe151b02c6844341422003304a18246c1dd611ad0504809440efe0e030a8e80654085a056f02b485d0c0cb601e902938149416ce08df04788085405d3098709a1409460b1a0a93001e81a1c14ee04170adb8194c259e0a9b02168547407560bfb02de80f6c141604bf025d8122a02cb01cb00048101c0fce003d04528208c104a0c3107988240c1fb20c6d0202820240806083d04988267407fe089303db810240d0e041703b181e3c02ca0bf50a8f8569410d6143902c6856dc221a065308d682a6c1412151c80b2c0104080e08c5020b800f4080a0409020180ffc1126000900de8072c02ca08df008e81e3c0ec60a9303f38229410460825061883cc412060fd90636826bc107a099d03db820240d0e0a770035805a42da2096704ad8255c130e0e03047880b840ca6052f0292834142a3a14f30128821ac1b5208fe8170c23c41012093103438105c0b1a14ad042a8158c295606570a78823a425fa0015076e85af202cb078f03b182a4c0fce08a504118209418620f31048183f6418da08c504d782024107a093104ce81edc0d0e02e104788261c1e76159d0a8d8250c023e014d0174801ac02d2020905c082f5c12a608e901758194c0b1e05b700b284cb40f120f9b046940bae135e0be7080280964215d02e983f38229410460825061883cc412060fd90636820f4126207b7034382fd42a3e15a50435850e40b1a110d08d6828242a9902e183c68429a039701bd00048101c0fce003d04528208c104a0c3107988240c1fb20c6d002082314135e0403041e8267407fe089303db8101410120409045a8072c11be02e50170823c205cb093104c383cec2b3a17b50a8d40b860a560a950535822d40fce08a504118209418620f31048183f6418da0809041e824c40f6e0687053b8105c269614ab047480054058e00610ad2836c42872151b02c684c142b06065b0a788536a058f006b00a885dcc004d01cb8203822d4037a000903f3800f4114a08230412830c41e62090307ec831b4008208c504d78101410120403041e824c4133a03ff044981edc08120687053b8105c2c76011d00b6805442b3a0bf50ad28259c12b6098504c3821ac28720e030b42823c40b1a15b7053f810b42da901bd82028101c101201bd045a807041e9e01b900e582a5405830bc1046f406f600120041020382314135e040504048100c107a093101ff8224c104a0409001e81a1c082e0a930a83806f40a0a01d5047883d3c130e01a900da8066c11d205c302de815bc0ad2015b0181808bc03be02550469809741b26065b0a7585af42036046104a1859d411fe0161010a83a7204bb07b7047880c0c107a00410462808bc135e07e704528208c104a0c3107988240c1fb20c6d0b3c821ac03be077f04ce81a1c14ee04170293814cc2a16151d050d853d4075603ad037480e4400c61303010483a7411fd02558462823c403be022f0181823a4104a150704d781e5c1a3a07850227853ac2d7a0a1304a185f5c27de016100edc085424b1015b82b4815bc0b7a05c30478820942a0e0a9303f38229410460c3107988240c1fb20c6d0462826bc0ca6065905f38149c0a66101b0ba18076c142a045902a6812a409620adb00ad84a5a03b708f1047f80bdc130e083d0498826740f6e08d3012183a7403e602ef010b80824298a006306d88551c0dce04610693407561526068702958429c0f3e01c103298170c032501bd84128541c152607e704528208c18620f31048183f6418da083d0498826740d0e08df0ae5802c4037a01a300dc84cac1dda0be90535823a40a4a054102a1814fc242e08ff04698090c03aa05c302b785d0c0cb2077f09658547404d60bf50435407560f6e083d0412812342c9216b30bc440026080e07e7001e8229410460825061883cc412060fd9063680104118a09af0202820240806083d049880ffc112607b70343833ac04a600e7011182a4c2a0e000900cd829ac0a1a019300498572c03460561047485d9c0a7e164908908234c29fe0043000883b4a0327019b04128541c2aaa019308534066e104a15070058823c42aaa019380d4823a2001304070412800f4080600e70a8382a4c107a0223012d833ac080a0809049880ffc11260041046281024082e000900258026e14d60a650530823c400fe0207016482f5c2aaa08e8803fc23c4104a150704d7807fc172a01d705ce8237c2a861555047f83d5411d1004b80048007404ba025f080b800f400820687053b8105c0136098b00c980ffc08120407007382094107a08c5045281f9c0f6e0c3104498541c1e62090307ec831b40332004b00ea8380c00fe16bd01b28066c07b5007f80b38101c01ce0a93002082314107a025d012b8246c1226003500b0801fc03ca01df046f8353411e101d580b381f9c007a08a504c58209418620f31048183f6418da004104628097404ae025f0343829dc082e077f036f80f6c0336091b0489800c402c2143903b982d82033707b70b5e8546c13ba177f0bcf83e1200970167020381f9c007a08a504c58209418620f31048183f6418da083d00258088c01ce1507054981edc008208c501ff8097404be0ceb0343829dc082e019b022381dfc17f60657032c856dc0ee605b7042a8573c128e003103af8335c2d7a151b02478254c139e094b099080eac10d5019b81dd8059c017e040703f3800f4114a098b0412830c41e62090307ec831b4107a004b01118066c01cd) (ReplayFast.packedGroup 2 0x83d04988224c0d0e0a77020b829ac0a56052f016482614130e0e030a8e8535414fe14f304358028411fe1755047440656008a026b0104805a400d601cb0549806f400120041020382314135e040504048100c081203ff001e81a1c14ee041703bf806540cb602e9070180c240f3e056306a6853c411be12fd0b4885af2061308f104c38391a05d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8c504d78101410120403041e824c4133a03ff044981edc08120687020b806540ca606590174823c4130e0b9d00ff83cec004a02590a8d80e4612320ef88174c2a6c1012) (ReplayFast.packedGroup 0 0xcac31b40082))))
def a7 : List (Nat × Nat) := [(4,0xfd07a03c41820b905a81e00e2069), (34,0x12807e83d01e20c105c82d40f0071), (37,0xfd07a03c41820b505402800f00710348160032008), (63,0xb003f41f00f407403801a00c906082f013c09c04902000f007102c0134090020), (77,0x1fa0f807a03a01a00c906082f016c0a8051028413009204402000f007102c013409003801b8080032008), (173,0x10007e83e01e80f107483801ae0d506603241780a804901f00f007103400e006e019), (178,0xfd07a03c41820b905a81e00e2049), (201,0x7e83e01d00d5068032418209203c0164090019), (202,0x16482c014c08c03f41f00f407883b01920c105c82d412407803881a00b0012), (205,0x1f00e8070034019209203c0164090019), (222,0xfd07a03c41820b905a81e00e2059), (229,0xfd07a03c41900c105c82d40f0071), (234,0x1fa0f807a03c41c20d5064830417809203c01c40b2019), (237,0xa6838010007d030817809a020), (296,0x16007c03800fa078038816009a020), (298,0xfd07c03c41dc0e006c035419e0cc06482480fa0780388158090020), (302,0x1fa0f807883b81cc0e407003741ae0d506082d415009203e81e00e206802780e0040008), (352,0xfd07c03841b00d006081e00c0054), (355,0xad012906402600d005802b813409203800c8058014008), (368,0x14c07e83e01e80f107683401820bf05a828013009203e01e00c005802a814009a04401c00dc05200c), (370,0xad00c805402600d006102c012407003701800a403200a), (373,0x2c014c07e83c41ba0d506601c40c20580268124040005), (377,0xb801fc0fa071034013406002f), (388,0x16007c03800fa078038816009a019), (456,0xa603300d805c028013402a005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e7001e8229410460825061883cc412060fd9063681edc2a3609430a7f85074009614f7020b829dc0d0e00090404801142a2a09af03bf81d140e26004f002e82d2c2a66038309b282154112603590bc1808d4018e008307408237c000a176f01ee81d8c17560bfb003dc14d40cad005d802581c4c0efe099f000e80104118a07e7001e8229410460825061883cc412060fd9063681edc2a3609430a7f8507429ee08090a8a826bc00120687020b8170c0af60653045a81dcc023e0bab011a850e41c3e01268027c209415260a8902e58589c11a6152f084b821aa003b07e7001e8229410460825061883cc412060fd9063681edc2a3614ff0a0e8012c29ee0417053b81a1c00120809002285454008208c504d7833ac04b6004f059585fb416960b6b0a9980e0c26ca152f067882154112603590435800740efe00f700638020c11be005d0224801ec2ab60a89054a8600200f7153f097d83f6c2295005d846282094145a0a6b0532829842f0608f10ba18195c0cb20be708028014e042a1572800ec00f40fce08a504118209418620f31048183f6418da07b70a7f8002400960ceb04048545429ee141d0a8d8013c2a5e086b053b80e0c06b21533044982cac19e209ed09b282d2c003a025f00208231412860417034380114135e0445059e85284145a0a650530823c429aa17830b1b860042ab20a7b01ee800142df1004f86758105c14ee0687040480114008208c503898017400b2022302228020c116a0a2d046f85fcc08ca0b3e8025c105c14ee0687000482024008a07b703f3800f4114a08230412830c41e62090307ec831b42a2a00410462820f4133a004b006b8034c019600df059e8528411260a1b05118289c145a0a650530823c429aa042b02138542411fe086b017b80914013a0ceb00738088c00a6004f003f808342f02007b05fc8507429fe151b04aa8234c2192045d0049845ec00060cc0804ec21ac048a08f1017b826740f6e08090a8a826bc013a014d0bc08083404da0cdf0aaf8057c04d1014d84358091411e202f704ce81edc2a2a09af0a7f8546c12861325066e8522c00f60f550469834f41cde08e8804ec1edc10121515061883cc4120609af04aa8252c12a2141d0a7f8546c11a60077004e80f74000a12a10293804fc08ba0de102db816f40ca6078f059f404fe116a011f06fb4027611e203e501f3839bc255a12a30474822d4299a1388803bc00c4006a01948025c20f4133a0417053b81a1c00120809002281edc0fce003d04528208c104a0c3107988240c1fb20c6d0a8a80104118a09af003b8012c029a006b00308018c027e0cd7048f8546c00660031001a850e40b1a11ad01ef8112407ce009c809fc20f400c2091304a385af42d6e177e804ec0104118a09af03f3800f4114a08230412830c41e62090307ec831b40f6e08090a8a8012c082e0a77034380024008a083d04ce85674029a006b018480184013a00630103801dc12a6091f0a0e853fc2a3601650018800d4027e143901ec84a84149a11dc8184c20f4133a07b7045a80966028a15bd00a140536082e0a770343800241012004503f3800f4114a08230412830c41e62090307ec831b4107a099d03db8012c2b3a00770a8a80104118a09af00128009c2b320209012c824141286016507bd80014000214ff05c08237c07ba033d04a9804fc028608b4809fc1edc0fce003d04528208c104a0c3107988240c1fb20c6d0a8a80104118a09af000481a1c082e1507009f8053414d617e90170c14ac2b55014d820b829dc0d0e0009002280104118a09af001e80c24075a02e0809fc1a1c14ee076300a683e24027e03bb81f284a8a075b08f104128170c0ade05690329819641fb60be701d4c557c11fd02e18478820942a0e0a930343829dc2aaa10c904748234c2c620f5507c5823fa04b3083d061883cc4120607b70b5e8546c2c9a094708e9850e2013b0917004e85af4065214188025c01dc107a099d020b829dc0d0e00090404801140f6e07e7001e8229410460825061883cc412060fd9063685454008208c506758095c04b600e701118007400960a930a838286c14460a6b05328298400fe0207010a80824004a025900338245c2d7a15db019484e4a04b307b703f38229410460825061883cc412060fd90636820242a2a00270012823c42a0e0a930462826bc1a7a09230a7f8546c2ad2094307bd82464000a0e67046f8587c02c2177d023282e7403970ff70329406f62a2a0207001380824016f00b7004dc066400cd0077841e8105c14ee0687000482024008a07b703f3800f4114a08230412830c41e62090307ec831b42a2a004104628224c00ee0ceb012d8039c0446004b05498541c013500778449820f4133a0417053b81a1c00120809002281edc0fce003d04528208c104a0c3107988240c1fb20c6d0a8a80104118a0f3b0a0e8546c1286016509f9801dc088a0b3d0a508288c14ca08f100de801ac02d20025017480b2417ae161f0002823a407ba0a7b0a7a8149c161a04f10a43406f62a3e15a500cac443428710165848d824642f6500778020823140fce003d04528208c104a0c3107988240c1fb20c6d03db820f4112608090a8a82674082e0a77034380024008a0f3b0a8d8250c283a14fd04d78049c10aa15a50035805a400ee13f70b544049e0e8a077f000481a1c082e15b705fd80f7407be06950b1e4011612ce0985022240026007a00410343829dc07fe040502048100c080e08090412820f4118a08a503f38208c0f6e0c31044982674135e0f31048183f6418da000900de8072c1526150700b28011400d6016900ca816340b86085504a38096411e210a705358237c05d2095704c28380c024e168501704049e152607b7041e8049c024a15f7024785af42a3608e904e780044027a12468174c24c41e760f7b0a8d40966104a1507054982024107a093104c382f5c1e7608e90a0e85554233215f680cac01140412016900358072c037a0009020381f9c007a08a504118209418620f31048183f640329) (ReplayFast.packedGroup 2 0xe5d0232836ac097600d38ba1852da00ff0729034381bd414f614f5097a8149c00bb0aed032b4013e29aa08f104a18209429ee07b703f38229410460c3107988240c1fb20c6d040485454135e0a7701c282d2c2a66038309b2854bc19e2085501ac85e0c20aa086b0c00858dc046a15590212829ec11fe0ebb0662836742cc10005800e80104118a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14a1050d828b414ca0a610027801dc0e5206f904ce8250c29ee0809002285454135e089300658020c11be007f01ef80f7406ae0693074080094027e0721008f85e0c00ea) (ReplayFast.packedGroup 0 0x1d60096141d0a7f80074167a))))
def a8 : List (Nat × Nat) := [(2,0x7e83e01e80f106082d41300780388160082006), (4,0x7e83d01e20c105c82d40f0071), (14,0x7e83e01e80f106082d413007803881a40b0006), (34,0x4001820bc05c02c0042019), (37,0x3f41f00f4078830416a0a804c01e00e2058), (39,0xf807a03c41d00e0068030417e0bc05c02d415209e04e026012408e04382100f00710340134050005), (41,0xb083b419805c028013408802d), (46,0x8003f41e80f306e02f016607c), (58,0x6ee2b404001fa0f807a03c41d00c105e02e016c0b505802b01440a104c0248118078038816009a040016802800c005), (59,0x37703f41e20bc04600a404a005), (61,0x8003f41f40f406a82f00f805d), (77,0x15a025011805402600b003801b80c00520260100064014008), (78,0xad010007e83e01e80f1070036c1a00bf05e02e016e0b5057027013008e04602200fe07803881a00b004d01f00d0052020), (91,0x2b404a02300b705402600b003801b80c005202000c805c014008), (105,0x10007e83981c80dc06a82d414409e04e02480f803d), (159,0xf806402100f006802c014009a02400a0030010005), (178,0x5402600d005802280e00600290100064010005), (222,0x5680b082dc15009802c00e006e030014808003200a), (229,0x2000fd07a03c81e20e606e02f014407c), (300,0x15a029012806402a00e206802c014009203801800a4014008), (368,0x4001fa0e106a8324140060), (372,0xad011805402600d005802a80e006e030014808003200a), (468,0x2c00fe07c03800f006102e01600a0020), (477,0x6302fc16e0b304b0238110087)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x503438105c14ee003d0191818d41dca063707f1818a40c760f8d0532829842a4609b50a508535412ce00a100208068c104e08a703dc81fac11920c6107988240c1fb20c6d0b2d806941c9e0ff70aec8225c019617ed041f406960eb201930b48836cc2a0101a380f880a6c05b50127820b800240d0e14a10a6a8001414ee0f8d05308299414360967070583b940142003d00208049c06461523031a818ec0c6e08e307f180bdc1eee0629046c807c41eaa029b00cac0bbc05b50127896d81ebc117a09b500ca818a419d605c302de815dc0cb2065b045680c0c03be053b0a2a82a64152e02130a9e8049a032b04ed046c806540343075900c9836cc2ff90195832c8195c0b02058702db82e741fba053b047182a64152e02f700f880a6c15fa02430093c12ac119500a180028002414ee04170050840fc1c46012707a381424100601c7046d4049e000a0a77005083e3414c20a65020b800240d0e14a10711840fc1dca003d00208189c168e0621055f833ac0b86057902b685d0c0cb2065b03ac8049c07ba019383a0805a614f614808093c049c2e9e01690418822a41162099d04d7808bc035201b50457822b40bf206010293822e4110a150b00658217417ea026b075d405a603d609b300e0806e4035608c10244820ec0f6608db0472808bc0a4e032703008542c2a02125100adc05a4215d012780f581ffc0ffa07f30403826bc045e099d00d88069410060805029380c9c0bf2150b083a8202c0fee10af013b83aea014300050004800f400820687053b8105c0efe074503b882e6c0c4e0b470310851a40ef20abf02e1815e40ada0e4f032c81df423260fdb0573853d41fc604490bb082b74024e0db301ef80f740dbe0695052784aac2a1615090ba18279c14b20a2100508468c1c6a07fd03f9841d40fee07f904978451c1e7100a183bf8105c0b860e4f0527854242a16069502bc833ac008210170ba78282c0a5600a100e08230425da083b08a384942014308b9017c80282024f03e9087440286117208310a858542410ba088506d380914006b02e3016e400160012003d0343829dc082e08250002800d41012012703bf81dc4014204490513828b414d60a650530823c41e9e01a9045a823a40336121702e1815bc029b1743032c4049e082e0a77034380024006a0809002281edc0fce003d04528208c104a0c3107988240c1fb20c6d0a8a8001400820445059e8289c145a0a650530802c411e20f4f00e3806a4116a08e900cd8485c19d605c302de815ec0ade083d0ba1819640cb6025502938234c16820da1012e40286006a0809000282094007a0041020b81dc4087a014d045a802842a0e01268050c0014006a080903b8810f4029a08b5054981d140efe0009001e81a1c082e0db3053d802840326104f01938113c0eda05c3075f819642a120bfa8050c237c2b9600b100d18028411d1014d80e083d3c03720b57046f4049e104a14eb03b881dfc0d0e0a9303b18049c03aa01930478833ac0b86057b02b7815a403520653032c84874265208e902998056c2a1208928093c2a4c11be115b00d18040e08c208e8801ac0014114a08230412830c41e62090307ec81edc007a07e70a7e800240d0e0a77020b8299c207e10170a93811240e8a077100278398c257214eb0199827cc11be08e900cf8068411e211f1045a40016008208c504d7820940012003d0343829dc082e00050533840fc202e1527022481dfc0e8a004f0a7585af4006a094306758170c0b960653032c81dcc15360a7f003f80c7c0626031d0a74853c42a12053b05078296417f617e905d485b3c27ae12bb01ef80d84125e013e803fc1d1414ce03dd068d82fea009f0317068d85f8a006b04170020800f400120005081f8405c14ee0687053381124009e083d03a281dfc104a15270b5e801fc07ba03d9068d843a4006a0bfb0553805aa00ff0041046285af4128607e7001e8229410460825061883cc412060fd9063681edc082e00090002840fc202e0a7703438299c0892004f041e8545c0e8a077f04d780c7c0626031d046f8049400fe0127008184bec0b1a15b708dd8194c0efa0a7f0a788198c15ae0a9b031e814ec15da17e905d480f7c01ce0361009f4040e1286099f04d7829dc2a6e007704a98530419c60257008184d02024f16bd04a1820f418620f310481826bc144a0a93003b8039c027d007f80eb8079c11e20657054a801d629e205628027c1d14104a152705338231414ee11e9038985f4429d616bd01c282154202209ed074d8237c06260125097d854dc2d9e163504788012e03ae15ce8002c1f9c007a08a504118209418620f31048183f6418da07b7000481a1c14ee0417040485454008a004b0002824142d7a03550027854c42b0e06f90389801241b6603d90a5081bd407ca06930a6a8224c28c200cb07494013e00960005048285af406aa003d0412853dc0f6e07e704528208c18620f31048183f6418da08090a8a8002400820687053b8105c19d605c302bd815ac0ae2004f09948464c064614f503a281c4c08920db301c380f9417f5004f845a823142efe0947011a826bc0cb2065b03ac807a407b20bab019380076023a08de8002c012c082e0a770343800241012004503db81f9c007a08a504118209418620f31048183f6418da1515002082314135e151b000e80014088a0b3d05168299414c2004f02e1816f40af6056b02b8822d42e86011f00a185e6c0cb1004f800481a1c082e0a7700028111414c20a6505168288c143614a1059e800740fce003d04528208c104a0c3107988240c1fb20c6d03db8546c29fe141d002580104118a004f003f801d40dde009d82c68340a00ff004b037c8105c0012068700028528429aa0a77022282994145a0a23050d82cf4003a003d0412853dc1012004503f38229410460c3107988240c1fb20c6d0020823141f0e04270a848027411fd0075842a8105c18620f310481800240d0e0a77000281114144607e7001e822941046082507ec831b40f6e151b0020801d41189) (ReplayFast.packedGroup 2 0x14f104da8286c12ce0e0b005080104034a134300ff846bc1c9e01d702db8361a034b0009000281a1c082e0a77001e80c8c0c6a0ee5031b83f8c0c520f77031d82a841f1a0a6505308548c294214f104da8535414360e0b002080bbc042a01a903ee81ec4117e11f30476831b4034a0e4f02db83fdc19ee0acb01218358203530215010380bbc0012))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xacb044b83f64128e04b1000a831b411ae155d0a8a858bc254617c480d2c0024000a0687020b829dc007a0323031a83b940c6e0fe307bb82a841f1a0a6505308548c2942) (ReplayFast.packedGroup 0 0xd4c16dc1fee15d904818215c159a))))
def a9 : List (Nat × Nat) := [(2,0x7e83e01e80f106082d40f0071), (14,0x1f00d403c0134092045), (26,0x9483f810007f03d01d80dc03e), (37,0xa603300e206102a813408802d), (39,0x3d017e0bc05c02d41400990440214068018), (58,0x2000fb07083701a00bf0500270124060), (63,0x1f60f4078830417e0bc05c02d413209404401c4082018), (78,0x7e83c416a0b005682a411802c), (80,0x7e83d01e20c105a81e00e2059), (129,0x1f00c9063821c0f0056), (147,0x3f41e80f107003641a80c105a82600f00710308150080019), (166,0x8003f41e80ec07303901780a204f027012407c), (173,0x9483300d805c0280134092005), (180,0x7b82fc166032), (201,0x3f41ee0f105f82cc0fa071), (202,0xb083f810007f03d01d80bc03e), (208,0xfd07b83d01e20d405f82f01700b504e02600fa071), (209,0x17e07f03dc10007f03d01840ae03e), (210,0x3f41f60f407883801820b504c02000f00710308154080019), (212,0x1c082000fe07e83ec1f20f707903c41da0e807003781ac0d006502fc1700b5056028813c09c04c024811c08803f01e80f0071030815c0aa0500268108060022010006402400a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe23047281ecc207e0807001e83b9409121515040d822840d0e14a10a6a83e3414c20a27050d8259c1c1600a10a7f8564403f609f1011e8223c002a14610013853242d6200cb01ee80f6410760a7b01bd83fe416d606290a67810da047b0041053b8105c00120005071182304033a0f8d053281a1c2942003d07c58109c2a1203ed01b7823d410ce0e4f03148264c048a0ceb0965407ee11ca080709518069417c2129b06e0800a407ce01338b5880f72025b08e5045882304135e081b04508289c143601d50099804b42b2208cf008f8050c19d602230b8583db4107601a501d282b240b3e08f505b5854cc086e13fb0ba18292c095e065903c884a5a03ab08b104d7807ec02890135853b8105c00120005071182394116207b3081f8201c007a0ee5024485454008208c104d780284026a01d5012f807ee02920ceb01118047c1076173b09764075614ee04170004800141c4608b10472804d4008208c104d78206c1142019d07c68298414ca0ee5001e81a1c02da01d503148159c0ada0fc50ba1824440cb2065b0ac8808bc03d610ae80eac053c14ee04170004800141c4608b10472804d40f66103f0403800f41dca04890a8a8206c11420c63002082304033a0f8d05138288c12ce06870a5082b2c1f8a091104e7827d42b220943008f8069400ee0dc1066185ac407ba0a7b00c98393c29e901a58591820ea033b0005053b83e3414c20a65050d8259c0d0e0e0b020b8002429420e23081f83b940142003d0020816040b1a058702e1816dc1eee0621031483f74034a051d00f48079c047a08c1040381224114207b3040d822c411ca08f504d785454033a01fb00fc812a41596013509d683fdc122205f5057485644111e011f000a80524029e027680cec29dc082e000900028388c047a07b3081f8201c007a0ee5024485454008208c104d781a1c0b860f77047280694116200a10a5083e3412ce0a650530816340c52058702c083f7403d201e702db8535414360e0b00ea82d0c0f2e074d009680604111e133901768067416fa0b5880eac23941162081b0450807a41596013509d683fdc122205f500ea85642047b0041001e802841dca103f053b8105c00120005071181a1c29420f8d04b38299414c2058d02e183ddc0c52058702c083f74034a01e900f3818840a3a05b70a6a8286c1c1609b5012b80bdc04b6118f01008094c047a023f08bf8081c04260acb07fb826f40bea0ae9012e80a6c0ffe07fb03dd81fbc0f4a07fd06f1851d41d8213ae814dc097c2c3607a9044285454002a02778a308532404c3032b01ee4097e1266013500a2409760fba080503d8847cc115e0c6d049980514271201370a7f4096e22a601f1056581f74100a07b1045f847cc115e084f0ba1831b412660947012d804dc08de14fe812dc26d41f8a09110a8d8047c0292016d0109852cc05d60656812bc26d40082003d005083b94207e0a77020b80024000a0e230343852841f1a09670532829840b1a05c307bb818a40b0e058107ee8069403d201e702db8209c114e07b903f58202c11920c61045c823b41e620933048183f6418da02570ba2804d415960ff707e2817d415d20911044b8546c002a011f00a48053c28c214c90b304095e000a058702c083b940012068702e1818a41fba07eb001e8229c104e0c6107988240c1fb20c6d081f8202c034a08b9049983ddc11da0041046481ee4136a00a1053b8105c1c4614a107c68259c14ca0a6102c6807a403ce05b7050d8382c04ae0b43009a82b2c1fee0fc502fa82444112e151b099c8047c1f1d0257881f800140b0e05810772800240d0e05c3031483f74101601a5045c824cc1eee08ed04da80104007a00a1053b8105c1c4614a107c68259c14ca0a6102c6807a403ce079703a6804b403020897000a8392404b60bfc80f3c535423fa01e7012a8209c114e07b903f58202c11920c61045c823b410ae08d70798824cc025a173704a3807bc12061735079a83f64129a086f06368546c084e011f00e38225a04ab11fd017b80834231e020101298090c04260801045584e1c119a08bb03d681f5c12661565063685dc2041b01f300f88233203d305ff02fb83fda03cf11fd04608201c091208a103d98206c116208e50428823d4119e1515009682664128e029b0121807e41e260f3504a68219c2b22042700eac047c111e01c780a4806ae033a133880d2c00140b0e05810772800240d0e05c3031483f741eee05b702c68105c294214d5053b83e3414c20a6505138286c1c160e23081f800f400820ecb00d08069411820807046d807542e86065700f3814ec14960a99054b8071c0b6e01aa80eac2b2c03d20a7b00ea40696000a05c30343800241d960621053b8105c1c46103f00d28049e024e080280d2c26d4000a05c30343800241d96058702c083b940c520fdd07bb81634082e14a10a6a829dc1f1a0a6105328286c12ce0e0b0711840fc0142003d0020806940ffe07fb03dd81fbc0f4a080503fa8202c03ae14fd00f880bdc27ce029b06338463c042a0fd9011e809140486023f0ae78240c0fee08010091831ac084e0423022d85562034b04170004840fc0d0e14a10002829dc1f1a0a6502e1818a40342058702c083b941fba06210a6a82984144e0a1b07058388c0142003d0020806940cb206570adb816040b0e05c302db82e740a760f7703148292c15320a97028e807a4038e01ab80d5812aa03d30aab056682b2c0bfa01d5021b84bd40e7203af039584bba038f05b702e18161c0b020ff702fa82ba4086e01c700eac07541b66074b02478279413c603e280eac438c16f6048f03a580f72038f01c704e7827d416f603dd039d80ebc0e5a12ee80e3c53ac1f92074906d9406ae0b6e04b1022d81d3408ba0ff70a75806a615d20db280d2c26d4000a0a7707c68298414ca0a27050d8259c0d0e0e0b020b8002429420ee5001e80104064614f10a9182a840c6a063b031b83f8c1eee062900d28098405ee030304138229c0f7207eb04648318411da0e4f0798816340351) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcb09768223c23c214e506a0800a6023a08da8009c29dc082e000900028388c116207b3081f8201c007a0ee5024485454008208c104d7806740d0e14a10a6a83e3414c20a6504b38382c014208e5009a804b4029e0151013a807ec120a00130976800a4299211e1019482664128e03d9061180d5406ca091f099a820ea03f70a77020b80024000a) (ReplayFast.packedGroup 1 0x135853b83e3414ca0417034385284207e0f7703148004c1d9601a08096c1a1c14ee0417032c8393c064500cb80f583ddc0af2083b067581ecc100e08c100b685674215e))))
def a10 : List (Nat × Nat) := [(9,0x3f41e80f106b03201820b503c01c40c0040), (20,0x1c00d40300134092045), (101,0x15a029210007e83e41e80f107003741ae0cc05c02d413007d03c01b00c00580280124060020), (147,0x1fa0f407883801b20d406082d413007803881840a8040), (150,0x3f41f20f407883b01820b805a82480f8040), (153,0x1e80e005e02e016a0b203000d0032015), (154,0xfd07c83d01e20e806082e016a07d03c01c40c0040), (206,0xfd07a03c41da0c105a81e00e2040), (210,0x7c83c41c00b805302200c0028), (212,0x7b83d01e60bc05c02d410a034), (213,0x14906b01d80bc057024811806e019), (227,0xd606401d80bc05802b814009204602200dc032008), (234,0x2900f907883801900b505802880e206002c013408c008), (243,0x7f03dc1e20e006b03381980c806082fc1580a204f027013009203b01c40b0020), (244,0x3f41f20f707883b4144077), (262,0xd606701fc0c205f), (298,0x1fc0f1070035819c0cc064027813809804901fc0ec071030816007c020), (303,0x148064031c0d005802b8140092019), (304,0x7a03541780b805a82c8068015)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9b000281dec061613dd03bf8267c007a0041053b8195c1ef214f5029382a64152e022b025880fac23fa12a30a758561c2bb61359012a8096404b600090073822c410ce11f50b2b84dba04b70a2d051381d8c091d02598467835841cd20834812ac23d4119208ed042b821bc11c608d70a018251c28ee10f8803fc05c40ef2043d05308299414d60a2d050d81d14082e0b9b000281dec0efe003d002081a1c04aa0aa9056282afc1596007f0b8581e042a8610430a918437c152e07750b81815540ed204ac812ac18441fee023f8a918196202e30a61053281d14082e0b9b03bf800f40d0e0aad0574836cc07be022b0a7581b7c02e2114f0107c1c4c0e8a041705cd800f41b6614eb021e8298414ca077f0343819642b6e065702e18149c29d20b110a97806fe0e5e12f0803fc1de414d60a27050d8259c0e8a041705cd800140ef6030b09ee800f40d0e0aab056282afc159a0acb030785c2c0b1e01bf00f38002411620807024481ecc11ea088f04d983d3c043e1653003f40026061613dd04da802fc00120827045381ee40fd6080b0630822e41e62021f048180a84205a165280f3c10f414360a7708fb406fe145a0a2703a28105c0ec6048d0afb80224030309e5069140026001200bf80df84f7a01430a2d051381d8c167d0009818584f74014202a1071b80022014309b501858267c057602bd010084d5427e208ab04308087c1d75007f815085cf400130b2b007340016007a00410343829dc082e00090002802840026077f03a282e6c00fe0f770310818a40ef2018104b38286c144e0a2d05358299414ce0a61021e8079c0b02058702db83f74017e09b50187808fc0cae0773039880bbc041e0253039f82ba41fee0acd0565817f425ea0a4b054085c0c0a7603b307658495c04aa08650446823b423960d60812ac095410161659044b8095e002a00ba812ac09541a42076902544094e0e8a03dd025d808aa047f000500f38161c00120687003f818a4082e001303a282e6c0b020fdd00c08298414ce0a6505138286c1eee003d03be857642e860bfb056682b2c1b6614eb095181a74253500bf805f8239203cf018105308299414d6000503438002400fe0621000981d140efe003d00208105c0cb20e4f0329853a40ee60a83029d812ec07b900bf83d981224100e151503bc81a1c0b02058702db83f7411ea01e7041d802fc047b05fd0a6b83fda017f0807006b829dc111e0015067c803ec017e0beb068f81b9403f703ab04334079e0f66048904038545414ee071300d2854cc0dca088f006380054033b00fb05f540606001200050343801fc0c52062107bb8105c0026074505cd81dfc007a0041053b811242ec2018100a0836cc07be03dd0a7581b7c0d2a019d032c856dc0cae058702e284aac149e04bb038984a842e1201d5897d83762033b06df0a7581de40efe0041020b81df40cc20ae7053f8182415460aa9031e828fc148a0e4f021b816340b8a12fb0955853dc2365007f80048105c0026074505cd81dfc133e00a10002800f400820687053b833ac0b86057902b3815b40aee065907278464c29ea019d00f3801fc118208070244822840f66081b041d822c403aa09af00228037c2b3a15a100f5c3a142b2101e780ce8002414ee04170343800f40026077f00028170c1c9e074505cd8159c0ada065908c9853d4089206530297814ac29e215090a0382fec0455019d853b8004c0012003d03bf80014082e05c3072781d141736056702b681a1c0cb211930a7a85d840ca6077302bb815e419d6099f005080104136a098903bb81cc404120213003f80754033a0f97096f81ffc11520833006f8096200ff0009053b8105c0d0e003d000981dfc000a05c3072781d141736056702b681964232614f502248194c0ee60041080b8549c00fe14cb0189814ea033b021301048081c131209b502bb815e419d6099f053b807541f2e01e707428067203cf07fd0b0d820c401be01a18acd85de2033b098904cf826d40aee057900ea83e5c04260209010380844061e05c3067581d1417360a77081a8503c028a019d0488851d4124214eb09f4836cc1cda0bfb042685394109d019d8a8d84e0c26fe12db006f85de41f5211eb0087825c42d71012f8455822e4024f02430065c07cc05b100138050800140012003d002081a1c14ee04170772840fc1f1a0e230a508382c12ce0a1b053282984033a012d0009826d4019601a103148189c19d605bd02bc8159c0ada0577009385d0c0a3a134300ec8196c042a0213029d82a64152e012f0b4880754258e10b900f38064c0e6e11d080f3c1e5c1f3501d58ba785c540fe50193810984b1c108e08ab041884e74026b094d0729404be0f5612df03ff822a42a2a15f100a284dc4025e16c5045d4032e0026003d000480014033a012d018181d64082e06870a508535414ee0f8d053082994144e0a1b04b38388c207e0ee5005080104019601350310818a42e160ecb00c981e84049e06670562836cc07ba14eb025d812f40cb60323031d818d42e860609094685e2c084e03ed01f88415403ce12a303c38075405ce0213016e84e8203ab091104da807540fe60833041884dfc2ad614a680eac26d42e2a01d504548088c2de501d584da80c0c172a022f0177809ec05ba02690111822e2026b003d000480014033a012d03ac829dc1f1a0a6105328288c082e06870a5083b940af2056702b685d0c0cb605270a7a829ec14fa0db305ef819440dc212aa8065c00f40012000500ce804b40eb20a7707c68298414ca0a23020b81a1c29420ee507bb813cc0af2056702b68189c2e860193032d836cc17be05270370853d425560a7d03284004e007a0009000280674025a0759020b81a1c294214d5053b83e3414c20a65050d8259c1c160e23081f83b940142004104608201c091207b304d785454045e01350675815e40ace056d02bb820ec2e8608b10009826740cb600cb00ea8503c2a7a014303c38236c119e011f0a72855641b6a12ec809ac00f40012000500ce804d40259) (ReplayFast.packedGroup 3 0x1bf836f82adc157a03570a75812d40dca09f50b858096c09d6024f007381dd4037e1715003082ec405c600bf016f823d2037f07f3041d84f0c038a0b368004c01fc145a0a27050d81d14082e0b9b001e81a1c15460ac5055f82b341596179d0004853ac254603eb01ef81b7c25560713083f40026037e0abf034382b142e16058f05668079c145a179d003f818141596077905358289c1436096703a28105c1736000503bd80c2c007a0041053b8561c283e15db09ac853d404b60a9d05508002401ce04b104608214410ce08cf0a29820ea037f0aa9055f828b40d0e0ac50bce82b3403ce01bf0b858163c00fe0607030282b2c0ef2043d0532829ac144e0a1b04b381d14082e))
def a11 : List (Nat × Nat) := [(2,0x3f41e80f106082d40f0071), (4,0x7e83dc1e80f107383041700b505082600e2041), (9,0x7e83d01e20c105a81e00e2040), (63,0x7e83dc1e80f106082e016c0b505082600e2041), (80,0xf107403541920c606082840e2041), (95,0x6401e40c2059), (101,0x17e07f02000fe07a037018409e03e), (147,0x17e07f02000fe07a038818409e03e), (151,0x2fc0fe067032010007a038818409003e), (154,0x161028013c09a02d0148080010007), (184,0x7e83dc1e80f307883041700b505082600e2041), (192,0x3d018a0bc05c02d410a034), (201,0x16106703201580a803401840aa0500268080010004), (206,0xb604c01fc0ec05802080e006e026010006402c008), (208,0x15a025011805402600d005802080e00600290100064014008), (223,0x8003f81f00f107603941c00dd06c035c1aa0c105a829c14a0a2050826012c095049021010007a03c81d80e205602080e0060020), (234,0xd006602c01580a7050027010e084), (243,0x7883b81820af05302840e2041), (245,0x2900e006402880d006002c014009a0490210088010006), (253,0x77038017c0b005302380c002e), (263,0x1fa0fa07a03c41d40d506082e016a0b205482840e2041), (286,0x4001fa0f907b83c41da0e805b82d4144078), (287,0x2000ff07e83d01d80bc04f027012407c), (297,0xf407883741b20c105e02e016a0b204e02600e2041), (299,0x13605b01d80ae03e01c00dc064019), (301,0xf1074032418c0c406082840e2041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41705cd801fc05be0009021e8298414ca0a6b05168289c12ce077b09ee81dfc133e06870aaa80bac100e048903d982394126201af017685bbc054e02a90acd851fa05db02ed047a40bae144e016303b1800f40e8a041705cd828b42aaa000501348088400fe02df0004810f414c20a6505358259c0ef613dd03bf801040d0e02f70175822fc1cd216fc817bc20141cd2080b0176c553c2a4605b7033840bae136a0a2700b181d8c007a0745020b82e6c145a15550134801fc05be0a610532829ac12ce0005018581dfc0d0e01c50171840142a8606570329846bc0b0e1743022d8451411ad02e3849881d14133e02070104851fc2e0a0695036f80f6204d3016303b1800f40e8a041705cd801fc05be0009021e829ac145a0a2704b380014061613dd03bf801040fe612dd03d381f0c06c60833041d807142a2a14fd04d7809a4106e1555041c80b8c040e0027072f855d40d3a082f0a7f80b9e13ea03f28171c29ac10760a6105328259c200a0c2b0aa1820fa04d309af03d381fcc2a2a0a6b041d807140ec60a2d05138259c27ba074500eb83d14040e147f0b2d84d340d2a0839084680f6413ca0e2880b1c00f40e8a041705cd801fc05be076100028010402c60268816fc29dc0e2600a10a98853aa04d30a6b04b381dec061600e7013481fcc1066083b0418820dc288601d7010984fb204d3077b00738299414d6096703a282e6c27ba099f00b8826d4017e0269036f80f640d2a12a100a18273c115207ff0b2084dc204d3099f00b8802fc136a17150073801840366015100a2842fc11510163803f81d8414d6096703a28105c1736000503bd84f74133e003d002081db402c6090f019380f640dbe09e501ae80d5426b2026900b8806cc017e0773016cc131405370f11028b409a60fe60833041d820c42786137f041580714298e1645012ec053c29b10163803f8298414ca0a6b04b381d14082e0b9b000281dec27ba077f001e801040d0e14eb00508058c0cb2065303b982a6c29d20a83012dc0f7c07ba06df00d9809560f4e07c301b1820cc107602690a7e406ce01ce099f0b8a805c400c209b5005f857f202c70005001e80104082e058d02c38058c0366020f836f84aaa036700050020800f4133e13dd03bd81d14082e0b9b04b3829ac02e200bf04da85c5401ce14eb01ec81a54036612df0b0d809542712025900dfc053c28fd01b384cf84f740ef609670535805c4017e09b50b8a8039c29d6025d03d5822a40ffe159d09c44058e0ef600e705358259c27ba074503f981e9c0f8603630419820ec106213c30846807142ad614fd0ac1809a4265d00a1853b806ca00ff0a6105328289c0e8a041705cd81dfc007a0687053b8028400fe071305a5854cc2fda016306f480d5c06aa174301e08282c0cb2058101074058e0012043d05308299414d60a2d050d8259c0e8a041705cd800140ef6030b09ee81dfc007a0041034380f7407b2035701aa82fec0cb2065702c7816dc1fee077301dc853d40a4e0a99054b812c4244211fd00b181eac25be08a903ff8389c110e08c9010f8059e2ca60d0e80b1c267c02c601670b0d8122425b6143709728047402db005307a24058e127a0937049c81e9402c6156b066d4059e2a02016100b3805b40322021f0972854641d09019183fe822c4115a01c507bd40586128610af0b048058200ff00a1000480014007a0041003f81e9c0f86036304198064429f900a183a280104082e025b0050845f4037e03d880c8c26bc0f4e07f30a8a829ac107601c504b381dec061613dd0073820c42ca602a1013480a6c004e069d016c8084c0402077500c8820e405bb0e6b016dc145409cd02d9841881fcc1d0a0e8b09bf40a6e1062077b0073826bc14d6083b04b380c2c029e020707d184ef4258e0f4501008063c0ebe083703b9809de1e2208388134c20c40ef600e704d781e9c0fe6151500e284b740d2a167f00a783a14258e0f9f0a80401fe14d6096703a28105c1736000503bd84f74133e003d00208088400fe03df01ec81a540142017104da802fc04d207ab096f822a40ffe16410bed8546a04d300050020800f4133e13dd03bd8259c14d60171005f826d42e2a0695011082994144e0a1b018581dfc0d0e041700a1853ac1416025d012a8586c04b217db0b96801ac029e020701538513c298e0201080280a840dca018f032b84a8c24a6033b05fd4050e017e09b50b8a80884064e026903fe8200c023a01430135c075c27150269805f826d42e2a02210a3f8081c1e8a01d7024340976133e13dd03bd8259c14d60171005f826d42e2a069501108299429d60a0b012a8096428fe01650a80824dc12720cd6812cc1ff4023e1018812ac02fc136a171501108288c12ce077f0343809542ef207fd080c8050c1286016d01098330c05d60b6109b4409562e2a099f00358053c2e0a13bd0878800c42171017184608122402e100a1834a829940142025b04f184a8202e308070498826bc0f660221045883d3c2c82159d0bb8401fe000a022100048298414ca0a6b05168286c12ce0745020b82e6c0ef613dd04cf800f4008206df003f806fc2e2a0171003082304100e048903d9822c402a209af07a7859042ee101bf80508096c13ca10e280b8c26d40dbe0005011081d14082e0b9b03bd80c2c27ba077f04cf800f40d0e1715005f8018422c20209013583d140402077303ba8550c0cae06530ba18163c0b02058d02db83eb404d212ab05a280b541b66086f07f482fea00ff06df00028088414c20a650535828b4144e0a23050d8259c061613dd03a281dfc133e003d002081a1c14ee0417055d80d7c157a0659032985c2c04b60773054d8093c2e2a14e9003082a0c00d60209013580f740d2a170104d7809a4046a08470ac982144038207f48004c10f414c20a6505358259c0e8a041705cd800140ef6030b09ee81dfc133e003d002081a1c0ef20171003f81d6c00120ff7032c8194c0efa15230ba181dcc153606130a74814ec0ede033f01da8366c283e03dd0129806fc183d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4500d3c24c41aed018184c48060404d201a700e28201204d30b3508b0406060fe607a701b1820bc107201c50a8a84b4a02c714f701a8801fe25f60a2e8004c1d14082e0b9b03bf800f40d0e0a23053282984001205c3032c8194c259e0a9b04f3853a415060db301ef81b7c156e174302b584aaa00130a650535828b4144e0a2304b381d14082e0b9b000281dec007a007f016f8058c0ec60269000480aa405d61403028d8122c0302074500208105c141611848175c0884061613dd04cf8201c09120c6303d98236c126200b1028d82394091616510969801ac111e17050aed801dc2a0102a985168289c17360e2902308060429d501af8b2880a9c2ddd00098002809a40442016303b1800f40e8a) (ReplayFast.packedGroup 0 0x134c058c0302076f0275811c408c20f4a80c0c45a403020807041d8223c11ca))))
def a12 : List (Nat × Nat) := [(4,0x1fa0f407883041700b505082600e2041), (63,0xd006602c01580a004e0238110084), (80,0xf1074031c1820b8054821c0e2041), (161,0x3801900b5054026012a08503c81c40c204d02080a4040014), (176,0x14c06a033019006c02e014009a005), (177,0x68033016a0b005482941440a004e024811c084), (179,0x2b403e019009804001fc0f206802c014009203801b808003200a), (182,0x76838019807903081700b0050026811008202d), (184,0x3e01c00cc06402a014409804901e40e206001c00c0052020), (192,0x10007f03e01c00d606082f01700b605802a013009204001e40d005c02080e0060024), (200,0x2300e006a032013007902400e0040005), (211,0x1f009804001e40d005701b80a4040019), (215,0xad00f804c01fc0f206802b8154082038014808003200a), (217,0x7c03801980c8054028813009203c81c40b804101c00a4048020), (223,0xa482600f20580208064028008), (263,0xf107203041580a805282100e2041), (298,0x1e20e006603201820b5054026012a09203c81c4082028), (300,0x190098043813408a018), (301,0x1f00f407883801980c806082f01700b505902a014409804901e40e205c02080e0068020), (302,0x14904c016007002000c803c010007), (308,0x10007f03e01e20e907203801bc0d806903401980c105e02e016c0b505802941440a004e026012c092047021c10808003c81c40d005c02080e0060024), (309,0x14907001e40c205802a814009a041), (315,0xf406e03541880a804a01580a8028), (333,0x7c03d01c00dc06c83541900c404c02500b0054), (364,0x3e01e80e006e03541900c404c02500b0054), (365,0x7c03d81c00de06b83501900c604c02580b0056), (366,0x3e01ec0e006f035c1900c604c02580b0056), (367,0x3c41d00c706082e016a0a905102480e2041), (369,0x5841e80f106082f01700b505402600f207102c0104052019), (371,0x7b031c17c0b805b825810e036), (373,0x1fa0f807a03c41d00e006b03501a00c905e02d41500a204c024811808803c81c40c004802080d0052020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x152281e5c2c941e96061f032c40f1e08020d9b01e2c3dac29d103bd892280ee60a5e0da281d6c22d411d20f0f046940e9627ba15f281b2c160c06c3059d02e840d7e0c060fdf07f284ed206bb02a506a780ce61bce087e8193c148c1699030980eb82e4a05ef035301ad8251c14ea12630854801ca05db15c704e78574c2b9102eb836e83da205c7068502d480b7e0cda026983388096e0a921522812ac2f8c2bf50253807d84f74130a131307bf8042a049f00e70048850b40125022d805f84b941161022b84da83d1204530a0309f24083e04420db08030c1eec0f7a07f103f781fec1fae0c6f03d281fcc044215170030407160a1616730680406ce1e8a080680d7c08a4045a10d68042c150c067217628035c494c16f1003d80e4849c20013074503bf800f40d0e0a77020b82e6c001204490bb0806bc00d60a950bf480214147a0a39051f814bc2e72065703298158c29d6077d02c0816340b0e066501768083c0c7a0143857680f7a010b0417003585fa4152a01af053b800242ec206870224800140ef6077f001e80104010a06590adb8195c0b02058702db814ac0a4a17030115853bc2a161509039f829ec25ea0141021b82aac15de0a5d052c8296c17d2077100a18146405ee01b308d8827a4145d01b383b083f1c0ed2172e80a1c1d1417360a770a8381d8c145e018104ef8277407b10085854a829dc089214f106f28158c17d2150905fd8094a00d70a77020b81a1c00120449001e80bac038a006b054d854240109006b812d80b7c038a07730175806bc14ee04170343800240892074505cd800140ef6077f001e801040cb215b702c38050c2a0e076300c0806cc1b6603d9053d8277c00d60a2f02938296c29d101b383b180c9c13c60cfc80c0c541c29d612fb00b8c01e4145d0143819d81d141736077b09ee8267c030203d9034a809540366017104da802fc1e8a02e303ff84da4028614ea80c0c0cec0ef6030b09ee81b7c041e01b304ef81fcc1076083109e1809a427d90085812d80b7c038a07730175806bc14ee00090bb08105c0d0e044903a282e6c000a077b018584f740efe099f001e801040efa0a7f0323853c415360bfb02e9853bc2a160db301ef8093c010a0ad70a7581b7c2e06063d0555816c40ed204af022e811ac01ce0180812dc0b7c038a0773019d80bac14ee04170343800240892074505cd800140ef613dd03bf800f400820a9302e2819641536150905fd8096a05bf01c503b980bac035e0a77000485d84082e0687022481d141736000503bd84f740efe003d0020853dc0e260de901ab82d2c05be03550a9985fb4070a14eb097d81b9413e20dd904b482a4c151205c5032c81df429e20a9b05fd83f6c0a7603dd012981a54096a030903b785f641ab1030988b480c24100e088f0458823941e9e17568184c0c2c017e0f45017780aec025e021f810f80a82038b02eb00d7800240e8a041705cd81dfc007a00410343829dc0ca605c500e2853dc0e260de901aa80916070a14eb04f68058a038b0687020b81dfc0ca605c502db8161c0b1a058102c7829dc00120449032b829fc067602eb00d785d840e8a0b9b000284f74007a00410184836cc26b20bfb0576810ac084e1509021480fa407ca15db07e682a7c1f5a076101ae809140fe60833041d8416c2722082d019980714135e094b09f483d1206bb076d01938131a048b099f011080cf4136a135904e780cec2806035d012281fdc274612230b2740d761192080b042b8597c2a75024584da8273c133e024506e38490c04f61371082080cfe03ae0730819ec23d410ce121b087940cee130a0989040340cce1076139f041b40c260e8a0b9b053b853ac25f6020f06ec80f7c17f60aed01f483f341f5a09e9084840bae035e0a77000485d84082e0687022481d141736077f001e828f414720a3f01758368c0cae06530a7581df40b02058d02c380bb4041e03df05fd82bb40856063c8176c29dc29ee07130a9985fb42a5e0fdb021b40bae035e000903a28105c1736077f001e81a1c14ee07730527829440a6603dd01ec801ac29ee071301aa854cc070a14eb05fd837640b8a06588035c1b7c0012000509ee8267c007a0041020b801ac136a09890a0183d140412026901758088400c202e30496841d205d707f303d380d8c1066108d041b854540105026981048267c13b6035d09ac85c141066082b09d884fa200d706df00d781d14082e0b9b000281dec27ba099f001e801040d0e0a770403820ec012208db0022824c402e2006105498541c0ec6006b017584d341c5209e50976406be14ee04170343800240892000503bd80c2c27ba074503bf800f400820ceb02e18172c0cb2065303be829fc0ee60a9b01348273c1b660bfb0576810ac084e150902148576c0c7a0a4f0528814cc0a5e1301055482a9407b21753036f80d54145e0f4b09ac8254c25f2076300d7834740ee202ed04608201c107608510433801140607023509a240bb6133e09b504c483d1404120cdd0b82850fc055309470419406be035e08e50402820e4136a1403017183d12035f074505cd81dec27ba0a7709838146c035e09b504c485ca41e8a0d570171820fa035f0807024481ecc107608db047a80114035d0269834381dfc082e05c3032c8194c15360773053b8002408920a7f03be8172c19d6074505cd800140ef6030b09ee8267c007a00410a75809a414720a4f0528814cc0a5e03dd01ec82fec15da06df055b810ac07d203e7031e82b7413ce12ab0a7b815ec145e09530509827bc23fa02a9017680bdc0a420303098380c24100e08b10976801142ade16548184c284c12a609890b9483d141e7e08b9046b8085c293903038472822fc115e080504278262427da156f09f440bde0ede04e48176c1dd40aa502a983b584a4a04d30745020b82e6c007a14eb034381dfc0b860659032982a6c0ee60a7700048112414fe05cb0675800140ef6030b09ee8267c008214f10a77853a42a120a59052d82fec07be03dd01158094c0dbe0ab7025a814ac04d1) (ReplayFast.packedGroup 3 0xb4881ffc22c41132030f04b3833bc044203ff010880acc053e0ba102f181016116e040189a1822b207ff02210677822c4136a089901878267c12ce010b0084850ec07d608b708f1803cc108e035108d6808cc07e612870a1981c941d9a08a881f9c33bc116202bd013d80a7c268605e3045640fc60c3e05c301f6c0a7c057a149081f5c177c116a08b102f48500c174202bb045682054136a180709bb80804039e03e984be84c2a064b07fd02ef822d40bd208ad00dd8586c064a083081f3c29ac152a132b0a558146207cb11d1042340f8e129209470878406ee251201bb03fe40f7e086603b581da80ff207b7061f055983d2c06ee0ac102d1841cc07b30a29050e84a8a07af0659032980f3e0a5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3e9008b80acc053e13370be880e0c086303590b8d40fa6113208150085850ec07d1041f845a8299c11320967010880aec23c6029f042384cdc2fa104098534822c414ce089901878267c14560a2304b3833a4102a05e102ef817940baa05e3045b822b42686138d01088211c0216010901a88107c080f039901cf82b541f9a174d0b9280dc406d6) (ReplayFast.packedGroup 0 0xe9c107c0456020105ca84d0c03c601d30454822b42a6a))))
def a13 : List (Nat × Nat) := [(4,0xfd07a03c41820b805a82600e2041), (30,0xd406401e40b2019), (48,0x12805402600f207101c00c0048018), (53,0xd604e02100ac004), (66,0x1c20d705f027c11c087), (161,0x7d83d01e60bc05c02d4148034), (184,0x7403901a00cc06482c014008c044021c108048), (192,0xe807203401980c905802b01440a004e0248108048), (215,0xe0607203881b40cc04d), (217,0x16007002600f205c02c0140082018), (221,0xc803c81640aa048), (226,0x10007c83a01c20d006683241600a205002480c0048), (233,0x3e01c00c806002e016a0b0054828814209e04c822010007d03c81d00e206102c014009004101c00c0050020), (263,0x12805401e40e203701800a4032007), (271,0x17807c02000f20760388160092038), (276,0x1b80d505e028013a085), (277,0xb003800f207103081700b0041), (278,0x7003200f2059), (290,0x3a01a00cc05c02d41600a9052828814009c0490220108028), (295,0x7c02a010a07903881a40c0054), (297,0x3e01e20c004001fc0f206802080dc060019), (298,0x148094032016c0a803401600aa04d02080a4010004), (301,0x3fc1fa0fb070837c138092), (308,0x4001fe0fd07b03b81c20df05f027012407e), (340,0xcc05400b405000d), (367,0x2000ff07e83d81dc0e105f027012407e), (369,0x1fe0fd07b03c41c20be057827012407e), (373,0x3fc1e20e106b82640e2019), (374,0x1cc0b6057029c10a006), (379,0x12c08003f41e20e806802a414a08502680f006002d), (385,0x5602000e206802680e005e02d0148090040008), (388,0xb0038010006102c015409a020), (402,0x3f41ea0c805a82a01300800388140090020), (403,0x8003fc1c20db0680334140060), (409,0x3c41da0e006a02a00ba028), (412,0x1f80d405a01e40ea034), (413,0x700260082021), (414,0x7f038015c0a804281c40d006001f00e0060029), (415,0x2c00e003881840b00550280134082020), (430,0x2f00fc07c035016808003c81d80d0058), (431,0x4001fe0f707883901a00cd05b82c0144070), (432,0x8003fc1e20ec0758340160070), (434,0x8003fc1e20eb0680334160070), (466,0x5e01f00f106a02d010007d03c81a00b0041), (470,0x14e07c035819c0c803f81e00dc00e), (474,0x7b02f81760b805b82d414c096), (476,0x1fa0e105a828013a085), (478,0x7e83841ac0b505002140ac006), (482,0x3f41e80da05d02e016a0a404f0264124034), (483,0x1fa0f406d02dc16a0a404f0264124034), (485,0x10007f83f41d80e907303901900bc054021c0f8079), (487,0x3fc1fa0fb070837413c092), (491,0x2000ff07e83d01d80e105e027812407c), (492,0xc6058829812c087), (493,0x1fe0fd07a83c41d80e9070832016e0a804b021c0f2070), (495,0x7f83d81760b805b82d414c096), (497,0x7e83c41900c1052013409000d), (498,0x7e83b01900b5058021409002c), (499,0x1f00f107083701a80c806082600c0058), (500,0xa0032018009e040017c0b404801c00c004001c), (501,0x1fa0f5070032016a09e04001c40d004801f80e8070020), (502,0xf807803b410007d03c81d00e206802c0140070030), (504,0xf507683a410007d03c81d00e206802c0140070030), (505,0x2e20f5070032016a08003e81e40e206802c0120070020), (511,0x1ea0e0064030016a0a905082780f207102c0120070029), (512,0x2c00e006a03200fa0710308160090020), (514,0x2c00fc07003501900710308160090020), (515,0x1f20f207203201780b505802b41520a40510264118088024010407e02c), (516,0x3e41ea0c805a82a41420990388160090038), (527,0x2c20f806402d41520a104c82000fa07402c0120070028), (536,0x4b01900b505602a414a08403e81c4090041)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e702eb822cc11620815018483b44115208ab02c585e54261a05d107f78192c01e7049302504035e14ce08990534822c400a208b5018684a2419de010d003e822cc145a0a2b05118259c102a00d7044280a341da200f304558175c0bce064f032684c342245028d85338226414d208b1045a80c34251209670674808440576041f08f185134053e022704238217406ce17248079c259c14460a2b0533829a4116608b509448035c110a0899045880c34145a0ce9040a81f44172a0ed10454822ac01e602b3016680a7c05461337014684994115e059102c983edc108e14eb0077854d4174e08ac8079c2264061a08b308f185134108e085d01a8816441c2a039908948266c1e1100d7844c822c4116a030d07b3803ec056602bb08f182f14172a0847007984fe411510051803e822cc14d208b1053382264145a0a2b05118286c12ce040b0674820540fa205e102ef817540bc60579045b822b42e3a01d900288035c110a0119045c80d0c042213e7045784f841156179507cd83c6c0b9e0ad3030a83f3408d20fad09f880dcc24b214eb04548125c24950343807d8042c2c96144d0bdc8266c1d31011987f284afa01fb08b3045882054172a0ed10454822ac0b061795078d4035e12ce0a2b05168299c14d2007d02f0817541166057902f1822b4113205df045b85c7400a2034b04588288c1436040b0674820540fa2161b03d4854cc13360187006b81a8c068606a90a25818540cf608b901c780dc406de036707e6853ac29fe085d09258513401fa06a7008c836f41f7e1155098e40e3e1aba14fa81a5c22cc11620899040a83d1c0c3a04fd02e68173c2f2a0fe50568822ac11720fcd08d7816940422019f8a2682172030f040b067480c5c07aa0b1701b780e2201af040b040a81f44116605790674854cc2e2a08990b8e8586c0f52034b09a7847e4222617190a7f822bc2b0e11d9002480dc410ba0fcd04a58035c108e0bf7066383ba4027a17230bad4035e102a0fcd04598226426360585033d83c6c11721795045585d6c236d0051803e822cc0af205d502f0829a411620a67044c828b41456040b0674820540fa2161b03d48061c110a15330b8a8035c00a2019f01c480dc406de0fcd0a75853fc062e038f098d816140c3a067b078d84d3c222608b90bca81684115e020d045585d6c13520ed281c7c28ac19d2007d0459815e4030e08850205820540fa2153305338226401ae019f0987821740f52161b01c480dbc29fe094b0a7580c5c0baa05e101b883f3400aa005104cd85c5414d208b102ef822dc0bc608ad00ec85c740bca0a2d04b38211c246600ef04548160c0b9a0f1b0585818742f2a08b909a78444c11560c190663804e4115d019f84428102c19d2081501aa80f540786037d058b85c6423f6061901fa4061e14d208b102ef822dc0bc608ad00ec8299c1132171d003e822cc0af205d502f281784145a0a2b0205833a4102a00c5006385c242e76126f0a4a82c5c06b203d50423841fc13e2099707e680d2c2466061d0a6f822a200fb0a6904588299c11320a2b05118102c19d208150187826d4030e010d02ef817940baa05e3045b822b403b20023042380d4400fa019f0be884c3c071b00c504424067e133e12e702bc85d340716039d021b808cc17d900238534822c40bbe08b702f1822b403b205e5053382264061e099f04b3833a40045010d85338226414d20a2b0205833a4102a07d1045a80364278e00c90442854cc156612e702bf82afc1586038701aa80f0c2e3203f4803ec061c14ce089905348102c19d2007d045a80364278e0b330be882b0c156612e702bf401f6030e0a6904588299c1132030f04cf8259c08160ce902ef817940bc608b704568076400fa002389c6848a401de002302898067c059a08af00868341c25c20885058780cd40c020f64803ec29a4116205df045b8178c115a01d902f280d44030e09b5053382264061e099f05158288c12ce0ce9003e80e7c086e00f301e980b34059e0d07039885194110a002302898073e222608ae803ec29a4116205df045b8178c115a01d902ea817940bc20351042e8061c136a0a67044c80c3c145a0a2b05118259c19d2081503e88586c0f5201cf0be885c94018a0051044280dc406de0fcd0a7f82b54071a0ad9056f80e3c15ba094b01cc8549401e6007d054b8376c040602cf0b8981146094208a8803ec21741132099f04b3810240232007d0227c0924088f0a2d050d810f6095608aa8204c2264021a0c190970822e40bf6066a80e7c22dc14d208b104da8299c1132030f04cf8298c14be0a2d05158288c12ce081503e884b9c0af2174d030d8185c15aa038d056c82b7c073215250079848dc115204a1054b8073c29260383813983062039f07d1021e4061e14d208b104da8299c1132030f04cf8298c14be0a2d05158288c12ce081503e88073c251208b50289817840bbe05e502ea8178c116e08ad00da8061c033e08af01c1804640422027301668080c24520ddb042380d44086e04090973815e42e9a061b030b85e8c07160ad5056c82b7c071e08a9042e812842baa043d8ab8822e208130a67044c833a4102a07d10be885c940092043b042e8102406de16d70889410ee06d611fe821bc48a4073a039f01198489a0813088505168286c102a1023045580e141f9a12a50203c11ac07ff118306eb40e16145a0a1b0564836ea07070a6904588299c1132030f04cf828ac14460967067482054021601090b25803cc108e035102034073e14d208b1053382264061e0a5f05158102c19d2081503e881024116a0cef01ff8073c042202bb014f84cdc20da03850a9982c5c06d201e38442847b410b901cf8204822d419de0a6705348297c07fe01d3045b817a4115a05e70458826d41132030f04cf828b414560a2304b38102c19d208150115808040612137700ee8073c115203e9015980a7c266e106d01c282c5c2172037309e2846ac1fdd01d3845a829a4116209b5053382264061e099f052f828ac12ce040b06748205403a5) (ReplayFast.packedGroup 2 0x30d09448298c14be0a23050d8259c102a07d101088107c23c6099b04238042c2de2035109a884b8406d616a70148c590c275100d785338226414d208b10028822d4061a128906778043400fa0a2d05158288c12ce0ce9040a81f4401ae08b70146808440576144d014f80a8c10ba1337014883d9c110a040b01b3847642e32038e8146c17a4115a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x815042e816a4161208b701a582e541152059102c18164c108e0bf7007780b34174e08ad0a9a81764162e0fcd0238857ba069708b9042e816a414ce08990534822c4116a) (ReplayFast.packedGroup 0 0x6970051045a80c3425120cef00868259c19d2))))
def a14 : List (Nat × Nat) := [(17,0x3e41ea0c805c02d4142099038812007202d), (40,0x7c83d41900b50548284132048), (62,0x7a832016a0a905082640e2048), (107,0x7a832016a0a905082640fe048), (121,0x7603ac1b80d0067833411804c), (126,0xb003e41e40eb07203801a00c805802000fe07d0380160090020), (134,0xf807a832016a0a90508264090039), (140,0xff07c83c81e20e406802a4144070), (195,0x1ea0e806402dc16a0b0054826412a048), (207,0x140064030015c07f0308120082038), (231,0x1b00c805b82a41320940440158090018), (233,0xf806402d41520a104c81f40e807102c0120070028), (241,0x140064030016c0ae03c8184090041), (326,0xb003f41ea0e0068032016a0b0054823010007f0380160090020), (328,0x1fe0f607883981c80de06402f814409e04e02480fc048), (417,0xa003a01800b805802a414408804001fc0fa06102080e006e020), (421,0x3fc1ec0f507883b41d00e4070035c1a00c806002d41600a905082640fc070030812008202e), (449,0xb8830010007f02080f005e020), (450,0x1ce0de067829c14204e), (454,0x1900b60240104072029), (511,0xeb06f035c1a00cf063023810e04e), (515,0x7583781ae0d0067823810e04e), (516,0x2800fa07c83b81bc0c806002dc10004801e00c005e020), (539,0x17c07e02c015a0aa052023010007d03a01c40b8041), (541,0x79039015e0ad05582a414e0a2), (542,0x7703781a00ca064023809c048), (547,0x3b81bc0ca064028409c048), (551,0xee06f03281900a103881bc09002f), (552,0x7603701a00ca0640230098048)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2838757822c2042b09ff0198858a2024705b908aa8526c1c05006d82bd8211c06a20899020a8100c102a07d10a7b815e4116a0813044d815ac0ae20ceb053a80e7c184a0ad502ca816fc0b220fcd0ad781114294214150454826f40ffa096705358299414fa14e90116822c412de02ff04d68077c172a0207010c80aec042a0e1b024884e742172024b04428109c076e13b307c38217429da0bdf06d980ca41172006d045680a0c15c612d107ab80614054a0123095b80a2c16b5049183d48586c0ffa151504548250c02c20b2705ef82464076e146104424123e23ba08468246c15ec1222139d045682a3c11520125054a822c403ae161b03d4808b40b8205c704b4815ac0ae20ceb02bc827e413ae095f04b08545425a207fd045b8102c20760313024683dc41131048d89ee80c341e8a17e5010881234082e15b88246c19640ca604358994814ea07df0907049782504277212db0465822f4023e0cc30a9e40f761fc2057102e640de607ba065709ea8194a06ef1515000ac00542dd900b9814a83d4c017212e301a6407c6115e068f02dc819fc0b8e0e3f045c822ac03e20e0e81bac172413320231811885232047708b304da835ca04730231011d808e4116608a905478305a053b07fd0012c261c00490139814c80a74115e04f303154042e1152058d02ca8461c116d00f984a6804e41bdd00f183d481f440f9e14fd040a80c1c2d3a010b06838592c01f200f1042384c2c18d21173014bc25bc1b9d02658836820c20497161b03d481ff42a2a0e0c8104c27d413e208b1040a838fc0402030905ca822bc1bb608ad045b8410c1f5d00638b8a822d417620063014b80a540412066d04578403c0a96024784d4822aa03a3081504bb800e603a2130a8019c4e740f52161b0a7f800e400660d7b0418406de03de0d8e809ec2444027a0fc480c7c0c3c085e110e808dc16b411660a89033d8301c257e0ceb008ac57ec10610047802382444023600f704a58370c031e0cc68013c586c0f5207fd0a8a8031c1ef60011801380044273901138287858e41b490067813980c3c133e09b5013280844131203090454807fc173a14d10237820540fa20067008983ae40492024b045c822ac0cea0e8f0543819cc0c52043503178190c0c7e15230abe8403406ee03850a758278c17b50113818780844131203090454826d403fe0b9d02378044c102a07d1042e80d9c06f203750245820c429d60ed10abc8091c2e2a0a070455835f4115e0a8708b5812ac09fa04d7024981ff4281a03f7043983fa40b2e10448033c09cc061e099f04da80994131202110a68811bc022a01130b0d81ea407de01b7042e80d9c1062171500628019c091615790457813f4033207fc8245c22e4090f05af0747411be0ab60ddb0100406de1166027304da8099429a2021104c483ae40492024b045c822ac0cea0e8f031482ee409a201b68235c33ac08d501b7813980454132208ad0a01806dc116a14d10234820c42e2a00c5057c82fd408d70ea70459411a625ce057907c1822ca05a708b100ec82e4426860ddb0169808ce275208b280dac08ec0466084680cbc06d4032d01cf8459829a414ce0a2d0515822d4245a12e706844065e102a07d10a7b8065c036e01ce822ec1ff400220b890b10408ce0466059504594116e132200c10934804542599045988658176c0c51043388148211a00330019000880d32081b14f901b4c542c089102b18459815e40d161068805dc22c405f60989058b80da4142210b90442803ec018a06f70b8a8105c08060a73040a81f4429ee07a903e7853f41cc2022d038c84654051e02f1015380ac405760ed1045581034017606f30219817a408af03dd0195c0cac063a167e8219c08b411620ed10455822b4032203090b7a822a4115e0a87073484b0c11661155034382dfa081b081503e8853dc0f5207cf0a7e839842c36069907fc811ac115e1639000a85ea40a3e034881e9c19e4238d03c38423815e4081a081503e8829d42b0e14fb085c80d6429ba094101b8c01cc1152036f854783e9206d7084704ca800c412820c1b01b5801ca059708b70a3980b2c06d708a90151c2a3c1f4d022781b880dac110a085d0086c03dc018a010a8084c076403fe134304b48046201af089901b880dac03c5007d86748205412ce0a2b05168299c14d208990458801f411660051045a8043419de128901868035c1172034b045b80a8c110a010901b782e54274a02bb020f8211c053e0227076785c941572058501c4c0dc41f99036f808480a8c110a08150516801f4116600d7045c80d2c14ce08990534822c400a208b50186833bc14560a230205833a40fa208a901c7817cc2a6a0b170b8c80dbc234a0b210a9280f0c0712056b07e68160c092a0f9c81c7c16240ae2122c8084c0a8c110a08150516801f4116600d7045c80d2c116e0a67044c829a411620051045a80c3425120a63052f8259c0c0605d90570822b402120dcd01c7826a4030f05a70455404260bb20aa7015182214102a0a2d003e822cc01ae08b901a5822dc14ce08990534822c400a208b5018684a2419de010d05158259c08160211015d8107c23c6029f04cd85d94044e084700848061c06a20f7c81c7c22c403b208b904b381f44172a0dcd05c8822a413520ddb04558111c0cd6038b824880dce086614e88151c2054145a007d04598035c1172034b045b8299c11320a69045880144116a030d09448043414560a2304b380a8c056602bb08f6821740b520b9508f1822a4108e0351079b816441566056b089580e64073a0f0901c58385c1f9a05d9045640d2e0bae02cd833b849da054700d7045c8299c11320a69045880144116a030d0944833bc021a007d0459828b414560967040a80a7c05461337014b80a54161608af01a5847b4042202cd01b9822dc0bae126081b9c2ae41162030d040a8193c172a08a902c88160c0b260847007782e9c115a153502ec82c5c1fca108507e640d2e145600d7045c801f411660a2d058582ae414ce0899053480d2c1161) (ReplayFast.packedGroup 3 0xaf83658261412661289036b8036c1cb2014f015a8055c005a02a1014f834c4051e00af044082404081700ed005340bfe13fe0a73020781a94070e069f0533828bc129209cf0527853a4001e13470a7c85edc081a0d1301ea8058c0782044908c484f5c093a14f1053e837f41f9a0dad0367816cc2e12039f09448100c060202fe8201c273c27b103b7809084f4a073f09cf04528237c1b2216bd0198c06e427a502ff849984a2427ba02ff0150834cc0653088b01478238a05ff02f1015a80514275e175d088d8603a054b056b0675815e40af60441020b8102c13e609d504ff822dc115608b509e585c74251213dd092d822b404fe029f015d80a2c1162150d014140a2e131209a906e681b2427b5))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x349035280bfc15820d4a817fc299c081e09ff026f8134c069e055f052780d240d6e09850352824cc001e0d75029e8427409b204dd02a1813840a8a0ced053983f1c139e09ef04fa84d94145e0387055b81b2c0d3e02ff0b0b838f4072a0e91084c81304089210890a848542c0926127d00574124e0c4e086b04628234c2d7a09910222c047c2f19) (ReplayFast.packedGroup 1 0x24bc36441d190493806c808940926116701fa845a2092b0e510a794124e054216f7015a8173c2f7a0144817fc103c14ce0a7304ff8137c09a6))))
def a15 : List (Nat × Nat) := [(8,0x46019009802c01200700370100064010004), (10,0x11802b81540700370100064010005), (12,0x5c028013209404400dc02e007), (18,0x8c02600c205801c0064028008), (19,0x11806402600b0055024010406e020), (25,0xc805c02c015e08802400d404a006), (28,0x1900a204f01840ba04d02400e803c01c), (35,0x50416c05f02b81040700370178058010007), (49,0x4001fe0f8077032017c0a804001f80d006102c012007003701800a404c020), (51,0xa083f41f20f607803a01c00c805c02dc14e07803881b00c205802a8120082026), (54,0x1e20e906802d415208c03e812008002c), (62,0x3d41900b50548284132048), (87,0xfe07e03a41900c105b02d013208003c81400920460208090032014), (92,0x26c0b805b0280132094044021c0f205701f00e006e026), (93,0xfe07e83801900c105b02d415e0a905002100fe0790340120082029), (107,0x14007383201800a905381e40c2048), (120,0x2800ee064030017c0af04f027011c07d030812008203801b80c005c020), (124,0x58410c05702780dc052007), (132,0x5801fe0f907903c41c80e0054828810007d03081600aa020), (133,0x5301e20ed066032015a061028012809000c), (134,0x140060020008203701800bc052020), (137,0x2c915f4ad011807c83841b2058024010406e00a), (138,0x94032016c0a80340120082004), (141,0x4a01fe0f9067832016c0af0380120082004), (145,0x2fc0fe07883bc1d20c105a82c014008003f81d80bc040), (156,0x4001f20f4074035419007f03c01dc090037), (158,0x1cc0d6064031c0ae007), (195,0x1fe0f1077832009c048), (199,0xa003fc17e0af0388184082038), (203,0x1900b7054826412806102f81640aa048), (218,0xed06401f40da048), (219,0x15606b01d80c205802b813c032007), (231,0x5e01f80f807603201520a104c82000e005802a8120082035), (232,0xc804f01840ba04d02400f407401e), (248,0x5802020f107483581900c6060827811c0800308160090020), (260,0x5801fe0f107683801900a704382000b00500278134090020), (266,0x18c0b7054826411c087), (275,0xa0039c1900c0054829c10004802080c0052020), (280,0x12c08003041700b005602800fa07101800b404800c), (281,0x7d03d81bc0c805f01f80e0048), (284,0x10007c83201600a903e81b409002d), (285,0x170078032010007d034018409002d), (291,0xce06401840a2048), (293,0x11806402600f205802400dc040007), (306,0x74032016a0b004c8214090028), (321,0x8003781ae0d006402640c0048), (325,0x2c00d706082e013208804382000fa079030815409e041), (331,0xb4e0c805d02780b6048), (334,0x11806402600c205802400e0028008), (337,0x7883b81d00cd05801f40da02d), (338,0xf1074834019c0c706082f416a0a904c821c090041), (344,0x7c833c1900c105782a40e0048), (357,0x2f80fc07883b81d00c805802000e805c02a812007802d), (358,0x7f83f41e40f106802a4144070), (361,0x2c00fa07b03801900be04001f40f606f02c0154090020), (383,0x2000e106f835c1a00ce064031c1820a904c8180092041), (404,0x1fc0d405b01e40ee054), (405,0xb2457d08c035416a09503c8160082008), (408,0x6402100d0055024811808802400c8050018005), (421,0xff07e83d41e20d005a82a4144070), (436,0x2000da06082f01700b00578280138092), (437,0x9603c41dc0e806402c015807d02400f0052005), (439,0x8003c41d00cd05801f40da02d), (440,0x4b02000f107403201600ac03e813009003c01800b404800c), (441,0x3fc1b40bf05b8278138092), (442,0x12c07883a41820b805802b014007d03880b404800c), (443,0xad011802b81540700370100064014005), (444,0x10007e83d01e20e606e02f01700b505102500f8034), (452,0x3c81d40e405b82a414e0a2), (453,0xff06783341960bf05b8278138092), (455,0x7e03e01e20e5070034019a0c005802a4100070), (463,0x7c035019008703c01a0092046012006402800c), (475,0x32010806802c01540920460120050018005), (481,0x12c08003e41e20c805a82b01520a603e8120078030), (489,0x3fc1fa0c105e02e015e0a0), (494,0x8003f41e20ec06e03401780b005482880f8070), (503,0xd4067033019008403401600a00490168090028005), (513,0x7e035019008703e01a00b0049023009002800c), (517,0x13405a01f408203801a80c8048014), (518,0x4001b40c105c02d41600af0500278138092), (537,0x7e83341900c1058029009002c), (538,0x3f41f60e607203801ba0d4066028813805c), (546,0x21009e04d02480c005e0240100050010005), (555,0xb2457d08c03d01aa0bc05c02d416407902c0104068008), (556,0x10007f83f41f20f6074037817c0b805382880fc078), (557,0x100068030810406e03501780b4052008), (558,0x4d82300c805b026009003e01c00dc06a0260128080010007), (564,0x2e00f907483201520800360184090041), (565,0xf907483200d2048), (567,0x2c00df06c832010006102c0140090020), (579,0x7f83f41ec0de05f02bc0fc06f), (581,0xfd07b03781900be05781f80de048), (582,0x7883a41a80d105a82a414008703c8120028009), (583,0x7e83c41900b5052023009002c), (584,0x29811807983301900bc05c02d414809803601700b005002400d0040005), (585,0x8003f81f00f607703a01ac0d006703201700b2058029813209604001e40b00490230104052008), (586,0xff07083701820bf04e024811a060), (587,0x7c035019008704201e00b0050024811808402400a0030010005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x579036b8127428b2049301df823d4119e04a18b41823ba077f0be701df412760972061702744124e1d8606268162c103c01660a6704ff80e7c13e60349053981a94070e069f0b6181b2c156e034f000782614126609ef05178293412920911025183cf4139e0d75067682d8c1c76015301ea80d4402c6044904d884b841f620213013a80b140af206d7083185164184603bf03628104429c2040301878098c1b961747020cc05cc10950411836b81b6428d103bf8aaf81cc411f502c58109826c40d960b6d00bf84f741e8a02c5036281272073f040f0533829cc13fe0155010282784073e03468059c103c14ce0a7304ff802cc26d604f9027a813fc09fa01550102827842076039f835b85b0c07030ac107e340816081e0a7304ff82eec070e0ac100c6c1bf41f8d015586768103c14ce0a7304ff8408416e616c30560851c201670ced02078299c14e609ff04888273c13de09f3051782524040a04f9027a83cf409aa04ff027e811c402aa103b0ab3824cc0d4a16c301c382adc0d96069f05b68054c1362017f00598396202ff09cf0b5e80e7c029f0003046f402ce042602b504e78252414ce040f04ff840ec14e616c3036581a94070e069f00a9826c40da20ab7018683d140d8a00b3095480e94072a039707f0821fc270a00010201402ce139e0a670207827fc20760a730b6181b2c0d4a0387034f8054c061a021301a88053c0166109301848422a02a7115101db4053e14ce103b006d8084c056a069f04e7826c4061a0f45014f81b1419de00b30845834cc02fe1385020b81272016702b50533840ec01b6030d014f833bc042609b107a281b140d62069f00598112425c202c501bc8100c22ea08e08059c0ad401b6030d014f8084c13620f4500a981a7c14ce0417020c810e4077e03fd0059845d4109a08e104cb801ce058600728059c036c056a030d01508053c126609cf001684f4c0806180f005980b1202ab02050238813f409fe04d50488827fc13de0f3d027a813e414ce0a7305178252413e609cf00d68103c068a0a4d018f82cc407020bbb01c3824d4177a04930b8880ad40426018d00aa80edc27a6098904d881284024206ed046583ef42dca086304718431c238e0e7f02d581044082b06eb09774063601b20bbd04e784bb42116098904d880c342bd20f45014f80c24270a070906778424c082e065305588162c16d9015580268244413fe0f3d049a8299c081e0a730517825240926171100aa80ad4031a0031048d8128411b608510467810542c2612c1046084f3c11e604b1047a851e4111e16af025dc307410cd04b184ea8103c14ce0a730935810bc19f6071f0a918219c111e06730257c2544049b024d0b8341286042600d9049a829cc145e094904c4826c41e8a070902508232c109a10970b728105410c611c7047141286056a030d014f833bc13620989010982524139e160d01848128425f6175f04258425c2dca08410be58215a094309890109810542c2608bb084b85b9410be11c704644124e126a09cf047885af4092e08df046982624136209f700188425c04260855043585b94082a162281c0c27fc13e609cf0533829cc13de0a2f05268103c1662094901ac80e042d7a092f024b40e0613fe09f304e78299c14e609ef051782934081e0b3101ac8124c1292133701c080eda063f031f086d85794001a160a81c0c124c156e133705b684f7407020a670539827fc13de0a2f05268252413e609cf04ea833b4081e0b31071d8344c07aa016301ac8112425c204a10201812740a5200cf02c5853bc2a1604ad832c8174409570ad70254c16c422aa0f328250c26c4139e15f5016284eec2115049d87718100a058b09b1010983d14061a02b5014f80564131215f5016283c8c109904938533829cc13fe09ef051782934129209f304e78275419da040f09b284d7c13360691001d82cc41c76049701ea8058c06ae0449006c808942e2212e100ac80ad40426027501db826c4061a0b9707a280a7c0e1202c502018195c0ca60fdb078c8162c11a216e5047d40ede25da03b7046d4081614ce0a7304ff827bc145e094904f98273c13aa01ad06768103c1fd60ac1056382b2c08e6136505dd85b0c26be0707001d80d34176e0691052682d8c1c7603d500b180f04089201c3028f8125c0e1a056302918127429e605d309028124a038707190314406b6081e0a670539827fc035a020502698070c0ab6136b07f58273c13de09f504f982b04159604a08102c081426d609f5025140816081e0a6704ff835d4035a0ced026f80d3c069206b70102853ac1f8e09e1056082b3c1775020582078299c13fe04df01a4807040d9206b7036381a941266034f0007813741aea09b104c4829cc139e09ef04fa84d94145e0387036582524149a069f07d88084c28c602050ba380c3c061a06c5017f812a42c2e125b01ea8189c073d04a981ca80e5c089204a58a788195205ff08f90b84823f2035b0ced02078299c14e609ff017f81f8c091207b30467854642ed601310b49806b4094604df026e80d3c0692000f035285b0c070e0ac10365827840d3e0fc70976827bc145e0949025284a2427a6011f00908230411b60a0d018e8585a094b0a670539827fc145e0a4d04a48103c0d4a038704f084bb40d3e16c3036582614001e08cf04d3823c40af20627047780f54133e0f350b0b82d8c10ce03950b0980e4c0bba11c7046080ebc11e608f5081b81b3c259504a382078299c14e609ff09b583fac13e60ac10b6180d22035b02ff046785dac081e0a670539827fc09a6136b07f582394139e09ef04f982b04159601ad0250c28bc26ca0bbb0b6180d34176e0a4d03488147c16c6071901ea818a205ff0ced02078299c14e609ff017f84dac1fd609d504e7827bc13ea09f3056082b1c15960473051784d94177616c309af825240e16003b01a680d24176e0b29052681a440e0e055705b1838ec02c603c10224853c414ba049502a88125c044a049301808481417060402824bc273c11a608a50b5e8269c092d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6c30499827bc139e01ad005780704039201b907a784bb4119e08db02bc81274063a08ef0a2c84aa411ea16130b41840dc118100af8207802cc14ce09ff01cf827cc06920a73035280e1c0d3e16c3036582adc069e000f0499827bc145e0a4d04a48244409460f3d04e7835d4035a0ced016280c74255203950b098579c072e044907d880ad4042602750a2e812c416da06d102e8812d4097a00af0b5e804fc118900af836081b2c0d8600db018680a7c054206d3036a8133c219e10d9025983f9415ae1509032d802ba097b12ed04608047c27a504b5836182614096a06c502748199c0daa03a9006d83d14054204b9817a823d2075303a90478412c6081e0a6704ff80d240d8206cb036182614069e) (ReplayFast.packedGroup 0 0x15f0ab701a78003c0946))))
def a16 : List (Nat × Nat) := [(57,0x2580ac03e81d40ba03c01800b404800c), (87,0x4001d20e006c034019c0c806383041700a9053029414009904b022010e0680248104048019), (89,0x8003641a00ce064031c1820a90530264092041), (167,0x1f00d403c006402a005), (169,0xe006a032014408403401800b0049023009003200c), (170,0x6803381900c706082a414c0990430210092041), (191,0x3e01a80c804381e00d0049023009003200c), (198,0xe6067032018e0c10548218082029), (214,0x4001be0d0067032018e0c10548264092041), (225,0x2000f907b03d01d00c105c02a4082029), (258,0x19c0c806383041520a6052026410c041), (294,0x12e07782b809e04101b80bc05200e), (383,0x7e02a414c09903e01e00e0028), (399,0x1ae0d405c028013809904a8210030015), (448,0x1d20ce064031c10c046), (463,0x6c034019c0c806383041520a604c8218092041), (468,0x16007f03e01c007802e01600a0020), (475,0x70035019008403401800b0049023009002800c), (479,0x5801fc0f007003741aa06102c0140082020), (520,0x10007e83e41e80dc06c03041780b80510264082019), (522,0x7503041740ac05582a4082029), (524,0x19c0ac037817c05800f), (585,0x8003e41e80dc06c035c1aa0c706202e00f0054), (587,0xf806a033819008703c01600920460120050018008), (590,0x1f20f507483781b00d706a825812a056), (592,0xb803c01c007f034018009e041), (593,0x3601ac0ce064031c1820a90530264092041), (594,0x2000fd076037c1b80bf05e027012407c), (596,0x3f81e20ef075039819c0ae), (597,0x3f81f60f1077839819c0ae), (598,0x2000fe07e83d01e20ec073034019c0bc05802b80f8070), (599,0x9703bc15c04f02080dc05e029), (600,0xb805802000f907483801bc0d806b835419c0c7062030415209904b01600a0041), (604,0x1fc0e004081e40c0041), (605,0x97038015c07f030013c082026), (606,0x70033019008403401800b0049023009002800c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84d00778390a05e30989013f80bc401de138d015c84e541f4a08e68178c212c202609a9071640ae604fe0989007784e341c86139507d282342056f12e104cd823c4114207b306318206c0fc208cf04728236c10a2168704338223c11e600d90a7e810bc052a03010077809fc11ea0ebd00fc80acc05e202b90bba8043c1c96098307ca4016e1336005b0478822840f660c63040d81f8411ca08db042885a1c111e08f3006c853f4052a03010077809fc056d005b802d80c3c060e030d047b839ec11f9005b84c48266c139e03b3002d8570c11d216bd046985144125a14ae81d9c422c11b208cb049680ff201ef099b04e78103c14ce0a7302248044407f203b3007b8422c11b208db0465824b40907098901fec26a41fe900f780888266c07fa08f1045081ecc18c6081b03f08239410a216870447823cc01b2027f0a7e803bc052a00f7015bc3af4056602b701558043c1a860f9908af40ff6022209cf04c48016c2b8606790b5e8234c10aa11af0496852c200b7098904cd8016c11a6084b04448235407f600d9013f803bc01ee0bf1075e4016e1352005a81fdc2334210608d2802dc254400b60e3f0a71807fa00b709cf015d83374125a005b002f85af400d60ba50a0240ece02220a7301d982f240762098904358571410c6086104368219410b600d904d480a541c5903b3808881c0c14e603fb01d982b6415aa0adf056e84524180a03fd089e8219c10d615c50431821b4131209a9006c845a41c5903fd833c81c7c218e066b04338218c152e149e81d9c1bac25de12f1052580ecc247103fb837581c5c0c16060d032e82ab4218e12f081fcc1bec07f503b3838284a4206430a6d02078299c14e609ff08108278413be0355082680d34145e0953052b84eac21da1541037d81bc406ce0427037e83f2415560ac705658473c07f20a810057c1bcc25ed003182078299c14e609ff001881bfc090a06b9024182bd426ca10ef01a38015613c210208018c103c14ce0a7304ff802cc015e0111021f800c4126606a504c281adc2d860387055b82b040d96069f07f583f1c139e09ef0517825240392005500e0806e41e9e08cf046d81a2c134e0fab047784aa4250a039305e440156016600af04ff829cc081e00310b6181a94070e0ab703658072414ce06b7056083f1c13de0a2f04a4827cc139e0feb034f8261402220055019081a2c0d0604fd033e842d4069e13bb00078084c27a6011f009080ecc141a12a9092d80b1411ba0dcb042640ece097a08c301cfc22ec26aa08c88190c27fc081e00b30057800c414e616c3035280e1c14ce06b7056083f1c13de0a2f055b81b2c0392005504a48273c1fd6069f04c2824cc087e0111067682db40cfe068702dc80e7c1f560f27019084aa427a616130af380e4c023e13bb01d9822ec212e085e81cfc273c130a093300a9805fc136200db072c80ad4042602c506998232c068b0ed1047140b1611c200030201407260d1a068f05b6401560d6e0ac107e3827cc13de09cf07f581b2c156e093306768299c25da09b107d88084c00aa0f2707198422c09fa156105b681a1c270900558533810fc139e12ed04d880444130a14630b7583b1403fe06c504a481a7c0d960ab701a28003c149a0055018e81b042552161308498517403be13850343851bc0d060dd4802ac273c25da091104ea80444211601550ab083b44270a0679083c400c6016600af021f80444081e0a670539827fc0062136b07f58128c122209cf04f7827cc15820acb0239828bc069a0bb709b282eec26be0949052681c1c00760691059885c94078203fd002a85f3c0392051f097681a2c0d0609b1083b84e1404460dca80e4c5014018a09cf034681a3c0d020497083b8089422d216f6802ac273c00aa068d034781a04092e00d90112845a427a616f7009bc048411b9005580888147c0d160683085a806b40242084d046e85ec411c1003184ff8103c14ce101f0059802bc087e0111053985f04026e091104e7827bc13e60f3d080184f6c145e034904a48293409a604d5027f813f4063e0ec5059880e7c070e0935002a81f5c0f5a08cb046784e1c11a6015504c485afc18da02130a8d80c24006208bb05068212a00ab09ff05398103c0166038704cd82eec177a093504f78299c015e043f0762824441e7a011104d383ec4056a0213013a8072400aa02c50018812d411e208db014f809fc11e60687033c823bc1be208f4825ac09d4042602b500ac8269c13fe0a73020780e1c133609350533828bc1292011104c483d0404020ed1084b805cc096a084d04718218c0cfe16f1084f82372096b09ff05398103c070e09890088807fc0e120a670ab080c24097e06870bc882e84096904bf8baf8584c118d04b5822081a1c2a8612030b518230a058b09a704e781104022212ed084585af42bd2098907a283b4403ba029f09c2841e40e2a154280e4c084c056a09a7049a8299c14e609ff04f7828bc129209cf0059802bc0222049701db80364053e098907a081c54127202c50845807242a020309096f40b16134e0a670539827fc13de0a2f04a48273c035a02c5008f8584c200d039f8533829cc13fe013704f7828bc149a094904f98273c122200b30057810fc19da040f01ea80d4406b203c101ab8058c07fa015504d380e7c25da08db0259c04840359039f84e7804440166040f0539827fc131202c5084585af4280a00c900e484d7c266e0b6d0afa81a1c080501c984c48269c139e00b300e48084c212e156107a283b44242a138500ee85f2c20f102c584d38273c125e049700d680484109a01c90109809d41da208e3033f819e426f608e080e4c103c14e601450b8884cdc26c901ad849783a3202ab07d703d68232c119e138704d8831b42a320ffb0a8d404de0166015504f080812016709ff04fa82b3c2ed6136b07e382dcc026e06b70a1480c442f8100af80d68103c14ce09ff00598128c073e09f301a4802bc0d920eae8057c103c01660a6704ff80e7c13e60349053981a94070e069f0b6181b2c015d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6fb0213810ac07ea0717030982b9c056e021b04788233c11ca08db04288219c11e608f5006c80c0401de0e2f00fc8308405e302b30af540ade0e3a0fd0810dc26241336021b017880c1c056e03b28178c23ac11aa08fd08df82402056f098904cd80764056e16bd0469823fc125a02b984d4851f2056f098904cd803641c5a09a9046680ae41095021b84cd821ac108208630436821941d2e00d9015c4016e087e12e105398016c056e02f1010d80c1c061a08fc8178c10fc0e3a15c5014ac10b42a16174307e84086e1336021b04748234c10aa0893047e803bc018a0e42810dc2624133609cf006c80bc42fa617d5047084e14112a01ef0a28824b4052a02bb010d846a4198102f18178823641196) (ReplayFast.packedGroup 1 0x16e26ca0a2f01a480d341ec20707001d81a441292047702888293416620e3b0b9280f540782016301ab803dc25c2043f002d810a42aa2))))
def a17 : List (Nat × Nat) := [(24,0x68033818e0c10548264092041), (42,0x3401700b0052828814009904a822010c018), (45,0x1d00e606b03501a00ce064831c1820b805802a414c0a5051028013209604902381100870420118082018), (87,0x7903041740b405982a4082029), (89,0xce064031c1820a90538264092041), (155,0x1e00d4038012408a005), (170,0x70035019c0c804f027012408402c01380920460120050018006), (214,0x320108058028012408c0440120050018005), (228,0x8083a41c80e1064031c182068), (330,0x2000fd073039019a0c105f82f016a0af051027012407c), (347,0x2000fd07d03981c80db06683041780b50548288082029), (348,0x38010007f030817009e0300178080018008), (354,0xfc06a032010e07c03401600920460120064018005), (376,0x5e410005102080f8078038), (400,0x3a01a00ce06383041520a504c8218082018), (418,0x2c00fe070035010006102c015009e020), (463,0x2c00fe07003381980710308160098020), (473,0x1c00d606a033810808003081600a803001780a404000c), (508,0x1820be05c02dc1640a90530258082029), (509,0x1f00d606702d80ee04e), (510,0x38010006102c015c09e0300178080018008), (577,0x38010006102c015c09e04101800bc018008), (601,0x32010805802a81400920460120050018005)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34904f980d1c0afa057b02ba82b04006212e7002d8407c14e6082507ea81f9c11a608a5041181edc1862128f047b850742cf60b99069a8118c09be04e30197853f41e62031104ee8253410fa08930481828bc21fe12f90056823fc0d0216430217819ba015b00c104cf826ac05f200fb05808090c04e60271013c805d41b8a00bd00fb807f4211d005782078299c13fe048101a4827cc068e057d02bd815d415820479001884b9c00b6101f05398015c15ea0387081080c5c0622031b018c82774145e0a57097c8544c1cf2036d01d38057421ea0ded0271802b411e208d3047b8237c1312099f0bc780a2c05270f6f09f040a2e01ee08fe8056c27cc21ea03370271837b414ae1289058f802b412be096104b180a2c111200c9007b8235a05170b1f0144803dc110208e3047a83184112e07eb04538209c0f7200c1068480a141e6214fd015780aec29ce0903010084ddc20dd0289858f80324111e11c104484057608c6069b072a402b625120a5704a9827cc21ea0ded027180cdc015a015d006482224043b1683044840326019213fe80aec03dc110208e30a9d8332c1a1100f78b21819aa015b02bd066a8508200af040f0533827fc0902034904f9815f40af605750560811e4006212e7002d81bf421ea0b99026f8138c065e005704a48255412b2095b04ae802b425120b1f0be1803dc13a6081d040b83bdc1dce0279013d805dc1e8a015d038081c241d5100f7858f803642512040f0533827fc0692032f053982524145e12f904ac81a64068e101f081085e4c019e08cf09b782f4c06ae088e8067c299c081e09ff01a380c44062e090f058f825542f8600d909448257412b60349034c829cc01ee00cf0a14841042816142b00c2855fc2d1e042f02d78057e1d1e128a807bc2c7c2f8600d909448222410e2088b0a15806142d1e157f0217816bc1d1e08948067c242c121a0b1f006c8257412b2095504a4824dc133610ff06658335419a20ccf015080a7c18020bcf003483d140526028904e2801c412ea015f0605402b614ce0a7304ff828bc25f2040f01a481a6413360347080f8209411e208d30947823dc112617930188850742f1e08df087f8333c19aa13e10131823fc0e22164309274015e081e0a6704ff80d2421ea032f05cc81a641336034705398033c015a102104ee828bc12a6005704788507411ee089304c4826d40439005785338103c13fe0347018b84c5c06320349034c81a44251203010be18379c053e02af002b803dc043309ab04da8233a00af0929002b849cc281500f784cd83364131208cf09b78497c111d00ad84cd8274c10420ba3041282044103a0f0d076b83a7c25b2081709068467c250e098900564033e081e0a6704ff80d2421ea032f05cc8266c203e0a73006784c5c01ee11310a7582dc4251e0b73090682dd4244a0ed7074f84b6413120ef708cf802b61d6e0829077d83382014f00e9076f802b4005f002f00534033e14ce040f04ff80d1c203e03170067853ac16e2128f05b9833bc1e160e9f096c834341ded00f782078299c13fe0349019781a64068e0a73098b810e4204209dd05178254c21da0219043f803dc06b1021985338103c13fe0347018880d24065e0699080f808640516071f0b21810bc0cde066b033c81c4411e608e1047e823e4135212890b47410e613a6080f040c82084104a12d9040b848341dce168e81acc4c5c081e0a6704ff80d24065e099b01a3829cc204209dd05178254c21da03d30145857e410fa0879043d822042512030d04c48470205170a670207827fc068e031101a480cbc0d32101f010c80d64081e0a6704ff80d240d32099b0539826241352028b00c2c2624081e0a6704ff80d240d32099b094480c342f8611c100c240866081e0a7304ff8119201ef13170348827fc081e0a67080f829cc0826041d021c811042a220b63057b85d0c13ba0a2f04a9843b401ee02190232c232c119e08d304448508c2512030d07a1843fc12520cca810cc27fc081e0a67080f8086406b308f1024481ecc26de0bd3044784a24163e151701abc497c053d021984cd8103c14e609ff04c4826a40432028b8a0e8224c043b10ff0494833920433098904cd84a24061a17c708e085a94030b08e3044b854ec17aa012984948497a01ef15f9043e821e410f6124d094482624285500cf820780c5c0dee14eb075a833d200b7040f0533829cc13fe005500678120400b500cf84ff8103c14ce00f704f980d3414e609ef05178293412920bb704e78244400aa0a6d080f800c4273a08ab04568003416620e3b01ea80d4402c6035901ab8211c132e00cf09b2804a427960aa9056382b2c043208b701fa8087416a60184810ec29cc0d12070d09eb8112400ea0b6e810cc4f2c15960ac705398103c26ca084704cb822ac14ce09ff04f982edc2e3a00ef00c284aec043208b30b0080842043300a1095840846108e08b30110842da030b08af038385c541162051f04c4826a403860ff5021f8499a02530a73020784d940e0e171504238265c13fe0a6704f980d341222139d05db822b4001a0813044d81f3c0f5209ef05178252427b604fd0458822d4131209a9006c80c3408ca08b70145803bc03b20e2d013f84b44060e021101678086404160f93066e804a4043a0fa100c2852e4205e094f04e6837ca08cb08b10186826a413120a7309b285c5407ea08b30a1580884085708b90815810a60cf211c7042e40fd6014215fe8067c27fc01ee09f305338103c069a0a7304f7828bc149a09cf0488800c4273a0bb704568003416620357080f829b402c603d5071d822ac2c3a0055097382b041f9613db027f813f4116208b505b684f74060e08b7034385b4c019e058b032c84e3c0ba21027056b854242a160f330190c447c11090307818680a2c0437027f060a403de13fe0a7305338103c00aa0a6d081080c8413c20ac10240841341f850055853680d24068e09f3002a4016e14da09ff02078299c203e0031053980c84139e09ef04fa827cc21c2046702308119400b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa6704ff81204069209f301a3815f40af6003109738407c14e6015d069a8030405ea00c9040882224163208910b3d80c64133e0b0104388417c1115015d853381204069209f301a3811e4203e0b85087a8408402ba0d488060c015c081e0a6704ff81204069204df006083bbc26b608288060c103c14ce09ff024080d24065e04e3026f802b400ae09f301a3815f40af605750560800c425ce005b080f829cc2042167b018882774145e00c1021f8544c1d5e01f7838680e1a0183017504408225c0182123f047d80c2c14ce1647015e830042cca08c900fb811040d12166904808166c2b82039880fbc23241b9205650291814b42aae166880bac1a04017b16430337402b600ae040f0533827fc0902) (ReplayFast.packedGroup 0 0x271853980cb421460b85087a840840dfa121908ed84be203fb00ad09448015c081e))))
def a18 : List (Nat × Nat) := [(23,0x13405a00f007003501900b4052014), (42,0x1b00d006382e01600a50500264110018), (43,0x3a41c00d0067032418e0c10548264082018), (45,0xd0067031c1820a90528264082018), (83,0x13409402d00ee06802080e006e03501680a4028008), (86,0x3a41a00ce064831c1820a904c81e0082018), (94,0x8003fc1ec0e6072037817c0a204f027012407e), (96,0xe906b834019c0c9063830416c0a904c81f8082018), (100,0x1f00b603f81e40d005802080dc04c016), (103,0x3e01ec0f007003781b00d706a03381820b605782a41480a204c821810a079034018409004602080a403000d), (123,0x7f83d81dc0e6072037817c0a204f027012407e), (148,0xbc821809e04601b80a402c007), (174,0x3a41ac0d0067032418e0c105c02d81600990440120082018), (175,0xff07b03b81bc0be04281f80f8006), (186,0xff07b03981c80e106f030417c0a204f027012407e), (194,0x7f03e01e00e006c035c1a80c105b02a414409904301e40d0061027812008c04101a80a403000e), (251,0x1c20c105c02c01520a605202200c2041), (254,0x74834019c0c9063830416c0a904c810404c018), (264,0x78032015808003e81e40a004801e00a404800c), (268,0x7003380e2051), (269,0x16107c02000fa07903401600aa038), (270,0xb803c016c07f034013c082036), (312,0x7083601a00ce064831c1880c105c02dc1520a4050026412e0880430120082018), (324,0x1f00f007002d80fe079034016009e0410180098040016), (325,0xf807b03b81cc0e406f02f814409e04e02480fc078), (329,0x3c01c008003f81c40d006102a813c060020), (387,0x7c035c1820b804c822010e07d03c81a00c205802a813c082038), (400,0x7f03bc1c00c805b01fc0f206102c013c090041), (506,0x3f41e20e8068033418e0c105c02a410e041), (532,0xff07e83201820bc05c028009002e), (533,0x1fa0f006403041780b805002000fc071034014009e0480180080018008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1051049380ada003f0a730207827fc0d4a0af50533835d429d60a19072b80c440682106b09258254c20c6098504d580084003e133f060081b3400e2085504358440c2b820be5046280e6411f9007185398103c13fe06a5057a8299c1aea14eb050c841ac24960e5701a08007c180206cd01888254c20c60985094480c6400e2084d04318440c26760be5045e8238407330ddf0bd3401c601b6128905398103c13fe06a5057a8299c1aea14eb0038835c4176a0d47043f821640cf20fdb01e980a0e082616a48038c254c0d420a730207827fc0d4a0af50533835d429d6098501578332c19b213530141839e410e20845007480a1400e103198487826142082140b0be780a1401d20d0901578336400e3007106bc400861356031108318243c124e0021082085074281617cf068480af42676109f099f83004251615c90aeb8509c17ca105880c6c0dec14e6040f04ff81a9415ea0a6706ba853ac0afa057b06c2828141d060e13092580d040622037f018c8258c124e0021082084144283a140b082f8063206ff011102248106c06db032d01acc23dc060208f88196c0c2c060a08fc818cc103c14ce09ff06ba8007c056e09ab00c640ade12a606a105398103c13fe06a5057a8299c1aea14eb0828823dc11ba087b09448342419961353044880a9606ce0282800fc29cc081e09ff035282bd414ce0d750a7580af4003e10410a0e8351c2815001f815e8254c0d420a730207827fc0d4a0af50533835d429d60cd506a28007c05060e790449844ec10e10283835081b0c21da12a50a5e8290c0a9e03f7027481abc04e30aef097b40636133e0a730207827fc0d4a0af50a75828140d5606a1084f830040d9a107101ce82f74088203a10b53852f40cd9015d835080dec14e6040f04ff81a9415ea0a6706ba853ac0afa057b0973854ec247e08ff06308235c11f6166704a68249c1e62090300ae850e4140a0e8309258238c11020d47015e8332c267e13530437839e4112d015d847d8267c11fe098504ff8440c119212b3091580c64110208e300748351c050a02af015e833641af2007106004031e130a151309b083604145e0d850a9d848fc11ae08fb0b338232412921063042b82534124e1064805dc000414e6040f04ff801340d4a0af5035b800c414ce16c3087784d94159e0fc90714813ec13ca0d750a7540006009a06b703528103c14e609ff000085b0c26ca0003856783f1a0003003103d4801342c361515045581f4414e6040f04ff81a9415ea06b704c28299c25ce0ac109e583f1c0d86091104e7827bc13ea09f309c0828bc070e13fd04a482adc000608b9005d84a240dae00db02bf81b440cfe10bd04c882544000216c1092d80a94115a044902128031c031a028300ae826a4061a01fd866c82ed2031b04d308c085a9a02bb08b9033f84a2425ce040f04ff80a0c0ce60307007fc409c116d00c7833f84a240cd205b5033180a0c1352030d0183833641ad208b68000c19fc14ce0a7304ff828bc0f52161b0a8a8103c072a03510b0980e5c089208730454817440cce00010bc6819a41fca01250867822b2017707d10533822d409fa067d02fc85164069e03d500078293425520b6301ca82c1c2f4900038533829cc13fe004d035b82b041f8e09ef0517825240d4a040f04fa800c40f52091109c084ff4070e09f309e584b9c2c36151503e881f3c29fa089b063283f4c11560813057a826140db60003045a815e409fa08b301a78267c2c021683017c8003c149a027301378356c2056085d06af8542c25c204270216825bc110a00c705e6839d4108e0351043983ff41b8a130a8001c01340db609ff05398103c0d4a06b7056083f1c13ea03870533827bc145e003109e584b9c11561289036b8036c05ea000304cb8264401fe0847042e80e4c076203af021f8109c0d9e0885014783aac0d8e01f301414000e158209ff05398103c009a06a5035b83f1c13ea0387055b800c425ce06d702bf80bd425120a6704f7828bc129207a9048884e0427fa09f304e784f2c2c361515045582bd4130a00bb092d80d44054a08ad04238000c0d0e16d300ae822c42e3e09a9015d851dc1a1e005a80aec299c0d9204f90bc34000e0f52091109c08000c108e02f5006d81b5c2512161b0a8a82614116e027f069980c1c01de02b3016880a9c05560d8904588043c1b16002d0a5c813e4039216e904bc84c2a017702f5006d81b5c25120a670517825242552087301ca8584c072e0001045482694017608b7007680a04210e0c0c805dc21cc0da21289036d81ea42c36151504c28299c0db206870b6983f840ba200bb027c804ee21ba034e805dc0bd41162148b088f8016e10ba04270442401360062040f0539827fc00b6004d03d48586c115600570560802ec070e09f507e3804ec29fd00bb84ff801340062005b002b82b04279617c10973822ac102a040f05338407c14e6037f04cd85c540d22020504e7827bc13e6100309ed828bc069208ad045882524149a0707027e8262413520c03045a80364061a0307045b8105c02ba16d300c6822e42916085d0213802ea031b06870389815c4082e094902078299c14e6126b081380d2c2a8614ef015b856dc2335015d8458826a4116611c1021540306085208b88056c2ad42789005784ff82eec21de09f5056780632009b005b00188103c14ce0a7304ff80134177610ef0537827d4159e06fd081083f241c5209e30be0401360062040f0533829cc13fe12e70240815ec0afa034904f9802b42512027100ae8030405ea004d04e984abc1dfa0821040883c34102e120d08cf4013604e209ff05398103c0062015d00608299c0902034901978137c03fa00ad09448015c13e6034702be815ec25ce005b080f840842cf60311018d82774145e12f901b680e1c0e1a120700268414400870043044840136009a03590196821c206b3099b017a843fc28f2142901abc0af41601032d84cd80bd4111208950580809bc24e50271802b8103c14ce09ff024080d2413e60479002d800c404e1) (ReplayFast.packedGroup 3 0x2a584938254c1996135301528222202eb08d104ff80d0409be04e3019784a641cae0e13045d8280c109601750b2184594119e066f013d819e4031b0b95046a4007e000200bb02bd815f41582004d035b83f240062047902408057400e209ff05398299c081e06a5057a84b9c1aea14eb03508031c06f6057504c28063420c6001f06c0828bc20ba121104ee8280c2c860e33000d8137c09c600f700ba819bc0cf2039d084f8414411ee08c30477823e4129a0927066780c62073b027b015b8507426e2136f094580c66251201df00ff40ade129a0d248038c299c02220021047b80c3c1e9a08f08010c2c7c061a123a800fc29cc081e09ff035282bd414ce0d750a75828641cae034108358492c003e))
def a19 : List (Nat × Nat) := [(0,0x6803381900c706082a4132041), (1,0x19c0c8063829c10c046), (15,0x34019c0c706082a414e09904301f809e041), (16,0xff078035c1a00c104c82040f2041), (33,0x1e00b603800a404e007), (38,0x68033818e0c10548264082018), (43,0xe8067032018e0c10548290132041), (45,0x1900c105f812006c02e), (56,0x1fe0f8078035c1a00c90608264102041), (86,0x1d20d40640314108005), (93,0x74034019c0c706082a4132041), (96,0xfd06403041780b805001f809002e), (99,0xf807803981a00ce064830417e0b0053828814008804302140fc068024010404c019), (127,0xff07d83c41d20c805482880f8048), (157,0x7e83841ba0d805c02d014009904b0220108035), (174,0xfe07483981b00ce06483101820a9053826410c07e0240118082019), (186,0xff07803981c80d7067032418e0c406082f81520a4051026412e09204282000fc06802c0138040019), (198,0x2c00fc070033810006102c013809a020), (254,0x1fe0f706b82000f206802c01400700300100038018008), (312,0xd305d02d0166032), (321,0x8003fc1fa0fa07b035c1820be05e827010a07e), (338,0x17907f83981b00d7067030417c0b805a02a414e0a004c825811e088043021409c0460208098032007), (347,0xb8821809e046013006402c007), (406,0xfc07c02040e2041), (427,0xbc83c010007f03881a009e030), (428,0x1f80f807802040e0041), (438,0xfc07c03c0102041), (447,0x1f00f006082f81700b00568280102041), (460,0x3fc1fa0ec06803341880c105c02c014009e04e024811804c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3530952838cc20c606ad000d8137c09c604db019780574051202ad015780a7c057602bd00ff81b14099a08e3015980b5a019f002102318117c08c2040f0533827fc0002047b06ba811f41522047f0b5a82a4c12d2034901a38137c09c600cf05dd829b42cc500cf82078299c13fe0349019b80cbc16060347018684a241aea09890537853ac2262120b04f0843bc13360049006c84a94019e010f00fc806140192028904444061613fe0a670207835d429d6120b0581854ec11ae088104a68061203f3071f01594043e017609290672848d42afe1230805dc41042afe128a8010c103c14ce09ff0000811ec1aea047d05c2800840692034704f9853ac13c210ef05dd81bf4225900218207829cc13fe06a5035b85b0c26ca112c8000c103c14ce09ff0018801340d6e0001005d84b9c158205750240815ec0afa0d75000f82444139e09ef04fa827cc08c2034f00108570c021e01f9014ac0c04061608f880fcc036c2512000f04ff829cc081e06a501c38299c145e098500fc80a54054e02bb015e80aac05a208e70ac783a1c2386068104488430c16420cfb0301829e407820311835784bda05a3099f04d584cfc250215c1084f8431c10821613042f40aae26ae08f904d584cfc213e02998863821b2052b00db094480a840daa02950475835bc21860894814ac4a2401b602a1036a834cc181a02950359835bc233a031d046c40a56081e0a6708618222c22f2119c80fcc036c251209ff05398103c0d4a0387034f823342faa01f906b780a84225e088880fcc2344133e094900fc4043e081e0a6704ff835d4069e0021006d829cc0d4a0387034f828bc129209cf09028043c119a08d10bea8235c133e0d2900fcc0aac057a1281045d82834109600ef8077834fa021f1205006d84a2414ce040f04ff80d3c001e0a7305178293412220d7504c28043c11ce158f047d807e412560d29089c80aec11220e8708da854240d92043f067f80a06152e05608087c48142b8609ff05398103c0d4a0387034f82524139e09ab008780c7406a20281042b8372c1201028184cf8036c251211df0b41823641b3e17d28087c26ac240a00db094481a7c129209cf04c284aa40726010f099f84a14057a092b014f85794050213848087c26ac133e1205006d84a24021e086508ef821ba021f099f09028036c251203b101d78109c0d9e11a08010c003c13fe0a73020781a94070e069f0533828bc149a094904e782bd4130a08d3047b85af4133e09ab049580084072a03510b0980e5c07260b63043e8231401a202950196823f4250a00ed057f821ac04e60e7f0bcc8043a052b09cf0b5e824ac11ee09ab0474826140db202950088810fc0cf212850bcb801c42cdd0295847b8299c08920e1d099483f6c2a12166f0449802a605f20071814c85c82004308d3047b826ac139e16bd0533829cc13fe0a2f052682524081e0387057a85b042362085501e8801c41b9612850010823f410d6166f06af810fc052900a5899483f4200e30111018785e1406590021842a823dc13560dcb0942823f407a6086a800fc103c14ce09ff0000802ec09020d7502be815ec0aea0ac1023c800c425ce0a73002681a9415ea06b704c283f2429d6001f01c38415c0d3e09e104ef80d5420c60e3308f2828bc003604df02718136c065e12f900108234c283a08f7042a821f4112609ab007480344018e08ff003880acc11fa15c10139809bc056e010f0a61802a411be00a5036981322018f02f90b41809cc22b100218533829cc13fe040f035282bd41aea14eb04ef828bc13c20e33019784be40d5a0953000d8479406aa069f048784a2401b600c700ae80084055a02af014f80af405a2123f047d8215c11c6133b07948240205a31289006d80abc053e02bd015d8418c130a0a67021780acc05a20441034080b5c099204cd02f882b940d8a0ae1033580e8c0d9e0b110aa48484404c601ff047740b5e11ba084d090784cec11c102d18217811241d12066d0b2185a2414a60ae1026782374241e109e8157c299c0da604c904718379c056608e08156c036c20c602ad043d8210c110209ab021780abc057a0d33043f80ace0cf2168d01e940abe1102087b084f84cec1d1e087e8156c036c130a0007068480a9c055e002d08828249c01d217ce8010c00842409015d8944829cc081e09ff035282bd414ce0d750a7580d5413be09e1034f84d9c11a2084b0185803a402ba02d10157809b4220a08ca8136c1b0409920f29026681b4c249208d480aec34241ce204c908994031e01b6035504c280bd402ba00c709b38212c11120f7f08ac4057605ea00db04c2822441e420853068780acc1e4900c7817a8418c1356168301218467c24120df901398211410e202d708304007e14e6040f04ff801340d4a0af50533800040176048106ba853ac158206b707e4815f40af60479001884b9c06f606a1000f8031c04da02f500ae409b6283a08f704a685a0c04da0d45044980d9c02eb0c1d043540576018e06a105398103c13fe06a5057a8299c1aea14eb0944805741f76034f000780c5c13ba0a2f04a9805d406221353019a8224411ba087b01b383b8410d202ad060e40cd6062e00db09448267c2d061209090f80af40d8e029f06f382f4c240e08e1018cc342410fd031188288410428161683015e83b8202eb00db04c2805d406ce02a50828857241356123c8152c249c220d0175806d82614019217e108838571a02bb128904c2827fc00360341019a803241cae0e130bf0849042b8e094908318253419c900c783508234c11a2128900638006c066a00c904444031e133e08d30350829cc081e09ff035282bd414ce0d750a7583eec069e08cb018b80c4413ba08770a14828bc1dc2092704a980ab419961353044480d9c292e0860800fc01340d4200bb01bd829cc081e09ff035282bd414ce00010240835d429d60ac1035b83f240afa057b02ba811e4006212e704c28031c02ba0071000f8234c2512017507dd80d3c1196031701888277410ee1429051780a941a11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x153a8087c0d4c20c609e104c48249c005a02010087807cc129a02b30672807e6213608c88087c22ec06120f290465400b6124e035308318082c199e0185091784d9c11a2127f04254001e14ce040f04ff82784068e0e33000d80d6c06a6030d094482624000e010f026681b1403fe02cf0105807e4030a08d101368212a000f00db01ad80d4c061a098900ae8081c041601f9049380614005a000709b3407e626e2140b0945842ac28350185849383d7a02bb030907084043e11c21041091882134117a092708564033e000216b5018684a240042045f02308103c14ce09ff023d835d413120475023e82a4415260a2504b4829cc019e06a50b618036c15ea10ef0350853ac0d3e090f08808492c13c2) (ReplayFast.packedGroup 1 0x1e13c2035301ad84404068e0e3308318036c0d42001b026d80cbc254a000700878414426e2140b0ae38506c01d20dab008b845640566))))
def a20 : List (Nat × Nat) := [(0,0x34019c0c706082a4132041), (3,0x1ec0f007403981c00d806b83381980c706203041700b405802a414e0a50510280132092044021810a08003c81840b00500230104050020), (15,0x68033818e0c1054826410c041), (16,0x6b03381920c706082a4132041), (22,0x2c20f006703301520a5043021408c041013006402c007), (56,0x1fc0f004001fc0e206802b813c082037), (82,0x2000fd07303901b60cd05e02d414407c), (84,0xfe07801fc0e206802b813c082037), (93,0x3f01f00e006a02d010a08003c81a00c205802800e0040006), (99,0x3c00fe071034013c08203801b80d405a020), (103,0x1f00ce064831c1820a904c81e40d0041), (119,0x12c05601f40e204101800b404800c), (174,0x5801f80e006602000f206102c01540a0020), (186,0x9703e015c07f03c013c082026), (194,0xb0821809e046013006402c007), (252,0xfe06602b00fc00d), (320,0x8003841ba0db06c0340140060), (330,0xfc07802040f2041), (332,0x7f83f01dc0c105302380f802e), (338,0x2180b004601c009804001900b005001c007), (345,0x3fc1fa0f606b83041700af050027812407e), (363,0x17007e03c01a80ce05601e40d0054), (392,0x7903041740b40598264082019), (396,0x5e01f80f805a02000f807903401600aa041)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe30051403160cfa085d00ef838ec238d00598207827fc14ce0007000d827cc069206b704fa829cc2d860ac107e581a94070e069f036585c24069e000f0ab58244413aa0ced0000825a400b20e5b0ac7823440f6a07e504518207c1206011f0a7e8230c151a08ef00e080514042601570b72823ec28b603d50369821ec01a200a30080803ac01c6106f0a3140166081e09ff05338001c003609f301a481adc13ea0a730b6182b041f9606c3035280e1c0d3e0573036585c24069e000f0ab58261413aa0ced00008287c12d2099f002c8031401da12ed094f85a6c114207b3040d81f8418c6011f0a7e803ec10f200d1008b80c5402ee0273013a8051c122a0ce106ad8254410ce01df047a80be41abe12e10a8583714179a096f00f2c038c1fe501df833e806e62662017d8b448431a02ef099f04ea8299c2d060263047a80c1424d605f9058385e9c11e5011789768267c0d96000f0ab58236c1c7a00ad00dc80484028a13d3096a805f412aa06cd00bb81aec180900fb8976827fc24b60351046d8043c10a100ed806280164081e09ff05338001c003609f301a481adc13ea0a730b6182b041f9606a501c381a7c0ae606cb0b8480d3c001e156b0000825a4151a01c90a2e803b4200200fb092d80d44117a08490087c06e4277100fb84cf81a7c0d96000f04f98275414ce00fb071d838f4200e0449068583cbc1c0a08c9013a82f4201f70875006881b0c0d96000f04c281b0403b208c90b41809cc04de16e30a728124c110e10dd09648231a01db000704ff8299c081e001b04fa829cc13e603490b61815cc00020a8d0a2e81b2c039200c5002c81adc15820fcb036181a94070e069f0b8480d3c001e156b04c28275412d2010f008f85794022e16830139809bc01f606c100768539409261405086e84b24270900ed806881b4c0bba00a3007684e12022f011700ec841e2023f011f04a1849e203b3145b02a08127202df011f04a184f4a022f000f071e8342c20f208e300908250c0661010f82078299c13fe0349034f80d3c001e125b01a880f5428b200fb0b41841e410ae08e300dc80fba01f7156b013a840dc028a01b908454031600b2040f04ff8299c000e001b04f980d240d6e09f5053985b0c15820fcb02b981b2c0d4a170901c3855ac069e0001050f825a4119e0a8d045d8031424b6035101ea8232c1096145900dc8574411ad00c583658233c0392099f035b82b041f9606c3034f8003c130a09f304fa8275419da12a90062813740a860541029e8189c11ae02f9007d82bfc04c60c29046a821842b0a157c807dc003c2ad60275081b8051424f601b9018a8422a018b087704678267c17de10dd071e82354093a14e5018282bfc28b20889013984b2411ad005984cf8103c13fe0a6700038006c13e60349035b827d414e616c3056083f2c0d8606a501c381a7c0ae606cb0b8480d3c001e156b04c2833b400020a1f04b481b240382030f00a28084c04ea1455077a8098c0d8a06c7036780164018a12a9007d8185c093a04e905b181afc15c60a3f0949403ee061e099f01318516411ae14930430845242b0a043f0074c4c640c4d00c5853380d3c24b603d101ea8232c03b208d5002fc1a0c28d100598207827fc14ce0007000d827cc0692030f0000825a413ea0a730b6181b2c0d4a1709013a830040d9a06c704cf8098c042606c9035b82b041f9603870ab582614069e11c10818805cc02de0c23002c80d4407aa145909db40166081e09ff05338001c003609f301a481adc13ea0a730b6182b041f9606c3035280e1c0d3e057301a7833b400020a1f0954801640d6a0ff10261812dc28b204e9043785614263100598207827fc14ce0007000d827cc069209f5053985b0c0ae606a501c381a7c255206ab0367800042e12129f035e81adc15820fcb036180d3c001e09d50512825a4180a0049024e812c428b2043f089f401261c760b6301cd828fc005b0adf094a4006e19da0b1709b5853ac09fa0d748003c0004081e0a6704ff811ec1aea002102308001c003614eb075684a3a0037000700108118c08c2040f0533827fc0002047b06ba85ad413120475023e82a4415160a930512825a414e609d309258006c0fce08d304528208c0f6e0c31047b82314283a087d0a7e83cc4133e030f04a68240c005a034901a382c0c2262033704f080c6c112608df0877843fc018a01d7049485a7c2eda0cd3066a8333c0dda09450101858cc20de0c01002c83ff2005b099f04ff81a94124e168108774006e00020a25023a827fc2496000700108118c08c2047d0548811ec08fe16b5054582a4c081e0a730722801240d4a16c30350843bc13c2035301ad838cc20c6001b027185a2c0c460625008881b4c005a00cf007484dc42516005f0a0d403a6124e00e88067c23541176084b002fc077c2465002d84c48414411a208c3047d823e4005a0ef28024c00840002047d02078001c1c8a0a25023a827fc24960463022f811842d6a0989023d811fc15160a93053380d24068e0b03089882f2c09c6168b04f080c6c0c460625087782eec02220715002484a940de2005f007d84144125200ce807dc266c021e092900748235411760877007d844ca021f13710a0584a2c208200fb8076848da00bf131704c48016400be00cf007d803a426e2140b0945808bc03be1696807dc235411760d83043b844cc03ca16988074c253419920ccd0ac68240411920881007685c4a019f099b08288234410f60891047d823e42e2e00fb0bbb4001e0042046102078299c13fe0001023d835d408fa0007077881c640dae14890b3185972000f002102308103c14ce09ff0000811ec1aea0a9300678001c2a520b748003c033c000216b501868008408fa0a91023d811fc1526040f0533829cc13fe00e904f080d1c1c6616c302718001a01d3040f04ff843bc21fa06a5082882344129a17c28003c0004144a047504ff8492c13a616b5018684a2400420463022f81184081e0a67023d835d41312047d054882a2c15260969053980df4000d) (ReplayFast.packedGroup 3 0x18b06cb0b8480d3c001e156b04ea833b400020a1f04b4803140d920a8d00e4822a401a208b90685807641c7900d1885c8250c0d9208b304cf822ac001e156b04c281b6c05f2168308158331410ba012506af822b42a0a0423021680c542cda0bee8062c21cc01a206a50b84822cc133e08ab04ff829cc081e16c303658261411620b530062822e403e6168301218469c04e60279013d821742b1a0179074e8357c129e09b90970810b41b8a0bcd007184c2a018b06a50b8482d4c116208730068822cc115609ff05398103c070e069f0b61815cc0d96000f04c28275414ce126b0a2d81b4c018a11a7099f84a1403da01f50137824fc2616))
def a21 : List (Nat × Nat) := [(3,0x3381920c706082a4132041), (13,0x1f20ce064031c1700a004c822010c084), (22,0xda067032c15604a), (36,0x3b01a80ce06582d01600ad052825412408c0420128058014), (44,0x3e41b00ce063830415209904201e0092041), (47,0x3f41f20f406e03601820bc05c02880f8078), (98,0x1f20e907303901b00d7067032018e0c105c02d01600a90530280132096044021c10807802b012008c0410140090032005), (103,0x3f019c0cc05602000e80610270104060024), (116,0x2000f907a03a81c80d806b82e0144078), (125,0xe006b83201820b5054829413209604201a00c00500248090032014), (135,0x32010806802a814009202d0120064028005), (143,0x6b831c10e084034014009a0490120050010005), (183,0x190084034016009a0490230090028005), (190,0xff07903901820af053028811c02e), (220,0x2000ff07c83901b00d506082bc1520a605102380f002e), (236,0xff07c83a41c20d806b83541820b804b02540f0056), (239,0xff07c83901b00d506082bc1520a605102380f002e), (242,0x1bb8afa0a202d010808203d01a808803c01c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d0454822bc1286012508ef83314198608b908188471c2b650105845980c2c115a00d904cd84a2414ce051f045882624060e11c1045b822e40cf211c7067d8112410ba088509708471200d310b904b4801a201a30007058b827cc13ea10b9002c84a240002096902078299c14e609ff099b8015c26ca16c3001d85c540442034d05db822cc0d2208ad0034c2a54151e08b10454845342049000f802c8103c14e60105000784cdc044a13648007c041413e600070059801642512000102078299c14e609ff003480344001e0117009080d24069a06fd034881c0c02de129f001d813e400ae0ac107f54003e00020969002c84a24000e0105006884eec042602b500348250c001e092f04f9802cc144a0a1f02078299c14e609ff09ee82a54023a102504678318c0262014b084b8041c130a029f068480d3410f2027f0006823cc02de0417003b84ff2029713dd04338036c11ea02f5015084bac051e0c0f044740476042608cb046d85b94131208e3084b8218c01b705a908634034600d201050003802cc00b212890000825a4081e0a7304ff804740d4a0985035b85b0c01b6156b006883964022e038702e381704056a0213054a81a7c25da030d0a2a82e540612029f00f084e14211605eb07d58194c08361616808ec27cc1222128905128287c12d2040f0533827fc06920bb708458047402a20a950b1684bb41e7a01d709c58052a02a3011d0488829cc024210770b8a81bf42e92030b015a809d422ca0d09092e84a1c2f9e15e509c2808dc1a0500698082827cc13aa00070059801642512000104b48103c14ce0a7304ff801a421260a8f05468045c02421077058f84bb406920bb70b8a81bf401b216bf04c48147c211616f7015a8084c04ea0dcd05ea84ddc053e022b010085124250e13850af281c540e1202d503878105c22da1079093585512020b00070059833b4081e0a670539827fc29d60b730a388407c158216c28034c003c000e00b3002c84a240002096902078299c14e609ff04f984eec056a0213013a801a4119608bb07c882a3411a20117009082c7c119e156104cf85124250e0bcf01a681a4401b2029f0150827240e1e13cd0a1a401a600020969002c84a24000e13bb013a8084c056a015904f98003c120a00b306768103c14ce0a7304ff80414022e034900348147c1fd60a8d02ac815742db608c30464851241c0a14b48034c016413fe0a7302078001c01660001067682414001e0969094484eec02b202b5010980414024200d904cd8045c04ea0151049785f0427b60b1f034880a7c0542014507a282624040216e500ae8015c0076006904e58055c11ba14e10bdd84ee410f6172504294055e133602750a2484a1c179e017303878055a02bb0709002c84a24056a0b1f006c80a84053e0001000384a7c133600b3008b809d4125e0969081e8375415621457038084a542f921449094382f3c0482017300abc0b0c286a014984a08308a028f109f03394051612d208ef0b4d851220243108109b24045e081e0a7304ff81a94210216c28082c275425120a2504b48299c27ba0a950547838c4118216e7045e84df41312030d07a2823242bea0d0900ae83f042dba029f00ee819fc2af61761045f80a1c2732047109358550c062603788007c001c0166005909448000412d2040f0533829cc13fe011104f98003c176e06a50b6180e1c156e103d07c88041427750111867684dac29d604f506ba4003e125e000700598000412d2040f0533829cc13fe09f305db81a9401a213fd07938003c023d0105800082a3c152a005909ee8084c056a128904b48103c14ce0a7304ff82d740faa08c10b73827cc1312030d046482edc2dba02010150819fc2d8600d1036381b540b7604f50793849ac2ada010185838028e062a14e8802cc001c00020a1f04b48103c14ce0a7304ff80164116a08d3094785af40166013104f9824bc01460bb70bd581a942d8600d101a780e1c27fa06cb055b83eac001e011f0b0b840f401db126d04624028e116a16bd049784a3c114a163504b48237c1b2200a3054a82a3411ee08c504cf85e842c5609430b488051c11fa0275034485a0c04c60267047f8041c046a1097042a821ac083611c68051c4a3c114a0d91046f822d42d7a092f050f825a411e201b100a48084c2dca1561047f823f40cf200a304358431c238e05a9020b8106c11ee087d042a85e840017000b0a364028e04ea09890497825a4212e0943046282a3c11ee17a10187840c200b3000702078299c13fe001b002c813f40a1e051302838028c2c3a00e3823983fac115500a384ff8103c14ce0007000d827cc13ea00d101a68244413aa0ced000082894143e0969053983f2c15560aa3055482b04158e0acb002b84d942e2a003b0348838ec01c60117094f803b40146022300a2809d4020a01c301ea84aa416620e3d051e828fc020101058088810fc0cfa1333046b80924227d01018376829cc0386071502f781c740b32039b032a81bac29da071b031e81bc4218d00a38348800ec2e2a08e70ac78234411de08dd047d826240242067d0a52852640386010500808055c07aa07150051821ea022f0a7309b2800ec0142068b06e88070c07aa0715059c817ba01db171500758239c11a208ef046e8262405f614a500908563a01d71715011180514042602750b41823342dbe08ce8071c287c12d208ab085c822bc116208ad00f782624295208a90547822cc16a6163101778085c1766085d0863846f4117216e1044240346000e040f0539827fc0d6e16c30062c2b041f95005984ff8299c081e0007000d827cc13ea09d5067680004143e0969053980d24069e06a504c281adc2d86156b000780e1c2e120ac1036581a7c1f9600590455842e41166099f00628496c06a203d1018980f54115a08470a2c82504117202f90b41840ac1b960cc5042e822dc024a0d5f034181044115205290a8540316000e0059085c8103c13fe0a67000d827cc069206b704fa829cc2d860ac107e581b0c0d4a0387034f815cc0189) (ReplayFast.packedGroup 2 0x7058b827cc13ea08ab0b0e842e400b2128900008289412d2040f0533829cc13fe06a50b8a803640692034d05db81a44115a003b002b82b041f9613db045880c1c116e01070082843c4262200688083c105c083a0b62801dc22b40d2200d90b8a8266c21720b1703e884a2412d2040f0533829cc13fe003b071d801a41166030b008282a3409f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf268082c22c41312171f05ca822e4116e0b2508ab40366152a08b1018682624151e08a9085c82c5c12d208ad00348049403ae048d05aa8015e050a0872801dc003c01a2) (ReplayFast.packedGroup 0 0x20b156b0b6080414057614bf015082174237a03ab04428581c062a))))
def a22 : List (Nat × Nat) := [(5,0x19008403401600aa05002480d405a005), (7,0xf8067031c1820a904c8210092041), (29,0xf8067031c1820a904c8210082029), (43,0x1900b403c81d40aa048), (44,0x67031c1820a904c82100f0041), (52,0x78834419008403c81600aa0480208090028008), (81,0x3681aa0ba04f026412a092), (98,0x1d20d6067032018e046), (104,0xce063830415209904201a4090041), (108,0x1e20e906a03441900a905002100f20580240104048014), (109,0x3fc1e20c1057829811c02e), (113,0x35819c0c8063821c09c047), (117,0xf0070035819c0c803f81c40b00500248118082029), (118,0x7c03c415a0a004702200f004c), (128,0x7f83d81b00d706a82e813c09904b0254124056), (130,0x7c03c41dc0e607203801ae0d506403041700b405802a414c0a004c823811008704202000f206802c014009e04d02401040700280100064018005), (131,0x3f41a80c105e8254108014), (136,0x35419c0c806382e01400990440218108049), (139,0x3e01e00c706082a414c0990340124082019), (144,0x7c03c018e0b805802a414c08804381a0092028), (162,0xb803c01c00d106082a410e079034018009e041), (163,0x17008003fc1f40f6078037810007e03881a00a0030), (164,0xa4814006002d0100038010005)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x6c003406990105885c8250c1162030d04c484f74162e128902078299c14e609ff05db83eac0209
def a23 : List (Nat × Nat) := [(6,0xb8050026412c08802a806002a005), (130,0x7c03c41dc0e607203801ae0d506403041520a604c825811c08403c81a00a004f0268120082028)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 3089 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 3089 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 3089 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 3089 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 3089 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 3089 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 3089 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val) < 3089 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 6, outRef (512+i.val) < 3089 ∧ newAt (outRef (512+i.val)) = (512+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 518) : outRef (i) < 3089 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_4 : i < 256
  · by_cases hp0_2 : i < 128
    · by_cases hp0_1 : i < 64
      · have h := routePg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
    · by_cases hp2_3 : i < 192
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hp4_6 : i < 384
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hp6_7 : i < 448
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · by_cases hp7_8 : i < 512
        · have h := routePg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 518 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 518 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 518 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 518 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 518 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 518 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 518 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 518 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 518 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 518 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 518 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 518 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 518 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 518 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 518 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 518 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 518 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 518 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 518 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 518 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 518 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 518 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 518 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 518 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 518 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 518 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 518 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 518 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 518 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 518 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 518 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 518 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 518 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 518 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 518 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 518 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 518 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 518 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 518 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 518 → wantedMask (newAt (2496+i.val)) = get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 518 → wantedMask (newAt (2560+i.val)) = get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val) < 518 → wantedMask (newAt (2624+i.val)) = get4 s24 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val) < 518 → wantedMask (newAt (2688+i.val)) = get4 s24 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val) < 518 → wantedMask (newAt (2752+i.val)) = get4 s24 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 64, newAt (2816+i.val) < 518 → wantedMask (newAt (2816+i.val)) = get4 s24 (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg45 : ∀ i : Fin 64, newAt (2880+i.val) < 518 → wantedMask (newAt (2880+i.val)) = get4 s24 (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg46 : ∀ i : Fin 64, newAt (2944+i.val) < 518 → wantedMask (newAt (2944+i.val)) = get4 s24 (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg47 : ∀ i : Fin 64, newAt (3008+i.val) < 518 → wantedMask (newAt (3008+i.val)) = get4 s24 (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg48 : ∀ i : Fin 17, newAt (3072+i.val) < 518 → wantedMask (newAt (3072+i.val)) = get4 s24 (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 3089) : newAt (i) < 518 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_24 : i < 1536
  · by_cases hp0_12 : i < 768
    · by_cases hp0_6 : i < 384
      · by_cases hp0_3 : i < 192
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hp1_2 : i < 128
            · have h := newPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := newPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hp3_4 : i < 256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hp4_5 : i < 320
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := newPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hp6_9 : i < 576
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hp9_10 : i < 640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases hp10_11 : i < 704
            · have h := newPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := newPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases hp12_18 : i < 1152
      · by_cases hp12_15 : i < 960
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
      · by_cases hp18_21 : i < 1344
        · by_cases hp18_19 : i < 1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases hp19_20 : i < 1280
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := newPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hp22_23 : i < 1472
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
  · by_cases hp24_36 : i < 2304
    · by_cases hp24_30 : i < 1920
      · by_cases hp24_27 : i < 1728
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hp28_29 : i < 1856
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
      · by_cases hp30_33 : i < 2112
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
    · by_cases hp36_42 : i < 2688
      · by_cases hp36_39 : i < 2496
        · by_cases hp36_37 : i < 2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases hp39_40 : i < 2560
          · have h := newPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases hp42_45 : i < 2880
        · by_cases hp42_43 : i < 2752
          · have h := newPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases hp43_44 : i < 2816
            · have h := newPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := newPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases hp45_47 : i < 3008
          · by_cases hp45_46 : i < 2944
            · have h := newPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := newPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases hp47_48 : i < 3072
            · have h := newPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := newPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 10550
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-10550 < 518 := by omega
    have rr := routeEq (i-10550) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 10550+(i-10550) by omega]
    change Replay.Sat f (wantedMask (i-10550))
    rw [ne]
    exact good _
