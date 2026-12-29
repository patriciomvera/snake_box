import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x10748f02b18ac52b00abe2af4abc6abcaa229dc2f80be42fa0bec30f0c0c8dd25542230884964087c21d254821c254011c0464118045811504501131c402c40b202d80b385b8151854516f420116fc1f707d81f516e81f407cc1f216dc5b607c40f603c80f003b80ed03b00eb03a80e9 else 0x1eece603b887801e0cb733c347862e08b801dfcdd22df0dc93b80b7b3ae8a781bc4ebf1c3ca741bc07002958dc31bfca551c18a673940a6636c1ac9160093937508cc14649023525ad56b1c45c248845d11d446612cdac62e0c3d70f603f10f7442923e841f23e08f71090abf10888f1) else (if page < 3 then 0x131d1896c29ad96b311ef0fe83fb0ff03fd101042e415dabc462918245fdafc6b89ad86b2d03a0cf03440d010936aa909f42642630981090097908f423025d422d08a04fc13d04f013a41481384144137413504c6b85ad76b2880120448583478eb821588573c247bc1ef8c671f00c81 else 0x4f5c79247b91ec4bf878f4bf51e247a52fb47853bd4be873545507344e5c7334540727453c72f45252f51cb91481cc914d4d987314ba5b0d41e459e16a45a717445d64285b146c31aff6b91ab44bc904014b453814b8532158856b15a856741850604a6d2994a612976c2c48e1278496)) else (if page < 6 then (if page < 5 then 0x49b0c96329126f6afcb132e74baa47f0b9c2e5cba447d4b9b2e991f852a0b9a2e951f6536ca882a1ca93457ca854570a864575b2a6c95b1d6c59b0e6c05af76b95adb6b3dab5210083d1f313701f212554f092594dad25250107ca49807c5497936e4db12534f012ff1e411e41e311e3 else 0x53d1b243b5ced9579cee7537d5806cd1b316cb1b276c61b106c0daf96bc5ae76b75ad16add3873ab0ea73a7cec73b04ec53b18ec84ddce754dc93764dc55a039fd37552cd37355f9b2335d130a37ad3044c0d58937d530752ad30655f1b176b99adc53014ed3264c973250ca149a4ca3) else (if page < 7 then 0x1ad06ad1cf473c5fec5e117717245c845df60817205c7d71e600c57315b856d5b518055b496d115c58015b416cf5ff5b386ccdb2e6ca5b1a6c49b056bedae96b7dad33ce53ee3d18f423cfcf3e3d7d50c6cddb326ca1b116c11ae84f30efd3be4ef83bd4f103c513de3c453db3c653dd else (if page < 8 then 0x3644da73668d92365980b602980e632d80860358ca6540d5f653594c5f44c2730f8c345f797dd5eccb3b2d30b462eb8bb62b6d9082b6590527dca072800aac2aacaa862f98d825f573325f18de5cc497b25fd72f5cb98d624749172470916246d6e85b9c91a630d6e663016e562fc6a4 else 0x42b973b42d173a42cd73767150715bc106f5bb99b55bb59b23f1d01040598864061887406588866150173d3cf4c61c192d61b197564acf6b61b597664b19743c118603c9191961759666460f286595917610cecd658984663cd84863d595d65dce393920e4038e8e3e63898296385963)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x675538460cd9d467452cb4b552cd4b4d31360459bf68c98104aa5a274a9d2a668917d248a922b48f523449f527b5f9127a67417e65f959f249e57e267319cb47011c147311c65f211fe47fd2045f1d2035f199f048017c466dd19867c519746559ee67b5763443510e445511145b10af else 0x692588d5251a4a6955a484fe94115039874683940f683141661e541061d5a1150498766835a4e683da3f4f4d3d1618d3e44fad3e76191a044fa186568d9a00680da3567fda4c680938c4e2d3894e298564ec53ac61353b34eb584e4ec985461459df68c135c4d193484e0d9d34e0582e) else (if page < 12 then 0x5691978569997b65f597965fda46563596765a996c65a196e64f1554556d559555d57755d5a7a55cd5796515a2055d9a7b6a0da79541551464c951764e1a17684da7464d9a1569fd4fb53f991f540992668214ff6489a0569b19246819a7d63e58ff67918fd679988351a1465525588c else (if page < 13 then 0x6528d4864a19132d7d9032aeca1b635494c62f08da1b6581916c57fa1511b3b6cf9b406d15b466d21b4c6d3d6845a299a766ada6266b1a6366b5a646a35a8e667167a59dd67659d567f69719a0697d9a1698199358b562c58ad62958a999557855ed57c55f357b15f057055da5669597 else 0x28bca1d243890c24247221c8471f1c6c71a1c647171c586fa1bdc6f21b985c85a21a9e6a716336a695e56a61a975671a96561d5656a195066a094eb698547e69693fe69513d54e35a3c4d85a2f4b9da22682524d67e91d967b117967699c442199b041159a63d499943c219823928dad))) else (if page < 16 then (if page < 15 then 0x17c45f017904fb56c84fa50e44f749084f344804f138c84ef13aca1413a86c813a03c456c43c350e03c148983be447c3bb38bc3b80ed4a130ecc6c70ec94834c053004999265497119444f113a44e51344010fe63f88fda3268c882b40acf2b34a8a2a0ca8229fca7e29f0a7b29e8a51 else 0x387ce1a385ce153850e123840e0b35fcd783024c063014bf52fc0bed2f88be12f0cb202c78b1b2c44b0b2c28b072c00ae92b7c9da27609d627249c327049c026f49b926ac9a2265498d22c95b622c546c22bc8ac22a88a822948a4228867219c46681974658194c64f193862f18405f4) else (if page < 17 then 0x7f81f8079c1e1072c11d03cc0ef03600d3032c0c709d014b04d410c037c0ce01d9b746dcdb686d8db5f57d15ae56b5427508d4214c993234c6d2b94ae12b74abd2ab48612164855210482d20746b51ab46911a1466d0e743950e443590cb43250c242e903740d903440c102d3890e23 else (if page < 18 then 0x40acac92b20d252940a4e2db0a253188c6128dcb60228c85e1b847761b6c7b81b704ab170c41a10593c93ba47cd1e50ee51e1529121acd3121888540da035e0d5c43810b435213204ac0d4c41513384b912a84a807a01e510f0428106441703640d70ef03b00da40cc03281cc0728228 else 0x5f097b95edd6c35b056bf5ea57a35ad96b45c1d7345c957235c657175c557065c116eb5b556c25b016be5acd6b15c6d70c5b316ba5a752a44a8d57f55f4ad246494de2b4519125c897942a94b241994a9419158253894ac4a8918b4ef92a04ef1288450d14247811df44dd24f44f91db))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x69359f4692da1a67799fe682d90a663590c655998b662993e63c591664a988960f983d617183661ad86960e9873609186a61897ba5ee18075ed978666397a85fc987861c57a6619d8615e958595fcd7f15fb17eb5d0d88a621576b5eed7675f857d95da17b55f817d75f5571a5c61716 else 0x5e4120e0d6c7880f4174038751140fa0be62204485445ca0443f89cd28246bd0fe573e2828e3438ec9dc19e8e2643a065458a190055595580e1d2300050a5d656da2d6a51a2c6a49a90643991167e590f67dda7e69f19d967619d7633d8d2670d8d16709a6d6705a8069b99f667cd9f5) else (if page < 22 then 0x51c93d852b4e9b5d148f95d383494c2c5bc41e935f3698b42513961f50806830e0c37f28189f022f979551ad11951b86795e6d83f1acd23e322c30e0c342ab3bbcd934f6882b2e1938610499e91d6178b1cc1328303121a50b8a0f2d645f314c162e4ae91b00d9c50e5d50b222214a0d else 0x44c547c51f567b58c9b766dc9b706dbdb6d6db1b6b6da9b676d99b646d89b5e572803b20e14675178b4a0a30e082df892d554ce4736a01e0286493611b88c339047ef32782cf1aa47042d24c213664a3d283889158d91d50bf45a43a8579224d4378492554700780165e2947b51c02d9)) else (if page < 25 then (if page < 24 then 0x53588892220887220015000f43930e34389010001d2ac4ab2234827b11184470f303d10a1c2900a3c1a506a80860208083020408a021c08c022408002344d20e744e5011c15a55e957b52754d952794a43818e4928687a3227489b22687b31dcc7721b40edd36a8b5e4ee53bb493112f else 0x5b1cb1a5030be531d445e1240b405ac050248bc87b32289d33e9cded5eb12ec4d587391bd46f414e52eb3600eed2c6452c46a92f11a057cc1c3811e1a5920c2fa162513fc19250a0c3b4de0592443c69523a91131b0c6661c28c4039097980df42ed2e345b357dd643253c97a176958a) else (if page < 26 then 0x2804a0203d026e5198b6b18c1232471435157906c61d9970e487c3500d3d563449974620dc8363160f3608dcf3b5c0c0292360a3e64088c22d9416d35d94350024b7d4bf069c5d3cd9531d0da946ccb8f4ed13b72cc83281b740ff0b98eee0b9c2d71b78c7b58256c61bad1fa323978d else (if page < 27 then 0x1e5c69358617025becb2c363d16319a54010d1415c4d28c4e5008312433512d369510a044010f5b3569e0ae122e24dc8bb48e0463333082e45857595e20a642ff0a8e1418bfd444083f27b0bff4b4839e4ccd0ac5a951d622647090bdc6e209e0fbe51759483ce1358513ca5c0df9741 else 0x6a7429a1af01be55042763679b750e6826d1f8015b0ba960a21544ad323d55c4b4049d1e2cf2d2d50ea0040134c20bd85a0b419fc372d3e10c897ce05590943234a8f0cfd1250c00e553a442cd46bc8435158831118067c5518c7c346c0b85d5409a14ac0f127d577b30c0d90487522d)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x32a51b821e8c7f46111da329ce2e0834423472d23c48a19464708576489c3d90f6874e141ca1028489f1261c71261f9453236c33b07fc70b3fa12f009288c81b540c002946d609693ca39b48265e380123f0187c20cc1b80f80d6a11b06e70f181661ca4f1d11a98e901fcfe91d35a8f else 0x129d6fd30457cf62c829d48815521d2170b62757645a5d16e623d6b762c52ed546d8a04090ed462bd8ad47ac89522595b05d9902a40a176541098ae5a410804204b7f383c2381ec89240d305940a9ce4f4344301083970a5c00bc1320017c1d0d7705ae49e2248d59d2ea0ba90c4cba0) else (if page < 31 then 0xafcc31194868b0d1c1490d9425b550ce190a949bb45bc06a017406c45101673d989ee224c98e01c804f557803f2ca84615af11c705dd6df21c58a71ab03e25b1408e19904fd1adc034486c69b0f706a062406781a85162194175f26bd021408969919ed1d13fa95d4103523601ac06d else (if page < 32 then 0x1f684fe543d32d2a586985d5932548345e71825693035895e3214c15302c4a227a89900b2cbc027bd8a549042ca5498689527166a54ac9885ab141709fd4981d850f316889f409c420c1a5064d548949b52650cc22d1039046c10d22dc7555cf56ff27a10ff039c9cc479510401a4148 else 0x26958bb5cb4bf22720e2165812ee033d6f85c480dd20c0760624cb5146f87a638a0e3638ace2917bd72738cce1e05a80900514ede381ca94104092e29b589a26918a25de0535209d549349c31926608255c4c91e3d10142605c0f526446b11e78bc24ba0ae83af95a15ca83024321726))) else (if page < 35 then (if page < 34 then 0x7669dd578b5dff7459bef6de9b80747dc5c7555ceb74f9d5675644b12bf18a33db0ce4447003a017d6691a5c0912fd0a90187c87201806921a442584674d86363549727911212d1d4c127f8d8a276cd192cb4c4c5df869d027c8241b60647271cc861fc0c1a264d5ff583ce371f54d1a else 0x89e6167877e1688c3222785ce13f86de169896a2988c2e1cf839a26d840a106870a0ff89c226c85e60da8bda300872a2ff8be62928a5230a8c1a0d083520c18039fba8085fe382b5feb82de0708245f067e5df907e85ed27d65f787a6df8e7c29f997e99fa37e79f287921d6c7715de2) else (if page < 36 then 0x8cc648891664eb931a53c951252c934e51b8cee3a394a24788fe251590fa4e58f663d18f7a3468f2a3cd8f32541920e3d3844a2de862e288860a2a0868e2c48b6a2ec83c21fb83ce0f988661c7897231386522528bd61f487d625f83a22e783f225088222ca8b3228f897a29a87c225b else (if page < 37 then 0x98fe5e49a4a69198be58b97c66159a6263e968259f95565769a125c3965a5f597da673955e55a9a426ab954e5c799125c897625f897d263098f25f7994266296e267696965298e1a5488ce64ea953254a8fae39d8f1a33f8cfa3858fca471949e52b8e823328d724ee8e4e4cc90da376 else 0x26b29a0663696ba6a79a0e63b963e59496465e598166269a9a59598ea5af9a7a65199b254f9a0a63897326aa974e637997e5ce99ee6ad9982632999a6a39a665c0995e5d195d65fd))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0xa0f703e01c00508510d2830c60bc0a21061ba0ad2400b623d11f07026f0ae0b90af1ef0060291a12080000020180310d406c0080bd0680e80e70040010770fb1580f602b26111300701a01b01e0de05610f07d00305b0c302433e03f319019 else 0x1204d28b0ed09109b2c616614c3170d908b13110221d1210fd12b0e309c08606202d0d00bf1770440220e68700c12b12590280410b039108d0b80df0390b10810a41f217627110405d3a70d218a19c1011f509a0a30510260321bb0dd0d80a8) else (if page < 3 then 0xee0640880130741f722509e01d2bb25013513301122603a0ef0ea0f200f04a20307e04807808c0e20cd0c20a90b70d60f40d50a59691f306304510e10c0160b208401530621717f2231462210cc1b12ab06b0aa0790a106f3070c80100b30c4 else (if page < 4 then 0x2a0fa0ec0580f80170b422418e3cd05408e00e0962190f30ac1e11080661552120c510a1fc0720090b50f10f500b13b25a17c2cc02303d03c0a609502c0420f01ea33009011a12f13e0c918d0650e503b09f0c000d04307f15e18c2731480fc else 0x1630fe30a0d10be13a0e40bb2a81e804f0c70ba2c00d301408a0750471b527b04c2762671e314904b0460a015121b29f21e0890db24b12e10b06903600c0400cb20206106a2700600eb24d05205f0e90e11aa03821409d08f238)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x10f5b6da652c0af049e452793c9e110413c9e4f0d2d7093fc4c5e9e11678046e192793c9e0316e3c0683800217d259272c5e1fd6482563cd8f13708fdca1d0789c7618038882e23 else 0x62aa4113c9e4f10ea70b4f254bb9e39a782d42cf2781e44c3a2a1b9e3b198be4d1aa1f0c844f09f3c034f278fc9e02a78f59e4248d3c98cf0fd2690aae78a894c81326563358bb12) else (if page < 3 then 0x33cdc38369a4bc5459508c1c8f940a54ac5c148ac64ef9e22144409e3653a54238d50d1f64ae2046c3d122793c9e3c9b13c9e4f0f6d280bd0b4a63a4ae34bd9e1ac74949e4f0ab3c else 0x9e4e8dec00abfa78fb1f04dc49f782b5c6d557afcf8fd85aba0e1a0c98d973536a960d3c2c02c853c8ccf0ea419e2813c1f9693670689e4f1488c88cf19c83980ddd28002a8cc2c8)) else (if page < 6 then (if page < 5 then 0x9e33e793c704da793c9e4f1693c59cf0e73c6845e793c374f2793c9e4f2793c9e4f0e13c174f2793c9e346793c9e4f2793c084f2793c04a6072978b3a278ed9e0d278509e1c8953c else 0x484f278de9e4f2793c3314a793c9e4f2793c9e4f2793c9e4f2793c9e1e2793c9dcf2793c9e312793c9e4f278149e4f1d73c9e4f23d3c9e4f278779e4f244c19e23a793c9e4f2793c) else (if page < 7 then 0x9e4f2793c218ce793c9e4f2513c9e4f1173c9e4f2793c9e416793c9e4f2793c9e4f04b3c9e4f2784b9e4f2793c9e4f2793c9e4f2793c9e3dd9ac39e132793c9e4f2793c9e4f2793c else (if page < 8 then 0x9e4f278e79e4f2793c5d4f0933c4d94e793c144f2793c9e35279329e4f2793c91cf1dd3c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else 0x9e4f05f3c9e4f279009e4f2793c9e4f2793c9e4f2793c9e4f2793c9e2c572f847cf11b3c9e46ce33c8ecf1e33c48cf279039e3aa793c9e4f2793c9e4f278249e4f2793c55442793c)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x9e4f2793c93cf2793c9e496793c614f0a30d164f2793c9e4f2793c924f2793c9e4f0233c9e4f2793c9e37cbf3c9e4f2793c9e4f278b59e4f2153c8c4f2793c9e4f2793c9e4f27831 else 0x9e4f2793c5b4f2793c9e4f2793c9e4f0c13c9e4f2793c454f279339e4f2793c9e4f2793c8e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c3ecf2793c9e4f2793c1c4f2793c) else (if page < 12 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f278dd9e4f2793c9e1e6793c9e4f2792e else (if page < 13 then 0x9e00e793c9e4f2793c9e4f2793c9e4f278d39e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f0033c3b4f2793c9e4f2793c9e4f2793c9e4e6793c4224a793c9e4f2793c else 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c))) else (if page < 16 then (if page < 15 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c274f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f0b73c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f1ed3c9e4f2793c9e4f2793c9e4f2793c) else (if page < 17 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else (if page < 18 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c) else (if page < 22 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c)) else (if page < 25 then (if page < 24 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c) else (if page < 26 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else (if page < 27 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c) else (if page < 31 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else (if page < 32 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c))) else (if page < 35 then (if page < 34 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f278629e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c) else (if page < 36 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else (if page < 37 then 0x9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c else 0x1393c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f2793c))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x1680ac04a00df405a02b012d782ac05e02bab03580bc0575606b01680aeac05e02d015eb01780b4057d80bc05a02b948467a4152069014f903480e40532803400e006002901300900112805400e006002901300900112805401a006002901300900112805401a007002901300900112805401a007003001480980112805401a00700300148090011520290138097901b80a404f4e02f013801f380bc04e007a701b80bc04f4e029013801f7014809c00f4e02f014809ef014809c00fb80bc052027a501a809400b4a02d0128017280b404a005a5014809400b94052025002ea0290128016d014809400be40b203900cc600b0038010006402c014004460130058010006402c01400446013005801c008003201600446013005801c008003201400459010806402f6403201700af201900b80566412e01900bcb815c02e007ae03700f805e5c03e017003d700f805c00fb807c02e007ae03700c805e5c032017003d700c805c00fb806402e007ae01f00c805f700f806402ff00c805c00f2a05500a80165406a015002d501a805400b5403a015002ea01d00a801654032015002d500c805400ba806402a005e806402a005,0xd850d580d2b0cfc0ccd0c9e0c6f0c410c140bfe0bcf0ba10b3d0ad90a750a1109ad0949091a08ed08be089008610832080507d607a9077c074d071e06f006c1069306660639060b05a7054304df047b044d041f03f203c3039403660337030902dc02ae027f0251022401f601c9019d016e013f011100e300b600870059002c0000) else (0x2080fc05e01ffe04101f80dff810407e03bfa03d0168077e80f406a01dfa03d01a80b6f40fa04101efd02080f403b7a04101e80b7e810407a02d8203d0168077e810407a035fa03d01d80b7e80f4076035fa04101e80ee080f407602d8103c81040737207901c80a7c80e4052019b903c8104073e408203900cf902080e40530407202900cf901c80d4033e4072035014f902080e406b0407203500cc101c80d4053e407203700cf901c80dc053e408203901bc101c80dc053e407203701acdc2533605b00f8070037019009802d3605b01d807c03801b80c804df40ea03d01acd016807401e00e006a0320124d016807401e00e006a02400a7a03901a8097b01b80d40672f096cbc2532e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801df80bc05600f9684a7e81b407a02d9602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800cad03680b401b5a06d0168097680b404a00dad01e80b404bb407a02d012ed01680ac01bb407a02d015fa02d0158037680b4056025,0xde20db40d860d580d2a0cfc0cce0c9f0c710c420c140be60bb80b8a0b5c0b2e0b000ad10aa20a740a450a1709e909bb098d095f0931090308d508a70879084b081d07ef07d90775071106e3067f061b05ee05c105ab0595053104cd0469040503a10374035e033002cc0268020401a001710142011400e500b70089005b002e0000)) else (if page < 3 then (0x6781bc09e00fcf037813c0974d0a4d3425b4d094fd036817409b4c03601700a004d02501100194c06601700a004d02501100194c06601b00a004d02501100194c06601b00b804d02501100194c06601b00b8050026811001934096045006ed026812c08b4b092e7832c09e04bcd06581340979605b026812e92141a484be9212da484a6900c803401600a00490230112900c802c01400920460220022900c803401600a00490230022900c803401600a00490220023240d2049023d1c22f9e0c7027811f3815c09e047c7024811c00f9c092047003e3815c092047ae049023801f3815c092047c7027812408f3c092047003e7027812408f5c09e049023e2813408a005aa04d022801714092045002e5024811400b8a0550248116a812408a005ca05502481166812408a005ca04d0248116a8134092045a084be8212da084a68008002080f80780380180082800c0040010407c03c018008304082039010e0810407a031c102080f40730407a039010c101f80e40438204101f80f7f80fc05e01ffe03f01b807ff80fc06e02ffe04101f807ff810407e02f,0xcc30c940c650c4f0c390c230bf50b910b2d0ac90a650a0109d309a5098f09600931090208ec08d608c008aa084607e2077e071a06eb06d506a606780649061b05ec05be059005610533050504d704a8047a044b041d03ee03c0039203640336030802f202dc02c6026201fe01cf01a001710143011500e600b8008a005c002e0000) else (0x1ba07d0308177e81840ba01ddd030817409bf40c205d026ee81840ba055c205d02a8077e81840ba055c205d02a8137e81740b604dfa05d02d8156e816c0aa04dfa06102e816f081740b6055d903c8164033b207902c8127640c205900cec81e40c2059f206102c8067640c2059024e102c8124033e40c2059024f902c8154033e40b2055024ec81840b2055c205902a8067081640aa049f205902b8067c81640ae049d903081640af840b205700ce102c815c0ab570a4d581ac07602f01600ae0520235581ac05e02c015c0a404600b5581ac07602f01600ae05200b5581ac07602f01600ae04600b57029811c02f7c0ae05300bdf02b814c08f550a6d54293550a0d5425f5508ce102e81640ab5406a01d00b805802a81480895406a01700b005502901100295406a01d00b805802a81480295406a01d00b005502901100295406a01d00b805802a8110029d40aa04500aea81740aa015ea05d02a8057a81540a6015d502a814c08bd40aa053022f502e81540a7a605702a814f9815c0aa053b605702a814e9e149a703380bc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00e,0xd6d0d3e0d100ce10cb30c840c560c280bfa0bcc0b9e0b700b420b140ae50ab60a870a580a2a09fb09cd099f09710943091408e608b8088a085c082d07ff07d107bb075706f3068f062b05fd05cf05a1058b0575055f05490533050504a1043d03d90375031102e302b402860258022901fb01cd019e01700142012c00c800640000))) else (if page < 6 then (if page < 5 then (0x1fc0de06b027f1037813c05ffc0e206f017ff03881bc09f6d092db01d807c03801b40d40640167681b409a02ded03e81b405bda07d0368137e81b409a02dda06502680b7e81b40ca02dfa06d0328137881b409a02dfa07103680b7e81c40da04dfa0710368197681ac09a02dfa06d03580b7e81b40d604dfa07103681afc81a4092029e206902480a7c81c40d2029f2071034812748194092029f206903281274819c092029f20690338126c2157b08556c214fb08536c2149b08506c2137b084bec212db084a6c2119b0038010006102f01600a0020b0038010006102e01600a0020df03f817c03fbe07f02f815ff817c0ae01ffe05f02b813f7c0fe05f02dff02f816c09ffc0be05b02bdf02d815c09fbe07f030817ff81840be01fdf030817c09f840be04f00fff030817c09fbe06102f815ff81840be057c205f02b813ff81840be05bdd03e81740abf40ba05500eee81740aa04dba0550268077e81740aa04d,0xb0d0adf0ab10a830a550a3f09db09ac097d094e092008f208c408960868083a080c07de07b007820754072606f806ca069c066e0640061205e405b605a0058a0574055e05480532051c050604f004da04c4046003fc03cd039e03700342031302e502b70289025a022c01fd01cf01a101720144011600e800b9008b005c002e0000) else (0xfa07b03a81b6f6153bd03e80f807b03901a80b403abd03e80fc07b03901a80b403afb03f81f40f7fc0fa07b01dff03e81ec0d7fc0fa07b039de42e3790b0de42af790aade429b790a4de42837909bde426b79097de425b79094de42337807c02000f207603a01a00b17807c02000f207603a01a00717807c02000f207603a01600717807c02000f20740340160071f207903480e7c81d40b2039f207503480e7c81dc0d2039f207703a80e7dc0fe07702bff03b815c06ffc0ee06702bfb81e40ee057f2077033815fdc0fe07903bff03c81dc06ffc0f207702bff03c81dc0cfe40ee07302bff03c81dc0e7750a9dd01e807c03a81c80c805401a7a81f40ea055fa07502a80d7e81d40ca055f20750328157d40fa07903afd03c81d406bf40f207502afd03c81d40cbe40ea07302afd03c81d40e7710a6dc425f71096f881c40de069f103881bc0dbde06f02780bff81bc09e02fde06702780bff81bc0ce02ffe06f033813ff81bc0d602f,0xb540b260b100aac0a480a1909eb09bd098f09790963094d09370921090b08f508df08c908b3089d08870871080d07a9074506e106b206840656062805fa05cb059d056f0540051204e304b504870459042b03fd03e703830354032602f802ca029b026d023f021101e301b5019f018901730144011500e600b8008a005c002e0000)) else (if page < 7 then (0xd805c02801320960440063601700a004c8250110018d904c825c0337209904b80668413209704aeb82dc12e017b704b821c02fae0b704b821edc13e097043db826412e017d705b826412fae09904b821edc132097043cf826412e087d906a826412baa0b504a80575412a08500ada825410a015d505a825410baa0b504e82575413a095042da827412a085b504c825402baa0b504c825754132095042da826412a085b504e826412b7f0bcdfc2c37f0abdfc2ab7f0a6dfc2937f0a0dfc26f7f097dfc25b7f094df810007f03d01d80dc05e01f5f81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f03d81bc07ffc0f6077037df42f37d0b0df42ab7d0a4df42837d097df01f808003e81e80e806c02e5f01f808003e81e80e806c01e5f01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7d03a817407bf40ea06d01efe81f40f605dfa07b02e80f7e81ec0da05dfa07b03a80f7e81ec0ea05d,0xca40c4e0bf80bc90b9a0b6b0b3c0b0d0ade0aaf0a800a510a2209f309c4099509660937090808d908aa087b084c081d07ee07bf07900761074b0735071f070906f306dd06c706b1069b0685066f060b05a7054304df047b041703e903bb03a5038f03790363034d033702d3026f020b01a70143011500e700b8008a005c002e0000) else (if page < 8 then (0x5e02e016a0b20520250069e80bc05c02d41640a401a7a02f01700b50590250069e80b805a82c814809401a7a02f01700b50520250069ea0b50528256f416a0a504afa82d4166095f505a82cc14b6a0b30528256f416a0b304ade82d41660a5f305d82d41676e0b505980cfcc16e0b5059dd82dc16a0b3ee05f02c015e0aa053023bb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef05782ac11f7e0af055823fb01780b005682a814808cec05802b41540a404600b3b01780b005682a811802cec05e02c015a0a404600b2b414a08d016f682b415602deb05782ac057d60bb05782afac15a0ab015f582bc15a0abb805802a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41520a7014dc82a414e029a90538294053d20a90538296e416e0a9053db829c10e027e705b829c10f5e0a7043809f9c16e0af053db82bc14e087a9053821c04f6e0a9053809edc1520a7043d782a414e087b705782a414fca0b50528096d414a085012f282b414a025ad052821404b6a0ad0528096d415a0a5042f282a414a085b5054829404bca0b50548296d41520a5042f282b41520a5ad054829410b6a0ad0548296e014009904b0250110018,0xe570e010dab0d550cff0ca90c7a0c4b0c1c0bed0bbe0b8f0b600b310b020ad30aa40a4e09f809a2094c091d08ee0898084207ec079607670738070906da06ab067c062605d0057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000) else (0x67831c10e047e7067831c10fae0cf063811f5c19e0c7043eb832418e047cf064831c10fae0cf064831f5419a0c5022ea833418a085d5064831408baa0c90628217941aa0c9062e6832418a085d5066832418b820be05e02e01600a00204041820a1020c041820b9020c041820b9050c041820bd020c041820bd050c041820bf020c041820bf050c041820bf05ce082fc17a041fe06002fc1740b605700fbf81800bf05d02b813c03eff05f82dc13ffe0bf05b82befc16e0af04fff82fc1760b7bf05d82dc15f820bf05780ff0417e0af04fff830417e0b7c105f82dc15f820bf05d82dff01800bd05d02b013803cfd05e82d413b7a0b505680f7f417a0b5056de82d415a09dfd06082f416b820bd05a82b6f41760b501efe82f41760b5bd05d82d415b820b90548266e416a09901cfc83041720b5c105c82d4133820b905a82a7041720b704ce082e416e0a9c105c82dc16bfe0f705f82def81700b7059029812c036f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f705b82cc14f7e0b7059825efc16e0b3053fc83d41720b5,0xd270cf80cc90c9a0c6b0c3c0c0d0bde0baf0b800b510b220af30ac40a950a3f0a0f09df09af097f094f091f08ef08bf0890083a07e407b507860757072806f906ca069b066c063d060e05b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a021401be0168011200bc008d005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x3dc1b20d7063ef83641ae057df06c835c12fbe0d906b831f641ae0d3063ee03601aa0d206202500a9e80dc06c03541a409402a7a03601aa0d206202500a9e80dc06c035418809402a7a835418a055d906a831412bea0d906a8317d41ba0d906aea834c18a095f306b834c0a7e60db06b834fcc1aa0d3029ed83541a6053f306b83541a7dc0de068033c1940c60476f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777837c19e04fef067831c09fde0cf063823f7c19e0c7027f7837c19e0c7ef067832c11fbe0cf065823fbc1be0cf065e7832c18e04fcf065831c11fde0cf065831f7c19e0cb063ee034019a0ca0620230099d80d0066832818808c0267603701a00cd0650230099d80dc068033418808c02676837419a08dcd062823409b9a0cb0468137b419a0cb026f6833419608ddd066832c09bba0cd0658237b41ba0cd065e6832c18a04dcd065831411bba0cd06583176c19e0cb025f5836c19e0cbeb066832c0979e0cd065812fac19e0cd065ed833c19a0cbe806c03401920c60620223601a00c90630310110048e8068032418c0c40440123a01b00d00648318110048e806c03401920c40440123641920c5024eb831c10e047,0xe7e0e4f0e200df10dc20d930d3d0ce70c910c3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a0f09b90963090d08b708880859082a07fb07cc079d076e073f071006e106b20683062d05d70581052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a023b020c01b60160010a00b4005e002f0000) else (0x2020e106e8366020e106f8287841be0d9030c041c20df06cc041c20df06ef0837c1ba0d9fe070037c1b40d604f017bfc1be0cf02fef835c19e05fdf06b833c13ffe0df06b833f7c1b60cf02fef836c1ae0cfff070837c0bffe0e106f827f841be0cf02ff0837c19e09fff070837c19fc20df06b817f841be0d704ff0837c1ae0cfff070837c1b7c20df06d833f841be0db06bfe03801ba0da06a02700b9f80dd06d035019809c02e6e835419a09de106e82740bbfa0e106e8177841ba0cd02ef0837419a09dfd070837419bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bfa0dd06d8337f41ba0db06aee836c1aa0cdfd07083741b7c20dd06d8337e01c00d906b0350190058f807003641ac0d404c0163e01b20d606a0320130058f807003641a80c804c0163e41c20d904cfc83641aa059d906a83240b3b20d50648267e41b20d702cec835c192059d906b8324133c20d906b8167841b20d704cec835c1aa099d906b8354193c20d906b8357d81bc0d806b834818c056f606c035c1a40c604b015bd81bc0d7069031812c056f706b831c0afee0d7069831f641ae0c702bec835c18e097,0xd4a0d1a0cea0cbb0c8b0c5b0c2c0bd60ba70b780b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508e608b70861080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a04f4049e044803f203c3039403650336030702d802a9027a024b021c01ed01be0168011200bc008d005e002f0000)) else (if page < 12 then (0x7b835c16e077f7073835c16ffe0f705b81dffc1ee0d705bff83dc1ce0b7f7079835c16ffe0f707982dffc1f20f706bfa835416a075f5072835416bfa0f506a82d7f41ea0e505afa83cc1aa0b5fd07a83cc16b0007883b81d80e806802c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00384041e20e9038f883b41d20718083c41da0e9f107782c40e30107883bc0e30107883bc1630107883bc1a3e20ef07481c6020f107783a6020f107783b7c41de0ed074ff03bc1d40e606702b80dde20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7067ff83c41de0e7f107783ac15fe20ef075833ffc1e20ef075f883b415a06df107683340dbe20ed06682b7f41e20ed036fe83c41da0adfd07883b419be20ed07281b7c41da0e5056f883b41ca0cdfd07883b41cbe20ed07582b7c41da0eb066fe83c41da0ebf10748324153f20f107482a7c41d20e5064f883a41ce0a9f1074839c1930007083781b80d80680282000e106f03701a00a00304001c20de06c03401400608083841b20618083841ba0a1,0xd2f0d000cd10ca20c730c440c150be60bb70b880b590b2a0afb0acc0a9d0a4609f00999094208eb08bb088c085c082d07fd07cd079d076e073e070e06df0689065a062b05fc05cd059e056f0540051104e204b304840455042603f703c80399036a033b030c02dd02ae027f0250022101f201c301940165010e00b7006000300000) else (if page < 13 then (0x6cc165b30196bc15dad0566b4059ab0556ac055a901469c14da7013694149a50126640319704b65c02d9504a6540290007f83f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e507203881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d035c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a034c1a40cc06583290107f03f01f00e00600202020f10608206020f10708306020f90788306020f90788386020fd0788306020fd0788386020ff0788306020ff0788386020ff07c83c6020ff07e83c6000ff07d03d81dc0de05f4001fe0fa07b03b81bc07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83bc17e07fff07b83bc1bffe0fb06f82fffc1f60f706fc041fe0df05fc041fe0f706fc001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f41da0dd05eff03ec1e40ea06d02e80f5fe0fb05d81effc1f60eb03dff83ec1e607bfd07d82ec0f7fa0fb07581ee000f907b03a01b00b803c7c83dc1b2079fe07c03dc1e40e606b01dbf81f00f7073035816c076,0x1ae71ad11abb1aa51a8f1a791a631a4d1a371a211a0b19f519df19c919b3199d1987197117791581138911910f990da10ba909b1095a092a08fa08ca089a086a083a080a07da07aa077a072306cc0675061e05c705980569053a050b04db04ab045403fd03a6034f02f902a20273021d01ee01bf01900161013200db00ac00560000) else (0x6482b415204901680a7241560a902480ac053f60cb05281ec096025cd064829409a049012e4830414a0490208097d418209903a8104033e20c104c81c4082019ed06082640da04100ceb830413205702080675418209902a8104033a60c104c814c082019cb060826409604100ce4830413204902080670416609902080cc033820ab04c8104056019c1054826408202900ce0829413204101280670415209702080a402f008203fe0fefe83f3fa07cfd83ebf607afc83e3ee0f6fb81dbea0f4fa81d3e2070f783bbde06ef683b3da06cf08383c2060ef837bbe05eee8373ba05cec8163ae0d6eb815baa0d4ea8153a60d2e7833b9e04ee683339a04ce5832b9604ae483238e0c6e3811b8a0c4e28113820c0df80fb7a0bcde80f3720b8db80db6a034,0x91708ce0885083c07f307aa0761071806cf0686063d05f405ab0562051904d00487043e03f503de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000)))) else (if page < 16 then (if page < 15 then (0x1580980160062a013002800c4c008c031f807c009fc024c0f1f0078009f0024c0c1c0060009e7024c09d9c04e009e4024c09190048009db024c06d6c036009d600b0027500930145400a00273009300c4c0060027f807c005fc022c0f1f0078005f0022c0c1c0060005e7022c09d9c04e005e4022c09190048005db022c06d6c036005d600b00175008b0145400a00173008b00c4c0060017fe0f107081fc0e2061f107083540e206102af683841aa06d0308157fc1c20cf03f818409fe20e106781c40c204fff06e833c0fe05d027fd83c419607b038812fc419a0c90388134093be0cd064817c09a049d506683240aa04d024f8832c1920710258127fc1e20c103f81c4083e20cf06081c409e041f106583040e204b020e6832418204d0248107fc19e0af03f813c05fda0c105781b408202fd306782ac0a604f015fd832c15607b02580af2c1920ab0258124057e20c905481c4092029cd06482a409a049014e5832415204b02480a7c41820a90388104053da0c105481b4082029cb06082a4096041014e4830415204902080a72417e0a902480fc053960b3054812c066029,0xd050cd60ca70c850c630c410c1f0bfd0bdb0bb90b970b750b530b310b0f0aed0acb0aa90a870a650a430a2109ff09dd09bb0999097709550933091108ef08cd08ab08890867084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x3e016c07801b7002d80c0036d605b015806da80b602a00db3816c04e01b6602d8098036c805b012006d6c04301b7c02d00f0034e005a0180069fc0ae03f00bbf015c07c0177c02b80f002ee0057018005dac0ae02b00bb5015c0540176602b809802ec8057012005d6c0ae01b00bbf815807e0167e02b00f802cf805601e0059c00ac03000b3581580560166a02b00a802cce0560138059900ac02400b2d81580360165702b005c02cfe05401f8051f80a803e00a3e01500780147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028c80540120051500430145b02a006c028ae05400b8051580a801600a3f00f8023f805181e3e00f0023e00518183800c0023ce027008f20090023b601b008eb805c023ac016008ea0050023fe04c01f8031f809803e00638013006000c6b02600ac018d404c01500319c09802700633013004c00c640260090018980218062d813003600c57026005c018,0xb0a0adb0aac0a7d0a4e0a1f09f009c1099f09700941091208e308b408850856082707f807c9079a076b073c070d06de06af06800651062205f305c4059505660537050804d904aa047b044c041d03fb03cc039d036e034c032a030802e602c402a20280025e023c021a01f801c9019a016b013c010d00de00af0080005e002f0000)) else (if page < 17 then (0x4700b801e700b801e3803c00f7007801e3802400f1404a0058a015002ca015002c50068016a00d002c50048016a009002c3801e1400b0c00b180166005b002f002f16381f02377e24308dfa2f3da62c9ff03f00fc07cfe07c01f80f1f80f803e01e3f81c007e0307e03800f8060f807001e00c1f80d603e015be01ac07802b7003580c0056fe06a01f80a9f80d403e0153e01a807802a7003500c0054d606a01580a9fc0ce03f013bf019c07c0277c03380f004ee0067018009dac0ce02b013b5019c0540277f03300fc04cf806601e0099c00cc03001335819805602667033009c04cfe06401f8091f80c803e0123e01900780247003200c0048d60640158091a80c802a01233819004e024660320098048fc03e010fe00f0043e0030010f3809c043c8024010ff816c07e01b7e02d80f8036,0x997097609560935091608f508d408b30893087208530832081307fe07e907d507c207b0079f078f0777075f0747072f071706e806b9068a065b062c05fd05ce059f05700541051204e304b404850456042703f803c9039a036b033c030d02de02af02800251022201f301c4019501660137010800e600c400a20080005e002f0000) else (if page < 18 then (0x8a043f603b015fe03b015f102080c7880c40530406202982031016e202d014f101880be080c405f880bc053880bc05b5808f08104043040420198202100ec201d00cc1010807e100f8066f807c01f7c03e017ba01d006f402a00ddb02ddd80ee7c03f3a01db603bec03ba2051a1010d1018d1010e2021a2009c401308026880371006e80268803e1007f8027c01b1e00f9e02f007cf00f803ef00f803e7803c00f7803c00f1a00d9a02d006cd00e8036d00e80366803400b6803400b2c017a00b89004c90048016900480164802400f4802400f1c04e007,0x6bc06a80687066706460625060405e305c305a2058105610541052e050d04ec04cb04ab048a046a04490428040703e803d303be03a903940380036d03580343032f031b030802f402e102ce02ba02a702960282026f025e024d0238021701f601d601b501950180015f013e011e00fd00dd00c900b800a300820062004100210000) else (0xcd05682373413a08dad04e82373411a085ad04682167411a085cb045c7822f24112085a90448216a4112087c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087a7044821e5c112087c505282171412a085c504682169411a085950468216941120859504482164c10f1608793042c582161c10bec0e6053ee073029fb03b81cfd81d40e7bc0d602bde06b025fb03781af681ac057b40d604bce047013f7033809fb819c08fdc0de067ea065022f503681974819408be6073eb035f28197d816c0a76c0a604bf605d02ddd02d814ef81740b7c40c2051e2051024e102881278814409b840a204da204d024e1028813e8813c0934409e04d,0x7e007be079c077a07580736071406ff06ea06c806a6068406620640061e05fc05da05b80596057405520530050e04ec04ca04a804860471045c04470432041d03fc03db03ba0399037803570336031502f402d302b202910270024f022e020d01f801e301ce01ad018c016b014a0129010800e700c600a500840063004200210000)))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then (0x7d83741b7ba0db065ef83741b7e20e1068f88344193e20d1066f8834419f760b3055fd82fc1777e0bb055df82ec167f60bd05ddf82f4177e20c1058f882c4153e20b1056f882c415fc20c1050f08284133820a104cf0828413b4209d04cf0828413f820a104fd0827c133be0bf04fef827c12fbe0a104fee82f413bba09d046de827411bba09d04ace825411bb40ba04f027012408adb05ddd822eec127b609fbb04fcf822f6c13b7609d9d045cf82774c1276609397049ca824f401600a00470230111a20a1b1050d082268411b1a089b1047d0823e3c1131e08dcf057823f3c13e08faf04f823f3c11e087af047821e7c11e087,0x7a30781075f073d071b06f906d706b506930671064f062d060b05e905c705a505830561053f051d04fb04d904b7049504730451042f040d03eb03c903a703850363034102f802e302ce02b902a4028f027a02650250023b0226021101fc01e701d201890174015f014a01350120010b00f600e100cc00aa00880066004400220000) else (0x1f60df05f827012408afe07703801ac0d0067831817e08e02f013a5c0fe07883bc15c03e0178098013f80e0056018007a01daa82700b803c010007402800cd00580280116088fd07c03d41cc0d605c02dc16a0b205302580ec036e806a83401920c60440122980cc05401b00b805002200a00191e08702700ba2e07203501980c80420117f033810007f03b01b80bc050027811807c00ee806c035419a0c90440122e016a0ad0548298110028d806b835419a0c9044021c091e20b8054829811006901478839c1700a90530220051f20e105c026412c08800c5301980c803601700a00480220033fc1fa0fb073039010ff20f105c02a414c0880147f82e016e0b5053029412c09501b7f82e016e0b2053025806d5008604200a26010c08400c5b0218108036c80430210091fa0dc068028013005f02b813c031fa0f407603ac1b80db05e01f3e817c0bc05d82c8155fe0f107603a01a00b00387e83c41dc0e806802c00e11702d00e803c01c009002bfc1dc0d7068033c18c08e0277203501980c804201100480140060025e01f008003e81e40d005801a80a7ec1e60b3f7079834fec1ee0f3f5079834fec1ea0f3f707a83cfac1960abfb07582afec1d60cbed07582afb41d60cbfb07683afbc1da0ebf7073831fbc1ce0c7e9073831f9418a0a5f50728297d41ca0c5ed0728297b41ca0c5f50768397a41ca0c5f3075f98397ec1b60cbdb069832f7c1b60cb,0x1065101c0f920f210ed80e740e380d940d3e0ccd0c9e0c470bb00b5a0b040aa10a4b09f5099f092e08e5088f081f07c9079a076b073c070d069d063a05f1059b054504ee048b040f039e037c035a0338031602f402d202b0028e026c024a0228020601e401c201a0017e015c013a011800f600d400b20090007b0066004400220000)) else (if page < 22 then (0x3c41c20de06c03040c1ba0d503081778b83c81d40e6032de01f008003f81e40d005702480e3401820af04f8230111c00a9052818005a025cf06682c014009d0470222900c803401600aa04d0248023f01c00dd06d035013807d02acb821c032017ab03580fe07302f01600ae0550237a83cc1bc0d806b83180adaa0bc05c02d41640a401a7602ec1600ad05202300590007f83841b80d004f8182000fd07d03b01b80b503e70025c10e07f03c81dc0c1b00d505c02801320880428063f81f40f6066032010804401e00e0048015c80d4066032016808403a011007803801200574030416e0b00548298110028e8073830416a0b0054821c0512c05601b007802d0150093681820bd05a827812408aff07883841b00d70500183a01b00d70678324110048fd07083601aa0d00608182e012c0940468218108018da06082e81420920457403041520a60520267541700a004c8258110018ee06f036c1a00cf066823809d4e06701c40bc050027811805ff00a804001e40ec06802c00e00600290130023e015008003c81d00d005801c00c00520260046603200d806802e01600a004d0248110018008be03f010007d03c81b00c205501e7e82e016a0b20520250069fa0dd0308176c00e004001f40c20580268082f80fc04001f40e805c026810405b6007002000c205e02e01629c0ce02f014009e04d023011401c00dfa06f03701b60d20655be2c9827813801e00e6d030417e0b704e0248115a809c04c025412408402a80675810c08402b57021810802ece043021009dc00860420183c41ca0b805a82a4110028ec06682f01600ad05200b26011e0870170063e01a808003c81d80e806802e01600aa04400a4001fa0fa07a03c41aa0cd03e6a0218108054cc04302100996007002000f206102b813c013c00d404001d00c205c02c01540a00440100053341920b0056828011c088ac04302100593303901a80cc064021008ba01700b505682a4110028,0x1656160d15de159f152e14e5149c144613e2137f135012df1289123311dd1186112f10d910760fed0f570ef40e910e3a0de40d8e0d380ce20c8c0c430bfa0ba40b410add0a4609af091808a70851082207be074d06f60678062f05e3058d052a04fb04cc049d046e041803c2038602ef028b025c022d01c9013200dc00ad00560000) else (0x6770640123811bb41c0060dde0e003076b07f01fbb583f00f9da8e87bb8d8fb18d3fb10d3ba78cefa70ceb930c4b928c47888bf7880bf3840bd37e0ba3690afbdac1f0078ad008604200180096007001fc0f206102b8140041fe0fd070836c1a00a00304001fe0e106e033c140060ec06082d41600ad05482300594902800c004000e0060023fc1ec0b805b829812c03f01b5f01f808003e81d00c204d01e00b65c0ae03f813c07c030017809a000ff07883b019e0b00386b82f81700b7059029806daa0bc05d82e016e0b505200d29c0ce03701780a004f024803800fe20c905c02a414c0289702b80fe04f02080bc04d2e05701fc09e041017809801d2c05601f409a03c01800b4049ec0be05d82e016e0b504b00da800c004001fc08203c0178082fc0fe04001fc0f407602f00bef209802c00e004001900a0022e016e09f04c8250110018bc03e010007d03c81a00b003500cf602f016a0b005682a411802cee05b82c015e0a604f823805dfa0f405c02d415a0a904a00d39815c0a8053828810c02f014f402e016e0af05482200517b03901a80cc064021008bf607f03ef6037019a0ca0620132500a803400e005a0290120022920d603b01780b0057023005af00f803e81e40ec06802c00e2000da06082f81700b5058028013c0920454b815c07102780f805e026f207203501a40cc05a024810807402200f007002400aee06f033c1940c60274001e20ec06782c015e070a98108044012005001800915021008802400a0030013681820bf057827012408a8003841bc0dc06c0183f41e20e106c03541820609b82600b0038010006402c008,0x12af128a12581233120e11e911d111b911a111891171115911411129111110f910e110c910b1108c104d0fe90f930f3c0ed90e820e1f0dae0d4a0cf30c9d0c3a0bc90b800b290ac50a6109fe099a093608d2087c080b07a8074506e2067f062905d205af05660502049e043a03af035802a8025f020801b1015a010400ba00640000))) else (if page < 25 then (if page < 24 then (0x3c41d2069a581c80d406603201080454703901a80cc064021008a8a07203501980c80420114540e406a03301900840228e02d013807402e00f007002400f005001a300b404c01d00b003c01c0090034014004bd816807401e00e00480154702d00e803c01c009002a4e05a01d007803801200545c11804c016007001a00a00252c084022009002800c0049683a80f406e03601ac09402a9783a80f406e03601ac09402abc83900e806c03401940880249e02f014007c030010007c02c00e0060022c209e02f00f804001f00b003af209e02f00f804001f00b003a5209c02e00f004001d00a0032f209c02e00f004001d00a00325a050018008001c00c0045840a00300100038018008aa8140060020007003001149043011804c016007002000f61043011804c016007002000f490420110048014006002000b2d0420110048014006002000b2f0420110048014006002000b290420110048014006002000b610420110048014006002000b4d0420110048014006002000b790420110048014006002000b550420110048014006002000b190420110048014006002000b7f0420110048014006002000b650ad209804900600255f012408a009002ac915a4124012ad008a04200280095a0114086005001bb51d041e4072e860f203970307503981c806a0330193a01c5c1d406ae8470307303900cc064e2c6ed07201932618841740b601d00db26188c16c036bcc5d105400a2e8169414409e011007af416fc144022bcc5bd051008ae8169c144022b785a704f007ade164c13801cb4c57d04e0072c915f4130018c9862305d00eb1117e4168034c205e705600b3771b141b405ad8e0da02d69f067013b4f19d4190048,0x13861364130d12b6125f1208117e10f4109d10460fef0f8b0f340ed00e6c0e080d7e0d1a0cb60c520bee0b970b400ae90a850a2109bd095908f50891082d07c907650701069d063905ed05ae057c053d04fe04cc04a7044e041c03d0039e0352032002ee02a20270023e020c01da01a801760144011200e000ae007c005700320000) else (0x34019a0c9058028011c085f807602f01600aa04601e0059c20df03f817fe011e07802700bafc0fe07782000fe07602f00dc05f2e05701fc06002f015009801d4e06701fc0a004f025011801dd80c105a82c015a0a404600b3541920b5056822010b5406a01d00b005702a811c08801700a7703841ae0d0067831811c04efa03e01ec0e406a03301900b404201d008a9c0ce03f81b80ae050027811805ff80d405401e40ea028da06082e016e0b5058028013c09c04902280817807c02000f2076034016006bb80bc050027412808cbc03e00fe07d03c81a00ae055f606f03601ae0c605b827c0ad7807c02000f207603a01a00337807c02000fe079034015c052019bc03e010007d03c81a00aa02900cd501a807d03a016c0b005702a8052f00f804001fc0f2074034015c0abf80f807203501780b805b82d414809403c80d2f80fc04001fc0fa06c02d8154079f00bc05802a814808c03c00b2a80d403e81d00b00550268110029f00ec068032818808c03c0132f00f804001f40f207603401600abb00c105a828013208804280637817c0a004f825811d7807c02000fa07903401540700199402a00d003001680a404c005d706482e0140099044021c031fc0ee07003581a00cf063027811c07f02b813bac1a00cf06302c015e0a6047013805dfa0fa07a03b01b60d505e01f23009802c00e003201600a6b831814c09f044021c00dfc0e006f83681ac09e03f8183b81820b705802bc15208e0177f03801be0da06b02780fe0579b02d80fe07601c00dc05e02900b6c035c19e0c90620220091b00b805b828013208804380638016a0a503000a404bb00d5066832418c0880246b83241820b704c8220031c00d5064830416a0880300062f00f804001fc0f206802c00dc033dc0c105d82c015e0ad04700bbfc1ec0bb05c02dc16a09601b7e83841ba0ba04f0248115a80cc06402d015c0aa05302100e804401e00e00480151804c01840aa04101a80640114c06601b00b8050026811005b2e08400c005ff010c08403e7f021810807ea704200a004f520a7042009e6412e08400bfa82d40f2075,0x181217bc1759172a16ee167d161915b515521509148b1428139e132d12e4124d11e911a0113c10d9107510040f930f220eb10e1a0da90d460cd50c720c010b9e0b550ae40a800a1d0986090908a6084f07f90796073306d0065f060905a6055d050704b1044e03dd037a031702c1021101ad0149011a00eb00bc008d005e002f0000)) else (if page < 26 then (0x3a01820b80548290110028f106482e01520a404400a2900c803401600a004900a8016900c803401600ae050024801e000fb070836c1a00a00305c00fe07d03881b80d005001800b73c18e098024811c031dc0db068033c18c08e02776036c1a00cd06202300995a01140490050027f81f80fb07903a80f55208900c6ee06402e809003a00e6802c014e0a0046021fb81bc0d7068033c10e04ead008a01480280135a01140190050026000f107703b01d0070b4e0da06402e813c048e106782c013e08c0445801c008003e81e40c20550280082c00e004001f40c205802a81400417003f81c40d8068028010406002fbf03f810007f03d01b80ae03e9702b80dc03e01800bc052007bf03f80fe07d03b01b80bc03ed706482dc15e088043d68045002800c004e905a02b01500a505100939816c0ae054029c14402f014fd03b81d80eb06502aa580ac03881340780300168092e815c0ac055828811402f016d301c80d4066032010806c028013808800df80f807203501780b805a829012807d02a80d2000fd07083781a00ba050027812408a0305f81fc08003f81f40ec06e02b810805e02200e00480140060025f01f808003f81f40d805c01d80b6f80fc04001fc0fa07303601700abb00b7054828013208700c7083401600ad04e8238111e80bc05b82d414809401a5f81fc08003f81e40e205e01b80bff41e80bb05c02dc16a0a401a7603701a00cd06482140994c06601c40b8050026811005b9dc17605acee0da02d7603681600ad0520278138092046022805928056829410a06801c00c0052008bc81fc0ae02f00f8066a80d403a01700b0055026806400b1804c01600aa03800e80640117c07e02000fe07d03a016c0aa03c8c02600b005701c007c0320088c02600b003800f806402c008ab03580ec05e02c015c08c01f00cdf81fc08003f81f40ec06e01d80be000fd07603ac1c20ba05a82ac13c09204501f3401920b0056828011c085b6054025c10e07f03b01a007003701780a4033780b0056829011807d03681369c0ce03f81780a004f02300bf841be0cf05d027012408a,0x17fe17a8175216ee168a163315c21579152314cd148e1445142313d7138e133812f912ba1270122411db116a10f9108810240fc00f5c0f130ed40e7e0e1b0dd20d6e0d0b0c810bea0b5f0a930a2209b1095b090508af083e07db0785072106fc06d7064d05dc0592052104bd044c03e80384031302a2020a01b4011d00ba00560000) else (if page < 27 then (0x1930afa0db051010407a02d011007b841ae09904a022010e0188003f41e80f106e02ec15a07cd706782dc152088043eb833c16e0a6047022010fd80bc05a82c015a0850167a02f016e0b50538290128034fd07883b81a00b003c81a40930107e83c413006100c77035c1a00cf047021c0fe06102fd2019007903881600a00490230022b4035c19e0c605b82a4114088005001bd81bc0d706a831812c056f106782f815e0a601777034019e0c604701fc0c205f9403c41d20c901c00c00520260047c03a01c00d6068032418c098044016009164c190048fd07a02ec16e0b50548290069e20d806483101520880244d016807902a80f00700350120016680b403a015407803801a809000ba20c4052025010b880a404a0230110085b0814009a030016808001c008de06d833c19a0c6047013a920e603b01a00ce04f02300bc04d2803c812406e02f0148093fc1e20db067831811c04e9702b80d603e01800bc04c00ea001f40c204101f00f0070030b0038010006102c015c09e020b805802a414808803c81a4093b00c105c026412c0940447f83f41f609e04e02481158a0b40540294144035014f883a01a00cf06483041720b005782b41100700175e01f008003f81f40f205802b81540531803c815c06e03100c8052000f107702c015e0ad05302340e002ee806b83401920c40440122920e004001840bc0580280082e016e0b505682a41100870147883b81d00d005802bc15a0a605282380e002ef306e03601aa0c404a0152b403e013008a04001fc0f207402c00dc06a03100c802bd81bc0d7069029c10e056d705b82bc14c088043811f1015a0a904a022010b64c19804cd3e5e62c9836814409c0115241f008003f81e40d005801b80678019008003401840b0057028013c092020004660130042019ad014806402280d005802b81540a004900500230417c0b705a82b41400408003841b80db06782800c1f40f607a03cc1a40b2bf03f810007f03b01b80b603ef606f035c1a40c605f82dc14e056ff070836019e0c10500182f00f803f81f40f206802c00d4053ec0e406a03301900a604201d008803c01c009002b8419e0b004c8238118088,0x18c1184e17f81794174b16f5169f163c15d9158f151f14ae142e13d8138f132c12bb1231120c11a9115310e2107110350fec0f880f320ec10e6a0e140db00d4c0ce80c850c2f0bd90b830adf0a610a0a098c093608d2086f07d8078206ce0678062205d905b4055b04ea04530424038a033402dd0294023001c0016a00f900560000) else (0x1ed07ee802c015c09e04902200c005e0200060022c915f41c20d505c026412c08800c5402600d005801c00dc0600290100064010007f107703a019a0ad03856807c02a011408003c81d00d005801c00dc05a0290050023cc1aa0bc05d82e016a09401a76a381f6a0438154092045021008802400aa403200d0058027812400f4004001fc08203c01c00dc05a020ad00c605b82bc13208a044002800d1804c01840aa03501480640110007e83d01d80dc06d02d413c09204501f3e019008003c81d80d00580248110070021c805401a00b004902200e0052024007d3819c07f030814009e046017fe83c41d80e807082c00e1e80dc06b835418809402a53819c07f037015c09e0490075f01f808003e81d00d80550208076fc0fe04001fc0dc05e02d812c07dd80bc05682a814802ca483e00fa07903b01a00b0038bc83500e805c02c015409a019002fb03781ae0d5067832412c056b0038010007f030816009e020dc06a83341780b505002763009802c014407001900a0023e81bc0dc06d834819e0cdbe03f010007d03601840aa03c01af083740fa05df805401f40f2076034016006e02f0148023781ae0be050027c13208ee406a0330134092045021008802400a0036b033810c084024811e920ce03f81780a004f02300bef00f804001e40ec07402c00a7e019008003c81d80e806802c014009204400474035c19e0c904c8122500a8034010406a03001480900117e07f02000fe07d039817807c037fe07c02000fe07903b01b80d005e02c00f8071f009804001e40ec07402c00e004001900a0023701a00ca062023010c0840265801fe0df067821810808002c0140041fe0fd07083781a00cd0500182c00e004001fc0c205c02780825c0ae01d80dc06002f016809801d7e0b8053828013209404402100310007883a019e0b005781c3a815c0ab051022807602fb605702b006c031a4046019009803401600a004901c0080032008002f083341600ad05002381116808403c815408803c01c00d404800c0040017f01a808003e81d00d805c02c015408803c00a6c02e014009904400d402a005b505682a414c09904400a3681740a104c8248115fe0f105b82c015e0a604700baec1700b50558290128034db06b833c19a08e043813b6c1ae0cf066831811c04e,0x1a291a13198a1917188018371776171316fb1688163115c0154d14e9145e13d4135712f3129d124711e31172110110b810540fe30f800f1c0ec60e620e0c0d9b0d6c0ce20c8c0c030bba0b560af20a5b0a1209a1093008990802079f072106be065a05e90579052204cc049003eb039502fe0267020401ae0165010200ac00560000))))) else (if page < 33 then (if page < 30 then (if page < 29 then (0x10007883a01a00b003f81bc05fb60d5068033c19a0850266b82dc0f007703a81a80cc06402b010806c022bf03f80fe07d03c819c0bc03e017ed835c1a00cf063023809c04b8083c41da0cf066831811c04e026f883a019a0ad03f81bc05f0107b03681820b805b82d4142096049022806d6103f818405e02000f806400f7c07e02000fa07a02e00b405600dec06a834019a0ca0460133b81ae0d0067832811c04e8083c81e20ed06f035c1a00cf066828811c04efa079835c1aa0d205b82d4165b60d5068033c19a0c40460132c207f03080bc04001f00b4041e20ed068033c19a0c6047023409d2c05601f406002d01500900192c05601f407603001780b404800cddc57d05101fc0fa07b021008803c01cb081f40c202d0100074029320890146802c014009904580a3a01700b705a82c01520a20490228110028f107703a015007002600b0051f00e005b0180072019ff07e830416e0b50580282000e106d833c19a0a00304b815c06e03680f806002f016809804b2f06401600a004902301100114e06701b80bc050027805c00f7807c02000fe07903a016006e019b002000c205e02e01600a0041bc03e010007f03c81cc0d005802aca015006802080dc052007a483900fa074034019408802d01270835416a0a904c8062c214806402100d005802a814009202d012002000b61042011005a02400a002000bc20d705b82a4132018a403200b00500278124088007fe07e02000fe07d03d01d80e806e03601780b97807c01fc0f207402c010406ffc08003f81d80dc06102f01700b005001f0083fc1be0cf05d027012408afe072037819009e04201100480140060026082f01700b705782800810006082f01700b70578283e00fe07d03c81a00c205802b81540a0020b0821808c02f0130058010007b082b00d803c01800b404800cf406082f01700b705a82c014e0a004a01000692e05701fc0f607701800bc04c00e9b02d80f205701f00e006e02600cc302100171605b826406c01e00c005c00df00e002c8124033820bd03e80f65c0ff07883bc15c03e01800bc04c00ef807483981c80c80546a02100e805c02c015408802400a0030010005b003800f206102e01600a0041c9457d05d028807402200f0073d20f1,0x199d193918e3184c17db1778170716b1161915b5154414ee14981400139d133a12e3126512011190111010b91097104e0fc40f610f180ec20e6b0ded0d890d250cb40c500bdf0b880b170ace0a2909c5097c09180881081d0786073006a7065105fa0570050c04a8041103a0032f030d02a9026d023e01c0017700e0007c00160000) else (0x5801c008003081600a002000f803f1815e0a904b022010fdc0be05802bc15208e04380bbfc1ae0be050027c13208efd07903c41da0e60517002000c205802b814009e0300178080018008ff077035c1a00cf043813bfc1fa0f1074033c160070ddc57d051016808403a0110078039d00d706a83341920a2049022810ffa0f5075039816a0a2a204c8248114089e406a032018a08604273035819c0c80638127a81c80b705a82cc15e0a70516a83241480a204a024811808a042ff83c81e20ef072028b681ac0d406982480ae0558003f41e20ec07203701a00bc05802880f8070ff07b83a81c80b70516ee3118274085bb8c4605a02100ebfc1fa0fb0730390145fe0fb07303901b60a2ea06d033019608a02d813777164c1440420115950510108045f00e606b033818e08603c64828812408a044e76326810b3a192c085520a20490228113c80d40640314108044f207503981c80a2a2049022810c084e6067032018e0860237303581900c7043011af80fc04001fc0fa07403580f005bae0c8054822010e04e02400da500a803400e005e029003eb833c1820b704f823803d2e05701fc0d603e01780b404d4806b831c10e06802c01400920089b02d814e07f03b00e006e02f00b5602a00d806801e00e005a02901200300117807c02000fa0790398160070037e807003541a00cf051021c0c00489402bc14e08701c00dc0600290120022c205e01f008003e019003eb83541820b805a8288132092045021f5c1aa0c105c02d4132088043d4829c10e0360175f81fc08003f81f40d605e01f00bf5819e0a604c822010e05602400d800d64c1580a204e00b004401e00e6803041600a204c824811c08c0456a833416a0a9051022810bd00b805a82c01520a204502140512e05701fc0dc03b01780b404df00f705b81fc0f0077f107703a01a00b003e81b405b0007883a01a00b003e81b405b4806402a00d00580280118050008be03f010007d03d01d00b802d,0x1677160615bd155a150414bb142413ce137813051295124c121011c7117e111b10ab1062100c0f740f2b0ef90eba0e710e280dd20d930d610d0b0ccf0caa0c850c490c000bc40b880b3f0af60a850a2209cb0975091108a0082f07a5073406c4064605ef0572050f04d3046203e5037f030f02b9024901e5019c013900d500640000)) else (if page < 31 then (0x38010007d03081600a004d02080b401c008ee05d82c015e0a604700bbfc1dc0e106803181300870270063841aa0b804c82140314807603701a00cd04281a00b00550280130092008a403581a80ce06401a00b00500248016a0108049004d3819c05e028013c094046003ff83f41e20ee06802b40e1c009904b821c0c0036a4814009e04101780800180088003fc1fa0e105402800c004e02600a3fc1e20ef06b032018e049cc0420130009500840140013501080540026703300a2049a204c024811408600c001bfc1ae0a004f821c07fe20e705c02a411008701459306d02e814409e04e0108045e20b805a02c01580a9053028811008401a80b4051fc08403f0012601080180027e83c41dc0ec07082c00e18806d02a011405801c0068028009d80bc05682a410a02c9702b808203b01800bc05a0260076a83101480990460217f41e20dc068033418808c026540214050006ff06d02fc16e09c042d93056028813803b016008bc81cc0e406d833c1960a2d705c02801320940440062580fd07883b415803c01800b404800cf1066830413208e042e402100d005802a814009202400a0030010005f807003501900b8050026412808802c006218108013d806a82d415209904b02200315807203501980c802c0030013c81dc0e4067833418c0a904b022010e04ed505b82a41400990438062580ac03580f006002d0120033541820b704c821c031fe0fd07d83c41d20a90516802e01600a205002641100860420062e014009904982200310007e83c419a0b003c81a40930007f83c41d80b004c01c009c018e806a83401920c60620264111ac0ce054012408e028c9a09f02d010b2683680b4042cc05e82b011a08a0426a82fc1700a705002641100870420063f41d80d0066831013a04cb003f41ba0cd03c81840b0050020fc03dc1e40e606b02d80f30007e83e81e80d506602b011a08a04201f0019fe0f1070834019e0c6047013b3010e04c0026a021c0a8004,0x168215f815a2153214e9144413c61397133312dd1294123011b2115c112d10fe10cf10a0104a10010fab0f450ea10e720e430ded0d7d0d340cc30c7a0c170be80b9f0b460af00a9a0a1c09d3093c08b20890082d07ca074006ea0686063d05e7056a052104bd044c03e903a0036e033c02f30276022001af015900c1005e002f0000) else (if page < 32 then (0xa002000fe04101c00dc06a02d0106ee009f883bc0fe06ff606c035c1a40c904b021c0adaa0d0064831815008803c81a4053b00c105b826411008700c6683241820ad0500238111fc0f807303781b00d706482d813208703f81e40adfc0ee070035819e0c9053026411c08702f013ba01a00c1054826411008704200d4050018d005c02d01600a7050026411008704200d40315a41440920430212b015002800680169c10e029013ff033810007f03b01780a004f023010405fdc0be05782a414c0870177f833c16e0a9043021005d9c0ae051023c10c08400774031816e0a904c822010e028e805c02a411008604200d805c028f804001e40d005701c00dc04001900a0023fc1ae0be05c02b815209604380d805dd00b805782a4144092045021c051e40ea07303541920c50517f83ac1bc0db068033c11c04ef804001e40e805802b80e006e02000c80500110007883b01a00bf05802bc11e070d506482e014009904280638183981c80cf066832c0d40660324001fe0fa077037816e07e8003f41e40f107303901a00cf05802880e1fa0f1074038415007001600a35c1aa0c105b8264110085dda0e003901a80cc0640307001e40c205c02c01400820300100038018008ed474237683a81c807203501980c9bb0afa0a202100e804401ce806b83341920880428122ac0d6030816c0b005702a811802dd00c1054829013208801453819c06e030815c0a004f003eb03401820b805b02c014a099042806000fd20d8054829c140099044021c031d00d506803241700a004c821c090018fd07883a01c20b0056028012a08e0450220108070e0607203501980c9c0c1c807203501980c9f00e8070035819e0c904c022010e0580244302100470c084021dc02c01520a604400d404a0059401a007003001480980480059704b015c0ac02080f007603001780b404c024cb051021810805a01d0078039c7067821f3c1920b70548264110087e805b82c0152099044021c051d00d506783241100870245501a807403081600aa04d00a0017c416e0a904c822010e0690147203501980c5042015409bd00d70680324132087024640210090004a603300d805c0280134092005,0x18f0187f1867183817d51765170f16b91615157e14f4145d141e13e213b3132912d3127d122711c4115410ca104d0fdd0f870f240e8d0e1c0dc60d530cfc0c710c0e0bb80b5f0ac80a5509fc09a6093508df087b07f1078107040660062105d5054b0529050704a4044003a80345032202cc0269021301a2013f00e9009300640000) else (0x7f0318150099044021c08203f0147a03b01d00e50620293c41d00b80548298148087ff078838016e0a6047018005de20e006482e014c0600147f03e01cc0d605f02e016e0a604b01e406dfe0fd07d03cc1a40b705aef83581a80d3049015c0abd00d006482dc1500a7044021c0d205501c00c005202400a003000be20d00578280118088043e602b013808d043ff02b00fc00d002d801fc0e006b02000c205802780838115f41c00a2030010807402200e7f83dc1c80cb05b82ac145d80bc056829014202cfd07603ac1a00cd06202e813c09c0490228099bb8b4a0a8051016807402800f7f83f41c20dd05c02dc16a0a904f025812408a04380dbfc1760b705a829813209601b7f82ec1700b705a82a413208701b7f82ec1700b705a82a412c08701b5c02d41660a9053026412c08f04400a0031fe0e105b827c132087f605c02dc16a0a6052825812a036fe07c03981ac0be05c02dc14c09603b00da980f207503901980aa04201b00bc05a02b014009c044006a804201a008803001680a404c014006002000bd00d0064831811005502280171282e807588c1740b601d00dba01c80d0066032418c0a804402100f2069014ee833015808d0438033f81c00ae03f81e40dc06102b80f806002f0135e01f008003f81e40d005801b80a7a81cc0e405b82d41660a2c6054026411008703f810407e028fd07d83981c80bb0516d02dc16a0b3050826412408af806a02000fa07903b01a00c205802a8110029fc0e004001fc0ec06e03081780b005001f0083f41e20e8068033c15e070ac0540104063f00a804001fc0f206802c00e006e03001780a4011fa0f405d82e01500a401b00d0051fc0e004001fc0f206e030815c0a003e0106e832c15808d043ff038015c0a803f81e40e206102c015c07c02f014009bf81c00df06b02fc16c0ae02f00fba01a00c906302200d20550228017541920b805a8280132096b805a8280132096044015402a005c6054026411008701b00b8051700b504e826412c08800c6ee2be82880c205d02a810807402200f7f83b81760b6054821c06c02ebc03e010007903981a00b005702afe833416c0b505480d80596c0a803c8104073fc0d605b01e40effe0df06782e8138087f805402000f207603401600700300148090011d00e0066832413206002a0123fc19e0be050027c132087,0x1ab31a4319fa19a4194118eb1861180b17b516dd1687164b160f159e152b14d5148c13f5138f12de127b120b119b111110c810580fce0f100e790e160df10db20d1b0cd20c3b0bca0b740b040abb0a5809c1092a08d408a508010791070706cb061a05aa053a04e40474041103bb033b02d80267021101d50199015000b900560000)))) else (if page < 35 then (if page < 34 then (0x9403801920c6054025810e07903401800700370120022c00e004001f40c205e0268083f816c0ae02080ffc41dc0e806802c015e0ad053023811a0700176b03500f2059024d3019807d03d814009a04401e8032fc0fe04001fc0fa07903901900bc04201f00bc0440120050018009ac09c04382100ac0048003c41dc0d005801f40da04dc906302bc12c087013f8834015a0a004e82381117e0bc03f81f008003f81f40f2076034017807c03d01c7f037c0c205fff07d83981c80da05102781380920456b832416e0b505002641299c0a804280a001f7c07e03341600ad055029011808003e81d00b80410167f83ec1cc0e405d828b0417e0b601fff02000fe07603881b80d806802f014007c030f107383601ae0c904401228813c09c043021000c004ae04f027010e0840170012000ff07d03c41bc0cf05b81fb601aa0b705a826411008700c5402100d004401c00d406002900a0030010005f1070033c17c0a603000bb901c00ac054029410e060014ec028013208804381e40a804101c80630815a41580a204f027012402c0115b028813c09c04902281080360026c02dc16a09904a022010e018d805b82a4132094044021c031e20d70648304152099042810400fc00c906281800a804cf405e02d415209904280d3f41700b5052024c069dd07e8187c41920b5054826410a028d706783241880990247e83c416a0ad0520230059fa0f106802c00fe06f034dc02dc15e0a90520220051fa0f4070837c19e0b705a829013209204500d3a016e0af04c822010c0840147e83c415008502080d0063fa0ec05a82c015a0850167702f815e0aa05300bbf41f60e6072036814409e04e0248115ae0c905a828013208700c4201540a004901780b404802000a0038010005fe07002000fe07603701840b005002780f8041aa0c906082d4132018e807203501a00cc06482e016a0ac050026411a0870240063c41c00c905c02dc10e0600147f03800fe079030815c09e041017ff038010007f03c81b80c2057028010405e020ee06082dc15e0870177f83c416e0a8053021c05c028ff07e83c41b80cd05a827813208703e4001fa0fa07602d414a09503e7f83c41de0e405f02e016e0b5051025806d6007f038019c0a804001840b00280106302a0132088043810406c031,0x1a20196e190a18ce183717fb178a16b11668160415bb156514b31484140713b1137512c3127a124b11b4115e110810b2104e0feb0f540efe0e9b0e1e0dab0d3b0cd80c750c050bbc0b660b1d0afa0aa40a5b0a0509af095908c2085f080907b3076a06ed0697060005690520046203ff038f02f802af024c01cf016b00e100630000) else (0x1780ab03e01ac08003c81d80d005e02b815408c045e006a02000c205b02b81540a00440100053d016e0b505682a412e09404400d0051c00d403e81e40c20550280110040014fd07d83981c80cb0510278138092b801fc0fa07103701a009a030ab03580ec06102b813c092016a403200d006102a8134092008b001fc0f206102e016009e020aa03500fa0790308154088014bf03f80fe07903701840ae03eec070836c19e0cd0460133b81bc0db067833418c08e9202900c803401600a004b4406201900a804c0228012940ca035016809c04b02149814c06601b00a004e006a303180cc056027011c00d3205901c8074034019808a2c09602b00d80300170035481a407202d01500a6042a503280d405a026012c0851604b015806c01e00c005e2809401a007003001500266831014809404402173c1920a604b022010fc80ac0540294108024c6053025811c088043e68324148094042f503681980cb02575036819c0cb02570835c16e0af04f823b841aa0b50568274119d80e807283541880b5056fd03cc1ae0d505b82d7f81f80fb06d02e80fe07dad054826011008703c8104072018e005402100d0060022010407003500c803000bc00d7064823811008703000d80520278c035413009504280e004001900b0022640f2059a204f027010c0840248027841b80d806b833c140060bf03f810007f03d01d809e03ee0607d03901b40cc04d9602b00fa04d02080c005a0248003fc1fa0f207883401520a203870303f81c80e206f03267833415a0a9050022010f4c06601b00b6050026811005a00cbf03f81c20df04001fc0f407601f73035819c0c8063815c09f980c8062829410804d002f083781b00d506682800c1f20f105482901320880147883b01d00cf05802bc0e1e20cd056828011c088ff06b830413e099043ff83f41e20ec06a82f013c09c04902280f97e07f03c416e0b005782a814c08e04001fc0ec05e0177603701aa0d00668214099c00c906302a012c084034018008803801a806402800c00400177715f414407f02f815c08403a0110073c41d20cd06483041780b405682a014408c04200d4058029,0x186d17c8173e16c1164415d41570150c14a8144413e0137c132612d01279122211cb1174111d10c6106f10180fc10f6a0f130eca0e810e380def0db30d770d3b0cf20ca90c530c0a0bb40b440aad0a3009b20990093a08e40880083407d0075f071306bd064c05db0585052f04d90483042d03e4039b0311025f0209013e00be0000)) else (if page < 36 then (0x114086042002800c004b603c8164092036fe077037c1800b6058029810e0360177883841b80d806803040c1d00d706a83401920a20490228110048fd07d83981c80db0517703b01d60df06d82abb41a80cc0628237b81bc0db068033c1600ac05002701100870277e83d01e20e106682f00f94c07403801a00cf066028810e06c03001700a000c002d6809402a011406801c00c005e02d014802bc41b40d005d02b414009e04902381140889403e01500a504281e00d00380186ee2be82880fa06102e810807402200f7f83e41e80f107403601ae078e405a02b01500a5014f883000f2059e805802600f204101c8063fc1e20a904c021c08203f0170063c41c20d806b83541800a9051026010e07c03c8180031700b0054829811002d0128017c41d20e407083701b00d706a83201800b805a82c01580a6051026011008704001f40d006002b015009e04901b0090040018e106e835415809804001f40e80410120063f01980ac04c02000fa07402e010406002d0120063d01d80e8072831016a0a9d505d82e016e0b50568290069e20ee06d034019a0b7054828814009e04c021c05c018f107303901c20d806b83541900b805b82b41520a204c021410007d03a01a00c005602a0124082034014006000ff80ed07203301960ac0365702600fe04101f8063c41ae0d506803241520850245a82a414809803f810407e02800c7903c41cc0e406f034019e0c6051023809d900a204f016809003a00f0073c41800a803c81678181fc0f207703901a80c9bc0dc06d834819407f03e81efe01780bb05c02d816a0a804202000fa07903b01a00b204401c00dc0520260120064018005f107303901aa0bb05c02d415e0ad052028806802cf804202000fa07903b01a00880350148064018005a0832418c0a804c021c0d004e01c00c005c029010006400bfe0f105b82c015e08701759308003fc1c20d806a83401740a204f027012408a03001080457e07f03c41de08003f81e80ec03ee6072035c1aa0bb05b82d415a0ab05159306c81e40b2018bd20ba01d6602b013808d0427502b81580ab0157502e81580ab0156082fc0fe03fe00420180009fc0f703c81df5018a045002f8828c0f2039ed06601b405bba0cd03e8176c9838010a060e003c81640937e04101fd690660132c982a00517e08003f81c20dc068028010007f03c81b80ae03e,0x1af51aac1a7019f3199d192018d7188e185217bb176516b31626159c152b14ab144813ff13d0137a130a125911f610680fde0f3a0ee40e810dd00c690c130bca0b670af70a6d0a0a09ce0975091207ec074806a405e5058f04c1045003d30394036f033302f702bb028c025d022e01ff01d001a101720140011100ef00ca00a50000) else (if page < 37 then (0x3c419207902080e7f41e20b505402140580288003f41d80e6072036c19a0b505101f2000fd07603981c80b705a82cc14a0a204f027012408a03e4001fe0fa07b03c41c80be05c02dc16a0a204b01f806dc00c6054026411008704001600ae04f02080d805000c00478834018c0a804701840be05702700a3fc1fa0f107603a01c00d0054829c14a08603c81540a004101c80be000fd07d03c41b80cd05a81f3c416807902080e6580f107703a01a00b005601f408203001680900192c07883b81d00d005802b00fa03c01800b404800cc403201680a804c02280e803c01c00900280094807883a41bc0db067833419008c02c01540a004e0260124010007fd07883841bc0db0500248114060d706a82dc15209904a0062900c8063821c0d00580280124011e20e505c02dc1520a204c824811408801478839c1700b7054822005164c19c09e04e013ac9833813c09c04381380840220027e021c0f80048003f41e80ec07303901b809e04e022810e07cfd07d83981c80ba05102781380920455400a000c004a805101680740280110078039e20d0067831817e0ba05b0278138092047022809c03eb0038010006102c01540a001db003f81c00d606a01e40c20540280082500e005702b01500a20340180070030014f4031c1700b0054821c051fe0b8053024c06d5009803c81040732807002b81580a8051024811406803000e0060029b003fc1be0cf04001840b0050020f683681980cb0257e833416a0b0054826011802c00c6ef078836018207f02f813ef80fc06682000fa07402680f001be20cf05802bc14008c0446b03200bc05d02c015c0aa050024811802c0150047b03d01e60db06582ca3009803c815407002000c802000b0007083781aa0d00500182000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c83581a80d306903301960ca7e83e81e80f1070837019a0bcd706a82d415209904b0220031d80dc06803341900c404601b00d005c02c01540a00490168022ac0d603c81cc0b005702a811802d79042011005a02900a00175010807402e01600aa04401680a4028005d406401d00d005c02c01540a004902200500115606b01d80bc057024811806e019a703bc19c05e028013c08c02fff07082dc14009f047021fa01b00d006483181880a2049022a900f106403000f207102481180117c07e031010007f03e81980c8054022810806a02c012808803c01900a804801a00a00270026010007f030815c09203801000640100078003c41dc0d005681c00db1806a82600aa04902280e004001900475834019e0cd06202300da04ce0617807c01fc0fa0790350160070029f806602b015007d03c81a00b0050026811007002d0148090018008,0x1fc21f861f301eb21df31d411c831c061b2e1aca1a8e19e9194418ad17d41764170e169d161315bd157e150b14dc144413c7139813351284122011a2111710c1108510490fa40f330ef70e870e2e0dbd0d670cc30c7a0c090bb209c709640901083607c5076e06e4064d05dc0578052204b2044103270290023901bb015800d80000) else (0xa605242580cc05602a014406c02a814009a04402080e406002d0140090018008003fe83c41c20cd05f82d413208503e0183c413208503c8130082039a483fc1f80f106b033417e0b705a82a01440a004f022010a08003a01c80c005802a8124082034014005bfc1c20dd06682fc16e0858003fc1c20dc057028013c08f0430183c417c09904281e4082039fc06402000fa07402c015409a049023010405a008a403200b0055026812408c008be832018008002c012408c04402080f80780300047e033015008003a015409204402080b4051f80cc04001f40e80550268124088041016f282e016a0b204a023011008501a7e836817a0b504f0217e019007d03c81d80e205802a812408c008f1054826410a07902080e6ac0fe06b02d80f2058027811806c016ff07d03c41c20cf05f01fa900c803401600920460224001fc0fd07e03ec1f40ec07583a81d20e407183881c00df06f03701b60da06c835c1a80d306903301960ca03c41d20e106f037019e0cd063031417a0a0047818009d2804201a008803801800a804801400600278838419e0cd06082f416a0a004f02140c1e209904281e40c204101cd0018008002080ec06002f0168083c419e0af05002301119008003401840b805802b813c0920440107883801bc0c605b02380f206102b8138082039e606b032018e08602b8127e018008003f81f40f206802b815408203c0178083b01a00cd06502300c205d02af883b41cc0e405b82d41660ad0517203501980c80628214093e60d705f02e016e0b504b00dbc41d60cf066831011804cc405a82b4128088042ff83f41f40f1076037016a07cd706a82dc16a09904a02200318a0850248116800fd05e82d410004101f00c00416106401600aa050026812406002d010002000f820bf05a826411008503c810407202c,0x14d413c7134a12f411a6115010d2107c0fd80f740ecf0e450dbb0d4b0d020c780c220ba40b4e0af708e5085b07d1077b070a06c1063705a0054a04a6044303d3037d031a02c4027b021801b501860115007d0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2409 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (9907+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9907 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9907 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9907 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9907 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9907 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9907 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9907 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9907 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9907 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9907 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9907 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9907 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9907 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9907 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9907 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9907 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9907 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9907 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9907 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9907 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9907 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9907 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9907 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9907 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9907 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9907 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9907 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9907 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9907 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9907 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9907 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9907 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 9907 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 9907 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 9907 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 9907 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 9907 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 41, refAt (2368+i.val) < 9907 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2409) : refAt (i) < 9907 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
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
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := seedPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_28 : i < 1792
    · by_cases hp19_23 : i < 1472
      · by_cases hp19_21 : i < 1344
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
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases hp26_27 : i < 1728
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
    · by_cases hp28_33 : i < 2112
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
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
      · by_cases hp33_35 : i < 2240
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases hp35_36 : i < 2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9907, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2409) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9907, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2409
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61504618239404b9011583208056c030e09f904a18251c128a0f5d03c082274110a038903c18240c02720b3b05e881e5406ea0f23008a816f404fa0fc508918158c0aaa03e302f284adc07f90115844e82cec11da00a108c384abc210a063102b28390a01ff05bd013e83d3a014b015b018e8057413f2094304a38251401ae1191002b83d7401b200c303c1803540efa0ce9093680e2421560781044e823b413c603bf01d1849fc0f0e088503ad81cec10ca00df03c9804540f120e8f04bc81e34053a063303bf816a41aea0b5101e882b94085e00f3005481e2c12060b3b03ca818f4014a0ab706eb80c3c0a8a01ed025980974145608c306cc8045c169e00ff05f9402a619b2116904de402960c6600d7002b81dfc022a078904bc803540efa09e3093680e240b5203d1093f81e1c128a1191074781e3403a609470674803640186078307288164405ca00df069f81e4c053a02d500ad827e40f0a077b039d81d6c176e0b8f07668215c12860f5d085581e04113a08ed01df80e8c110a058d054c818f40bf6028d005280f0c1d7a03e300508461c081a0375049982f4401520139012f83c6a06eb002901ba81e3a0153015b006b81e04113a08ed006181e0c01b200a908c382eac0576092b020681e3c06ea0bd08146c16f4051a12088054c02a4014203c3049482eaa0c6700d7093f8015c0f0e0945006a81df42322126d008a81e241d1e078d00e98278c128e0ce9006c8030c0f060e5102c880b9401be0389069f81e4c053a02d500ad827e40f0a077b039d81d6c176e0b8f07668215c12860f5d085581e04113a08ed01df80e8c110a063302d58098c04d2025b055781e540c7a093d02ef804341c150aaf871e846da127b015b04fc81e040c7a0b4702ef81e2c0b7a090300528021c169d0633806c8030c01ae005703c1803540efa0ce9093680e24215609e301df80e8c0f02094304a38251423220f5d044e8056c11da0f4903c9803b424fe0787008a81e241d1e078d00e9839440b2202e5006f834fc053a02d504bc80c7402ba09f9039d81d6c176e0b8f03c281dec156e0dd7018780c540a8a01ed070b81e540c7a0ae3012e8230c13ae09dd008b803fc0c1f0aa70306c2e6c16c20599842a80be616d21045065183b1204bb0ae309638267a022b00d7002b81e4c02b2015b018e81e140ef6119104a3825140e76075b05db82e3c1d9a085704a183d7401b200c303c1803540efa0ce9093680e2421560781044e823b413c603bf01d1839440b22127f03c3834fc110a058d054c8033401be0907012e81dfc113200ed013680254169e007304618239411ba011504708043423ba00a1013581e3406b602f9060080a6c052e0d7301fc83e9407c202870142810dc0f160795029e814fe0c7a0b52817cc1e4c04da078100ad823b41e9200ed017280c740eb6073b055780b54062a01ef049e8385c17e20795017c8183409db060f075e409ae053a0267810082aba04bb00d7093f8015c0f0e090703c98056c02f602e503c281dec2322094704a281cec0eb60bb705c783b3410ae094307ae8036401860783006a81df419d2126d01c4842ac0f02089d04768278c077e03a30728816441a7e0885054c8033401be026b0133822641e92026d05a78237411c204ed03c680974188904ed844c825dc120e038904a283a3c227e035b08e582e4c1a3e104505cc84a1c10aa0853088e82d8416ca0b9b05c683c54154d040584da8328204d700d7002b8251c128a073b03ad82edc171e00d503be833a413c600d9093f81e1c24da0389069f84644018607830728816341532094307ae8033401be01d301658468c039201d703c68471c0f1d026784bb8035c00ae079300ad80b94063a09f903c281dec2322094704a281cec0eb60bb705c783b3410ae094307ae8036401860783006a81df419d2126d01c4842ac0f02089d04768278c077e03a307288164424fe0787069f81634153200cd006f809ac0f1a113f01ad8472c1a3e0405016a8101c01e60267029f807e402ea0315070b81e540c7a05fb057183d5c23520ed102aa813a40c66040301fc4101e07fe129506ba4101602b60781044e84644058a0c01014d80a5c07f2040301f183af4175a059905d380f4402860a2901e18352c18ea078b095781e5204cf00d7002b81e4c02b602e5018e827e40f0a077b08c88251c128a073b03ad82edc171e0ecd042b8250c1eba00d9006181e0c01aa077d0674849b4071210ab03c08227411da09e301df80e8c1ca20591093f81e1c1a7e0885054c8037c05aa030f01898099c04b2093d070b83e940f2a02bb0495824a40c7a078f05e88028421de037501eac461c2109026b84bb8035c00ae079300ad80b94063a078503bd84644128e0945039d81d6c176e0b8f07668215c12860f5d006c8030c0f0600d503be833a424da0389085581e04113a08ed04f180efc07460e5102c8849fc0f0e0d3f044281634153200cd006f80a74040202d5012e80d6c1a3e04ed08bd835cc07f200f3020180f8c080e030f018983af40b5a0e1701e881e541452063d093b4097604020121014e8241c02b601af018e823b401b200d7067480354071210ab00668037c034a019d049f80d74189e0d1f007984a4c061e1233089382d3c1252010d00504015e128e0945093f849b4232200cd006c8037c01aa00d7089783ba4069a12a509598402c0f6a0f4303df82cbc110a09f904ed83de407020f3b03dd80db40f7a013f09628461c080a12cd0483804842582031d00e08487c00ae07c3063280804258607ad0940827840722097709468267c07fe12b904f384a4c259610df01ea8113200af015900d782514128e0ee901a681efc13b60f3b03de83de40f7609f907a181cfc0f66075f03cb8250c10ca10a5093e81904156a089901c88254c07321125096784b4404ba118f0132809ac21c20bd105a78237411c2010f004c8015c0f5e09df07e58267a00af0057003882b6417ee01eb00c484544034510e187a18227421c212d3895081eba25a3089900ac805ec25a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x127f03c38033401be015d00ad802940c82011503c5809f40f2a11bf005083fec04f605df07e180f8c0bca0ab501fe832a406aa1285030a832041186028d84728161a04fb064104fc8250c128e094507ae81df419d20389085581e04113a08ed04f180efc07460e510791815740b720fc508df8028404f6112305a380f8c0bca0ab501fe82544250a) (ReplayFast.packedGroup 0 0xa5806a81df419d2126d01c4842ac0f02089d04768278c077e03a30728816341532))))
def a0 : List (Nat × Nat) := [(43,0x1e209904281e4082039), (82,0x14907883841a00b805b828813009204502140f204101c80d8030007), (84,0x76038419e0cd05d02c0138092046022811004c), (127,0xff07e83c41d80e105801bc09e02f), (302,0x8003fc1c20dc06802c015c0a0046022010c060), (307,0x17c07e02000fa07402a813408202d), (309,0x17c07e02000fa07902a813408202d), (326,0x8003841bc0dc0680280082021), (380,0x312816808403a), (442,0x16e09804b806002e007), (490,0x7f83c41de0e405c02dc16a0a204b010407e036), (514,0x19dc13e05a), (515,0x3c41cc0e405e02e016e0b505802b41480a204a021406802c), (630,0x3fc1f60f2073039014407b), (671,0x3fc1e20e106e033c140060), (716,0x308816808403a), (774,0xb7e0a202d0108074022), (775,0xb260a204f02700b404201d008803c01c), (1367,0x38185e01f008003f81e40ee06a03401900b0055), (2160,0x7882a014008c044021405000f), (2409,0x78833c1500a0046022005c028)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d703c281dec0e76075b05db82e3c1d9a0857085581e04113a08ed01df80e8c0cda05910367819ec0d0600df036d819c40cce00cd050480f8c04fa057f02c08150c133e09bd024d812d4097a04c300768155c07fa09e9003c822fc022e011f017180c6c1a8a0577816a809a4155d055785048035c01aa005703be833a413c609f903c58095c128a126d08c88251c01b200c303c1839440baa127f03c38250c1eba088501c4834fc0c9211dd005282bc40f120979012f818f40f2a05c9008a81e4c2156078102c88037c145e0079045f84a6415d2078e8261c2b940efd049b89438126c255a01450587409f60cfe0979044282bc40d5e09f9033581a5c0d020685025883ddc12ae128704868198407fe03f9034784ab401e60a2d0518804fc028a087f034381b340d4a06ab034a813440cc6099109554097e0afa057704cf8130c09650257806b8015c0f16011503c9802940f0a077b08c88251c128a073b03ad82edc171e0ecd042b8036401860783006a81df419d2126d01c4842ac0f0209e307288164424fe0787069f816341532094307ae8033401be027d08df8095c04be055702b081e3c0392013f067c84ab4120e128703c483a3c12f2128f03c683af418ba0127049080d241cf20319874b83e9204bf0257006b80364019a11910936849fc00ae00c303c1803540efa09e3067482a640712094504a3839440b1a0787069f8029404fa078b008a81e4c13f2073b03ad82edc171e094307ae822140a2e025f075e80f8c06320a2f01fe80fe413d2035b04ab825442272078d04ff8281415e204b703c440c66018600d7002b81e0c24da1191006a81df419d200d9054c8278c128a094707288163424fe094307ae80e240f0e0d3f04fc802940e76075b05db82e3c0a2e025f075e80f8c019a027d08df81e2c022a10ab03c08227411da03bf01d181644110a00df02eb817040b8a00a1018c83474120e0af1067c81e340f1e0615826d839920633079303c281dec128e0945039d81d6c176e0b8f07668215c0f0e094307ae8221407120ce90747825e40f1a0cd90578845a40632077f06ba810be15ca042f07ab40c6605ba029d016a80c64023e00ed075a82abc04d20127055b80c3c029e0545045f8161c13ba011682ebc030c01ae005703c1849b4232200d503be833a401b20a9904f182514128e0e5102c6849fc12860f5d01c481e1c1a7e09f9005281cec0eb60bb705c78145c04be0ebd01f18033404fa11bf03c5804540f2610ab03c08227411da03bf01d18164401be0079045f82434120e090f03c48177c1d1e097902d5816a40f1a0cd903bf80a7401da031b008b82774254e0587029780ffc138203d0818dc047c05c6031b016a8158e1c2e0314803cc030c01ae005703c1849b4232200d503be833a401b20a9904f182514128e0e5102c683af407c60921093f81e1c0e76075b05db82e3c0a2e038908df81e2c022a07930052827e40f0a077b07668215c12860f5d085581e04113a08ed01df80e8c1a7e088500668037c02a20cf900a7805140286078f094381344161e05f5089d826341312078d06a880a7415e2012701aa81e241f4a1265024980bcc05020d4504de80c640ac603fd003c828c41a11056383c9803cc084a0eb503bf401e6148a007908ce82f940b52025b06ba40f46154a0b14812fc1e2c0f0e05b101e88097a0a2f11a300eb8138615fe11dc81e8c241c121e07890149c165c0bbd025f83c58251c128a073b03ad82edc171e0787044280544029e0145094381344161e098d0248835441a3a035b057881e3204af00d7006a8015c0efa126d01c480364019a1191093f8030c0f0609e3067482a64128a09470728816340f0e0d3f0052809f4237e078b008a81e4c13f2094307ae842ac0f02089d047680efc0746073b03ad82edc171e088502ae816e404ae025f01e882d1c121e027b03918028423ba120f01498053c028a1175066984a1c09a2078904c68481207a3078b02dc8157413f2078705118165c161e04d3068e833cc13220907075b805440a2e01d705674097e0f1605b902ae81e1c1286094704a283d74110a0ebd076c80f8c0c6e043d08ee8097c1e8209d701aa825d41aa203ff09438271c029e03c3848682d4a04bf03e303c5815740f0e0943012f828c40bce078d057881e2425920dc4812fc1e2c0f0e0d0d091681384161e0cf3075b4095e01ae005703c58157401aa077d093680e2401b200cd08c8849fc0186078304f1833a41532094504a3839440b1a0787069f8029404fa11bf008a81e4c0f0a077b039d81d6c176e0b8f07668215c2156078101df80e8c12860f5d07688437404ae0b47051083af407c60a2f01fc80d5412a20cd904de4095e0b72089d047682214121e027b039180284241e029300a28050c19a60b0f012f8095c144e0baa813ec1e2c13f2078704a18251c128a0f5d044281e540aba05b907e2809f4144e0a2105878134c168e0cf3075b82644121e015109078145c03ae0d06813ec3f141da20ebd076c80f8c145e062f01fc80d541e810115806b8035400ae077d04f18251424da119104a3833a401b200c303c1839440c82011503ca83c8c0247055d0868404560c8200a504fc8035c00ae078503bd84644128e0945039d81d6c176e0b8f07668215c12860f5d006c8030c0f0600d503be833a424da0389085581e04113a08ed04f180efc0746127f03c3834fc110a0e5102c682a64019a00df08df80454023e0293009183f0c07c605e5055a80ff41952035504a884a1419020cd9046182394197101238052827e400ae00d7006c8030c0f0600d503be833a424da0389085581e0411da094704a281cec0eb60bb705c78278c24fe0787069f846441ca2090f02eb8334c02460d1d01328428c0efd012384878250c128e094507ae822141d1e097902a081e34246e01d3013283dda022b0d45005083fec04f6028502ef83f0c0b2a05a301f18179417560d1d01fe8048c120e042d08ee8053a014b09f904a18251c128a00d708c88015c1eba00d90061802940f05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x94307ae822140b1a0a9903c682bc40f120979012f801e41d7a128f02488126c09650079806b8035400ae077d06748278c13f2078b012b8251424da119104a3803640186078307288175424fe078704a183d74110a0389069f8192423ba00a503c682bc40f120979012f8336422d2011503c980a740d8e06a9031e81e54237e068b058f81a340b92) (ReplayFast.packedGroup 1 0x3cc251424da119104a3833a401b200c303c1839440b9205d503c58029413f2127f03c380e241a7e))))
def a1 : List (Nat × Nat) := [(60,0x4041e20e106a02c015209804281e40b004e02080e4050018), (82,0x5241e20e104281e4082039), (145,0x8003fc1f40f1070833c16e07e), (299,0x8003c41c208503c8138082039), (329,0x8003c41dc0eb0680334160070), (396,0x38185f81fc08003f81f40e4066032017807c02f), (481,0x8003fc1c20dc06782800a2049), (488,0x8003681820b805b82d41600a004f027012408a), (535,0xb260ec06d02f416a0b0056829014409e0460108058022), (624,0x3c41c20de06c01e40c0059), (651,0x2c983c41c20de03c8164092018), (689,0x5f025c0fc05702000fe07d03b81d00d803c01800bc04c00e), (699,0xe0617807c02000fe07d03c81d00da06a03401600aa02d), (778,0x3e81e60d706a82dc16a0b2)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf70520823cc24d607c2810ac035c01b2126d006a839540186127f002b804ec087a0967080a825a412c6094b04a4844bc232200df04f182a6414c20d8b052b8297c077e0151095683b94071a08b10455822e4111208ff091183c0402560121009383d9413ea0215027183d4c0bf2105705298102407c603ed022583af4070209bd02cb8265c19dd04e384fa8278c10ce094b04a48377c18e60213071e8223c0302027f07fd80a0c1f4a0f2d042b83ff41c4a08e703cd8025c1cba0fe101ee83df40b56125502238417c2335021584338239401aa0e5508978015c24da1191006c8030c01be00d703a281e740eca07c9010a83d4c04260e3d071280602042b094b04a4840542186021500768273c221a0f5b008b408561eca09f504a582524100205a30786829640c7210c304e78421c07010143806a8030c01b2127f002b801e41caa013b021e8259c12d209490472844bc24da00df006b808b41b960d4100a181d140f6207fb040182a6414c20a5f09118138c0ff20ced00f88335c03ee021508c24050e01be08e5003c844bc1a8200d500618036424fe0057072a804ec087a086709368035c0a1a124f07b981ef40286015300948149e0f76051781a884a220a1b00df003c844bc11ca0dcb011680354018600d9093f8015c1caa013b021e8259c12d2126d006b8496c14c20ee509118138c11120f530780817e403e20cd700fb810241eca125502258422209c700d500618036424fe0057003c839540276043d08978050c02a1043d85268294424b60eb880a1c037c11ca00790897835041b96022d006a8395424da00d900618035c12ce014303d881fec100609e3054c8490c0b1a122303fc807c419ae01f703fa80856100205a3052c84a2a0287096704b48219c02ba00df0472801e4225e022f010a808b412260d4109368464401b200c3006a8050c0f2e124f084181ef40bf2108b020482d3411da0f6b0225810f411aa0893008b849340f6e00e303e183c2c2111014384b3825a41296094900d78037c11ca00790897808bc042e0dcb006a8395400ae127f09368464401b200c3006b8278c15320e5102c68362c077e0ee501c68488c028604b3082b8294c07da03e301c083b7c1b120ed107e2818e409860f01066b84952098708910436821bc0fae116d03e7412ce20d20f5280a1c035400f20e55006b849b4244600d9054c8037c11ca112f0117808541b960057093f8464401860f6b00a183d4c12960949042e8217c176e08630430844bc045e022d048982de4107a0df106f7807c419ae1249042b83afc179a0827042783bbc203209f502d18233c132e0cef06c44050e13c6112f0116846ac0fc20fd500f88335c03ee044b03ef842240fd10079802b849fc24da1191006c8030c01be00d5006b81e0c0efa0a4f03ae81cf40f0e0f5103c8833a413c60e5101d0844dc1112118904728243417fe077f04798224400f2078b00a18497c047a0b4f06e58229404af079500fdc46ac0f01014383c881e1c121a0889068b81e3c06e21149045382d3c17aa014f01178372c0252021703ca81e34014b05f906b3401e601ae078503bd846440eba073d039d81d6c176e0b8f07668215c00ae0f51006a81df419d20a4f089b81dfc1122126d006c8278c0186078301d080efc071a0ecb05dc8394417fe127f03c381e44121a08e508c4822240b1a0a99006f835e4130a078f068b801e4046a023d00a88053c24be0d13009e80494025a114903c681e2406de014302df802940f01014384f9837c411e604d1026a833c40422049102b983af417560ed901f18179c1e4e040f0076818a40c4a0a9105bb4029601ae00d503be8015c149e0ce9006181e0c1af2078f093f81e1c0f22090d04728037c0b7205c1084781e5200f3098504f981e140ef6075d039e81cec0eb60bb705c783b3410ae0df103c881e0c045a022f05ab808440f2a05b902688134c12ce0a5301f183af409220a27068e83f1403f2063905bb4015e24fe126d08c88033401b200c3006f8035401ae086504a28251c1286005703c181df41eba077b03c281cec0eb6078706748278c15320389072881634110a0bb701df834fc21560b8f01d181e041d9a08ed044e8215c1be2007908c58462411ca090d005281e2c13e60257067c8053c0f1e128700a18226c12a2097905ea83474045a0af100fc807ec0f1a0b7701aac17ac1bb50143806b849fc00ae0787003c84624128e0945039d81d6c176e0b8f08c5824341286119107ae8221401aa077d06748278c01b2126d01c4834fc01be00cd006181e0c15320e5102c6842ac0f0208ed044e8239410ca03bf01d1802940f1609f3012b8053c250e0cf903c7805440286014503c281dec1d9a085702c88354406b6035d01aa8149c0f1a0af1009381e24251e0ebd05d5817d4093604b3093282ba40a1a0f5706ad8138c0f2601f3066b80a740343024300d0412ce11ca0781047681df40ad6056f03ca808bc237e023706a24126e0ada0c5a812bc251c128a073b03ad82edc171e118b03c281dec1d9a085706f880e24047a0b4f01168226c04ae0789074781e3419ae01f705bb835bc0b460ae1094b812c4144e031b84ab809f61d7a025f81f182ad204af089b00fc8226416ee10af03bf402960f0e090d047281e04113a08ed044281d6c0e760783009c837b41a2e0bd1011e8056c169e03750116808bc113608d504898235c22a60a3f07a481dfc215e0beb00fc81e4a00f300d7002b8251c128a073b03ad82edc171e00d503be833a413c600d9093f81e1c24da0389069f8250c23220f5d006181e0c13f200a5003c837b403a611a300e48075c23ba051703c681e3c13ba064908fc815640aa2053d01e8401e6014a09f9006b8015c128e0945039d81d6c176e0b8f006a81df419d209e3006c849fc0f0e126d01c4834fc1286119107ae8221401860783072881e2c04ae064902e48477400f20e8f01ad83474120e0151067c8053c028a078f0943831ac022b098d06a8401e604ae064908ee8035c01aa005703be8278c00f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c500a180262087b03a101b3832c4070204ff08274085613b208f302048102c230e09eb008b8050e1afe0d88809dc035400f20e5508978015c24fe126d006c8030c01ae013b021e8219c12ce0143011d80bb404820235011e808542016124f07b983a0c1ad6015305ff804a410ea0125043781eec0f6e03510561827d42512099b07728286c1c9e) (ReplayFast.packedGroup 1 0xa1c1da4176e079f04728464401be023b01a3808d417aa08a5045181f741b0e081d010980854232a05f5088483af4078e))))
def a2 : List (Nat × Nat) := [(43,0xf104281e4082039), (60,0x1e20e004c01e4082039), (82,0x7f83781ae0d506302dc12c056), (138,0x1880a404a023c110085), (157,0x3c41c00ce06381e40c20500278124082039), (161,0x32605841e20e6072035c1900b805b82c01580a6050826412c09204702280f2061028013c09004101c80d806002d0120030014008), (208,0xb083500e805c02c01540a4014), (253,0x7f83c416e0b004c021c05c018), (266,0x32615f42800f605c02dc14c0a2050826412c0920450200082036016808804001e), (299,0x7882dc16009804381f805c018), (303,0x7e83cc1700b705a8290128034), (318,0x3f41d40e607202e016e0b50520288128034), (397,0x7e83a81cc0e406282e016e0b5052028810a034), (426,0x7e83701ae0d506202d4128054), (542,0xd706382e016e0b50548294140099044021c06c018), (589,0x7b03601ae0cf06302dc13e056), (601,0xfe05602100fc00d), (609,0xaa03f01a80ac03c818401a005), (651,0x35c1aa0b705a8264110018), (659,0xd705b82d41500990440150050018)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11508238c030c24fe07f3002b8293401aa07b10472801e41caa112f09368464401b200df006b8222407ca07fb01b48488c1dfa07f903ed804a408e208930448821b40fea117908068200208e308a504768030c01aa07b104f1849fc0fe608e5003c844bc01be0f6b05ea8053c045a0dcb066b807c41006080103fa818e41e3903e583f9822240ece074703d883504026a0d17011e82ffc14c20153054083f4c1d32086f06cb83bd2078f013b04728035400f20e5508978015c24fe126d006c8030c01be00d701e380f94051605d70238822240ab2062e82ebc39541fb6036701d0816340b22114902968264418490471809d8035c01aa00df00618036424da127f002b801e4225e03c701f280a2c1caa11910709811c40c5e08850319826c423fd0471806f8464424da0057003c844bc11ca00d5072a80364027600d70061849fc078e03e5014582a6424b60471027c808f4048203210550836e413c608b1068b835ac25820bff07b283f64150209f502818377c148604b28238c04ec01ae00d5006f8030c01b2126d093f8015c00f2112f01e380f94051608e5072a8464408e205d707b080d440b1a0b2f06dc82a841a82020d0120808f40c66062f00a9822a415550633870982214225a09ab08ff4175e078e08e5072a822240ab206328238c04ec01ae00d5006f8030c01b2126d093f8015c00f2112f01e380f94051608e5072a8464408e205d70444818ce0c5e0f8902c68345c1069062f847282a841a2e0bff07ec818a611da0ef482ebc278c078e08e5072a83d841eca035104fa82cbc0b1a0db9055083c841a8209d5011e84354225a0151044f82f5417fe08ed07ec411c6027600d7006a8037c018600d90936849fc00ae0079089780f1c07ca028b0472839540ab20f6102388163606ce03a1079481606132211488238c035c01b20079006a8395424da0057006f849fc225e08e50061804ec078e03e50145815641ec20351059783d9413ea08b30458822a4111a09e308c883cc41b720aa107908345c1a82020d04ea82ffc058e024b053080904046e023d0122806e4030a10d507ec8429c150201bf06038054c00460a85048c83d2408e208950933415661162089104378149c1b720aa100a98155e047a0d408293c395407420f8906c58345c0fa1028b84728035400f20e5508978015c24fe00c3006f83d8c14a20f73080b81ef421020d17077a82ffc058e024f04488224c051503e5806a801e41caa126d006b80f940a4e013b00618035400f2005701f2829441caa101704528420401ae00df006c849b424fe112f01e383dcc1ec608e502ab8224c03e20fba82abc035400ae03e507b18035c01be00c3006c849b424fe00790897804ec078e0129052883954202e08a5084083dcc11ca07b702ab808f417aa014f044882ffc058e024f01454155e225e022d01178335c210601f7010b81f0c211209cf04c08112c1b79028b83db827d411ca0e5503d68393c13c205a901458290c0f8a107f084c40f9601ae00d90936801e401aa0e5501b58405401be00c3093f8015c225e013b01e382394232209e3054c8496c244603e50547810f4180e039d054f823b4114a0fdd027c80c84046e023d059d830240aa2112d0286c2f540a1a0507054641546139e044b077c4143611360057093f8035400f20e5509368036415320ee705478278c225e119100668035c13ea0f2104e78140c0a0e04b1025a833bc03ee097302a783aec216e03b309384141e112612c1009c843520a070057006f8168c0b5605a9060582adc01da0a84827cc08b41b960cd700f8807dc18120c0b0546813de0c720ed30937410f600ae00d5003c8395401ae126d01b58488c24fe00d9054c83b9c151e09e3080a82394225e119100668030c01be0a6106c58295c077e0a8501c6810f4081609a501f683aec1fd20b2f01c082b2412e6112d04ce8138c047a022d00f8807dc1b4d04e386f68053c0903012905ac410f61c260f9f079883e7406d610150472844bc0bf205ff06048372c05da023d016a838f41bda0c01014e80a8c1816043d04d280fb41fd20b2f05ac844b41c69043d84728372c04760213047981044230e1285081780fec1c4a03530444804a41c6503e5872a80dac2446101504728219c07420efd06c580efc1862114901c682644114e105301c08104408160a5301a98461c0bfe03e507a9820f40fd607d904448426a07cb08e506e58084c205e028903e38434c11e60891044482f52078f08e5072a81d240ed2074b03b581ed41f060a4b06ae80e8414ae085b01b382ed41bd2114903ee8264420a60cb107948104408160a5302968461c0bfe081d00a1c084c0512102e809dc23940d460079089781abc01aa0e55035d8015c24fe06970936803340d0200df036d819c4232200d900618035c02760749040281da40f3e074b03b581fcc0f6a0f83052582dfc176e0367092d8278c1532124301d0829841b160a5701df8216c1d8a067903e581b3c071a08f3033480f1424460481021e8050c0d52081304ec8273c1156086b043481a3c22f2065f040d842d4078e06ab01f2817e40bfe04ff02fa82074217e0ebd06e58084c07da091f011d80bb40482018107f182d1405aa0e3d014181f74230e04430151829ac022e0d8908ac82f7c1afd03e586ff81b5413b2068d04e7812040d26066f01b3840540cca068503418199c1c0206cd02048102c230e09eb01f180f9407da03ef01f481a2c1b120ebd077b819f4218206c90344847d4148e1279027c813dc0da6053704fe818e40bb205c9035b81a940d3e069b036c81b140d86122681e3c0e8406ce050302838413c217d03c5888c820520287127f002b8292c12c600d9006181fcc01aa07b501d08278c00f20e5501df80d9c11ca112f09368037c01ae12230409810f4139e014301168372c19ae01f100fb820741036108904074050e24fe005707c1803541caa0a4b006181fcc0f6a03a109368362c0f96089104798036413c603bf01c68201416fe0ec5054c8496c06ce076b03a581d240285) (ReplayFast.packedGroup 2 0x9f504cf4198e0fe60a4d03b381d1c0f620e5503178430c13aa1015079d825940ff60a61068b41986113607b104f1829340ece0747072a844bc0ff211790400818dc069610c304e782604133e09f50781822640f9203830857418de149a076703a381ec41caa062f086182754202a0f3b01be8259414ae052c8317c273c06ca038082acc0d4c11a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xec504298346c16d9055983f88293410ce076503a281e74161207b104f181fcc0ece0747072a844bc113608b102ac8198c06a2034b03fc819842186012104e7826041eca) (ReplayFast.packedGroup 0 0xcc3085105cb82d7c16c607f1082182e8c16ca))))
def a3 : List (Nat × Nat) := [(157,0x1e20e0067031c0f2061028013c082039), (161,0x7f038010007f03b01840b005002780f805e020), (325,0x7883801ac0c605401e40c20500278124082039), (482,0x3981ac0ce064031c09e048), (483,0x1e20e006702dc0f2061028013c082039), (498,0x3c41c00c805c02d816a0a2044021c10006102c015c0a004f01b00a0040005), (542,0x1e20e006b82dc1520a604301e40c20500278124082039), (568,0x3c41c00c605b01e40c20500278104072005), (576,0x15a010c08402a812408a006), (625,0x2b4052019008604201a00b0055028013c092008), (635,0x1fe0fd07883981c80dc06682d414407c), (636,0x16007883981c80e005a828810c08404001e40c205802a814009e020), (641,0x2f80f1076833410c0790308154082039), (643,0x2900c8051027813808604201600aa04f026812401a008), (646,0x17c0b085201fe0f107003501900a9053828813c09c04302100f206102c01540a004f0248104072030017808001c008), (659,0x3c41c00d606402dc16a0a904c821c10006102c014009e04901600a0040008), (680,0x1fe0d705b827c13208e), (683,0xa4838010006102c015c09e020), (684,0xf107003201700b605a828813208404001e40c205002780d8068028010006001a004), (704,0x18c0a60508258110087), (710,0x6a831816e0a904c822010e018), (747,0xf107003581900c605c02dc1520990438160050018), (788,0x7002000c205802b814009e0410178080018008), (791,0x2e013e09904a022010e018), (793,0x28813c0860420124012004), (795,0x7883801a80c805c02d816a0a204c825010805801b00a0030004), (816,0x59306d02e816c0a204e00e806c022), (817,0xf107003201700b605a828813209404202000c2058028013c06c0280100060010004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5072a8036423220a5104f183c8413b20a9b0472849fc14960889042f8217410b6112f09368030c01be015300a782ffc058e024707ec82a0411da0101059a82a14112212a30075803b417aa0c0b0450842b4204a0d0b023dc2fbc22b9021b854d827cc225e022f05ab8086c1ac60aa1026b816c406d60973075e83aec0bea09a70284410a600f2013b04f98035c01aa0e55006c8015c23220a5104f183c84132e0a9b04728496c24da0a99093f8292c1112112f006f810941d6e036b091182a3c1dce012900a980c74047a022d00f8807dc151a05030258410960282047b055040ece01aa0057052883f7c11da05b904f1827cc24fe126d08c88033401b200c3006f8134409aa0da504b9808ec047a0ebb04d1826942482042502068461c0c4a0117007980fec07fe038301d982a140bc600ed051183bac181500f38942803cc181504258525822240c460ed902488288c151a0b47009280696049e014e804ac035c01b20079006a83954165e013b04f9844bc00ae127f093684644019a00c3006f825241296036704c284304202a038104618266c13b2069303da81efc1ee6049701d3825a40f5e108100d2816e41a8e0ef30268813541b12123b060b808ec046a023d03028189c0a5a04fd02128109c085207ad03e18045c11220bd5004f80264012a0875074381d3e17fe014e827ec111407c203fb0522817b420c501a58349801e401aa0e5500618037c01b200cd0936849fc027600d705978430406ce101501c081ed400ae0f73024b825a4210203a703d78301c0f7e098504f981f1420fe074f00d2849cc207a05c10268813f40ae501a58936801e41292094b006b8036401aa0e5501b380e040e9e0d8901f08233c0d2600df00618033424fe013b059784304202a07b5002b83dcc092e0969083f81f14074e07af01d681efc118608610897846440f7a128903dd80694045a022f09248079c0432124c80d2c035424fe07b503dd804a4119e07c5002b83dcc0f7e0079006b803641caa038104ec8265c1186085b009d844bc24da119100668030c01be023b01a38090c047e023d059a8053c02a60429016482ffc058e024701fd80ffc22ba0a1500a583afc22b20e6100d281dbc22f20f8b03e181e6e251e0eea83b7c1f1410c2087100058452c249a0e730685406960f76086103db8224c03e20f8b00b88069400160919092641d3e0d2600d5003c8395401be00c3006c8033424da127f009d8035c165e10c101b384054070207b5002b83dcc092e0969083f81f140f7e08c304c2827cc225e0cf102e0840940f7a128906c0839dc0f7607b70094807c411260e050391c08fc02e1049783df81ed4132e08c304c280d9c1296094904f983954225e0d7708a481ef408fa047f024b8281c0d9a07c5015a82d5c047a0e8300a980b34024a012f02968180c0f6e040b0731840ca0d9b0e5501b3826142292047f06bb81ef40f7e07b504a58252413e6112f02dc84164200e09bd02698123c140a07b700928054c047a0b57055883f140c7207c2824bc395406ce098508a4811fc08fa0d7704a58252413e611910366816e420b204968366c1ef40f7e07b504cb8230c13e6112f08c881f1416ae023d07418054c059a01250097814b420ea07b70355c4a3c1cc606a3875e8362413ce0df28349c01e401ae00d9006a8395406ce038104ec8230c24da101504a58217c10ba094905db8430402760985042d82cbc225e127f08c880334018600df054c8496c07420f8906bc8362c14ae114902968085409be0817074a81f2c11e604ff040e841d4056a0b5708c3808ec05da0117016a803bc01d600ed060080fec1722081b01f080f8c19b60ef708fa830d209ff03a104c280d9c1296094904f9816e420ae049785298401c092d04df84448497a042b0079006a8395424da03a106c5804ec1af200d9092d82a6401ae036701c08230c202a098504a582524165e09f3089784644018600df011e808540fa607d1011782d5c042207d902dc8415c14a60497826981256137a03e3079e4085601b20079006b803541caa036701c08266c074203bf052b804ec1af20f89092d849b4153209d9046184054130a094b04a482cbc13e6112f08c880334018600df010a80aee057603c782fd84652057708f301728057405aa0c01015d8104407f6118700778045a0577098504a58252407c203e304de8180c1d7a100707e74085611e6023d00ae827cc0812040b08c3827ac07c603ef01f48045c137a0ebd00768125c0b6204d302b4827ec045e0847077b8291a027700d5003c83954225e0057093f849b4232200d900618037c01ae013b054e81d3c102207b905c1820b40ede07f7040381db40f42074d043380d9c07420f8905db8278c24b60b6d0472840541b160a5701df83b140f9a08f3015d82cbc21820381092c82644176a11490664833b41dca0891092f813fc02ba023d05a783bfc042902bb81c681fdc153a0367080a80e840e9a07a103b68201c0ede081103a780d4406a603ed04148102c05620bb305da8495c139e098106588452409fe052c8158c222411220f34809dc035400f20e5508978015c24fe126d08c880364018600df006b804ec0ee60753054d8465c16f607bf03d181d440ee2080903fe8205c176e03a107c48222416e609e3092d8362c077e0b7103e980e3416da0891076280ac406a20353079a820da056308f301b384304070208c304c88452424be0ee500ae82d3c09fe08a3010a404ee01aa0079072a844bc00ae127f09368464401b200c3006f8035c11ca013b01e381d140f3a07f103d881d1c0eca0767052681fcc10ce047105d982c2c17d20bb507668215c10b2067d04ea80d2c202a0f3b031b8198c12ca0c0d03fd822ac14c20a5f06a080834026a0241011e80914030a018100dc84ab4037a0919049b80aec0562019308ab828ec1b7604df057d83d94092a1154833ec1d940ece074503a382ecc176a07f103ce8430c136609b5033082324118e0b8505c982dc417320b6d042983b1417420b648330c1e740cc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb35044e82a1404370bd50041c020c18e90095806b8036400f200d5072a82cbc027609f308978015c24fe126d08c88037c012a0a4b052882a6c13c60a99092d823941e42099104cb82764085203b306048086c092e01290092804bc151e0a8d09308398c15420c2b0268816fc0b82108f054f4125e047a0347011d8015c18120079009d827cc01ae) (ReplayFast.packedGroup 1 0x10a6251e0503075e812d407c605f50948825cc08161187075d80e74136e044c81d9c08dc04760e5505ff829841fb210a705408301c11da))))
def a4 : List (Nat × Nat) := [(65,0x25c0ae03f80f406002f016809801c00d), (74,0x1e20e005b82500f20500270104072005), (121,0x50017a0b5043021010004101f00f4060020), (157,0x3c41c00ce03c8140082039), (210,0x14806401e40e20580280124088008), (266,0xa483c41c00b7054825010e0790280138082039), (269,0x16109702b80fe05001e80c005e02d013008001c008), (344,0x32010806802c01540a00490168090028005), (349,0x14907c03dc1cc0e406b034019e0c005c02dc16a0a6051027813809604a021c100079034016009c04101b00d005a020), (473,0xb083c41800b805b82d4152099043021010007f03481400820360140080010007), (483,0x7b82dc0f2077), (530,0x19e0c70430210092047), (532,0xbe03f81e20e6072035c1a00cf06683101800b805b82d41520a204f025811808604201e40c20550260104072036), (573,0x6301980b4056027011c07401e00e0048014006), (586,0xe6072033c1960ba05b82d41660a204f027012408a), (623,0x148064031c10e06802c0140092005), (639,0x7f83c41cc0e406782e016e0b5054828813c09c04c821c09c036), (816,0x2c983681740b60510270074036), (830,0x16c0a204e021006c004), (849,0x3a81cc0e406d035417e0b805a828814209904a0248114034), (853,0x7883981c80d5068033c19a0c405f82e016a0a205082641280920460228098034), (870,0x1fe0f1070033c1900b705a82a014c09e04e026410e08003c814009c0360140080010005), (913,0xb083300b8050026812808800c), (935,0x14807883a41900580280124088008), (973,0x3f41ea0f1073033c19a0c405a828811804c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d706c58295c20ea1187004b8465c102e0849041f81f4c023e0889026f80894056a08f3044880e04067e03290461805fc169d0097806b8035401b2127f003c844bc012a0085011f8175c1caa0f89002b8037c11ca1067011e8025c103a04df07a94025e24fe0057003c844bc012a0085011f803541caa0f89006b803640bae126d01b38405401be08e50833808f401c21091004b40386102a04df08784025e010a0213003c844bc012a00df04728419c048a0235017680d1c0476023f01b38035401b20e55092d8030c07420a57083a8461c24da09e301df80e34027600d7093f8175c02920d8b080a83e24130a086704a5825241532005708c880aac100a0f83074a81f2c0fba02b50812806fc11e6089102238110c08761109089480b5404fe0283048d826f4022e030304a08038401d6081b0673847d410ae02fb07d280bf40546092508ab81c5c012d02ab80428084c00f2112f004a8037c11ca10670122808f405da0347011d808fc06ce00d5006c8395424b600c301d08295c20ea1187009d8035c24fe05d700a4812fc0992126d080a83e2412960949054c8015c2322125f026f822e4055610f10597842fc070202b500df8434c0a5a09d9089480b54088601170181826f424aa053508fa813741551023f84f1804ec13e600d5003c83954225e0057093f8464401b200c3006f8035c14960a9b060483c84154208e506e582754139e01350848808f4225a015105ff83f62012b00d5006c801e41caa125b093682a64010a013b08978015c24fe1191006f8035c06d60d7909118292c15360a8f0604810f411ca04f9060380e74046e0b3d054f40216027609f3006a801e41caa0057093f849b4232200d900618037c012a09a100428294415360ebb04f182a6424b608e504dc825cc12e209b107298276406ee01f502dc816fc0b8205b1060482a7c1d7a010108128113425220aa080fac292c1cd204d500f3c4a6c15410085803c849b4012a034b01a980d441342013b04f9803541caa112f002b849fc232200d900618037c1292036704c280aac023e08e50042816e41de6014b03da83dcc031e06cd01d6825a41a8e04d503dd826f4088a03e103de804a422f207c3031c834ec1dba1073021383bdc148a061f051583baa031f09cf022584002029709e301d082954077d011f81a980d441caa07bf040b820dc13c603a107c48362c077e02ad03e940216012a02ab009d8261400f20367093680d4401aa0e550897849fc11ca0085040981eec07420f8906bc8452409be023d09234021611ca009501558218402760985003c80d9c1292126d01a58268413e600d5072a844bc00ae119100618037c010a1149060380e84074e07c5083f8405c2102018f03de8052c045a022f09248079c03e20d63010c81edc0b82124d06c18233c137a0d8907578443c0f5a12a3008f83a2a029700d5003c8395406ce013b04c284524074207bd004a80aac24fe07b500948030c21021017002b83dcc11ca086104338252424da034b01a980d441342112f08c88037c01ae023b0121808f4029e015301648091c1f160a8908ae81edc03ce01f500a58360c22b20e6109268233c137a0d8907578443c254607ac80c7c035424da007901a880d4c11ca127f03da804a422f207c3042f8268423060bb503e28015c1ee60861042e804ec13e6112f08c88037c16ae10250810845f404760243011e817041a260153016482ffc1ae20f8b05448067c1c9e09e500fa806dc25460e6109264021611ca02ab04318218402760985003c80d9c10ce0949093680d2c06a6035104d0803541caa112f002b849fc01b200c3006f8035c08f20969023e811fc092e07b5074a8207413c60f8906c58295c077e0b57010780ad41c3e07cb0296841d407e603f501f6808ec068e02ed011f80914037e0aeb016a8206c11e6089107fa83094230e040b08bf806240546018f008b8273c204a032d0301828cc01c205c1049a80bec14120b21014281f7407ba044308cd826f4010a0a5b029b8168c0c310497872a844bc1112012900a9808f407660b5703de8278c1f120d8b01df80ab40fa103b3872a81f1413c60f8906c580efc0fb202ad81c680ac20557013b04c2801e406ce126d01a580d4401aa0e5508978015c24fe00d900618037c1ec60f8308cb83d8413c603a107c4835e411ca0a5701df8452421e203ed023f8294c08160f53015e82d5c041e02ed011e80914042b117f095640256027600d5003c83954225e0057093f849b4232200cd006c8030c01be00d70597802541ec60f8308cb82a6424b608e501d9825241296036704c28430407420f8906bc80854202a0381052b8452421e2052d092f813fc13b2047f045c83d4c20ea12ad05ab8083c056a1187047f808ec068e02ed012280cb4037e02d5008b845fc12760303048d83004124e1255015584a14055a03fb08ab80f84085304dd04de40ece00ae009508cb8239401aa00d9003c839541ec6125b04f1849fc1f0600d70597804ec13e6112f09368464401be063307908264413aa09d9086a80ecc0b720fdf0476822740852023b0190808f417aa014500a88483c092e02c905ff829841ae20f61054081784180e0c0b093082a1404e20bcf055083adc254600ed044a80c54004604d501878245c1f290145809f80514147a0aa0824bc035400ae0f6304f1849fc1f060151090784b0417fe0f650281817820853013b004a80ecc0b72007904f98035c01aa0e55006c8015c23220f6304f183c84132e099108cb8239424b6126d054c849fc1f06112f006f808b4247604d10212810a41d6d03b3803c804ec13e600d7006a8395401b2005708c883d8c13c60f2104cb8465c11ca126d054c844bc24fe00df060480ecc045a0b570550810a624c20a8f07738335c03e201f7060583d141ec903b3802b83024232200d7006c803541caa0b2f04f983d8c13c60f2104ea8435413b20997093f83e0c0c6608e5092d849b41532112f00618037c0642023d01d9833e4029e0aa101b584984151e0ee70090810a41ec9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47906bb8405c2102107f06f48301c169100e1806a802540f7e00df003c844bc0f8a008504728372c047a127f03da8015c1ee60a51009d827cc0f7a028b009a842441a2e096906b581ebc1aca02cd05ff8277c205a043b004bc19341b3500958042804ec01aa0079072a844bc00ae127f093680364018600df006b8496c012a023f01b380e841f12) (ReplayFast.packedGroup 0 0xe186e5808dc01c2))))
def a5 : List (Nat × Nat) := [(66,0x78838016e0790280138082039), (74,0xfe078838016e0a903c8140082039), (75,0x7f03f01f00f1074038019e0c005802bc100070), (112,0x15a01fc0f1070033c16e0a804c8238114088043821010007f03c81840b005002781040720360140080014006), (162,0x3fc1dc0d0067823810c084027012408e007), (165,0x7f83c41700b705a82a412c095044021c06c028), (199,0x1fe0cf05b827c132087), (243,0x3981ac0c80638218108049), (250,0x1dc0e6068033c1940c8047021810804e), (266,0xbc05582900f806b032010007903b01a00bc05802b8154092046), (342,0xc805a82a414a08403401600aa05002480b4028005), (473,0x1fc0f106402e016e0b5053026410e08403f01600aa05002480a0028005), (532,0x6a834c17409e04e0248114053)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62f02b9402160186127f003d81fcc111207fd0472804ec00ae0a4d04c2803540f6209e3003c844bc24da1191006c8037c01ae11870042810ec08920803087d804041df5009f84ea82bca010b08fb03f982224149a0985043381ff40eca074500428137c047a0b4f0116808bc11b2009f00f4807f417e9043b809d8015c0186007b0526826140ffa09f3021d4112611ca123b080382f54013e1010821ec04ec00ae00c3003d82934130a127f03f981ff413e6007908978037c02ba023b026f848ec08770471026840f7e11e600c3003d81ff411ca00d503d88278c24fe07f3002b8293402760079072a844bc24da1191006c8037c01ae0801004a80f7c08f2096904b38490c097204bb03fd8298414ae1015033e8137c02ba023d011682d5c15660803031c83c8c0c6a06310784828b4230e1285030e40f7e012a023f0061801ec100207fd0472804ec00ae0a4d04c281d9c0e8a074703b282edc01aa0079072a849b401b207b1054c8278c24fe07f303f881e7413e6112f08c88037c0516067d04448224405fa07f9009480dac0ff6036908a483bf4180e0e9901a5813440b7205c102d88200c21f60ebd049080f7c04160219021d808b4249201f105c881fd4087a0d4d0789410f60f3a0b9705af82d8c21f60a4d01b48224411e60ba105b28214c17320b9504d98273c1b7a1019022782e8c1792011107cb410ee025208910444808dc047a0bc5074583ab4029e000b01f2c091c162103df8444808bc205e023d05e280b1c19f5034b84f9813040ade034a81bbc0c54045d036b8061801ec0ffa08e5009d8015c149a0985006a81ec413c6127f03f9827cc00f2112f006f84a74042204c101a5c08bc1ae20315811e8053a05fb023f01458030c00f60801009d8015c149a0985006a801e41caa126d006c81ec4153207fd03b381d1c232200cd006b80d440bd6062f08bb80b340ff6129d0108828040ae609bd031c8109c0c3e0df3077b40b3606d212228145c030c00f60801009d8015c149a0985006a81ec413c607fd04f9801e41caa112f093f849b4232200d9006b826a4135e09d501a584054086a037d04cf83cec12ca09c503fd8295c077a129d0108814b40ae605eb031c83c8c0c39023f8061801ec100207fd0472804ec00ae0a4d04c2803540f6209e304f9801e41caa112f093f849b4232200d9006f8035c010a01630238819f4135e09d501a582bcc086a099f031b848e4228a09c502f58289c0c3100958061801ec100207fd0472804ec00ae0a4d04c28035400f20e550936803640f620a9904f1849fc0fe6074704f9844bc232200cd006f8035c012a0ebd07758085c010a047102ac819f413aa034b057984054086a099f079d818dc0cc603fb060681fec15160a37009a809141e0e063909584085e0186007b03fe823940276005705268261424fe07f303b381d1c01aa07b104f9801e41caa112f09368464401b200df006b8085c09aa04d702dc816fc0b820803087d8439c204a102f011781fec058e023d01b48488c0ada101503fc8430c19f602b0810bc2934130a07f303fe81ec413e60e550897811e412d2096703fd82984202a067d026f808f4045e0b5701088200c023f05b90269402560186007b040081ff411ca013b002b82934130a00d503d88278c24fe07f304f9801e41caa112f09368464401b200df006b816c41ae2009507348135409a607fb04b380844202a022f033e80386047a04de804ac030c00f6080102ca804ec0b6207fd04728015c149a0985006a81ec413c609f3003c83954225e127f09368464401b200df006b8021408e204d9033e8085c135209af04ea80d2c086a099f079d818dc138a057302f5818e40c2d008583fe829341caa047904b381fec202a03e5033e401ee027609f3006a801e41caa112f093f849b4232200d900618037c01ae0085004a8038413c60a99092d8047c047e094904a58219c06ce03a100c78175c202a014b05298362c14ae03bf025f842fc070203e301f480e340a5a08c304cb83af400f60817074a81f2c1a8208f3011a80a2c0556112508858206a05570e6b040740a2e0f9608f3077b8165c103611250407401ee232200d5003c8395424da00d9007082a6424b600c3011f80d9c012a03a1052980f8c1d7a00d700a580e041186094904a5804ec031e1057080a826f41da209e301df80e34010a127f08978047c0bae04bf07138362c130a05b9002b8037c051608b1045c82224232e10f10545808d4055602ed016681c6c08920fc501ef818e400f60e5d092a40bb60e86079903b1833b4176a10c5042a83cfc208902cd84a4832fc19860ef702cb84954224a0f028155c46ac21a5028b872a83e24074209e3092f80a2c1ed6107908d58345c0fc5028b872a80e841b16028b08cb822440fa5028b872a83e240a4e0d170448843c2047f011f00708278c0276009502dc8021413e600d5003c83954225e0057093f849b4232200d9006f8035c14960f9d079883e7c1c260a9b079082a841fbe08e504ea82764139e0d410106804d411da08a50896808ec06420235011e8091417aa015100a9835ac05920bff01638091c04960d3f06b8821bc15020a4308b9806fc071a0c0b086a82a1404e200ed00118225425460ad3018a801cc0293094106814047e01aa00d9003c8395401c2125b093682a6413c600950042804ec13e6112f002b849fc232200df006b80dac1af21223080a8292c15360f2107ef82a3c087a08e504e7823b4114a04f9089680c84047a050c8070c04ec012a05b90042827cc01aa0079072a844bc00ae127f093680364018600df006b81d840e8207b507b1829441ee6036704c28063c202a00e1023c835dc0ad605f9026c8305c137a1167050181edc1a460893093a4038601aa07bf0472849fc0f6a005707b9829441ec600950042801e4225e00df03de80a2c1a82013504b4808f402a6108b0437818a2012b0085009d8035400f20e5508978015c018600df004a81d840ebe073f03a08460c0f7e0f63052881f14176a08e5042d8261401c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7fd0472849fc0fe609f30897849ac0bbe0bff0042807f4100601e9021d811e409be07fb01b1c08f416ad01fd8061801ec0ffa08e5006f818fc087a011680f4c030c24fe007b03f9822240ffa08e5009d8015c149a098504f98035400f20e5508978036401be00d70873808bc0476023d008b8137c029e09d90238833c4025210c703fc80d8c0a26) (ReplayFast.packedGroup 1 0x7a619ae012908bc808ec203209d9008b4021611e600ed04488024c04c60271072e801e401aa0e55009d8030c00f607b104f18015c149a0985089281fd4013e))))
def a6 : List (Nat × Nat) := [(61,0x3c41c00b703c8140082039), (66,0x12c07883b81c00ac03e81e40a004101c80b4048005), (74,0x7883981c00ca05601f00f205002080e405a024), (79,0x33c19a0b004e826411c088), (112,0x161064031c10e06802c0140092005), (143,0x7f83c41bc0d0067832811c04e), (164,0x3d81a80cc064029810807402200f007002400a), (244,0x7003501700b504c825811008003e81e40c2055028012408203e01e00c0040005), (267,0x1e20e006501e40a004e02080e405a024), (287,0xf1070032c0f8079028013c082039), (325,0x1e20e006302740f80790280138082039), (341,0x7603541a00ca0640230098048), (358,0x6b835416a0a904c822010e018), (374,0x1740ac05102781380920450124058009), (382,0x3c41cc0e006a832c18c07c03c8140082039), (394,0xb083200d00580280124088008), (421,0x1fa0f1070037c1ae0cf065832016008003c81840b00500248110040008), (433,0xa483800fe079030815c0a0020), (437,0xfd07883801960c603c815c0a004e0220104072008), (443,0x70032010006803081780b00500248110040008), (495,0x9603c41cc0e005601f00f205002080e405a024), (498,0x7903901a80d205a024810807402200f007002400a), (541,0x1e20ee070037818c0790280104072005)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6db03388199c03ee00ed062e80a7405c60323017480b6c18a6009301388098c03fa06d7015d82ce4051502bb80768461c11e6076b03a481d2c0ed20bb703cf820140a5e0dc1055282e141d02011705b880bd411ba08e105c0846ec1d8609b3070140a2e0d3a06c5035f819940cde06ad03b581d2c0d2209f9034b838040d6604b1058e826342292021107c98123c092604bf025c812ec154a0699035081adc0d8605df03468160c0d7212268108c0f14102101fd82a08489203ef11ed040d401ee00ae127f034b849b4019a0681006c81a1401860683006f81b6c01aa0671006b8199c1c0206bb003c844bc1caa06af003d82314010a013b04a48252c10ce036703328405403d209e3054c8496c07420f8f0695819bc14ae03bf033c81b3c071a066900fe83e0c102e09090482824440d3a080f0350820441d6606c507c9826141d2a06ad02eb808440d520813029683fd4184a10bf03468265c06a603f500a580fcc07da065f036481b6420ea081d0344819fc08161187010780ad40c060a35051981a2c0d6a06cb035281b4c047e06910145812ec091e04930361836240d32044304f6819ec0cea01f70359812c40cb205a3036b407de03ee04a1035881afc0cb9028b840982044101e04b5025b817140b4604d3040d827ec15dd023f88c983afa042301fd006a849fc00f601e9003c8395400ae013b00618205c120a0eb3040882424101e00d90936802141a56009501d08295c24b60a99006b80d9c202a094b04a482314232200cd01a883c941e5210cf05978265c09fe10750108813a4046a09bd0247839ac0b460597040d83af401da03e3021b80fea046b03e104f380fea0423099701a881aaa03fb00d5003c8395424fe007b00f48036400ae013b00618021407420a5707c48496c24da0a99006b80d9c202a094b04a482314225e11910066824341206090708cb820b41046098506bc8452408fe01fd0956804bc0252083701a883ca4165e0997027f84a3c1cc606a3083a407f600ae007b04868465c01aa127f00f4849b401b209e3003c83954027600c3004280e84077e038d045d822d403fa035101a9820dc02520bcc80fec057401aa127f003d807a400ae013b003c839540186008504868240c105a0d79006c849b41a56009504f180e84077e0a5707c48496c153200d701b384054129609490460822fc118a112f08c88033401be0b2f085f80e0409fe052d04ec841d40576118702058045c07c203e301f780fa401da09bd075e8211c0a6a05950523407a60f6a090d03df404ee1496090d054d402560fa6090d03e5402160ffa090d03f9401ee01aa0079072a844bc00ae127f09368464401b200c3006f8035c027609f3003d81ec4149a07fd03f98278c130a08e5004281f2407060a810532834fc1d32039f04b48259411da1015033e8222408e2009500a780574047a022d01178084403d1009583e481d9c0e8e09f30097804a4024a07f903fa80d4412fe05a903178398c193d00858061801ec0ffa08e5009d8015c149a0985006a81ec413c609f3003c83954225e126d08c88036401be00d704798025401da0085033e82754202a009f08758267c12ca07f5044d80efc1562026d01c68386a010b009500618035400f607b104f1849fc0fe600570526801e41caa112f09368036403fa096905308362c23aa04df00ac8021203fb00c3093f801ec0fe60889004a8035401b20079072a81ec400ae0a4d07ac849b4153207fd03b381d1c027609f3089784644019a00d70238807f404220235011e808fc06a2028b00a7804bc10ea0125004281fd407060a6504bf8447c0b52049104b2812c41d7a0f2f02738123c1b1203e701fc40a2e012a00c3006a801ec0f6209e3093f81fcc00f20e5509368036417fe0d3f054080e340109023f811e808d40186127f003d81fcc1112009503fe8239401aa07b1003c83954225e126d006c81fe40252117900a7821c417fe0a8100424085e0ae210e68108c030c00f607fd0472804ec00ae0a4d04c2803540f620079072a844bc24da00df006b808bc19ae07f9016681fec0422129c80fec030c00f607fd0238849fc0fe608890472804ec00ae0a4d04c2803540f6209e304f9801e41caa112f09368036401be0217026a8135c071a087502dc834fc029e10e706964025611e600c3003d81ff411ca013b002b82934130a00d503d88278c24fe07f304f9801e41caa112f09368464401b200df006b80254071a03bb01df834fc073e096904b2840540cfa08890238821d4029e015d011e808b4045e01e980f48135409ae05b90873407a60186007b03fe8200415660471093f81fcc111200d5006c801e41caa07b1002b829341eb208e5093682a6413c6013b04f9844bc232200df017e80dac0ff207fb00f880d2c0fea043b02d1816e40b9205cb087d84a141db500958061801ec100200d5006c801e41caa07b1002b829341eb207fd04728278c24fe07f3009d844bc24da119100668037c01ae009501c1829941a7e096904b2840540cfa088902388085c05fa07f9009480ac406d6035303fd82c9c06960eeb02d8810ea012b00c3003d8200411e600d5006c801e41caa07b1002b829341eb207fd047281d9c0e8a074703b282edc24da0a9904f1849fc0fe607f103ce804ec13e6112f08c88037c07be0095011a802b4047e022d0117807a40cfa0889044882f5c11b201fd05ff8093c048e024b0530835c424860fd307788301c1d3205c102d880bf421f60803074583ab4175607f9042b8404a03fb00c308c88015c00f600d5006c801e41caa07b1052683d64012a023f00f4819f407be0159093f81fcc225e04df067d80bf4056207f880f4c015c0186007b05268035400f20e5509368036401ae101504b380a2a010b08f3009d8015c0186007b05268261401aa07b104f1801e41caa1191089281fd4013e067d0076823cc0186007b03fe8239424fe07f3002b8293401aa07b1009d801e41caa126d006c8037c01ae008502dc816fc0b820803087d840940ff603690166807a40ff1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x78703b583ba40f6a00d9002b8292c018607f301d08295c24da0367003d8276c0702014b092d838c4102a081d015a8278c077e03ed02058180c146606d3051a81a940d96107508c381a2c071a0669033f80fcc0d1206d901fa81b241f060d2b03e58224411e606cf0409840640cbe1015033c832c4225e06af07c481aa4019a0681034281a0c01be) (ReplayFast.packedGroup 0 0x517033901a48028c1676104b016a407de01aa1191093f81d2c01ae))))
def a7 : List (Nat × Nat) := [(61,0xf107001e4082039), (66,0xe006402d80a2036), (74,0xe006402b00a202c), (157,0xe00640218108051), (244,0xe006402a00a2028), (251,0x78835019a0c403c8120082039), (254,0x3f41f40f4078838419a0bc), (264,0x1cc0d6067032018e048), (267,0x6f833c0c205f), (282,0x7a02fc1760b805b82d4128034), (287,0x1c80d40640314108005), (325,0x2fe0f8057029810007f03c81d80e406e03401980b0055027810808203e01b00c005e02d014008801c006)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x123f01b381d840e7e074103af82edc00f60e55006c8035c23060dfb03dd804a413b60c25028a81ef424da038101a9844bc1ee609f9093f8464413c20d93067281edc113604dd00758112c0406019c826ec1eec1802029d06bd83192092f0343024b4133e0d8e0c010364412d60da606d1058f8182c0f8504a18344803bc0d0d0497803a81b640d6a068b036581b6c0cb6065d036a81b14121e024f013d8113604c610d881fcc279407a1034383358011c0cd102c7835e816ac0d7d0075833a801d40ce5021f84488092c008a0bc1016a406ae0aba0c7b05288395406ce098508a480eb4180e0f63042d81d040ebe076108c182ed40e7e0de903dd804a413b6112f07b981e5c23220ffb026780ca40672033f01a180284115208af04508053c05920bff012780674033e0203048a81edc249a110f010381eb407f207c28075c23b401aa123f003d80364201600d7072a8276c00ae0a510612814540f7a126d01b380e0406a60761039f81d040ebe0bb708c1837ec0f760b5d080a83d8c1126085b05da844bc1ee6079704fc849fc232200df01a1806ac035e12c1057883c5c0282013505ff80b1c049e098506f484524180e047103e281134043e02270114813441ff6032f00508029c115a08fd010184174249a0857053b837c401e200eb07e082dda08e309f907824113601aa00570528848fc00f600d908058035c1caa09db06128145424fe112f07b980d9c0ec2073f03a081d7c176e118306fd81eec035e12c1078b8261415e202c703de804d40282034304fc8037c089a04d107fd816e40651044d802b83dcc24fe123f08978035420160a5101b381d840e7e074103af82edc00f60e55006c8035c23060dfb03dd806bc15e2024b016382ffc13b60c25028a81ef425820141078b80d0c13f200df02bc81574065205c1073f809cc07cf09e103d6409ce24fe123f08978030c01aa0e55080b8219c2016094903af8252c23060bb5039f837a400ae0f73003d8036401ae09db0612814540f7a07c507b180494120e0367006f80ad407ce098508a48301c07d610370840849b40702035305db837ec0f761015052e8224c0f66079704fc8464409a204d502bc815840abe0c810467810f404f6044b010180674152601b105ff8337404e604a900b54080e0f2e020300f58493208970907046e82284169e0bd305f0831b42581043d819480ce4067e03430756802842582019d00cf82284027a020300f58304a08770f63044981f140f7609f9026883fec0876043d00f881126040a0586821ec1eec0f5e019d00d5806c4014e00810537410ee11260bbb070380814230103f983208252c129209f901fc8135419ba059b051183bac2152041180238452a07f3056104a5825241ff605b1019483bac17760047085440fae114a0135072282cea07cf03f903e240af600f609db006c8035c06fe051501c08241c24da00c3006f803540812041101f680f9c077e07bd015e80fac143a05f708a48405c0f8a098501fcc0aec0f7103eb803d8276c01b200d701bf8145401aa126d01c08030c082203ed01f380efc0f7a07bb002b83dcc07e203eb01f180f8414ba112f04a58252424fe1191006f841d420a203f904de82634086e114903e183194028212c281f3c01ec13b600d7006c80e0424da00c3020880fc407d603e301f08102406fe0515052e844bc120e094b04a48015c24fe1191006f80354132609e308a483d8c1ee607bb03de80504143a012500a9841d41dca031d0800826f407ce0437831e8252c12920d3b077b814c40c41034b802b8467c120e10f7003d827e424fe126d08c880364018600df006a8035c082608f301a5841d408120411031e817cc0bf603e101fc81df41ea2078d053082224024a11d500a780ac405ca017b00ac80b54224a019703c983294224503f9844c8241c21ee094b04a4801ec13f20057093f849b401b200c3006f8035401ae09db082880e04133e106d04de8052c130a0f6307b981eec0f5e07b9078b8049402a6031d01fc83daa0827007b04fc849b401b200c3006f8035401ae077f03e881eb413b603bf01c08267c20da03ed00a5826140f8e040b03ec81f34057a02ba81a5c241c21ee007b002b849fc24da00d9006a8035c1132034b03c683c040f7609db04448049423aa0f8901c08053c06a60bcc81a5c241c21ee007b002b849fc24da00d9006a8035c0826034b03c781ef421e209db07c484754203202b08209c241c00f609f9002b849fc24da1191006c8030c01aa00d701e28276c0702099f01a98229c130a098101d98052c08260f73078b84b02076703b307a94104e063a089904798241c12960949003d827e400ae126d006c8030c01be00d502228052c137a0f7305a780fe611ca0b5501f3c09ac0f8503c584a5825240efa077b03c281cec0eb60795054c82edc0c7a044505298104c08960b8f01f183d5c1dbe055501b5c3b440c69034b80908461c120e10f7003d8015c24fe126d006680364018600df006a8035c056a036b01e280b54069602e507a880f7e1112014e81e2c01ec13f200d9006f8035401ae0bff01278298423b612bd04ed835c4215a0ddd04cf841b4143e062d04c28170a06d702b500908241c21ee09f9016483004053a034b03be83d440a5207930444847540c820af1015880cfc02f6001100cb83e04046a0ca508c78177c1ff6062d08b580ca4044a022903c582bfc19b20b0d022640d2e13f209db01c08267c20da035304538261412c60981014580bf4044a0135014480604030e0154817ec252c129207b903b681d3424b203bf05da80e3405620bb2815dc0894026a0fe28145c405c21a601f788ea80ac2028f007b04fc8015c24fe126d08c880364018600df006a8035c100a079f03a581dac0fe6078703da83e0c149608130774838c4225e09db04f18496c07420f8906958216c06ce081501c08295c077e07cb080a8052c07da08f3083a8207408161187015a8180c124201f704078467c133e106d0453826140fba0811048080a24044a0a6901948051c0515) (ReplayFast.packedGroup 3 0x27385db8395401b200d708c1837ec13b6038101a9830940a2a07bd015a8030c21021017081b84054190208cf00d5813540d42114902bc815d418f6055f010181eb408960f6301a1801d4096a055301fc81a340d8603e1033f815740db206b503dd841c40d4a06b302bd81ae4180e066d03458216c176a0de9033d81a540d96012903478197c0d5a0a5d036781aa40cca112f035783dcc099e0697034081a140d0606db03388199c1c020497034c8124c0f6e0907026e813a40d8a0655036a80a74043e02728274c093c09cf027b086c4137604ca026d036281b540ca9044b835e81afc058e118e8101c233c01aa005707b18402c14a2))
def a8 : List (Nat × Nat) := [(58,0x6ac05e02d), (117,0x5541e20a803c81d009a04902080f807202f), (163,0x3c41a80c403c8120082039), (213,0x1e20ef070837c1a80cf064031816e0b5054026410808003f81e40ec04901f00e807203401800bc050014), (251,0x3201700b0054829811008403401600aa05002480b4028005), (257,0x10007883701760ad054029c13c08e03c817809204101f00e406002f), (271,0x1f008404001e40ec07403281600920440168050010005), (313,0x7303781ac07883841be0d0067832018c0b705a82a0132096049023811408704202000fe079027012408203901a00a002400a), (325,0x1900c605c02c015c0a604f027013208804382100d005802a814009203601700b4050014), (349,0x3f819c08003f81d80ae050027812408202f), (350,0x78835017c0b70530270132096044021c0f204d024810407202d), (355,0x7b41e20cd), (382,0x6703201700b5058029813c09c044021c10806802c01540a004e02480b4050014), (417,0x69405a005), (421,0x3e01e20e606b03501980b705802b014c09c04b022010e0790268124082039), (437,0x2000ff07b03b81cc0e406f036c14407e), (473,0xfe07883201700b705a829813208704201f80b00550280124050014), (482,0x1e20e607082fc1700b705a829814409c04c025811008703f00d8050018), (495,0xa403200d00580280124088005), (499,0xf105882a0058028), (501,0xc805701fc0b0057028013c09204402080bc04c008), (508,0x8003c41b40c105c02dc16a0a004f027012408a), (520,0x3901580a8052821005a005), (521,0x78835816e0b0056029812c08c044021c0f2050024810407202c), (539,0xff07e83d01e40f107303841b60bc0510278138087), (541,0x2000fe07883841bc0d4067833018c0ae054028011c08404001e40e805802b814009c04d02200f806002d0140098028008), (542,0xfe06a032015c08003f81d80e806e03201780b005702a813409204402100f807403001780b404c02200a0048014008), (548,0x10007083781a00a003001740aa04d), (549,0x7b41e202d), (550,0xfe04001fc0fa07603881b80d005e02800f806002d), (568,0x3fc1e20e1067831811c04e), (592,0x6f408202d), (602,0x1fb05d82a00fe028), (615,0x7d416a079), (627,0x7f02000fe07603881b00d005e02800f806002f), (628,0xfe04001fc0f207603881b00bc05002480f806002f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe55089783d8c0e82076104fc827841b26099f03db8226c179a017d0320810c40b4a017f0047807c4040a058705a98186c14fe10748047c44bc0f7607b700bf805f40b4a0431032080e4c0e8207b303b0806740346016b00b883004054601890047824c4204e03fd030b8187c22ca0dd301f1814c4182a0a2900b2809dc20a21161013a810ce0e5a061280bfc0a741891017d83dd81f0c18ca0c4880bac05ec01aa123f003d80364201600d7072a8276c00ae0a510612814540f7a02b5093680d9c0702035303b081cfc0e82075f05db8460c1bf607bb080a82974225e0f6304fc8030c01be108b03d7841d413be05bf02238110c20da118704de8320411360bcd00be847bc09a60d93024c81edc02de017100f8805d424c607c280bec226c0f5e05bf04ef8070402f6033f03de8276c1caa0225089482bac03720329049a805fc0506027900be810cc1b260d3103db805bc0c820171018281f0a0867085b03d981e5c0f5a102b002282d3c14d608dd0708406360f7a01410528825a412c60f63009483dcc0e82076104fc83b940f720a19050e8286c1206022502048102c02a6118701f080cfc030e01c10641806fc211607af00c680ca4225209df0223841b404f205e1087c826f41f4e05dd08cf814bc0f8605790253846d201d700d5002b83d8c20160a51091f80d9c0ec2073f03a081d7c176e007b072a8036401ae118306fd81eec025209db0612814540f7a112f07b9849fc01861017007581ee41e2e033984818080e044a0db700a9403ae247e00d5072a8015c14a2103700618405c1ec6085b080581d040ebe076108c182ed40e7e0de90840849b40356036705db801ec01b200d706fd81eec025209db0612814540f7a038101a9844bc1ee6127f006f8261401d61149033c819dc180e09e106c9809cc0f6e04a90483819040866020302bd8083c0671043383db8241c14a20985023883d8c112207bb009483dcc040a0575021d80b240562008f055c4080e00f6100b006a8015c14a2123f01b381d840e7e074103af82edc1caa00d9006b8460c1bf60f6303dd804a424da01ab0075819dc0cf209e104ed826141b2604a9032084524206e00c3080b84204202a09f902c3831ec0abe02030640406ae0d1206870250810cc0f5900eb803d8035400ae0a5104c2849fc1ee6123f089780364201600d7072a8276c184a051503de83d8c06ce0761039f81d040ebe0bb708c1837ec0f760129042d82ed41bd200c3080b84524180e0273023881b640d42066d081b81a2c0cf60695015a81b2c0d1e126d01c080d4c0cbe06ad052e81b3c0d52066503578133c13f20697006681a040d0a0683006f81b6c0cce01ab02688135c1ff606c1007582434120e090f034e81edc0d8a110f02478124c058e07ad076e81a6400ea03430352810f201d7127f002b83dcc247e112f006a801ec01b2100b006b8395413b60a510612814540f7a0f6301b381d840e7e074103af82edc23060dfb03dd804a410b60bb506f48030c202e098508a48301c04e609f900d5813441ff60471081b80ad424da038101a98037c094607ad04f08364c0f6e04b50252819040f860c650100803aa094b007b091f8276c13f204a502c3412d611ca020f00f8838a2094b00d5091f8395420160057052880d9c130a1149003d827e413b607ad04f08339411360d9303db849fc1ee6112f006c8035c184a051503de83d8c0ec2073f03a081d7c176e118306fd81eec0252085b05da837a4018610170603809cc09a205b107fd8135c08e203ad081b84204056a126d01c080d4c202a1191006f8081413fa114502a683bac086205a50252803ae01d6019c8252c04a40592029d05788187c067e015b05e680cbc014e06fb038a8374a0947127f002b83dcc247e112f006a801ec01b2100b006b8395413b60a510612814540f7a0f6301b381d840e7e074103af82edc23060dfb03dd804a410b60bb506f48030c202e098508a48301c04e609f900d5813441ff604d7023881b640d42066d081b81a2c0cf61081034a80ad40d96068f093680e0406a6065f052e81b3c0cca06af026781a5c019a0681034281a0c01be06db03338224400ea0343022580ce424e604a30252812a40c82043b02c380b24040a0af1015882ae402b60e468254c03540f7600df063284af2094b09f902558129419ca05cf02c34128e1ff606c103de81ab40f7606a903b0827e40d3a07b702478124c1dba06990352810f40d8a05d302e883394092f04a302c3410f60d7206b704fc819c41c02043d03598161c0c820649036b81f0c0d1a0b1f0328410f613f206710700815040a8a04a3036b81f0c0d620ce5058f8194413ca068c819cc035400ae0f630448849fc1ee6123f0897801ec01b2100b006b8395413b60a510612814540f7a036703b081cfc0e82075f05db8460c1bf607bb00948216c176a0de900618405c130a11490603809cc13f204d107fd8135c08e21037084080ad424da038101a981ecc0f2e1191006f80ca4067a0339019f82eec014200a707458053c008a007d045680b2417fe024f008b810f413ca0649074881edc094e05da8139c240c07d501ab806a8015c14a20985003d827e401be00cd0936849fc2016123f01b381d840e7e074103af82edc1caa00d9006b8460c1bf609db01c080d4c184a051503de80ad401861081080b840dc202a0c810467806ac09aa06a108a4815e40aea0c7b02af8080c0f5a044b07b180d0c00ea04b502a980fe40d1a06c301f0819fc0aba06d9035a81eec20e206a50359815ec0d720c07033681a2c10b60bb506f4819ec0d2a06cb009481a3c0cbe06ad052e81b3c0d520665089781abc1ee604cf034b81a040d0a0683036d819c40cce0e01013981a7c0d3a049f02558058409520699024b8099404da06c5036a8195a092f09070225801d40d8606d9035a81acc0d1606cb035781a5c0db60e01027481b1419ba065705ff81b54040212208139c035400ae0a5104c2801ec13f200df0066849b424fe100b091f80d9c0ec2073f03a081d7c04e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47d00ba8040411da01c100ad805ec035e033f00ae8297410b607b303cb827e40f6e119f025480d2c02fe02bd08368190413ca01a300ce805ac02e20299049880204011201170456831d401460285065e4068e056a01f10102807ac0b0e0b5308c0831ec19020a7f014080a1415d6032d00b2c233c18d1008f80bd806bc0f7a07bb052880d9c13b6) (ReplayFast.packedGroup 0 0x22601be00c3080a80ad4031a))))
def a9 : List (Nat × Nat) := [(68,0x14907883841b20d606a03301900c705c02dc16a0ac054029814009904b025412408e045022010e08403f81e40c805802b81540a0049023011008203901680a004a01800a0030010005), (71,0x5241f00f107303841ac0d406782e016e0b505682a014c09c04c8238108079028013808803601a00a0028008), (117,0x78831815007f03c8124082039), (178,0x3e817607c03d81c80d40660320168084022), (186,0xa483c41cc0cf054029811c07f03c814008c04402080e405c008), (190,0x2a80fc06a02a00f20580268110050014), (191,0x15406a01f40f205802a8134088014), (198,0x1e20e106c835819c0c806382e016e0b5054028013809604a822010808003f81d80b0055024810406c028), (213,0x1bd05a82a0082028), (257,0x6703200fe05802b814009e049023011005e008), (313,0x6402b80fe05802b813c09204402080bc04c008), (412,0x33819007f02c015c09e049023011005e008), (537,0x1fc0fb07903c41d40da06582e80e204b), (587,0x10007083781a00cd065828011a060), (602,0xfe04001fc0ec06e03081600ae055028013408203e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x437007580b9418ba079280b1c01ec0aba00d5006b8011c19d2126d006c82a6413c609f9002b849fc232200c3006f829d402460ebb07ac82614133e089b00b1816240b0e08e50486806341ca20d2b06bc8484c17fe0591012182bcc04ea0b47014c83d440f1205290444807c40e6a0129055c40a6606ce1014813ac26140e6207370238814a412ce10148121c0e840aba05b904f1827e4233e020502ef81cc40e6e04ff029440816130a05b902cb8129c1d7a04d901f18259c14a5018d84f1827e419d20a75009183aec130a099f02ae816e40f06051503fd805c4031a067d01028447c0f92024305a3817740b4604a705ff8200409a601f3094f4090e1112090d04f1827e4130a099f044d8093c0e62014f0238825a412ce11d5010fc40641799020584c28278c0fea119f00f880e0c14ca0d3f04b484a7c08e1018d83c18261413c60ce9080a8027c12ce096503fa811c414c201f1094f405c602520121033e8027c0fe9016380238278c00f609f9006b833a414ea005708c88036402460ebb04c28267c0b72126d006180354138a017d033e804a401861191002b8011c13c6007b04fc8035c19d20a75006c8048c1d76098504cf8271401aa126d02dc805f40cfa0889044d8157424fe018d06c980e0c14ca07f5069f825a4120e020502388136402c601710104c05ec15e1018d89368035c00f600c3006a8036400ae09f90674816e413c60a750091846441d76098504cf805f40f060e3704e2819f40aba00df03e48467c2046054102a2812bc09b2080102ef8259c053a00ed0131840641b1d017d84e2826140aba0d2b09098467c2046052f026c826f412ce10548091c3c7c0eb90047803d827e400ae127f09368464401b200c3006f8035401ae100b091f81d840ebe073f03a08460c1ec60a5107b9844bc1caa09db01b383094176e0dfb01c082974202a07bb01a9804a4008e07c5031e84144024607c30632805f4130a00eb00c682d4c19ee020904de806740a9a0611018f8443c035b0e8103d64063601aa00570528805f4130a00c3006c8464424da127f003d8402c247e0f6307b98035c1caa09db061280d9c0ec2073f03a081d7c176e118306fd82974202a038101a98011c024607c303e281eec0252051503de844bc01be090d08b6807cc035e0243071f8054c041a018b80a0811c202fb00d508058015c14a2123f01b381d840e7e074103af82edc00f60e55006c8035c23060dfb00618464424da127f07b183dcc13b60c25052e840540702035300238048c18ca07c303e2841440c7a07bb0094814540f7a112f03cb827e40f720f1704818054c035e017d08b68314c033a07b702a28081c0b0e055504de8233c20b2124d01d38258411ba07af088783f9c1ed5012383e2841440c7a07bb0094814540f7a0367089781d040ec20d3b007581ee41e2e090300a9806bc02f601870091815d420e2055502b2841cc137a105902138305c075a03a7031583bdc0f5e0621055f817a41c120cdc8091c1f140ec207410828834ec01d607b9048183c5c0c7a07bb009481ef413b60e550897827e41f8a05b507b3816bc202e0eeb090a808341b460b5502c381edc137a05470449805fc02d6042702d38187a01d7063d00914023e0aba0fc48023c0354247e007b006c8402c01ae0e5504ed8015c14a20c25028a81ef406ce0761039f81d040ebe0bb708c1837ec0f76126d080a829740702112f04fc849fc018600df015a803ac12d2018d023e8011c121a0907048781edc0316008f0320815040b4605870263812e419ba0b1d00d1c282c1c11018b88c3804042116104c8047c037c00ae00d507b183dcc247e112f006b801ec1caa00d908058294406ce0a5d09368276c0702035303b081cfc0e82075f05db8460c1bf607bb0094830940a2a07bd015a803ac12c60047048381edc221e07ad06328087c0f8600ed01a1819e4058e090f036281a74120606a1048682304117e00c3093f84054031a047d00a0825a4035607b303cb827e42322008f095682ffc048e01a3031e819240af20117095f806b4067a0c95075a80674033e020700c582e441f4a0b97042b82e7c10a60b6505b383b541d8602f505b58334416de05c1056082e1a0347068b007682c7c0dae068f032f81abc00f609f9093f81a5c24da00cd03408037c0db600d503388035c0cce00d90061805d40412019d06c7806b41d0a09e5008b405d60d72066f015a81b2c0d5a06cf035481994099e09f9034281a0c1c0206b302c382d4c1a1e1071063d8157c190204c7025c81b6420ea06a5035a80fe407c2044304f681b0c0d36068d033f819ec0cea06528047c27e402ba01af008b806740c92054506878161c0abe03f88023c035400ae0a5100758037c018600d90936849fc00f6100b091f844bc1caa09db01b38035c184a0381080a814540ec2073f03a081d7c176e118306fd81eec0f7a02b500c6811f40282096904b183d8c0252035307b9827e402a6033f00d7805d40202004702648089405120329031e8414420b2073302c381cbc182a0089863280672008f005707b9803541ec6100b0528848fc06ce0761039f81d040ebe0bb7003d8395401b200d708c1837ec0f76012900758258c12d209db0612814540f7a0141006f8030c24da127f089780e04202a02b500c6811f402a601750080823b405ca01af019f80c7402ba0353052e81ecc0f2e09f908c880334011e07ad044882f34008e004500448068c053a116d062e8314c02fe00ed00ce8067c048e054501038062c17220b9705cf8214c16ca0b67076182dac16de0275075a83e9410ae0b87076a8154c1a1e048f017a818f409a6027787fd8334204eb09f9032080c241ed201eb888d8161a0347074103b081f0c034603f105394068e0a82064104ed827e423da10a9014684a12011300d503d68015c1ec60f73080582944247e036703b081cfc0e82075f05db801ec1caa00d9006b8460c1bf607bb0094849fc13b60c25028a81ef401d6014108978054c24da038101a982244179a004504b1825a40111) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf6b00a84058e0b7200d5006b8011c19d2126d006c82a6413c6007b04fc8015c24fe119100618058c1186099104ed8275c13a60783052783d44226e077f08ed8496c07420d790444804a411e6089105ff81644077e078f00c68259c1ef60dfd00fd4063619d2078306bc81e3c0742073d03ae8415422920a5304de811fc07c603ef01f483b44255a) (ReplayFast.packedGroup 1 0x90e13a60f5103bf81e3c1112089100fd8063408e204d304b384154092a0a5280c6c240c026a))))
def a10 : List (Nat × Nat) := [(35,0x1e20a803c8124082039), (68,0x5501f80d405401e40b805802a8110050014), (71,0x8003fc1f40ee070833c16e07e), (117,0x3fc1f40f1070833c16e07e), (145,0xb8050024c110018), (177,0x2000ff078833c0f205802a8124082039), (184,0x6782d81600a204c823811008402a812408a036), (186,0x8003f81fa0f807b03b01ce0e607203881be0de06d03581a80d2066032810007c03c41cc0e106e03581a80cf06382e016e0b5053028013809604902280fe079030015c0aa036), (190,0x3fc1dc0e106e834019e0b805b82d41520a00490234114088043821006c028), (197,0xff078838419e08e02b8138092047), (198,0x3200d005802b813c0920410178080018008), (209,0x1f00e9073032018a0a8), (214,0x2f80fc05602a010007d03d01d00b8028), (245,0x17e08003f81c20dc068028010007f03d01d80c003e), (258,0xff07883b41cc0e406f034019e0cd05c02dc16a0a6051023410e036), (260,0xa683200d005802a8134092008), (271,0x2920b805a828013209604402100aa0440120030010005), (289,0x1fe0f107703981c80e106f03581a00cf06402e016e0b505802b01520a60510284138098049023811408704201a00b004902080d8040018), (315,0x17e07f03c41de08003f81e80ae03e), (332,0x5c02dc16a09d04c822010e018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38101fa80fcc14ae00c300be8058c1eb203ed0205846541af206030519807f40dae0a35035281b4c124206cb033f81a2406a6065f083a8461c11360e370354845240cca038d036781ab414c2066f04338252c129206af08c88037c11fe012900908049c025610f107a9849540d3a0691062e80d2405b6027503a181e640ec60bb305da805d401e200e305c983a4c173208cd011382e24065210f3042a8170421a60f7d0822405d6008e09e3006b8030c00ae017d03578058c01aa00d90936833a41a5603a10337835e40d5a0a57036780efc071a007b00778276c0532036703328261422920f59083a838dc0d520d01044d8467c07020353032f80fcc0d1203ed033f8102c232a06cb0301828cc0da60a35035280fd403fa06d70094843c41ea61255009081a7402560691053083174069202db013a80b8c024e08ff04908461c08fe066908c88252412960e510433849fc01be017502e584ad4116e0427047c8045a084f094b04a4827e4154a072102a9847ba02eb076303cc81d0c06920323002b83d4c0dae00c3006c841d4230e068b032f8467c058e089b033c801ec13f2127f034b849b4019a0681006f81b6c01aa0671006b8199c0d8a04270257816ac23020ab7071281a8402e9042783b181e640e860349002b83d4c00f609f9006f8177c161a0ffb03e384604196e0545047082f6204eb1187034580b1c0cd2067907c98252c129206d909368133c00f609f9093f81a5c019a0681006c81a1401860683006f81b6c01aa0671006b8199c1c0208f300768024c04e2026302ef82c340d8a0ffb0263812ec099a067b03608460422d606b7034d81a840a5e0545035c82a940d62068d0327403be008e126d006c8278c01ae0ce9006a80e84077e038d052b829841af20d2b07ac8252c129200c3002b805f402c60a99003d827e424fe119103bd81e140e76075b07a881dfc0f2a078f05db823cc11220b8f07668215c04ea078d0094803bc01da0c5d016d80b941e4e00930956809c404d20263009e8177c054705b105d5403be01ae027503c6849fc018600570023805f419d20d79006a8036407420a5702948252c0eb6119103bd81e141d960bb903c78058c0f2a02b50936834ac0efe08f307a88222413c603bf01c682984130a0f5904a482a6400f609f900668037c0f2602a3021a803bc084e042d0640810f402ba03f10223c230c088708e502c2410f60e760d1305788243408770789021bc150416090309839d82614129202e3017280fc4117e0d128151c1e4c1ea20889039d827e4054602d501728344c15e2090f03c483f0c0bca11ec8151c1e4c1ea201290444827e4180211ed03c48241c15e202b100bd80044032e03fb065280f8c1f85027580238035c19d20d7903c78030c00ae017d00b181e54056a0f51006a8036424da0d2b03bf8224411e6088904f180e84077e038d052b82984130a0f5904a5825241532007b093f84644019a00df013a8230c13ae09d304ee80a8c0f12090700928053c179a015d01728056406c203f1016a8449401de0c0103c980fec0a76061d01f0849420547007b013a82774132e08c3006b81e140ef6119104a581cec1292075b05db82e3c1d9a08570023833a41af2078f00618015c02fa016303ca80ad41ea200d5006c849b41a56077f0448823cc13c603a101df80e3414ae0a6104c283d64153209f9093f8037c0a7203090151803b407e2011d0171844941e4e0093016a816ac04d20297025883e8c025e03f9809e84ab207e30b35008b81e0407df11870148c16fc07b1027580238035c19d20d7903c78030c00ae017d00b181e54056a00d904f180354074203bf052b849b41a56098507ac82a6400f609f908c88267c04ea119f014880a8e0f2605eb015140a46008e00d700618015c02fa016304f1801ec13f2098506748267c01aa00d90936834ac04ea119f0184814e40f0a077b08c88252c0e76094903ad82edc171e0ecd042b83d440efe08910479822241af2078f03ca80e84077e038d052b829841ca2127f006f803b4052205c502d58129c0126011d01ac822fc121a122906878157c07f20b3508e440d66130a125f00a8804d409a90291806b81dfc01da007b029c8030c00ae004700be8058c0f2a02b507a88224411e609e304fc8037c052202d501a480b6c06b20093018fc098c0bbd0291803d814e401ae077f04798030c00ae004700be8058c0f2a0f51006a833a424da00d9054c8278c13f2127f014b80a6c063e0337014880d640bbe090f0890833d206b300d703ca801ec13f200df07fd816fc23861180818fc03b40a72089104798222413f2112507938024c1f460263009e8177c02a212ad0486804bc2452031d826082c72061300d70674835e40f1e0795015a8015c1ea200d5006c849b41a56077f0448823cc13c603a101df80e3414ae0a6107ac82a6400f609f908c88030c01be033f01728056405aa0c010151803b4012605ab013180bfc0bbe0b0d07fd81e04057b0101066840a8e0a72094b04a481e4c23da05a3093d82a4407d20de501b78102c14660602813ac011c13c6007b04fc8261401ae0ce904cf835e40f1e00c3002b805f402c60795015a8035401b2126d069581dfc11e60f51044480e84077e038d052b829841eb2094b04a4849fc232200cd006f826a4135e0af3029e80d6413860789048380494029e02e500ac80b54224a0c0103c98379407f601c981f183bda02fb0ce908978072423fa0a4f06bc81e3a02c70047003d8015c24fe126d08c880364018600d5006b8058c040a017d03c18090e1c6e07f88102c293c1c6e0a8e80bec278c19d209f904a48252c130a03a106958394414c203bf01c6805f413ae0af3014c8267c0f120f5103c681dfc1136090700928222411e6014f00ac844940f2605eb079183c1a02fb0ce901d0829841a56098504a58252424b6055d02dc82a6413c609f901218484c133e017d08cf8161c040a05df039881ce423de10e500754090e19d20d7901d0826141296094902ae816e413c609f904618276c0485) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xce9007780a6401aa0d2b04f1826141a02119f01d080efc13b6036701c080fd407e60a570061805f402c60f5901f68102c232a0d790301828cc03fa1149023f80d4c1136038d0530849fc01be0175095680b9405aa029d092a8222417990175803d8015c01ae00d909368011c19d200ef014c803541a5609e304c283404233e03a101df8276c06ce) (ReplayFast.packedGroup 1 0x92b04c70552810f60a5e05868213c0cfc02b202748113c2224179a12ac80bac01ec00ae00d7006c849b4008e))))
def a11 : List (Nat × Nat) := [(119,0x2000f106782dc13008703c8124082039), (177,0x10007f83c419e07902c0124082039), (186,0x2000f106782dc10e07902a8124082039), (190,0x6782a410807902c812406c018), (228,0x7e83c41da0e605b82d41660a2), (258,0x38416a0a904302100a8018), (275,0x32010806802c012408c0440120050018005), (289,0x7082d816a0a904c815006c018), (314,0x7f03f41f80fb07603ac1d40e907303881bc0d9069832c1940bf04b02000fe078833c19a0c705f82dc1600ac050027010e07f03e81e40ae04101c80b404800c), (328,0x78833c17c0b0057829811c02e), (337,0x70307883bc1cc0e406781a80cc064), (350,0x17e07f02000fe07a037015c08202f), (388,0xad0179078833c1900c0058029813008704001fc0d005802b815409204101e00c0030008), (398,0x7783b01be0dc067833418804c), (399,0x10007883b81d80d005801f40da02d), (428,0x148077034019e0ca064021c0d005802b8140092008), (503,0xf106782c015e0a6047010407e02e), (504,0x5001e20cf06002c014c09804702000fe04101e00c0040018), (508,0xa403200d006702c015c092044), (531,0x3f81fa0fc07d83b01d60ea07483981c40de06c834c1960ca05242000fe078833c19a0c705f82dc1600ac050027010e07f03e81e40ae04101c80b404800c), (539,0x4001fa0e106f036019a060), (541,0x10007e83841bc0d804c0180098018), (542,0x8003841bc0db0680334140060), (545,0x8003841bc0d80680280082021), (547,0x4001c20de06c0340082021), (586,0x4001de0e1068033c19a0c706082fc16e0a004e0248114060)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb705c783b3410ae0ce906bc81e3c0efe00ed047980e840f2a098504f180574067e015901f8844941e4e00930461804340f120fa3017f82bcc065a11290668808a423de028503c082ca42391025b83c281dec1296073b04a481d6c176e0b8f07668215c19d20d7903c781dfc1122088901d0819040f26063d03ca8261413f204df00a78054406b211490092804d4027a036f03c48134419e20fa502488124c0afa11c90793801cc04b60281017982f9a036700d7009581e140ef61191006c8015c00f609f90023833a413c6011704a581cec1292075b05db82e3c1d9a08570077818f40f2a00c303c1835e40f1e02b5089b81dfc1ea203a108ea8476c0b920bff032081e4c01da08910479822240c92064504c2805f401aa0f59093682a6424fe00df016a80b8c064602db017280fc41d6a11250049822fc0f12026900a880d64027a0fc680b8c035c01b21191002b801ec13f2004706748278c022e094b009581d6c0f0a077b076582ee40186078306bc81e3c23b60bff0077819040f26113703bf803b411e60f51044480e840c7a079503248191402fa127f006f80a7406120c508095c01ec01ae00d908c88015c13f2004706748278c022e00ef031e819140c8209850061805f41292127f09368037c01aa09db071b804ac1006080103fc805c4053a01b304448099404c6038d01df80eec180e0e9901cf825a40b920fab028a815e40ff6027302684099613b6063d03228261413c60ce904fc80d4c20320d7d01be8259c12ca100902bc82984077a02d502e480b9409a20903067d4098e0186126d006b801ec1c6e07f9014e8200c19d209e3006c8464400ae09f9008b826141a02089b04ed8252c129200df006a82eec1c0e0bc105e5808041b8201f303fa8447c036e07c903fd823cc01da0c5d004982ffc1d0e030507e983fec21f60cd080dbc276c0a2a112a80d9c20040e8a067d05d9832bc15e61185095d81f22025700d70023833a400f609e3006c8464400ae09f9008b826141a02089b0936838dc0d5209db0077819240d1a063d036c819140d9e0641036b83e4c0186017d0357803541eb2094b04a482a64099e127f034b803340d02068503418037c0db6067103338380407420d2b06bc8394406ce0c2507c480a640cde03bf033c8467c0d5a05c902ea817640cca038108a4841d40b06057f02bc80e3407e603ed016381b0c0d8a0353023f8461c0d7206b3035b819a40d12067f02058197c0d1611950301828cc146a06cb036981a9402c601b707b0843c41ea60c5d017284ab40242012b034e82c740d2201b280dbc197c0cd206b3035481abc0d2e023f011381a44024a069d058e806ce097e0493035081a64244d0163841d82ddc24aa077903d5820340eb20def01134045e149e09db0790403be01ae00c3002b8011c02fa0163006a833a424da00d9054c8278c00f609f9093f84644019a00df04a48252c1eb20985007781e0c100609db071b834040ff20171008b80e34222603bf01dd834fc180e0e9901cf825a412ca0fab00808405407020515033e80d4c0ff610090444809cc0366080100db81fd4233e0af102188169405ca02d5060080ff40c3e0617051b815d4237901b784fc815040b46127b0570840d4190209bd0268831040b96044f022883b6a0367088903fc8200c0eca07f103ce81d14053a0c5d081882a4c069202e90172808041b82020700cf84ab4029e07f502c3806dc0366013d045f822bc223e055f019682f740f920045056d4045e01861191002b8035c008e0ce904f1803bc0f0609850936801ec1c6e07f900b8834041136094b03a2825240eca0bb704ed805f402c6080303f881e7401aa00d907ac82a6413f2127f00668037c022e035306be80df4070207fb08048149412ca0a6106c581f2411e60265062e803b4069202db017283c9c01260b390956809c404d2026303fa804f40bbe0b0d004f83fec0b6207db087d819f4199a0c8d05d58002c10ae11028132c1e0c13b6035301be814940c5e098506808219c129609490400805d404ca009f02d1849ec213e0ae08132c20040f06035303b281fc40f3a074503fa8467c1e2209070465826bc084e0c01016a80b9419f612a880bac226c0a82103e808bc030c23220057006b8011c19d209e3007781e0c130a126d003d838dc0ff2017106808226c13b6017d00b18200c13f2127f006c8037c01aa0117060383a64073e096504768040414ba101501bf819f40a2a088905dd81fec179a0bc905df805d41002026508c0802840a8e08af00ce80b24029d026582e0809ec215a05df05788168c0fe9017585df82f04177607f90401827e4053a0c5d00bf8381c17fe07f502a2839fc23010117806b80354018600d908c8849b424fe00570023805f401de0ce9003d8278c130a078306808226c1c6e07f900b88045c13b60163040183d64153200df05308362c14ae114901b480d940ff6100900ba826bc15e609c504df8270c0fea0907013280bbe053a0201054940996018600d703c1833a401aa126d06c581f2411e600d9052b8298400f60e3703fc8276c10060f5904a582524153209e304fc84644019a00df04008109c18020eeb02f280b54152605b107e180b6c05de01f10132833040b0e0cd30088847ea084f03fb030e8379404eb0a37077b405d611360949033e8467c11120bc1016a831741802080102a08168c24a5011783c1833a412d20967023f82984202a0227033e403be130a00d5006c8035c008e0ce907ac8252c129200c3002b805f402c606af093682a6413c6007b093f8037c07420d2b06bc819bc14c20a5701df81ab40d9e038d00778276c06ce0e37014c834040cca038108a4841d40d52089b08cf80d4c07ea03f301f6811fc230e065f0344819fc081611950301828cc146a06cb0369807f40d4a06d700ba820f41e02083503e7820ec047e08f3007681a44044e0125034e8109c09be08bf04868243c04ea011d008b83924154902758076823cc230e094b04a4801ec13f200df0049809d404e2033d02ef81254022d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x903048380fc40d72069d03c480474067a053907938024c0d660fa3017f804f4255a087300978197c0d220b1d02588123c0922049304cb83af40d3203e30131831ec0abe0b3308e44098e0cfe06a1036181ab40cde06d90367826141f260685034181adc09a209670332841d408161187051a81a2c0d4a122680aec1e140ef6094b039d825240eb6) (ReplayFast.packedGroup 0 0x8ec22fc121a))))
def a12 : List (Nat × Nat) := [(119,0x8003c419e08703c8124082039), (139,0xe106802e01600a20440218108018), (142,0x1c0c4001fc0fd07d83e81f00f607a03b01d40e407003781b40d606a03481980a403f81f00f107703b01cc0e407083581aa0d006783201800b805b82d41600ac0548298144098047021c10007f03e81e40ec07503901a00c805802b814409204101e00d806002d0120060018005), (149,0x3c419e09903c8124082039), (174,0x14907f03c41dc0e4068033c1800b705602a414409804382000fa07603a81c80c804101c809003000c), (177,0xfc06a032010e08403e01a00b0049023009002800c), (184,0x3c419e07902a8124082039), (186,0x1fa0e106e82b011a087), (217,0x3c419e07903a0124082039), (219,0x1c20dc06b833c132060), (301,0xa404041e20ee070833c1900b705602a414409804381c80d006402c014009203c0180090030005), (314,0x3f41f60f107683981660a2), (375,0x7c035010007d03c81d80d005802a8134088014), (531,0x10007e83d01e20e606e03681780b805a828813c09404902280f8034)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38100a580e84077e03ed02058465414ae02990718834ac1c6e00ef07ac8037c1ebe034b04108209c0576081e808ec03bc01ae00d908c88015c00f609f90023833a413c6011704a58252424fe126d006181e0c1ea2113703bf8476c0f1603a10444823cc11220bff048184754025a07930320804dc0366012900a780564023a01fb079183dac1186010f00498169c15c2017504cf8257c1302105a808ec047401ae007b009681e4c026e005707a88222401de078b0481849fc008e09e308ed82ffc0366012900a78056402b60187017280cfc19d200d908c8827e4022e113703bf8030c0f0603a108ea80ac4001605910448823cc0eb6073b006a83d6410ce126d054c8037c0f2a0e3d00be80404114a028907b583764118608dd008781e3c1e4e009901b8801c402560ebd00cc82cec03a6022100c1c3754030501d385f682fc422be092d08948182405f501998320827e420da0d2100ba8320c032f0c7b02c3405f60f26013703c181e041306017d03c780ad404d1017d84c1819041296094901b88450402560ebd077b816cc1efa0c8b01ee4047624fe0057006a8035c008e0ce909368036415320f5100be808fc00f6012d03c9804dc111200ef03c58240c13c611db05ff806cc0252014f011e80b94232209f9008b844dc0efe00c303c180e8423aa02b1032080efc0b220891047983d6412960949006f82394169e0f6b045381e0403f607950109845bc023a019700f880dc4228202d503c480ae40b460f0d093c8102a02fb00d7003d804b40f260137002b83d44111200ef03c58240c24fe004704f18476c17fe01b300948053c047a0ce9006c8464413f20117089b81dfc0186078301d08475405620891006f8066402fa0e3f04728084c1ed6025680d9c035c00f6012d03c9804dc01b2004704f1833a401aa1191002b827e4022e00c303c180e84077e11db05ff83d44226e077f04488222401de078b07ac849b41532127f03c6805f411ca01b303c780834031a011d012b406ce0bd6053b03208219c129203710287804ac1dee061701f480fcc086a040b02798494c0a0a0c3080bec01ec01ae012d03c981904018607830077803642322005704fc8011c19d209e3008b849b401be017d00d98143c23ad01b3806b801ec025a0793009b8011c13c611db05ff8015c1ea20ce9006c8464413f20117089b81dfc11220889006181e0c074200ef03c5803541eb2127f03c7806cc1186018d00fd81e54044a011c80d9c035c00f6012d03c9804dc008e09e308ed82ffc01de078b0481849fc00ae0f51044481e3c026a015100ac849b40bd6053b0320833a401b2119104fc8045c226e077f006181e0c074211d50448823cc01aa0f5904a5825241492011d03ca807ec15c60b5500c683794021e0f38808ec1e2c1206078f009a80544030e02b5064182a540239017d83c58240c13ba0acb0725810b40a1e0795071081e3c0f0202b5015d404de03a601d700f1847741606078c8096c035c008e0ce904f18036423220057003d827e4022e113703bf83d440186078301d08475401be012d00e980b2c03ae01e308ee81e3423a211f88096c035c008e0ce9006c8464400ae007b04fc8278c022e113703bf803b41296073b04a481d6c176e0b8f07a88030c0f0603a108ea803bc0f16090308ed82ffc112208f3044481dec01aa126d054c849fc025a0795031e807ec114a0137013280564169e112500498396c118608dd047081e24027a121304cf816bc1dbe097d076c80f8c154e040f05cd8111423410137803d8035c025a0795031e8011c19d200d908c88015c13f209e3008b844dc0efe00ed03c281dec1296073b04a481d6c176e0b8f07668215c1ea200c303c180e8423aa11db02c882ffc112208f3007781e2c01aa0f59093682a6424fe00df04af8294c07c60ebd076f8247c026e013d004980b6c02b201b2809ec09c4063d0137806c8278c01ae0ce9006a8464400ae007b04fc8045c0186078301d080efc24da079504af8294c07d2105500a582604131a0991089b81dfc1ea211d5047983d6412960949006f80b140bf6040901e28317c0a920543060a8473a025b00d70023833a401b21191002b801ec13f209e3008b844dc0efe00ed03c281dec1296073b04a481d6c176e0b8f07668215c1ea200c303c180e8423aa11db02c882ffc11e600ef03c5803541eb2126d054c849fc01be013704c88257c13060781008080a24027a02c5015980ae4055e040b01f183af4175a091f05d380574025a0e38809ec240c1112077f04fc805f404b6033308948084c0aca063d091481e34053a012906d9404de01ae004706748036423220057003d827e413c60117089b81dfc01da078503bd8252c0e76094903ad82edc171e0ecd042b83d440186078301d08475401de078b04818476c0b220bff0448823cc111200d507ac849b41532127f006f804f402fa025b013280b94030e0159016a844941e4e029d014b80a6c0f120fa503c6804dc0506053901348143c059202e301098156c246a11d3017fc230c222902e383c580ccc190611d9019840b260f1602250633807ec0661026983c581e3c044a011c8132c240c111204df00a884524026a026381b881e3a04b70891019b80cfc06920f2700d9c0b54052e015c80bec224405e202f300ae80b9402b202d500b8c0bfc0125015d848182224029e01510096804dc1f49013d83bf81e0c056602af015a81e3c06e21149009583aac175a015905d3809a40125012b81f1817d40815011d83c58240c0f1e0ee5009a8452402a20373058c403be01aa00d9006b8011c19d21191002b801ec13f209e3008b83d6412960949093682a64099e127f034b803340d0200df036d819c40cce00c30700805f40d5e09850077819040c8a063d032481b5c0d1a012b03c181dec0f0a073b03ad83d44226e077f08ed81e540f2603a106bc82edc0cf208f304488128408960343007682ffc0b9205d502ec82c7c23aa078f05c781b14056a0ecd03658215c02e206a703c6806cc052e029b00ae8047404b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1191002b801ec13f209e3008b8047406ce09db01c08052c074203bf01f68102c232a00ef07ac849fc1c620ee508a48263406a6038d014c83e241a560e3708978037c1206041300be80aec0766083c80bec43c405620834809bc20c41086084f048180aea025b00d500618036424da00d70023833a423220057003d827e413c60117008e80d9c13b6) (ReplayFast.packedGroup 1 0xccc1f3424b208330415820a4176a02fd062e833b4176608b500c3c04a41781017d806a8030c01b2126d006b8011c19d2))))
def a13 : List (Nat × Nat) := [(119,0x1e20cf03c8124082039), (142,0x1e209803c8124082039), (149,0x79835c1700b705a829812c036), (150,0x78833016e079024810407202f), (155,0x1fc0fc06b033810007c03b012408202f), (158,0x8003c41dc0d005801f40da02d), (174,0xe0614806401c80d406802c013c092005), (184,0x2580ac03e81ec0ea03c01800b404800c), (190,0x7882dc0f204f024810407202f), (193,0x17e0a703f819c08003f81b80bc05b028013c07c00e), (195,0x179042015409202400a0030010005), (203,0x8003841b80d005001fc0c005f), (204,0xfe07c03581a80ce06402e016a0b0056029813c09c049022811008704201f40f206802c0138092028012005002400a), (305,0x16e09804b821c0ac018), (383,0x3841bc0d806a83340c0021)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x845047281d540eea0bb7042580604105e0213006b8372c21fa083904128056413ea0819009a83b1c0a4205d50533406060eaa075703ba81ddc101607a703d482d6c1be20857076682ed417620ebb05db82d74108a08e50425827cc0366081907638060417fe059302c7817540b1607c1009a823d419c201c7041c807cc03a60841023980774091610b100e882e3c15620aad006982094194e021906b1837e412f2098b04c4831e40ffe0cef094782e74164a0eb102a783af416be0b45003783b5c07c60c1105c5407760f52077703ab83b1c101607a705ad837c410ae0ecd03aa81dd4176e084504ab8119c104a0ab100e78076e1e760b8e80e9c083c038701c305564071e0f52077703ab820641d8e084502358071c03a601db04128308412f20c7f025e839aa03b70845028881484108201d7810782ab203a707a903bb81d5c10320ec7042282ac421fa052101078309c108101c780fc82bf4194e082480d9c27cc101607a703d482d6c1be20857076681ddc0eaa075703ba82edc108a090d00aa820e402b20dcb0558808bc045a0825073e8085c041e0219057e825e408de084108f18441c119e01a704de826241882099f06b18399c129a050106934069e06ae0c5e80c0c1ea40eee0757076382114034e047304208083c21fa082504bc8119c18fe0485025e8071c096e118d05564051e0c8e075703bb81ea41d7606490422823940c7e084d03218212c0c96045b022f8118413ca05cd02e381724028e081900c0804d4105e01a702398132c10820c7f0107843f4104901a783d481ddc0eae081907638211414e204870244820e403a2046700ccc2ac41049018183d481ddc0eae0819076383fec0eaa0775040581e9c16b60df1042b83b34176a0bb1075d8211404820237002c816fc105e0905044f8084c1f5e01810420811dc10ee0d2f07da8121c12aa095904128146c133e0f7f01eb8312a00b307e7047680404113a0ccf005081f0400b203bc80a3c191c0c7e084d07fd817240ba205c703aa81d5c0eea0777040581e9c0f520b5b06f88215c1d9a0bb505d883aec0c92084504728117c08c209e500a380904046e0189088881f9c11da0101044e8333c014207c1002c83b04077901898486820bc02f3089f00adc084c1681014782e3817340c8e080b03d381ea416b60df1042b83b340eee075503ab81dd4176e063f04268190c1096064904228192c026a082f00aa820e402b20ab100a38209202b301d900ed82e3c1dd20adc80aac2434039a0cd480a3c25e4121a05c702e68192c0c921107073584634098a022d079b80764171d013584228035c1b42083900fc804b615fa011d888382092021f0d7503ea403be1032080b03d381ea416b60df1042b83b3410960845063780e440b3e0839065d80d3412ae0b8f069781214039e052a806fc1ea41d1a07c08045c0e4c01160c70806cc0a9c1aa900d786d08069c1b9500d5831d814740be200c3030340336225e01dd03c34030e083e051d0200846e423c1007182778376c03be01c702918210200af089300fc8449402f20bd704358303a008f00d7006a8036424da127f002b801ec008e078703da83e0c1caa0e37054c808fc028d0047803d827e400ae127f09368464401b200c3006a8035c008e0ce904f18045c1292094b07ac803bc023a112f04ed838dc025a074503b281fe40fee0bb70481804dc0ff600cd009a823b401be095f04b28303406ca099f05308362c077a03bf044d81f24071a007104be82714138607f500908055402b201c1089284ac41002063d0791802660c36017d030e401c613c603bf01c68362c0f920a61047681fdc0ff60135048181fe40fe2079d033e8222403320f7500c68002c02b201c1046e8043c17220b95004c82e6400e2085305b282e8420860ec504dd82db416e20b850086c0624043a01bc806fc03bc0186012d03fb8035c01b2007b0023833a42322005704fc8278c022e011d009b80334114a08ed03fd804d401aa0f59093f83b941206126d071b81fe413b6112f080a80e041dfa067d01a9822240252015300d78056c03320c0704b08339404e6089b040183dac021a00a10589816f401be0d9307b781fd402fe0800806fc01ec13f2012d0061849fc23220057006b8036424da0047067480474202a067d0444844bc01de07f704f18045c026e07fb0066838dc0ff20129006a83d641dca0efd04818276c0702035300cc8301c04e608030452804d402a6015b04768339411360f6b0086802840b7a063d05898177c050e00df052e80b94179a038d069f8403c1a8a08e1046e806bc0eca07f103ce81d140f92119f07a4801140b460ad9040080a7418a5019984f1829841b1603bf015681f22026f09db01b48145406fd00cd80968030c023a00d70023833a401aa126d006c8464400ae007b04fc8278c022e0e9906c581f2411e603bf01c68298413b607db08368260c1296094907e9803bc0fee0903071b81fe4225e0f59093f803340ff60ee5009a84524181a0365009b826bc12fa09c504df8270c0fea012100aa80564038211250958820040c7a0f23030d8109c02fb05950775404de01ae00d908c88015c00f609f90023833a413c60117008e8030c025a07db04c183a6401de00d507ac849fc1dca114901b2830340fee07fb009a849b4077e038d06c581f2414c209db08368240c1c6e07f908978252c129200df033e8467c11120f750158804a4038212b1031e816ec1efa09bd02aa814bc0b0e08e50106848bc253d012d8023849b401ae007b008e838dc13b6112f00778035401b20ce908c88015c13f209e3008b83d6424fe00c301d0834ac06ce0f89071880a6407020ee501a9845241dfa09810096829b40f8e07e1048180a2a025b00d5006b8011c19d200d908c88015c00f609f904f18045c07420a570061849b4023a036704ed80e0402960f5901df80fb40816119507188180c146600ef093f83b942292098101f980fd406a6038d014c83e241a560e3708978252c129200df0096807f4026e017d03b681d340331) (ReplayFast.packedGroup 2 0x521023583564090a048b00c08309c108201c500d9c3f24171d018183aa81d5c0eea0777040581e9c0f520b5b06f88215c1d9a0bb505d8808cc0f820bff071d81ffc19c208f502c583b1c04620ebb047282edc105e0ec904828227c1f7e0bd505c78226c01a60d6108f2821f422620ee0809ac1d5c0eee07a9075d8202c0f4e0b5b06f88215c1d9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1c784f28191c08c2045f03248115c0c86045b0325818fc109a0147009a81d5c0eee07a9075d8202c0f4e0b5b06f88215c1d9a075503ba82edc108a0159040c827dc1d8e) (ReplayFast.packedGroup 0 0xc0c060411ea0ce10069835841d62005300eec35940fcd))))
def a14 : List (Nat × Nat) := [(35,0x7881e4082039), (43,0x1980ac03e81b00c2050026810406002d012008001c005), (44,0x9703e01d00b805802b811007f03c01b8082007), (56,0x7a03701aa0c404a01840b2054), (69,0x76030416a0b0056823007a025), (76,0x2000fd07d03c41cc0dc05e02d414407c), (97,0xff07c83c41d00d705c82d4150059), (102,0xc803c81840b2048), (106,0xff07c83c41d00d705a82a00f0059), (107,0xb0038010007f030815409e020), (108,0x13405a01f40aa03c01c00d4048005), (111,0xf807402e016a0b004502140f0028), (119,0x57d07e03e01e20ed07403801a00bc05c02d415a08804281e0090034), (134,0x15606b016c0b005702a813c08c016), (135,0x7c03b01780b505802140f002c), (142,0x7c03b01b80d506802140f004c), (150,0xf807603541a008503c01840ba04c), (154,0x16008083f01f00f1077038017c0bc05c02c014008604001fc0f0041), (155,0x3841ae0b804c822010e018), (163,0x4041e20ef06082180f0041), (170,0xb0038010007d0308154092020), (172,0x2c915f41aa0b8051028012408a04281840b2049), (173,0x29c0ce03f81b80c2050027812401c007), (188,0x14e06701fc0dc061028013c092007), (190,0x3f41ea0f1076839816a0a2), (192,0xad016109403e01e20e906a832418e0c105f02a011408603c01a00c20410148064014007), (196,0x14e07c03380fe0780370184092007), (204,0x2c00f8070033010007d03c01840b0020), (211,0x3701aa0bc0500274118085), (217,0x2c915f41aa0c905c028010a018), (225,0xb0038010006102f01700ae055), (227,0x8083c41aa0c104301e00b2041), (233,0xb0038010007f03081700ae055), (235,0xb0038010007f03081700b0057), (237,0x2c915f41ae0b80500250110018), (238,0x3e01e20cf05f02980f002e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xecd05da82ec4041e00290918820bc0312001d013f80614050606ef000d81ba415d60fb30015c2ff422a9002984fa82ffc0eea0777040581e9c0f520b5b06f88215c1d9a0bb503ab81d5419da090d0425807cc046e0321047282edc0fce0059047680a3c1ce60bd502f081f54112a05ab0076832d4189a0eef001183982003b020f04fa80734109601f304178062404f20df702f081f540b5600ed06e180c44061e07ef019280644069a0f3b00df4006613ca064702308117c0c92045703218116c0c96063f04268051c026a0245011e809040eae077703d483aec10ca075503ba8202c0f4e0b5b06f88215c1d9a0bb505d88211411ca0bb700e3806041032090d067680064171e0ee901a780e041e7608410107804fc19f2002900de806e402a60193049f80b04057e1287049181ffc165e001d047a800ac17aa0bcf00268014c0fce0d6504178062404fe018505fc801fe02d211628015c1d540eae077503bb8202c0f4e07a905ad837c410ae0ecd05da82ec410320841009f82134114e089d044f81f9c105e03d904f980ea41d6e0c38800ec2ffc0eaa075703ba81ddc101607a703d482d6c1be20857076682ed4176207c1053082c8c07460e1d03f34006613ca064702308117c0c92045703218116c0c96063f04268051c026a032103ab81ddc0f520ebb042582114003a00190036823cc01da002b006581fbc06b60e8f01c480fdc104a05ef05a5401b60c8e07a903bb81d5c1d8207d507a580e140baa0cfe8015c00640c8e07a903bb81d5c003a0ec100c082064038e09e502308117c0c92045703218116c0c96063f04268051c026a023d011d81d540eea080b03d382d6c1be20857076682ed41762084504728212c01da0d4306f5804040ffe07e7061682c8c18f20bff06f6400660c8e07a903bb81d5c003a0ec103ba8202c0f4e0b5b06f88215c1d9a0bb503aa8060410320ced032482114121a01c704f28118408be045703218116c0c96063f04268051c026a023d011882ec41d7608e5047a81c2c01a606e1001a800cc241606dd043c8006410fe035f042082f540ffe015100a98226c00da128706a88347c071e03b503ea81024113205f502fe820941d7a09f502cb81782003b064703ba81ddc101607a703d482d6c1be20857076682ed40eae075500c08206419da0649042282434038e09e502308117c08ae0643022d8192c0c7e084d00a3804d4047a02330118808ec17620ebb047282edc109607c1047a8034c0056003500198482c10fa0879000c8004c10fe001d01af8018400ce0bd500a982ffc0492024d01298234c240e1287003f8082c1dde00fb00718046200ff08d3032381f0401a608f504f28118408be0649022b8190c08b6064b031f82134028e0135011b80904068e0321011d81d5c0eee07a9075d82194108a007f0085844440bc2082f04fa8061402d208248085c190c0c8e084b03d38202c0eee075503ab81dd4176e063f042682d6c1be2085703d48234c1cb2089b03ff821040f8200d3047a8279408c2045f03248115c08b6064b00a3804d4068e0321075d82114043a0d5104c7807fc168a040d01d4817fc0bea032d05998042c01f603db08f182894062205a1075e408761422021981cc80e5423bd007f842581e9c1016077703aa81d5c0eea0bb7042682d6c1be2085703d4839640ffe0841047281f9c18ea0101074b82ccc00fe0119073d83d34043101ff83218191c109607a7040581ddc0eaa075703ba82edc0c7e084d05ad837c410ae07a90469839640ffe084104f28118408be0649022b8116c0c960147009a80d1c0642023b075d82194108a08e500ff804041d2e0b33038c804641cf6021980718478c062d01ff842581dd41016075503d481e9c07b603d90512827c403fe059f01e483b8c241a07ee80ffc1f5400a3007f08cd400ae0c8e07c10069823d40eea0777040581e9c0f520b5b06f88215c1d9a0bb503ab81d5403020819067681924108a090d00e38279408c2045f022b8190c08b6064b031f82134028e01350122808f404660239011d82ec41d7608e5042581bcc069e002b028980dec1082020f009f833e4003601b900a982ffc00a202c1016184a1c081a040900298019c179e06df0453822741aa60f4703f380f6c0bc2097705128059e0dc600f184f88466a005706ed032381d5c0eee07a9075d80d3c0de60ee903e081dd4101607a705ad837c410ae0ecd05da81d5403020819067681924108a090d00e38279408c2045f022b8190c08b6064b031f82134028e01350122808f404660241011c808ec176208e50425834f40056005107df82104041e013f067c806f402a60bff0124809340dd61287027a813c403fe06f5005d81bc40bc209f504f982094105e016707b8402ee0642030f018b8042c01e20e9f056d401460f8200d3047a81ffc01fa0051008c802ec00ce00e9037281b7c07fe07ee80c0c071c13ca064702308117c0c92045703218116c0c96063f04268051c026a075503ab81dd40eee080b03d381ea416b60df1042b83b34176a0bb1075d82edc108a01b300ef80864043a06e7028f80602043b07c1047a81dd40eee080b03d381ea416b60df1042b83b34176a075703aa8337c1d8e09f70119808c411ca00350019821f410f2001b01af8358400ce084108fb824340dee0bd5044d83b8204330647022f81d5c0eee07a9075d811840eaa077505db8202c0f4e0b5b06f88215c1d9a01b300ef82ed419be09f700e3827940c92045703218116c0c96063f04268051c026a0231011d82ec4108a08e50425807c40e0a06e108e0800d4041b001b0420407c60b2607a903bb81d5c1d8e08e5067e82cfc01be038503f781f541ffe00e9047981ffc1a86039d00f1c04040fcd01df83d481ddc0eae0ec700658034c0fde07c101c4833f203030461022f8191c0eee075503ab81dd4176e080b03d381ea416b60df1042b83b341d7601b3023583b1c13ee09e503248115c0c86045b0325818fc109a0147009a808cc176a0bb1042283564090a048b03e082ffc0301) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90d0425807cc04820321047282edc105e01890109809e41bee05e103ea816ac11e600ed06e182f54062207ef044a80c9c1cb2034d074f83cea0037064703ab81ddc0f520ebb0412825e400320839009382ffc0c92084500e68243413ca0461022f8115c0c86045b0325818fc109a0147009a809140482032103aa81dd4101607a705ad837c410ae) (ReplayFast.packedGroup 0 0xec1d5419da))))
def a15 : List (Nat × Nat) := [(12,0x4041e20d506082180f0041), (13,0x4041e20c104c822010c078034815c098049023011408200e), (14,0x6ee2b405841f80f807883b81d00d7068033819a0b80580288140099049022811008504001fc0f006102a8124084041011004801c007), (21,0x19407203501980c805a026012c084022), (40,0x3a81740ac05580b404a00d), (54,0x2020f106082f01700a904281e0058028), (63,0xa203100c8054025811401a004), (93,0xb083f018208003f81f40e806c03301900bc05c021010404402000c8048014007), (120,0xea05982b015602a), (179,0x7503041660ac0558264082019), (239,0xf8078832417008503c0104072019), (241,0x1f00ae03f81e008203f), (248,0xa003e01e20c905c02c015208504001fc0fa0780308104070028), (262,0x1f00d603c006402e007), (268,0x1c80a80528214052025), (270,0x1da0a80528214052025)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19041c807cc0036088b04b783ba412da094d04a782064171e07c100e68034c1bce0c97001a81fbc197603f700098283405520e5907408043a0037064303238212c0c920845000c820e403e609e502308117c08ae045b0325818fc109a0147009a80914046e0233011880c840476075503ab81dd40eee080b03d381ea416b60df1042b83b34176a0bb1075d82394176e001b04fb80164114e002103f3823b40202005300438046403be0b8f001281f04009a0ccf00648030418ea07ef03ff803bc1886034d0871807440702084101b68083c1cc2006d018880c3c064a0e5900dd806541cad006d804083a1c00cb0bff00324009613ca0647022f819240c86045b032581d5c0eee07a9075d8118408ae063f04268051c026a0321011880064003600530043800840fce01010476827dc1072023b04228164c004a006d038581c240bc100878425803b401d200ef03f7401b6109601f3040581e9c0f520b5b06f88215c1d9a08e503bb81d540eae077505db804641b86030f00ef81fbc055210b905c7400960b2609f7032380064107209e502308117c0c92045703218116c0c96063f04268051c026a0321011d81d5c0eee07a9075d8212c108a01f100368037c0049005384fb8191c0032083904f28118408be0649022b8190c08b6064b031f82134028e01350190808ec0eaa075703ba81ddc101607a703d482d6c1be20857076682ed417620ebb05db8212c108a0cdf044182e3c0f8201f108598164c00da0025808881fbc00470e8706e140086003609f7032381d540eae077503bb8202c0f4e07a905ad837c410ae0ecd05da82ec41d760bb7022f8279400420cdf044182e3c0f820b3f085e80e741f5a0cfc8010c191c0c7e084d03248211413ca0461022f8190c08b6064b03ab81ddc0f520ebb022b8051c026a0321000c820e4003609f7002c8262c105e021304828261c131a08a70425807cc0eaa0775040581e9c16b60df1042b83b34176a0bb1047282edc024e0825009c823cc01da0bd5044a8023400a6027102cb8167419660cb5018880c3c189a0fb7077780bcc054a0ba5008182f7c17520021001180094175e07ff09488210200a703210425803b4011a089504798209408ce09f70422820e403e60233040581e9c0f520b5b06f88215c1d9a08e503bb81d540eae077505db8329c19de0c4702a7826b41382114f094680e64071207c10029832d4189a0eef008182f7c1d3e002501c082e3a00a70e87004382ffc00ca004d00298428401230a2b08cd40236104a046704fb8212c108a083900f981ea40fde0dc302d5802341d0e00910653833bc0b260cc702a782704228d0139832381d5c0eee07a9075d8006c13ca045f03248190c08b6064b00a38118408ae063f0426804d4003208450190820e413ee00590453826341316082f04828049c104a04670119808c40faa00ef02d481fbc1e9603cd01e7833bc188e07c101e08450c0e3e08f500648178417fe0c9c8093c27dc10720233011880c84108a08e504258042c0faa00ef03f7803a41b86026f0130832141e9605e101ca81f0417fe08f506d7403be0faa0839042582114021e05ad02ea803bc024300e906e1403be0722059f04fb820e4101607a703d482d6c1be2085707668211411ca077703aa81d5c0eea0bb70425832ec01de035d01a680734171e01df00194042e11e60d4e802cc212c18fe0c8904cf820940faa095104a9809b401da0b4b06e180aa407ee07ee800dc191c0032083904f28118408be0649022b8190c08b6064b031f82134028e0135011e81d540eae077503bb8202c0f4e07a905ad837c410ae0ecd05da82ec41d760845040c833b4039a001b044e8227c10f607e7041784b042542001d84bc820920037064703248211400320839040c807340eea0777040581e9c0f520b5b06f88215c1d9a0bb503ab81d5419da090d03218212c03e609e502308117c08ae045b0325818fc109a0147009a808f4046e0231019082ec41d7608e505db805a4003609f3095081f9c021608ed05c78304417aa0e6f03f78007417fe05d500a88043c11020895063a839641cd9001d83bb81d540eae077505db8202c0f4e07a905ad837c410ae0ecd05c781f9c176a081906768016401be027b006981784006a001d043f802ee25820824800dc191c0c920845000c820e4103201cd03ba81ddc101607a703d482d6c1be20857076682ed40eae07550676824340c86084b00f98279408c2045f022b8116c0c96063f04268051c026a023d0120808c417620ebb047282edc105e01890109838bc1bda0139013c80a0c0242012705ff8006c104a0b8f0608827d40fde05e1006f816ac01a600bb00cd800ca02d3089b04bb82f54027f08f303ea4042e0c8e075503ab81dd40eee080b03d381ea416b60df1042b83b34176a0bb1040c8006c0272082f04f9804fc10820881043f81924108a0019041c8073419da090d03218212c03e609e502308117c08ae045b0325818fc109a0147009a808f4046e0321075d82394176e07e70476804041cc20bd50050831d41136010b05ff81754029e11710943820941eee0cef02a78232c13820e59079d839b40dc60c7c8085c09ec11da077503bb8202c0f4e07a905ad837c410ae0ecd05da81d5c0eaa08190676820e406420bb7042581784003a08250941809bc112e07d5072c8167c0622129300748032e0fde002981a684a32003b0b5b06f88215c0eee075503ab81dd4176e084b040581ea40f4e0e7302d581f5401da0cb5044a831341ddd001b832381924108a0019041c82064039a077503bb8202c0f4e07a905ad837c410ae0ecd05da81d5c0eaa0ced04868190c109601f304f28118408be0457022d8192c0c7e084d00a3804d4047a0237019082ec41d7608e505ba82edc02a20153096082ffc250e01270412827d412f2001b0420800742542128f03f38016411da0281014780a141ce60bd502f081f54112a05ab02ce832d41f6e0cb307dc4007613ea077503bb8202c0f4e07a905ad837c410ae0ecd05da81d5c0039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90900fc82ce404da087506074013617fe0593002f40096121a0e0f011640086039e01d900e28078410720a6304204006e01f600e306a14006604260d6304174004e0c8e077503bb8202c0f4e07a905ad837c410ae0ecd05da81924108a08e503aa81d5c176e063f04268190c1096064b022d8115c08be046104f283aec17620147009a80c840462) (ReplayFast.packedGroup 1 0x3061aee114d0296402361306098503f38021e0512082e8040c084c041e082f0420801b613e60d6c802cc1ffc1d1204088029c1f54104a))))
def a16 : List (Nat × Nat) := [(9,0x2020f106082180f0041), (12,0xf8077034018c08e03f81e00c205f), (13,0xa001fc0fa06102080ec070030), (14,0xf804682140f004c), (16,0xf8066832411008703c01840b2019), (17,0x2f80fc07883b81d00d005802000fa06102a80f006a02d), (18,0x16007c038010006102e0124040019), (20,0x1880b50568264110085), (38,0x12807883a419203801800a4048008), (41,0x5302580f806602b00fa07803080f0060005), (44,0xf805f02e014c09603f81e00ee036), (50,0x12807883a41500300148098048008), (54,0xf1077035c19e08e04381fc0c205f), (64,0xf807883b811c08703f81e00c205f), (67,0x1f00ce03f81e00de02f), (70,0x1f008f04381fc0f006f), (72,0xcb05d02b015602a), (93,0x2900f806603200f005802a812408c008), (96,0x7c03801b20d406782dc14c096047022010e058), (101,0x7c031015a09904402140f0034), (133,0xb0814009a041016808001c008), (144,0x17c07e02000fa06c0308154082035), (159,0xf805601e0082031)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27b01308242c02de0f8d0244820dc02660201000680674036211ea80b7c242c04c20893009281c94049e016f00c0c0a5422e9016d824f837dc0e5604888087c1efc0b26075103a981dc40ee6080903d181e9416f60ecd05da8216c1762047507638224c130a09f3042482794021e011302b7835a40ffa015f00bb81f4c0222016d0477837da02ef07bf03d281d4c0ee608e9007a81f940fda041b07e9405b6118209e500888054411de016981378178202bf01250099834ba02a30849015b81efc0222011903f6802dc017e02d101a480b9c1666011b8183805aa0233041b05404044e185e08488087c044c1c1a077103b9820240f4607a505bd83b34176a075103a982724139609cd02318452407620423020d81ff40f2207ed005b8349200ef064903a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb10416811d413e6098502688135419e20ec703218211c1c1a002f031f821240c96064704f28221c00ee08bd047b823c411ea08eb03e981f940222108d057b810fc0ada09c904e581ff412fe010f01ec820fc08c6011b0876834dc17fe103b016c8018c007e087103f683f5c083a0790803bc221c0c92075103a981dc40ee6080903d181e9416f60ecd05da8216c1762082d023a827cc130a04d1026a833c41d8e064304238383410ca002f031f821240c96064704f2801dc024e056d0088804e401c6059306b481ff402320f8d07c2820dc0f22029d01008373c1c81011982c981c3c0e1a0711008c404e60f4a077303a983b1c009611328088c1d4c0ee600bd03f24038e13ca06490416827cc10ca07a503b981d4c1d8e075103b8820240f460b7b076682ed410b60bb1023a8044401c609850268815b4110e0cf100178190c108e064b031f8191c02720ac7022a8051a02230bff0128837dc02210147842482af415be0134809cc038c0f4a077303a983b1c109209e508758443c137a0111055e80adc15be07fd0552804d202230bff012a80944208201110697404d610920abd055d80adc232a029f03fe81fb4082a0b368093c1e940ee6075307638212413ca083f015a830ac139209cb04e68443c22920fe500878046c157a0bff012a809442082011102444046e13ca03b701dc8118c0e0e070b008cc48e40bc1010f84f2849fc01ba0462803bc19240ea2075303b881dcc101207a303d282dec1d9a0bb5042d82ec4105a047504f98261409a204d5067883b1c176e06430423818fc109209e503e9829e401ce0fb705be801dc107e0c2b04d482724133e04ab0835401de0c9207d3001e8221c0ea2075303b881dcc101207a303d282dec1d9a0bb5042d82ec4105a047504f98261409a204d507638224c005e06430423818fc1092064b0323827940ade003b0071801dc021e011903fe844cc1ad20066808cc221c0f4a077303a983b1c0ea20771040481e8c16f60ecd05da8216c1762086504f98352400960f8d0697801a4106e049f07c38094402230a0f02f04043e105a047504c28134409aa0cf103d281dcc0ea60ec703f2842340ffa0ea101ec84534186e03dd07be81154160e04fb08cd82bcc159a00fd83898451200ef07d3042480cd405b2009d072e8480c127202f30039801dc065607e50074c110407b500e383d281dcc0ea60ec700628036c01c607fc801dc1f4c007a07a503b981d4c1d8e075103b8820240f460b7b076682ed410b60bb105ff800ec05b2009d081d839740ffa0ccb03f2801cc240600db0071c307c0f21003b82c982ffc007a088703d281dcc0ea60ec703a881dc4101207a305bd83b34176a085b05d8830f4009a00c50899400be0c92082d04f981dc40ee6080903d181e9416f60ecd05da81d440ea60bb703218211c0c7e084903258191c2312112f040b81e441d8e0cdf00ea800ec039601e5041b820fc184e0acd0235811b42176046505ff8164c0b920ebb08cb8224c0f7e0ce304c2815bc0ace056d07348038c005e07e5084681ff4017a07d3001e809b41d4e0a79007382c6c056e0335016c805dc05a6030d0181805b401bf032d00af8041c1ddd00bd84f283064158e11e68027c1f4c0063003d059c400be0c92075303b981e9423120817089781e4403aa083707638072c107e01e50613811ac1d76098505668164c0f7e1197085d8224c17fe046902368435c08e6003b03b8820240f460b7b076682ed40ea20cdf04f982edc0c860847031f821240c96064704758037c009e0d61019a80b64017a00fb03f6803f415a200e903fe80414056e0ea9000a80cb405a60031001780c041cb20103846582f6a01fb064903b881dcc101207a303d282dec1d9a0bb503a981d4419be119703df823ac01f602d9019a8190c108e063f04248192c0c8e0e0d007481ff4020a02b70874403a60c9207ed03a981dcc0f4a0ebb04b281efc1d8e09e5020a803a4154a0403022a843ac21920ae6807dc000c219900e983df8465c0ee20773040481e8c0f4a0b7b076682ed40ea60751066f8118c158e00e9088282f1c0fda0c2305a1403a60f4a0003000381fb41be603e1075e828ac144e0a448071c1924225e079100e5820fc105a09f303d281dcc0ea61189040b83b1c03ca0acd02e480754106e0c27023583aec130a0e690671815b40ace056f02c981efc232e10bb044982ffc08d2046d086b811cc00760771040481e8c16f60ecd05da81d4419be06430423818fc1092064b03238118408be0457022d8238c226a08f503f68038c020200df00278358402360119007681f4c21d609bd00748472c07c211a5002182914178e0a27017b833ac01df000706f9403a60fa607bf002781fb4232e1189040b844bc0f2201e503d281dcc0ea60ec700e5820fc21ae01d5041b800ec198a07fd08d880adc008611b28071c164c0f7e08f503c88238c17fe077103b9820240f4607a505bd83b34176a075303a88337c105a084903f2846b41aca03a701d581ff41ac200fd015b80cd405b210e9008c4037e130a07bf03d281dcc0ea60ec706bb845340ffa0adf06434034e13e60d628064c42340fcd) (ReplayFast.packedGroup 3 0xc2c47140bc1016f813d805ba02db075103a981dc40ee6080903d181e9416f60ecd05da8216c1762047507638219403110151808781efc0b26075103a981dc40ee6080903d181e9416f60ecd05da8216c1762047507638261413e6084904f2804640fda00b700b6805440bc2018503f28044413960efc80a8c27cc0f4a077303a983b1c0ea20771040481e8c16f60ecd05da8216c1762047503df8164c02da011903f68039401ee089304c282194176e084901378288c0b3e0ecf0777823340456011306b48057c0ffa01510483806261f1a048907c3820da030b075103a981dc40ee6080903d181e9416f60ecd05da8216c1762047507638224c13e6))
def a17 : List (Nat × Nat) := [(23,0x4041e20c103c81800b204e), (24,0x12c05601f409a03c01800b4052005), (29,0x38183e01e20e9070035c1920c1056023810007f03e81e40c005801800a4018005), (39,0x2580e005601f40c004d01e00c0052005), (59,0x8083c41dc0c906081e40c004e02680f4052005), (94,0xf107703681a00c105782b413c092047022811002e), (100,0x3e01dc0c105b821c0f002e), (105,0x7883b819e0c604701fc0c205f), (111,0xddc57d0bf03f81960a204001fc0f407602f013409604201d00dc04401c), (113,0x4041e20ee06b83241820ad05401e40c004e01800a404c005), (116,0x7703041600af055023807e02e), (119,0x1e60d505e02ec1700b501a006402a005), (125,0x5402100d004401c00d406002900c8030010005), (126,0x7503681980cb06482ac09202b), (129,0x4a40b803c010007402800c), (135,0x7f03e01e20ee070037c1b40cf064830410007d03c81800b004d01e80c4050005), (136,0x7883b81c00da068030415a09e04702200c002e), (137,0x3f81c00df06d035813c060), (140,0x3a01820b505682a4110028), (141,0x2980cc03e81ec0d8050026811007a00c), (147,0xfe07c03c41dc0e006f83681ac0d0065832418c0c105e02b411c08704202000f206002c00c0052008), (154,0x3f81f00e006082f81760a804b02000fa07903401800b003801800a404c008), (156,0xe006b832411c08703000bc052027), (163,0x3f81f00e006082f81760a804382000fa07903401800b003801800a404c008), (168,0xfe07c03c41dc0e006f836819e0cb064830415a08003e81e40c005802680f4050005), (175,0x74035c1a00c9044013408a005), (180,0xf107703a01a00b003e81c00da04d), (182,0x3a01c80e0068033c1980c90300134090005), (183,0xf1066032c19207f03e81e40e204d02480c005e005), (187,0x1d00e0060821c0fa06001e80c405a028), (192,0xa681fc0fa07103701a009a030), (194,0x7e03c41dc0e807203401980cb05802b00e006c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83f023c805b40ffa0e4d0082806ec048e024b00de8054c22ba01c501a480cbc05e202f305fd40716049602470424804140f4a077303a981efc1d82080903d1839041d4a029f018182fec0fda032f020d82a04066e0d3f03e980e3411d201bf803983972037b033f017280cbc06060e4080ddc3464029d01b1812a8036c1ba2014e8072c1f94102e012504448241c11260865042d820b40ee20773040481e8c0f4a0b7b076682ed41092075103a980adc056a07fd041f8039402da07bf04758095401b600fb00a781fb402ae005f0922847a40353004304bf831c202db0bb1023c83b041ad100e583a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb1041682124056a083f023c80acc055e0817009282224120e0893042380394106e029d010083264035e01b105788054c02d6024b08ae8042604b20bfa8072c1d440ea6077103b9820240f4607a505bd83b34176a085b05d882124056a083f023c80adc0ffa0adf015984654055e08170423838341ace056700b683af409b6050b0289803940fda0415089d84a4401ef09ef089c40396024a088904838224c10ca085b03b981d440ea6077105db820240f460b7b03d2803dc01ca00030068804241f6e004905be82ef4178611270019805ac11b6019180f783bba02db083f040b804941112089304328216c02da019103f6803d40006010903e980e5c070e0bc103df80954147101918483817b4227a107d03e980e6c071607bf012a8036c2401016d83a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb1041f811e4102e088904328445c14260109003b8139409d6050a8084c1d440ea6077103b9820240f4607a505bd83b34176a0bb1023c8261401ea00b7006881f4c079a099506b4835dc0f7e03af04758095415750077865681fb2001b064903218211c1c1a075103a981dc40ee6080903d181e9416f60ecd05da8216c1762002f0416827cc0c7e084903258191c08ea007702e3817241ff605bf02db816c40fca01090087800340322016d015a820fc032b05110908804cc1fa1016d842480644024a090703f28224c1c1a075103a981dc40ee6080903d181e9416f60ecd05da8216c1762086500b6806a40ffa018500ca823ac04aa00db06da83af4235e02d9023481fb4227a05ed08e6848f203530105072080d2405ce10f50197406561112075103a981dc40ee6080903d181e9416f60ecd05da8216c1762086500c2809541b6a11af03f68179c082a03e301fe80fec1846036105e0405b6120e0849018680c0c0616016b01a080b9c065e010503fe8061404aa00db058b404ce109202b508ca82b7c107e00bf826d83fe2001b084907fd81d440ea6077103b9820240f4607a505bd83b34176a085b05d882edc0f22000d028f8425c1e4a07ed03fe803dc016e00e5015b80414017e02d101a4831dc1a1611030777820fc04560ff08006c1e4413b207a503b981d4c1d8e0e0d03a881dc4101207a305bd83b34176a085b05d8820dc053a02010099812340a32083f015a802c410e2000d03f6810742032096501b3841dc0ffa0db5016c8352201630837010080a74024a088904498219402fe0a93070380ba404aa02d103df802c41f62038d03f6404ce106e0791009281e940ee60753076381d440ee2080903d182dec1d9a0bb5042d82ec410ca048307c383fd414260a1703fe80654056e0a93012a8066a021f075103a981dc40ee6080903d181e9416f60ecd05da8216c176204750763827cc1f1a04870244805b4106e013305098285c021e0791028c820fc032a017f0174834d403370fb103df406560022000d03f68064e083a03f68087c20dc0402029d044981d440ea6077103b9820240f4607a505bd83b34176a085b05d88219413ca0cdf064c8001405d20e07072081ff4030a121b001f834d40fa603cd03f6820fc12f60cad07c282a8a021306490416801dc0b7e07e502e48171c0ea2075303b881dcc101207a303d282dec1d9a0bb5042d82ec408ea0ec703218211c1c1a09850017827cc0c96063f032382794021e04d7008483e34090e0489041b812b4053a020104cf83a441186079107d08337c19320005027d806a400661149006d8393402df03a103df40426108e084903d281d4c0ee609e500848484408ca04ad00c883a440f210109839481c740fca084907fd81e940ee6075307638211c1c1a075103b8820240f460b7b076682ed410b60bb105db8279402de0837014e808040322079104ec81464221e083f03e9829e4056a009b007a838b40fda0e59020e8042408c60329080f80d241a6a018480c8c20dc0402029d03a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb1064c80ba41c8207fd00c28062604aa0c5480b7c22240fca084907fd81d440ea6077103b9820240f4607a505bd83b34176a085b05d8827941dda051f041f81e44056a018900c2823ac0e1e0255006d8315c02de02d9001e8010c152e124480c4c2124107e02b503fe8041418ee0345090b83934029b014d06d5406160f7e04170849405be11d6070f012a8036c2009010f832481d440ea6077103b9820240f4607a505bd83b34176a085b05d8820b408ea0ec704498261410ca002f04f98190c108e063f04248192c0c8e09e50247812ac093e099f074881224091a08c305638115408ba0791044480494021e08eb03878095401b600fb08148051c0fda07fd089980f84107e052b057380ad4008610048087c22240f2207a503b981d4c1d8e075103b8820240f460b7b076682ed410b60bb1043281efc21261077067f81ff41c9a0c05037c80414021e08370776820fc02a30e15000f82c02021f012504448224c10ca029d010081c9c000a0e06803bc19240ea2075303b881dcc101207a303d282dec1d9a0bb5042d82ec4105a0475076382614005e09f303218211c0c7e084903258191c13ca0cf1026a8134400ee07bf02c98043c02a207d3004d803d40fda041b07e982a640fca016f024f839d40912072b02f0405be13e6084700b6805bc0309) (ReplayFast.packedGroup 2 0x3bd014f8072e083607ec80e3c0414191a0c7701978440c060608df000083f32038b03a1056b400de0f4a077303a981efc1d82075103b8820240f460b7b076682ed410b60bb105db821240ffa0e4d000f831dc1d52110308a480ef411be000101bc800da037b081700d881efc0ea2075303b881dcc101207a303d282dec1d9a0bb505d8820b41092))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbb10017820b4176e06430423818fc1092064b0323827940b8e05c907fd816fc0b6e05b103f280394036207bf0760806f4038a07fd07268007c038e033b01a483aa41c82) (ReplayFast.packedGroup 0 0x1f840481e8c0f4a0b7b076682ed410b6))))
def a18 : List (Nat × Nat) := [(6,0x2020f106483040f2060027013407a005), (15,0x2020f107783801900c104902280f2060028013809a04902200f40320120060028010005), (27,0x5f826c11807f03e01de0e8070031816c0b004702000ec06002c015c07402f0140064010005), (59,0x7a03801780b705202500c0034), (88,0x1f00e8070035018209904402000fa07903b01800b004d02480f4028005), (95,0xf607983601ae0d5064825810e056), (123,0x3f81f80fb06d02fc0fe07d), (132,0x14703e81c80da0660320134084022), (135,0x3e01e20ec074038019e0cc064830417808003f81f40f206002c0134090005), (153,0x1fc0f307003601aa0c904381e40ee060), (166,0x1fc0f806482000fe07903b01b80bc058024811c07c038), (168,0x5b02600f205802b80f80700370130080032008), (182,0xad00d706782dc1520a20490228014006), (183,0x1c00b7053821c0c0028), (194,0x7883801920c105b821c0c0028), (196,0x17807c02000fa07902a8124052019), (200,0x1bb8afa0a203e817409a04201d008803c01c), (201,0x7a03041780b50520264128034), (202,0xfe07503a01cc0e006b83541a00c9063028812408a04381e40ee060), (205,0x7403801820a404c82200c0028), (212,0x1d80cd06082d41600ad01600a404a005), (216,0x7c03200fa07903b01600a004902200a4032008), (221,0xf806402000fe07903401600a004902200dc032008), (223,0x12c05601f40d603001780b404800c), (226,0x74030416e0b0054822010e028), (229,0x1c00c105c82a40c0034)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75103a981dc40ee6080903d181e9416f60ecd05da8216c1762098504f982edc0c7e084904f283ba413b20e9108878226c0fa60a7900768039c01ea0fb703f682df4083a046308cc805ec002e025501278091c049607bf00a982b541fa60cff00bb829841532124303fe81f94071a0055072f817840b620bab0039c01cc1d5a00ad072e4005e02f60649031f821240ea2075303b881dcc101207a303d282dec1d9a0bb5042d82ec4001a08230774820b4130a09e5004f827640c860847088781f4c01da0e0d007a81fb4083a046300588039c14f2009b040b800bc176e064b0323801f4106e0e9d041f8440c002e0c1b062b8054c0ff90017841f821242332075103a981dc40ee6080903d181e9416f60ecd05da8216c1762082d04f982edc069202eb019480cb41ff60e5900518005c08fe01b880bdc19240c7e084903a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb100068208c1dd2082d04c282794013e09d903218211c221e07d300768383401ea07ed020e8118c016211990073829e4013608170017827cc176e064b032382ffc0baa05c90051811fc08f2047d041f8440c02e6083701a8805ec069202eb0196806e4002e0e5880bdc276413ca07ed020e8118c0fa607a503a981dcc1dd2082d04f98306c05aa0c5703fe80a840f7e0e23021c82a9424ba03fb03f2832fc23de11f3081c405ce02520c5d0072c0b94255900a3842484664083a07a503a981dcc1dd2082d03a881dc4101207a305bd83b34176a085b05d88261419e204d10552827340ffa0113060d83a6c0ade0349041b80cb4053a0129000280c1c1525009b83248205c001a082303218211c1c1a082d03a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb104c2800bc13e60bb7031f821240c96064704f281e441dd209d9004f8443c0fa60a7900768039c01ea07ed020e8118c2332009b041b80a7402520f3301a9802c401460bff02e480b54152603490172807b4060e12ad077780cb408fe022b0268402c6105a098503a981dcc056e02b503fe820fc1b060aa48051c19240c7e075103a981dc40ee6080903d181e9416f60ecd05da8216c17620643042383834001a082303c883ba4105a098504f28027c13b2110f053c81f4c01ce00f5007681fb4083a0463004d820dc102e001f003e4026e1092119903c881fb4083a09d903d281d4c0ee60ee904168261413e6075103b882edc101207a305bd83c941d3a03510561820fc0c5e096708818492c14fa0df304f5816dc0b620ebd02f680fea00fb063f03248212413b20643042380034104607a503a981dcc1dd2082d03a881dc4101207a305bd83b34176a085b05d882614221e07d300768383413ca00f503f68107408c61199053c82edc01ce0fb705be8026c13e60e91040b82224005e064b032380a74025202d501a480b7405ca014f095682304115e090f023f8397c0bc2111107fd81f94065e00a1005180bc405e6092f003e83e94005b091d05f14007e0c7e0649042481e4413b20643042380034104607a503a981dcc1dd2082d03a881dc4101207a305bd83b34176a085b05d882614221e07d300768383413ca00f503f68107408c6119904f983a44113608890432800bc0c960255012781efc248603bd067f8397c1e1e0d9d01c681784106e035307fd80a7402520e0705dd80c1c065d000d832481d440ea6077103b9820240f4607a505bd83b34176a085b05d882194005e082d04f98190c108e063f04248192c0c8e09e500068205c003e079107748276401ca00110016809540f7e0fed021181fb414c20965056180e0406a600b08016c1d4c105a09f304f281e940ea2077103b9820240f460b7b076682ed410b60bb104c281e441d2209d9040b8049411120907070682124029e033f0172805ec18c202d5058b800b40fda0303003d810841ff6016b8231805062332032e8008c1e4413b207a503a981dcc1dd20817009282224120e075103b8820240f460b7b076682ed410b60bb1015b82b7c0ffa0f25020c8054c106e0381012a80a7404020011090c403960c9207530416827cc13ca07a503a881dc40ee6080903d182dec1d9a0bb5042d82ec4130a001f03c883a4413b20ee900068205c024a08890483800bc0c860847031f821240c96064705ff81724029e01af0172805ec005a02b7056f81ff41e4a0419041b80e040022017e8016c1e940ea6077303c883ba4120e082d03a881dc4101207a305bd83b34176a085b05d88261418c202d5058b81fb4053a030d018581084106e0f810561812ac12ce04d4800fc1924001a0817009282224120e0893041681d440ea6077103b9820240f4607a505bd83b34176a085b05d88261410ca002f04f982edc0c860847031f821240c96064704f28007c01ca016b03df8054c1d82016d01d08105c17fe083f01df8053c056a02e500bd8070418b20c61058b80c34061607ed07c0805cc0706038d024981f4c14f20bcd026a8039c2206002d00a0806e202d70817009282224120e0893041681d440ea6077103b9820240f4607a505bd83b34176a085b05d88261404aa00db00d88053c056a02e500bd820fc059e0e69018680c2c1f02016180b0805ca02a707a503a981dcc0f7e0ec100e240396003e064900068205c024a088904838224c0ea2075303b881dcc101207a303d282dec1d9a0bb5042d82ec4005e082d04f98190c108e063f04248192c0c8e09e503fe83934056e01bb00d882ffc049e0247012581efc0bc200e500a981f941fa6039f022983f8202a7064903218211c04de063f042480adc102e0907041682614005e09f303258191c020a01bd016880b9405ce0153023f813441cea016b018382ccc0ade0229041f406f60f4a077303a981efc1d82075103b882edc108e0849040481e8c053e0297018181fb4065e041b054080a040fa60a7907d28039c20c900e58137804941112090704c280cfc0682034900a98390408fe030d073a83e02003f064900068205c024a088904838224c0ea2075303b881dcc003d) (ReplayFast.packedGroup 2 0x51c447c05ae007d8461800ca00ab09e503a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb105ff8054c0ffa07bf0760820b4176e0847008c82b5408360a9903e9829e41fa60cff05308490c112200e700bb82bd40fca0965002a83edc020a0b7d003983e941756092102d883caa002f0649040b8003410460643042383834105a))
def a19 : List (Nat × Nat) := [(6,0x10107883040f2060027013407a005), (8,0x1d00e0064030416007f03e81e40ee06002c0134030005), (11,0x2020f10640304132079030013807a005), (15,0x10107883a018207903b01a40c004e02480f4030005), (22,0x5e40e806c0340194088024), (42,0x3f01e20e0066830416a07f03481980c806002700f4050005), (57,0x5702b00fe07d03580f806002f016809804800c), (62,0x8c028413005801c0064028008), (77,0x2020f106403040f206002700f4030005), (81,0x179067833415a0a904c022010e05801c0064028008), (88,0x38019a0c105f827010e07f03c81dc0c004e), (114,0x5e419006802c012408c044), (160,0x17e07f030417e08003f81e80ec06e), (169,0x7403801820b7058021c0c0028), (176,0x14c066832c0d805c028013408800c), (181,0x17e07f03041780b8058028010007f03d01d80dc040), (185,0x7c03200fe07d03c81a00b005702a812408c005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77103b9820240f4607a505bd83b34176a075303a88337c176e084901a480b5c002a0eef072c807ca00770649040481e8c0c8608470024803e40f4a077303a881d4c0ee20bb7007383edc16fa00f503f6803b411220b7b076682ed419be001707638003410460e0d04168216c176209850017827cc0c7e084903258191c13ca00db0478800f4013608c3046d83fcc1dde0e5900dc800ec035e0005041b83bb41d46020b041f406be007a08f1006d822440ee20773040481e8c0f4a0b7b076682ed40ea60751066f8216c1762086505db8212403fe020b041f83bb4106e029d0094806ba041702b5088182be4200a0349020d80cb40e060462801dc164c00761005015a820fa03ff00db03a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb1023a83b1c10ca0f8d0244820dc232601ed890e830fa0373077103b9820240f4607a505bd83b34176a075303a88337c10b60bb1023a83b1c10ca09f305ff809541f1a0489041b8464c053a000500d7c07b41c0d009b8024800f411e200db03248190c108e00f50076822440ee20773040481e8c0f4a0b7b076682ed40ea60751066f8216c1762082d000b811d41d8e000d04118383410ca002f04f98192c0c7e064704f28026c17fe025507c681224106e1193005bc0014177a122a804dc036c0ee20773040481e8c0f4a0b7b076682ed40ea60751066f83b1c105a085b05d8826141092009b003780b5c00d20c1b062b844cc107d009b806d81fb40ee20773040481e8c0f4a0b7b076682ed40ea60751066f83b1c10b60bb104168212400660035000382bb4229a0fe5003480b64183601af016781ff405420415070c401260c92077103b9820240f4607a505bd83b34176a075303a88337c10b60bb104168005c08ea0ec700068208c0c860847070682614005e09f3031f821240c96064704f281f4c12fe0a8702d480f341186009b006d8010c016e00490033806bc05ae02d9001a8018c02730aed0063c3f9422990067806d81dc40ee6080903d181e9416f60ecd05da81d4c0ea20cdf042d82ec408ea0ec704c2827cc17fe0ff7012a80944106e0fa10888848ac0fca006f0475804e400cd004984f2838340fa605a904bf80f340ee20773040481e8c0f4a0b7b076682ed40ea60751066f83b1c10ca07ed0024844041a7202550244402de01b6077103b9820240f4607a505bd83b34176a075303a88337c1d8e085b05d880e0c076a07ed08a6802dc00060adf06d44026e0ee20773040481e8c0f4a0b7b076682ed40ea60751066f8216c176207bf00c280e0c0ffa0e4d03f6802dc00060b3107204005e0c92000d04118190c108e0e0d041681d440ea6077103b9820240f4607a505bd83b34176a085b05d882614005e09f3031f821240c96064704f28205c1112009b000b80154009207ed00dc81efc018e01e583e98077e12fe01d582d482caa018f085b00068026c0c8e064903218192c0c7e084900178208c102e0017002a82794108e082d04f981d440ea6077103b9820240f4607a505bd83b34176a0bb104c2838341112004903f6806e403be02e5016b80d240f7e041b05db803b401ce00f900f280adc018e01d5000a83bbc1cb201f3086d804140fca01f982df83bea03e7082d04f981dcc0ea2075303b882edc1092080903d182dec0f4a01ef041f8342c065a01f187fd8088c19c50015800a8324203df1103064983964065901d5832481e940ee6075303df83b04102e088903a881dc4101207a305bd83b34176a085b05d8820b413e60bb703218211c0c7e084903258279402a6016d01d081724107e01c106498230c1cb201d480f2c19240ea2075303b881dcc101207a303d282dec1d9a0bb505d881efc1d820f590017820b413e60bb703218211c0c7e084903258191c13ca07fd00a9805b4074205c9041f80ad403c20e2300ea81f9419360e5880f0c1ff4105a098504e881154209a096700ecc33c403b101df832481d440ea6077103b9820240f4607a505bd83b34176a0bb103df8106c1d820f5904118190c108e0e0d041682614005e09f305db818fc1092064b032382794183607fd00a9834ac02da03a102ea817240fa60a79041f803b401ce02b5062e80b54106e030300ea8265c13a20455073584134091e096700ecc044c09a101d588818261415e6046308cc82a9414fa032d0468811fc068a0c8f0777406e60c9209e503238192c0c8608470416827cc005e075103a981dc40ee6080903d181e9416f60ecd05da8216c176209850706800341046081704448026c002e063f042480154009207ed006d806e40fa600ed0478800f402f601d1006884014183601af03fe82bcc082a00b102314074601b6081703a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb100e78306c18ae07fd00b6820fa039f0985016b80b6405ca0f9901d280704117e0cfb026f80736186601c78576845220383088900dec261400660035043982bb4255a047f08a4406e6013600db0324827940c8e064b03218211c105a09f3001781d440ea6077103b9820240f4607a505bd83b34176a085b05d8826141c1a000d04118205c11120017031f8212400aa004903f6825fc0b52008b00bd8443c1186045d00d780b5c01a20033091580e0c000e083701e9836141cd6048f0563406be08ba00db0416826141092075303b98306c162e0c5703fe8465415be083f06c1839c202f700db040b81d440ea6077103b9820240f4607a505bd83b34176a085b05d8821241332096b04ae8256c01a20c1b058b831540ffa1195041b81054081200b100bbc152c1b9100d1844480b5c05b202e5002f822f4015b08c106ca401260ea2075303b881dcc101207a303d282dec1d9a0bb5042d82ec401ea0003006882cb40fa602d7016c825fc0b52003301e68230c117a004904cf825ac0147005f03df401561112075103a981dc40ee6080903d181e9416f60ecd05da8216c1762082d04238279417fe025501238092c0f7e0153076081ff41c9a005503f6803d4016e000303e98028c1c81) (ReplayFast.packedGroup 2 0x107702c983ec40ffa0965057a8406c106e029d08238001400930bc10720400ee0c9207a503b981d4c002e0ec700068208c0ea20771040481e8c16f60ecd05da8216c1762002f04168190c108e063f04248192c0c8e00490073803e401ea07ed001d81efc030a0593020d81ff41c9a0fd3015b81f94020a009b060d8390400aa029d07c6820da0137))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xec7016c8013401f20837085d83c6201f3086508238001424390055820e827640ee20773040481e8c0f4a0b7b076682ed40ea60751066f83b1c10b60bb1043281efc030a) (ReplayFast.packedGroup 0 0x35f))))
def a20 : List (Nat × Nat) := [(10,0x8c02600b003801b807c032008), (11,0x1010788320182079030013807a005), (29,0x2020f106082600f206002700f4032005), (36,0x3e010808003f81e40e805802200dc04801900a0030010005), (42,0x7c03c41c00d006483181820b504c82000fe07d03c81800b002d0140064018005), (51,0x1f00f1076038019e0c905802a013007903481800b00290120080032005), (77,0x2f20fe078838013008704001f40ec06002c013807c03a01c00dc038019), (81,0x12807002a00d006001c00c0048008), (86,0x14808c032013006802c01240700310100064010005), (91,0x4c02100f205502200e004802000c8030010005), (99,0x33c192096044021c052027), (104,0xbc832015009803401600920380148090032005), (124,0x5e41d00d0064831811005501680a4032005), (156,0x678324110087014809c032017), (187,0x1aa0cd05e02d414009d), (189,0xfe07c038019a0c806082f016a09804482000fa07903401800b004e0148090032005), (215,0xbc83c41c00d0064831814409904902280c004c01c00c005a0290120064010005), (222,0xa4046019e0c8053026011008703401600920380100064010005), (224,0x5202300cf064029813008804381a00b004901c0080032005), (227,0x31814c08e044021c032017), (230,0x46018c0a604c023811008702c00e0032014), (231,0xbc833c1900a904c022010e06802c01240700300148090032005), (232,0x1f00e0067832015209804402000fe07903401800b00300148090032005), (234,0xf106682f016a0b005682a411802c), (236,0x3f81dc0e006b034019e0c604f02380c004e), (239,0x7883341780b505802b415202c), (240,0x10107f03e01dc0e607003581a00c105c029814208703b018009c036), (242,0xf107003341780b505802a40c002c), (246,0x1f008404001f40f206802a811007002d0148064028005), (247,0x6ee2be85f82300fe051026010007f03e81d80b005702100f80740380110070032008), (248,0x1e20d7068033c10e07f037817c0b604e), (252,0xf106782f81600af054823810e02e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4503e9823c4007a121d00278024c2032082302d580d9c180611110062c1ff400b70c2903f24011612fe042b0411847c4021d000b84248211c106e083f069a80b640646029d015a81e940ea607730774820b40ea20771040481e8c16f60ecd05da8216c1762098505db801140fa6097f04118080402620a9301898002c203202f5072c8259406ce110303fe83fbc018a010707fd836aa008b088703d281d4c0ee60ee903a881dc4101207a305bd83b34176a085b05d8823c4007a0c3d002f83f9400b60f6d08a6400460c8e0649031f8192c0c860847001780034001e0027044381d4c105a09f304f281e940ea2077103b9820240f460b7b076682ed410b60bb104c281e441d22089b04ec83ba410ca0849040b80954008a0837079980a740252035304df803b40ffa0ff501b38030412d20fe501d381f9411d60abb003d8039c0022104903e9400460c9207530416827cc13ca07a503a881dc40ee6080903d182dec1d9a0bb5042d82ec4130a0791074882764005e06430423818fc1092097f06888208c154a001102e4833c201cf0837014e8219405aa0a93090e8039a01db0837014e81dc40ee6080903d181e9416f60ecd05da81d440ea602b7006282a4c1bea00e78100803da008b079104ec81e940ea607730774820b4130a09f3079283a74158607fd08048259c1b7e00e68013c1d4c105a09f304f281e940ea2077103b9820240f460b7b076682ed410b60bb104c281e441d2209d90774821941092002700228205c04aa00ed079283a74158607fd08048259c180600c5081d80b84185200e783f2816fc01cd00ed840b809540f4a075303b981e441dd20865042d820dc1e660129007680d4c05d2121d00cec05fc01ef07d3007ac25fc1045004583a9827cc13ca07a504c281dcc0f220e91044d827641dd2084902c983e4418760c1d08a682b140ffa083f0804820dc1806038301c6803141a6a07d3016d80b8411e20c29004981f94007705bf07434009e0f4a075303b981e441dd2075103b8820240f460b7b076682ed410b60bb105db8212412ca096901cf80e8407720ac301c081f940ffa083701a980adc018a029d016880d2405d202d9017080b941852003b061d8411c107e019d00cf806d4004e0207072c82cca00770887040b809541a920af1001e8208c003f110f03e94003e0c9207530416827cc13ca07a503a881dc40ee6080903d182dec1d9a0bb5042d82ec4130a079107488226c13b20ee900178190c108e063f04248192c0c8e07bf02118007c0fa6097f04118003c1b1603830540834ac12ca0cfd05ff81ff415860381040b80adc106e0353009280bba001f079103df8108c13b207a503a981dcc1dd2075103b8820240f460b7b076682ed410b60bb10432827940fda0fed07f582ffc0b260f9b040b82224120e012500a780b94179a0c61000782b7c0701001f832481e440f7e042303a9820b413e609e503d281d440ee20773040481e8c16f60ecd05da8216c176209850748827641dd20865000f81fb41fd603bf01e583d52003f064903c881efc084607530416827cc13ca07a503a881dc40ee6080903d182dec1d9a0bb5042d82ec4130a0e91044d827641dd2000d0432800bc0c860847031f821240c960a99000f80b7401ea083700228046424860fd307ed80ef419fe003b03f281ff412ca0c07057a8205c212a0489008284064208e049d05e0829ec09a900458325819240c86084700068007c0646063f0424803d4106e029d075a80b9405ba02e901a481e440f7e042303d281d4c0ee60ee9054c820b413e609e503a881dc4101207a305bd83b34176a085b05d8826141d22089b04ec82194005e0bb7032382ffc0b2605c9040b83ccc11120129057880d4c255a014f041182f04033a047f0460822bc008a11d501038134412ca0c0701cf80e841f560f2b03f281ff40a5a092100828367c0ade0fb7073c83ef201eb064903c881efc084607530416827cc13ca07a503a881dc40ee6080903d182dec1d9a0bb5042d82ec4130a0e91044d827641dd2000d00178190c108e064b031f830741586081704b3800ec0b9200e6800fc19240f2207bf021181d4c105a09f304f281e940ea2077103b9820240f460b7b076682ed410b60bb104c283a44113609d9077480034005e06430423818fc1092064b03238007c102e003b05ff8172401da083705618259c01cf04d106788039a01db077103b9820240f4607a505bd83b34176a075103a980a7418ba02d5041f80adc02da07fc8073c1e940ea6077303c883ba41d3a035103178044a0077088903c881efc084609d903d281d4c0ee60ee903a881dc4101207a305bd83b34176a085b05d882194109209e5008c8490c1fa60fdb01de833fc0fca07fd04b282bd411d20105015b82b0c0702083701a980a7402520bbb05e58381c01260e8701828469a003f079103df8108c0f4a075303b983ba41532075103b8820240f460b7b076682ed410b60bb107ac820b413e609e504c283a4413b2086504238212408ea018502c9833f418761077060e81ff420120601008c83f4c107e0965041b81f94202a0381014e80414233e03f301f680fd41c560463000b813441a9a05b1076e83af401ee0d0c800bc08a4203d000d8324820b40ea2075303b881dcc101207a303d282dec1d9a0bb5042d82ec4130a002f04f982edc0c860847031f821240c96064704f283834001a0823000b83b1c08ea003b03c8827641d220ff303e9829e401da00e7007a81fb4183a109d020e820dc107e0463014e80ad422061199053e817241ff605bf019480d2405aa0db5000f806140912101f002ac127409ad003b832481d440ea6077103b9820240f4607a505bd83b34176a085b05d8820b4002e047507638003410460643042383834130a002f04f9818fc1092064b032382794007609d907488027c1fe6089b03e9803b401ea07ed020e8118c01620055006d806bc162e02d105ff80954053a100280d7c00f411e2077103b9820240f4607a505bd83b34176a075303a88337c035d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb5042d82ec410ca09f305ff80954102e0fa9023a820dc203a0d908005c003c0c9207530416827cc13ca07a503a881dc40ee6080903d182dec1d9a0bb5042d82ec4130a079107488226c13b20ee9000682194005e06430423818fc1092064b03238009c00220475061d83074107e0837015a834d405b602e1000582ffc04aa0251080e801ac0912) (ReplayFast.packedGroup 0 0x8c1d440ee2080903d182dec1d9a))))
def a21 : List (Nat × Nat) := [(5,0x2020f106082e016a0790300138030005), (6,0x8083c4182079030013807a005), (7,0x10107883040f206002700a0030005), (8,0x3c41c00cf05c02d01440a004c824811408803c81a40c003c01c00d405202400c0030010005), (11,0x1fc0e006f835817e0b605701fc0ae03e), (15,0x78838019a0a004702200c002c), (29,0xf1074034019e0b005781f40da02d), (34,0x7c03c41d00e006a033c1920c506082d415a08d04001fc0fa0790300160090005), (42,0xde068033c19a0c6062823811a04e), (45,0x4d81c00b605701fc0ec06001c00dc052016), (98,0x26c0e005b02b80fe07603000e0052016), (115,0x3e01c00d404682000fa07903b01a00c005802200a4028005), (122,0xe005682340c004c), (206,0xaa03801a808d03e81e40c005802a8110058014)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8eb0030802ac10ca0bc706f08001c01420101070c400f610ea0871001cc371c029d003584758036c18360105002580b6405ba00a107cc822bc10ea01ba8008c23ac102e00db03b881dcc101207a303d282dec1d9a0bb503a981d4419be085b05d882614056a0c57016b80b64001e001107cc821d4007e003d0021806c40fda07d306388241c01e9001184758205c0ea2075303b881dcc101207a303d282dec1d9a0bb5042d82ec4130a03a5002e8012c22920f6d00e74003e01b61005055e821d410e20fe506f18452400170aed001c40006000a0009006d819240ee20773040481e8c0f4a0b7b076682ed40ea60751066f820b410b60bb104c2800bc13e606430423818fc1092064b0323811d4000207d300058003c0ffa001103f2823ac006a05c902db816c40082083f015a8315c200a0abd016b821c41fca114d0022c2bb406ce0c328020c1e940ea60773089982af41576029d00ca820da006b0649031f81d440ea6077103b9820240f4607a505bd83b34176a085b05d88191c0c96084903218211c005e00090002800040fa6000b000781ff4002207e50475820b408ea00db066f8261413e604d50268833c4006a11330071400d60ea2075303b881dcc101207a303d282dec1d9a0bb5042d82ec410ca0849041f8049c056a042b0031840120023082d023a8261413e605bf066580e9c09a20cf100898272c2299000f83a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb10416811d401b60cdf04c2827cc056e0c1b06df80b5c05b207e502df8134419e200bd02b68272c107e10ff0876821c41a660abc8005c1924000207d3000280024105a075103a981dc40ee6080903d181e9416f60ecd05da8216c176209850017827cc0c7e084903258191c13ca0593000781ff4001608f7047581f940b7e039f069b834a420f5000f82c981d440ea6077103b9820240f4607a505bd83b34176a085b05d8811d401b60f9101d0835a4082e114d041f841ec15da0c5701c180b5c000707ed0001830ca001705930324800040fa6075103a981dc40ee6080903d181e9416f60ecd05da8216c1762082d023a80014001200db04c2800bc13e606430423818fc1092064b032382794056e0c1b01a480b6405ba02e1000583e6410ea0871001f80104008607ed020d810ac20f6039f01d081f94020a00b9070a820fc001e05c707fd831c41ba600a7007381bf41d45000f808280adc13e604d50268833c40ade0dad0599836ac19560e79074b82a0c05ea0e7302f08456c0e0212388005c20b4130a09f303a981dcc074a004b03f2816fc1aca0cf1021f802f20003064903a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb10416811d4000a0009006d8337c001a002f04f98190c108e063f04248192c0c8e09e50448823c4007a000b02c9800040ffa0c1b016c80b6c01f20069041b8012c1d4607e5037f816fc24d1000182c9800f411e2089103a881d4c0ee20773040481e8c0f4a0b7b076682ed410b60bb10416811d401b60cdf04c2827cc176e084904f283e4407420d69020b84534107e0d5f056f80dbc15da0c57037f81c440e0a0349016b80b6c167200930649830cc006a082302d58000c000208c30579844440fda0e59063181f941666056906a64002e007a08f1032481d440ea6077103b9820240f4607a505bd83b34176a085b05d8820b408ea000500048036c19be000d04c2800bc13e606430423818fc1092064b03238279400be1005016c80274056e02b508ca82b7c187e02cf068281ff4107e114d041b80a840fda03ad0288844cc1b9a041507fc8126c0ace0e7105688267c00160eed09088208c09ca004f01e580fda00170649031f81d440ea6077103b9820240f4607a505bd83b34176a085b05d88191c0c860847032580014001200db066f800f411e2005f016c830fc106e002f080282124056a083f0288804cc013a082d023a80034130a09f302c7817241d7a00e3026a82ce4092208228002c002401b60649041681d440ea6077103b9820240f4607a505bd83b34176a085b05d882614005e09f303218211c0c7e084903258191c13ca0bff012a8205c1d460ec7023a820dc053a0005080e8002c001e0db5072082b7c0ffa114d01d080e9c0fca08eb000882244007a106e8008c192404aa0817041681e940ee60753076381d440ee2080903d182dec1d9a0bb5042d82ec40c7e084900178190c108e0bff04f983a8c106e029d03258191c13ca09850004811d4203a000b0007836d415be114d072081ff4074e07e5047580e84000a0489006d81f4c0022099f044d8011420de0063801f81fb200230649012a8205c105a07a503b981d4c1d8e075103b8820240f460b7b076682ed410b60bb1031f82124005e0643042382ffc13e60ea3041b80a740c96064704f28261400120475080e8002c001e0db5056f845341c8207fd01d381f9411d60fa101d0844cc0fa600e302e38230c08b2106100218019a001f0837000281e940ee6075307638036c0ee2080903d182dec1d9a0bb503a88337c05ae02e9007c800cc02fe07d3046182a1c1a29000b83d281d440ea6077103b9820240f460b7b076682ed410b60bb10751820dc000a0817023a83b1c130a0e9106d8820fc1a6a02e9007c806720013000d032481d440ea6077103b9820240f4607a505bd83b34176a085b05d8800bc105a09f303218211c0c7e084903258191c0f22000f04438002401ba041902118114c083a07fd03f680adc053e003f06da80b6405be0d57041b8002c17fe025507514002e00c60dbf07f28432a0013000f032481d4c105a09f304f281e940ea2077103b9820240f460b7b076682ed410b60bb104c281e441d22089b04ec83ba4001a0865001782edc0c860847031f821240c960647000581fb4053e00cf07f5800fc00220a39016f80b841aae00b50059820dc1b1a000907928144c158607fd0804820fc12ce0c030057830a4220607e50013c16fc14fa0d648008c1fb4007e00cf044381e940ea6077303c883ba40021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x419004f814cc154a10748019c21240ee20773040481e8c0f4a0b7b076682ed40ea60751066f8205c0fca003503fe823ac01b6085b05d8826140022083f06b4835dc06e20fe5055e801841576119500378055c053e029d015081fb4106e0415074d8359c0ace056d073882b44133e089b001e8001c024a08730411800cc15e608e306314001e082a) (ReplayFast.packedGroup 0 0xfe120e012f00e08208c163a))))
def a22 : List (Nat × Nat) := [(0,0x2020f106483041100790300138052005), (1,0x2300e005a02600c005801c006402c005), (2,0x10107883040f20690300138052005), (3,0x3d01900c105e02dc16a0b005702a014e0a003f81b80d0058024811007003401780a404c02400c8030010005), (4,0x8083c41820790300138030005), (5,0x11804b821c0b00380100064028008), (7,0x4601f00c806302a011c08804382000f207603401600920300148064010005), (8,0xf8076038019e0c8063030416008804001fc0fa07903401800b005701780a4032005), (19,0xfe07883801ac0d0067831815e0a6047017809c02e), (25,0x4041fc0f807603801a00cf06403181820b0057022010007d03c81b80d006002c00a4032005), (26,0x7c032015c08003f81e40dc06802c012406e02f0148064010005), (28,0xa40460190098034016009204401c0064028008), (30,0xa4046019009803401600920380128064010005), (31,0x29011807f03e01d80e607003581aa0cf06503201820b7058029812c092047022811008703c81a00c0058028812408a03801b0080032005), (34,0x8c02dc12e08702c00e0032014), (49,0x1c00b403000a404a005)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x67003304b48259c0976047f023c820fc18ae0173016b80b94106e125f0956822fc007d
def a23 : List (Nat × Nat) := [(25,0x2020fe07c03bc1d80e6070034019e0c806082dc1600ae049023811408804382000fe07d03c81b80d006002c01240700360148064010005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2410 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2410 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2410 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2410 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 60, outRef (256+i.val) < 2410 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 316) : outRef (i) < 2410 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_2 : i < 128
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
    · by_cases hp3_4 : i < 256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 316 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 316 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 316 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 316 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 316 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 316 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 316 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 316 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 316 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 316 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 316 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 316 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 316 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 316 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 316 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 316 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 316 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 316 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 316 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 316 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 316 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 316 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 316 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 316 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 316 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 316 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 316 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 316 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 316 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 316 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 316 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 316 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 316 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 316 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 316 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 316 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 316 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 42, newAt (2368+i.val) < 316 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2410) : newAt (i) < 316 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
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
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := newPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_28 : i < 1792
    · by_cases hp19_23 : i < 1472
      · by_cases hp19_21 : i < 1344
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
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases hp26_27 : i < 1728
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
    · by_cases hp28_33 : i < 2112
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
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
      · by_cases hp33_35 : i < 2240
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases hp35_36 : i < 2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9907
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9907 < 316 := by omega
    have rr := routeEq (i-9907) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9907+(i-9907) by omega]
    change Replay.Sat f (wantedMask (i-9907))
    rw [ne]
    exact good _
