import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1e70f047e63f11f81e4a9514931ab0d5c6bc39c1cc8e54e8e87843bd2485482bc4191d10f1e78b39b9e583821bf0df06ec3747873a30360e8274006a9cf41a873b2da89584ae26a12e91688b245822b868c3344c80cb065432819323482c08ce46205482a08ba45c else (if page < 2 then 0xa68531a9754aca4b99d4cf268634199ed772bb84b818f130a63656da5bd2fab8446b98651d08e730aa9d54e88d65aaa38167a5b82c2160d0605822cd206503058040b9691042581410531695749624b926093e79ca55525485c4362371d469534944dd8ee47743bb else 0x66c938e9f14efa4d910088a47a23c91e19454f7a7753929b54c9a57d269c163dc1f20f79bfa3fda76d38e9b34d2a5e52ba9323791c30df47483a81d1b269ad74e2a68d31e9774ada4c0b8c5ca2ee66407943c81e20f087719840fe07d83e01eec9407a32459214d8)) else (if page < 5 then (if page < 4 then 0x429352d0828546a6d42aa0b500a7cd3c69cf4dba65d2c693a6b735d9b2cd886be770bb81e20f3c79ab7d1bf26436fe37e9d6eeb56f9bbfdbf0f136d1bc50c4661d6d5b9e5ceeda277eb3c4bce5c82e39718bb45c42ecb4dcbbc5dd69d39969ff4f0a4e12ac96a4e2 else 0x8943c12a23502a7dd3ce9bb4b3a4fac5961cb357722cf1fecb347732cca144b3a773bfd5666ee384eacddfe70b75752bd1d86ae985b2bc9d7afd85784252148a82542aa41d06fd1541aa3e1249a44dd26892249296df244521afd06daa43ea1f4a667e1f11086840) else (if page < 6 then 0x942c7eca5653a29997d0bf85fb2fcc98c9135145e9b13d892c4c62ebec589cc5f7d9b18df6f118a8d5466a2750ea8253f69eb4eba6fd35e99f4c3a5ad285e54bae5d52ea1780bc15e3bd06a31512a81d3f29e94eaa6f535a99d4b4a503c1d6ecb745b92db96e2f1d else 0x93eca1263127c940cc566df314941cc5e6f928298b4dae62736a9bdab05572abf55dc9a24d7304933abea6e136e528c94a5e3251977cbba6c494b4a6a56138f301457a2c116f2ed9009fbcfc87de434219d0d9211437c84e4212e29804bf25f27633b11d865cb2e4))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xa15cf8a8413dfa0fd0b1d46e9b74fba767a2ecaa11d085ca53c07453a2e77cddc6eeb79dc28e126c63711b853bd68c3451ac6d6590dcecd9d93c9675cf1a78acb0657cee254ec03604b02180ac6f9574aca55ec719c52ecd79b37f9a1ade16f6b795ca2e426e332e else 0x834c19e6b94139aed0526b7412a37407a05302b9a4c0be6a140d9a650268b902d9a7502e8d3003809c05a03733d9ff4ce67f545499dcff2558f8c7c5be25f81434797bd25e94f46a16d015e18f28794bc9e8493f676b3b5e5152909f24a367c34229f04a3e5113e3) else (if page < 10 then 0x8bdcea23113aca24ceb6895476a25d1de8f11698b3c5ce73f3a3a22ce9288d1729d1450e29b1519cbd0fe2491259c44456219106885442223912088f448e70738185ec2fe705384a17c31270f432a1851f21550ac9b9cdd684b0b09bc50a28af0a98574dda84f47a else 0x7acba51c9cdd86c4b4818febdf55a28e128e8aa3f748bce345489159055f68da66ab3555a66c5e629b14989ac4a6223109880c27612308d52aa8d544a9f9452999427a01cffa7943ab97c0bd25e82ef9744b985c32e096fcb765ad2c99640b185862c295e48ec470)) else (if page < 13 then (if page < 12 then 0x84c3f65ae8d7377e34d1b3cdef43e21f944280f4691fd92d48024641b80ae457030818d0c7a46b1c638994266f13721b5862030d1838e847284051fd8fb87163f90c506207403901c702581283120e206803321870c205e02ec0b405780baa7b5318ac44ce18f036 else 0x1b5956d4fea734589780ba941da3ecd9a83747ba3cd1aa8cd3059844c1e7ad45d97acf0e5e93c2a2ad03a7bd3f4a01cd5a62532d9a0cace4ed233918c8ba45b1ea9abcad255b21e90bc83c68523291848aa453216907483239d1a3515338cf52ce27ea9d6994efcc) else (if page < 14 then 0x878202863f0ed3f4a9c60b24346cca0a113649033f9969a4d0477ccbc586a62f57440a3221e4c218ec1b55fcf8e75f346e32511193c14e45762ba68d10d56d8f18351a3c9da10cf1360d103fe25a2ee1091f1a4261da342e3cec1935d0f54f8a49d53dc19a0d0b65 else 0x3bc9cb426c02f101080040220810188183fc20c0a5051c2861440a1052c2921450a4053428214f0a7051808003d01d80e807c04102180e408e03f38798ccc18b5277cbbeea7953aa9cd4e2a6f533137914040a6b910223956c22073329978fe23cb3921998ca4be9)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x3690bbda2ab6043a0ad859c5474e08985ed85767be0a2e0e86b183782f17421cb89d2e957f080960b166dd831135fdad79f043b71e8871435e5697a1a5e87783dd46da644e8a5962f715cc3a2417762b7c58030ce338bdde54c28947f0a409807863d593a1a3e1f8 else (if page < 17 then 0x414a03136e8893649abe31a51a17ec150f646fb50304fa2cc1671d980cd29c6ed00a9f75c9a82c51dc110c9477c120091d7fc76b13ac3ecd5256b10fa7420948490a9b06c86ee5709f9680d6510e88800d494213a35805998430d10d584f17fe48d9af8c88f449a3 else 0x56ba3a930ef765c70f1453e22e619b439eea16415541c00642830a8a65a0d8d8433995f00a66871298a38cfc56d34f85c862e6c360521282d82b50b53a643f423d0fa856e0c2d27356084e1e623787cad7de444955f5afa87861b46658bcd096e9869222888dae59)) else (if page < 20 then (if page < 19 then 0x3239b1c4840cd82039747ca22996f418a0752cb95d4b365b8e6a9674b6e5b4ec863c4b5d97acbb10c885439a94616e260d356c75415981525091d4dca60834839a6f348d0fd8d78327193c46ac0260c19dcce910587006857dc5ab466074d7521d87402df423a91c else 0x4e7a5f0a6e6608cc1a6859b0270360175314df52488f60f721b53fd115034a19281ec1415c0ae51daba9c3d8cc182e465952e7227e23a9a2b2ab75a8413db4e4fb080c1cdf221d63fca21830222c1c193f00263be1248efca6423e3fbafa02aad9302f01911ba8a9) else (if page < 21 then 0x8389ca231677f3c1913897a4be93997bdf3c1cc6eba50a6da9456944caa57c24310daaf42fc4a2187ae65b6c7260ac86c5d2e7d61a70ec83302b33522ef22dc220400c52658e4220e4123da3c00f27c8d1dc7693f3321964564ea29619f203521730b8307d2e8ab6 else 0x4ca8e1e1b01ac138899954e1680b14b4d05ac977cb3a8074406a58c434c700510480a9a9d889c901498aa13d0398894644616eee4a605b460b2bd50a42e01fe92b59daef614e24d5d009497b4cfa14319b01330ea479b4ed73acb7828afb608d05e29ec109a52120))) else (if page < 26 then (if page < 24 then (if page < 23 then 0xad458aecc566ab7a557ae19653b77dc2aa9b5ffad3d83ac1f588aded756dad5deadc55e4fd056c125399cd3c0d2353aca5e66b28711bced99423a176c7c9cf08f156205b802817c3f5995206278489dbe61bfcbef5002f8847e5d310701821b853b826c2642ae5a6 else 0xc336032f9379fbc8de36ff387dbb85fc70e3756c51e0630377afbae5cc6f07816c1de0a30557e8bd260870ad757b925d66f4575abbe61bef2b8a7bb9dab6de156ab7fda9eaeb5b0ab2d832b41652ab9d9a6ccb6e3b715b86c895e1b05567ac9b557ab756cabf96bc) else (if page < 25 then 0xc6fe3cf2919b5cb9e53737d93fca0e7533978deca9e4d33f99c1d0064e32db8c0ce7e5a73939a5ce767df3e59a6cf8e4a72e99b6c97e49f285903c63e4b337f99bc72e4eb1b79b1cb0e70f297904ce2e6a31999b8c9f656f251922bf561170f387abf4dedaf81859 else 0xe0f6edf90fb96d1fea475e7b01d2a6c274e5aead78ea7b4fdae5d4d6bd7499b1fd51e9e3683b20d126c6b437aadd4fec7b5fba97d4869ef665aaed13689747da4ad89e927537a19d5d69d351ba47d7ce3871b18d9c6165e32eb971cbe65f73c9958cc9e4e73ab98c)) else (if page < 28 then (if page < 27 then 0xdf7f0e782bbf2dd6f1537b7bb2deaeea36bfc75df3f1db7a7c4de2770c785fb90e1e71ff885c43e20f0f769fc5bdb0f0ab703c47dba6d8f7c5b56dde6f1787db48daf6e47867c4fdcc6faf77dbe5df66db3881b70dacf1ef77fbb0e1feeef875be8dbe71138f9c1b else 0xeb175b3a81ccee5df3d3a85ce9e9cf34ba5dcc8e51f27fb05d6beaf744794dcdfe8af547937b54e2470d38abbd9daef187795bcbde87023719b89e35704f85dc37e1b6ffb913c74e23702b7b5c62e1aeebb743ba4e11ef7f7b9c50dd5f19b767c86dbb6fc7877c6c) else (if page < 29 then 0xedbf7dfbe1e3bf23772fb63d8fee07773be3e3aeef76a7c5de12f00f74bb8ddfbf02f787c27d89ef2f78bb69dd4eca7803b3fe11edaf2db9b3d1ce76f3b3961d0ae827363a7fd06e817563a11d46e83f27b999d36e8ff357975cc1e5f75cfa83ca4ea2f3abaadccd else 0x1e4aed07697b77de4efaf687be9e39edef8f3b19dd7f1ef79fbd9de9ed5f6c3b27e17eeb78b3c57e14ec77823c13da7ed478a3b37e1fee2f62bbb7dc8efd781fbd5dc2ef37667c09e1def1f8bfb71dddef4780fc0ddf6)))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 1 then 0x200701e8180701299f8b40e61000982830815c2882501c2e05580594608c2a0530d2028150920a45d41e01109c0c44f02b01a114750bd0ca0540c84827291023814384dc0c613b09a7e4d1acb02e0e8d896c09800c3f816 else (if page < 2 then 0x80040900b14a5a80d07508829c010aa1400306781f1f8dec040460c02304b80004c140198351324502c04106e13c7280f07628457009036238a704b0722fc8182905c0901b0a403a018038a233a44c390cc1a20804f81e else 0x19c0b116034c43822))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x86863d215b06533b5f4d648665861e86864f86861c2550348667304e2a80864270404b3e5779153c07001610357d203f5c2f1b727c26586d494a2c7f02757e68 else (if page < 2 then 0x18686868686868686867886374586868686868686862786868617868686866b868686868686866132868629282331665e1f0b03543a8614116c1a7786866036 else 0x528618868686862e8686863886868483865986862d74868676867b4c86485a73411d86868686638669868686862486868656866a868686868186868686868686)) else (if page < 5 then (if page < 4 then 0x8686866f868686868686868686868686868686868619868686865d86868686868686868686868686868686868286438671868644868686868686868686868686 else 0x868686860c8613868686868686868686868686868686868686868686868686868686868686868686868686624686868686868686868686868686868651868686) else (if page < 6 then 0x8686868686868686868622868686868686868604867a868686868686868686868686868686868686868686868686868686558686868686868686868686868686 else 0x8686868686868686868686868686058686868686868686868686868609868686868647868686868686868686868686868686860d868686868686863386868686))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x8686868686860a8686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686860f8686 else 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686) else (if page < 10 then 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686861286868686 else 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686)) else (if page < 13 then (if page < 12 then 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686088686868686868686868686 else 0x39868686868686858686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686) else (if page < 14 then 0x868686866e868686868686868686860e868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686 else 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686 else (if page < 17 then 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686 else 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686)) else (if page < 20 then (if page < 19 then 0x868686868686868686868686868686868686868686868686868686862b8686868686868686868686868686868686868686868686868686868686868686868686 else 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686) else (if page < 21 then 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686 else 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686 else 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686) else (if page < 25 then 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686 else 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686)) else (if page < 28 then (if page < 27 then 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686 else 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686) else (if page < 29 then 0x86868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686 else 0x8686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686868686)))))
  (v >>> (8*(i%64))) &&& 255
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00eaf017809c01ff80bc04e00fbc056027007fe02f015809e5a1299684665806c01e00c005a02a0120032580ac01e00c005a02a0120032580ac03600f006002d0120032b405a02b006fa02d0158036d015809401be80b4056025d602f01680afb01780b40572908cca015003801800a404c0240044a015006801c00c00520260045481a4072029a903480a404b52069014809f480c4052027d20290138097f01b80bc04f9c06e027003e7017809c00fb80bc04e007dc052027003de029013801f701780a404f520a501480975016809400b4a0350148097280d4052025d4052025002d280b4052025b4052025002ea02d0148097c81640720198c016007002000c80580280088c026007002000c80580280088c02600b0038010006402c0088c02600b003801000640280089900c805c02b6403201700af201900b8056100c805c02b2e05700b801eb80dc02e007ae03700c805e5c032017003d700c805c00fb806402e007f806402e0079904a806402b5406a015002ca8154032015aa03500c8056a806402a005d4032015002d500e806402ba8074032015,0xd800d1c0cb80c890c5c0c2f0c020bec0bd60b720b0e0aaa0a7b0a4e0a2109f409c609990983091f08bb088c085d082e080007d207a507770749071c06ef06c2069506660639060a05dc05af05800553052604f80494043003cc03680339030b02de02b102820254022601f701c9019c01700141011300e400b60088005b002d0000) else (if page < 2 then (0x50426b41097d0425b41094d0423340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00418208102080fe040fe04101fff01f80dc05ffc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e037017c101f80ec05f820bd02080f7e80f406a02dfa04101e8076f408203d016fd02080f405b0407a02d00ede810407a035fa04101e80d6080f406a02dfa04101e80ee080f407602df905c81e40737207901c8066e407202900cf901c80a40337204101c80a6080e4052019f203901a8066e4072035014f901c80d4053c80d40520198203901a80a7c80e406e019f203901b80a7901b80a403304072037014cdc25f37094cdc2333605b00f8070037019009802d3605b01d8070037019009802d3605b01d807c03801b809802ddc06e033013cd42533508ccd016803c01c00d406402400a4d016807401e00e006a02400a7501a809402bd406a033012cbc2532f08cf782bc0de02f9701b807c03001780a804c00e9702b807c03001780a804c00e9702b80dc03001780a804c00e,0xd270d110cfb0ce50ccf0cb90c550bf10b8d0b290ac50a960a670a390a0b09dd09af09810953092508f608c8089a086b083d080f07e007b207840756072806f906ca069b066d063e061005e205b305850558052a04fc04ce04a10473045d0447043103cd0369030502d702c102ab024701e301b501870171015b012c00c800640000) else (0x3b815c0a6047be057029805eaa14daa8526aa119aa03500b805802a8148088014aa03500e805c02c0154088014d502a811402bd40aa04500add02a811402b740aa053022d3c29b4f0a4d3c2834f09bd3c25f4f094d3c233de0cf037813e9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0de05f027df027811c01f4d0a4d342834d09bd3426b4d096d342534d08cd3019805c028013409404400653019806c02e014009a04a00653019806c02e014009a0440065d026811401b7409a04b006cd025811401b7409a04b022eb0278134097490a0d2426b49097d2425b49094d242334803401600a004902301100114806401600a004902301100114806401a00b00500248118011a40b2049023e702b811c00f8e04f023801f3813c08e007ae04f023801e7812408e007ae04f024811f140aa045002e2813408a005aa04d022801714092045002e281540920459a049022801728134092045aa04d024811682137,0xb9a0b6c0b3e0b280b120afc0a980a340a0509d709a9097b0965094f09390923090d08f708e108b2084e07ea078607570729071306fd06e706d106bb06a5068f062b05c705630535050704d904ab047d04670451043b0425040f03f90395033102cd029f02710242021401e601b8018a015b012c00fe00cf00a00072004400160000))) else (if page < 5 then (if page < 4 then (0x1e40d2065014f90348194093a40ce049014f9034819c053e40d2067024d842af610aad8429f610a6d84293610a0d8426f61097d842536108cd8010006102f01700b00500105801c006102f01700b00500105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107082040c2059e1030817c0b3c206102f8177841be06102fc081fc0c205ffe05f02b813ff817c0b604ffe06102f807f7c0c205f027ff030817c09fbe06102f815ff81840be057c205f02b813ff81840be05bc205f02d813e040fa06102efd02e815409bba07d0308177e81840ba01dc205d0268077e81840ba04ddd03081740abf40c205d02ae102e815409bf40c205d02dd601b007803001640ac0540246c81e40b2019d902c8124033e40b204900ce102c8124033e40b205500cd902a8124033840b205500ce102c8154093e40b205700ce102c815c033840b2057024e102c815c0ab570a7d5c2935708cd581ac05e02c015c0a404600b5581ac07602f01600ae04600b6b815c08e017,0xc050bd70ba90b7b0b4d0b1f0b090af30add0ac70ab10a9b0a850a6f0a590a4309df097b091708b3084f082007f107c2079307640736070806da06ab067d064e062005f205c4059605670539050a04dc04ae04800451042303f503c703630334030502d702a9027b024d021f01f101c30195016701390123010d00f70093002f0000) else (0x8103f81f40f7fc0fa07b02dde42c3790a7de429b790a4de426f79094de42337807c02000f207603a01600717807c02000f20740340160071f207903480e7e40f206902cfc82040f2039f904081e40d30207903480e7e40f207502cf903a81a4073f208103c81d7e40f207701cfc81e40ee059f903c81dc0d3e40ee06901cf903b81a40b3f207903b81d7c81dc0ea039f207703a81a7e41ee07903bfb81dc0ae037f703f81dc06fee07f03b815ff81dc0ae037f703f81e40effc0f207701bff03c81dc0affc0f2077033f903b81cc06ffc0f2077039fc83d40f2075ea06502a80d7e81d40aa035fa07903a80d7e81e40ea055fa07903a8197a81cc0aa035fa07503980d7e81e40ea073ef037813c05fde07f03780bff81bc09e02fed036813405bda07d03680b7b40fa06d026fd036813405bb40ca04d016f681f40da065fa06d0328137681ac09a02db48566d2127b403a00f007003481980c8048b403a00f007003481980c8028f206902480a748194092029,0xb980b690b3b0b250b0f0af90ae30acd0ab70aa10a3d09d909aa097b094c091d08ee08bf089108620833080407d507a70779074a071c06ee06bf069006610632060405d505a70579054b051d04ef04c0049204640436040803da03ac037e0350032102f202c4029502660237020901db01ac017e0150013a012400c0005c002e0000)) else (if page < 6 then (0x1f20d905c8267601700a004c8258128088b8050026412c0940440063601700a004c8258110018d805c02801320940440062e413208900cec8284132019b905082640334209904b80675c16e09904bea82d412a015c085a70010004081f80f00700300102020810308106040f2061020c081f40c20418103e81e40830207d03c8186040fe061020c081fc0f20418103f81e40c30207f03e8106040fe07d030c081fc0fa079bf85f6fe179bf8586fe157bf853efe14dbf8526fe141bf84defe135bf84befe12dbf84a6fe119bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe07702f80fff81ec0be03ffe07b03b80fff81ec0ee05fbe85e6fa161be853efa14dbe8526fa141be84defa135be84befa129be8466f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3e81ec0ea05d,0xc150be60b900b3a0ae40a8e0a5f0a300a0109d209a30974095e08fa08ca089b086c083d080e07df07b007810752072306f406de06c806b2069c06860670065a0644062e0618060205ec05d605c0055c04f804940430040203d403a603780362034c03360320030a02f402de02c802b2029c0286022201be015a00f60092002e0000) else (0x1f20b90548267e41820b904cfc83041720a9c105c82a4133f20b905a8267e41720b5054fc83041720b5c105c82d4153f20b905b8267e41720b7054fc83041720b7c105c82dc133820b905b82a7e41720b705adc82dc16a0a9c105c82dc16b820bf05c82dfd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f605f02dc1640a604b00dbdc16e0a704bfb82fc16e097f705f82dc14f7e0b7053825efc1720b701bfc83d41720b5c105e82e416be80bc05c02d41640a401a7a82d414a095f505e82d414b7a0b50528257d416a0b3052de82d41660a5f305b82d41677c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc15408e0177782fc15e02fef05f82bc14f780b005682a814808c0167602c015a0aa0520230059d80bc05802b415408c0167682f415a0a5e805c02c01520a60520223a01700b00548298148028e805c02c01520a604400a3a01700b00548290110028b90548224053520a504480a6e41520a5014dc82a414a089b9054829c053720a90538226a414e0a5044dc82a414e0a5e705b82bc14fce0b7054829f9c15e0a9053da82b414a025b5054829404b5a0a905280979415a0a9052da82b41520a5,0xe090dda0dab0d7c0d4d0d1e0cef0cc00c910c620c330c040bd50ba60b770b480b190aea0a940a3e09e8099209630934090508d608a70878084907f307c4079507660737070806d90683062d05d705a80579052304cd0477044803f2039c034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1f20e106c835f841b20d7064fc83641ae0d5d906b8354193c20d906b8357e41ee0d906bfb03781b00d706902580adec0d806b834818c09602b7b03781b00d706302580adec0de06b834818c09602b7b835c1a60c7d906b825c0aff20f506c8357841ba0d906afa03601aa0d206202500a9ea0dd06a8317641aa0c502aee83641aa055dd06a834c18bbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e02777837c19e04fef067831c09fb80d0066832818808c02676837419a04ded066831409bda0dd0668317a01b00d00648318110048e806c03401920c40440123641920c5024ec832418e049d9064831c113b20c906383175c1920c7023f3835c1920c7cf064831c08fce0cf064831f5c19e0c9063ea833418a045d5064831408bca0d50648316000c105f02f01700b00506082f81780b805802800810006082f81780b00500102000c105f02e01600a00204001820bc05c02c0140040c105e82e4083820bd05c8286020c105f82870417e0b9050e082fc17a041c105f82f4173fc0bf05d02d815c09e01f7f82fc15e03fff06082fc16f820bf05b82bf0017a0ba05a02b013803cfc06002f41740b404e00f3f017a0ba05a02b013803cfd06082f407b820bd05680f7f41820bd05ae082f416a0ad,0xed10ea20e730e440e150de60db70d610d0b0cb50c5f0c300c010bd20ba30b4d0b1e0aef0ac00a910a3b09e5098f0960093108db08ac087d084e07f807a207730744071506e606b706880659062a05fb05cc059d056e051704c1046a041303bc038d035e032e02ff02d002a1024b021c01ed01be0168011200bc008d005e002f0000) else (0x4001e20ee07403401600708003c41d80e806802c00e10107883b41630107883b41a30107883bc1630107883bc1a3e20ef07682c7c41de0ed068c041e20ef076ff03bc1d40e606702b80dde20ef05781bfc41de0cf037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067f883bc1ce0aff1077839c19ffe0f1077839fc41de0eb037f883bc1d60aff107783ac19ffe0f107783aff01da0ea072033015806cf107682b40dbe20ed06681b7f41e20ed036fe83c41da0adfd07883b419be20ed07282b7c41da0e5066fe83c41da0e5f107683ac15be20ed0758336000e106f03701b00d00504001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183841be0d9030f0837c1ba0d9fe070037c1b40ce04f017bfc1be0d702fff83841be05fe106f833c0bffe0e106f835f841be0d7067fe03741b40d406602700b9fa0dd06a8177f41c20dd02ef083741aa05dfd07083741abc20dd06a8337801b20d606a0320130058f806c83581a80c804c0163e41b20c904cfc83841b2099f90708364193f20d906a8267e41b20d5064fc83841b20d5e106c8354193f20d906b8267641ae0c904cfc83641ae0c9,0xd9f0d480cf10cc10c910c610c310c020bd30ba30b4d0b1e0aef0ac00a910a620a330a0409d509a609770948091908ea089408650836080707d807a9077a074b071c06ed06be0667061005b905620533050404ae047f0450042103f203c3036d033e030f02e002b10282022c01d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 10 then (0x10107f03f01f00e00600202020f10708306020f90788206020f90788306020f90788386020fd0788306020fd0788386020fd07c83c6020ff0788386020ff07c83c6020ff07e83c6000ff07d03d81bc0be03f4001fe0f6077037817c07eff077837c0fffe0ef06f82fffc1ee0ef05fff83dc1de0dfff07d83bc17ffe0fb077837e020ff05f81fe020ff06f82fe000fd07d03d01d80bc03e7e83b417a07dfd07683740fbfa0ed06e82f7f41ea0ed06efe03ec1e40ea06d02e80f5fc0fb07903a81b40ba03d4001f20f607a03a01b00b88003e41ec0f407403600f10007c83d81e80e805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41b20b903cfc83d41b2079f907b82e40f3f20f707a81e7fc1ee0d705bfb83cc1ae0b7f907b82dc0eff20f706b81dfe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b81dffc1f20f705bff83e41ee0d7f907b83cc1affe0f907b83cfe41ea0b503afc83d41aa075f907a835416bf20f507282d7e41ea0e506afe83e41ea075fd07c83d416bfa0f907a8357f41f20f5072fa83cc16a075f907a83cc0ebf20f507982d7e41ea0f306afe83e41ea0f3,0xda90d520d220cf20cc20c920c620c320c020bd20ba20b720b1b0ac40a950a660a370a0809d909aa097a094a08f308c408950866083707e1078b073406dd0686063005d905820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1c008b0306b022c0ada808b02a67022c09d9808b02664022c09116043c00458102d8116036b404580d2b811602eac04580b2a0116028a3045c5808e6011601893045c5804ffc1f20e103f81e40c3ee0d506681dc0aa04df907783240f206f024fc83b41920790368127e419e0c903c813c093fa0f906081f40f2041f907783040f206f020fc83b41820790368107f41c20c103e8184083f20e106081e40c2041ed07083040da061020fc837c18207902f8107e41ba0c103c8174083f20c906081e4092041f906283040f2045020f083141820610228107f41f20b503e81e406bf20ed05a81e40da035f907082d40f206101afc830416a07902080d7ec1c20b303d81840679e0c9057813c09202ff907082a40f2061014e782bc15204f01780a70415a0a902080b40539a0ad053813405a027f906082940f2041012fc83bc1320790378067e41be09903c817c033f20dd04c81e40ba019f906b82640f205700cfc833c1320790278067e419209903c8124033f20c704c81e408e019f906282640f204500cfc83041320790208067e417e09903c80fc033f20b704c81e406e019f905982640f203300cfc82bc1320790178067e415209903c80a4033820a904c8104052019bd054826407a02900cfc829c132079013806784182095030810402bf20a904a81e4052015,0xf410f1f0efd0edb0eb90e970e750e600e3e0e1c0dfa0dd80db60d940d7f0d6a0d480d330d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 13 then (if page < 12 then (0x7981cf9c0cfec0b604bbe05b025df02e816f08144093840a204dc2051027f6033015fe03b015fe03b019c101880a6080c405b880b40530406202fc405e029c405e02dc2041010e10108066080840330404201d8202100fdf01f807ee807402bd00a8037440a362031a1010d1010e2021a2009c4013080271006c200da200fc401f0803fc01b3c05e00f9e00f003de00f003cd01680366807401b6807401b3401a005b401a00589004c7013801e3805c00f3805c00f3803c00f7007801e3802400f3802400f1402a0059402a005e005e046efbf45e7fe04581fbf011607cf804581e3c0116070,0x72f071a070506e406c306a206810660063f061f05ff05df05be059d057d055c053c051c04fb04da04b904980477045604350416040103ec03d703c303b0039c0389037603630350033c03290316030502e402c302a30282026102410220020001eb01ca01a901890169014a0129010900e800c800b800a000880066004400220000) else (0x12c05601b007803501800b405200cd806b82dc1520a004c8063f01800bd05d02d013807d02080d6f80fc04001f40f407903600f006bfa0b005682a814808c0166b027813009704902180ae019b0038010007903081780a0019fb079834fec1ee0f3f507982cfd41e60d3fb07a83cfdc1ea0f3fb07783afbc1da0ebe7063829fdc1ce0a7ef073829fbc1ce0c7f7077839fd41ca0a5f50728317b41ca0a5ed0728317d41da0e5f10708347c41a20c9f10688337c41a20cff106082c7c41620a9f105882b7c41620afe1060828704142099db045dd822e7c1173a08bd0058028011c08c0446882c744143620a1d1044d88226841131600bcb045d5822e3c1171a08bc9054822724132089a904c82262c10f16085ea073019f7033811f4819c04fa40ce047ee069033e903280974819408bd40d2065,0x999092808d2086207f1079b073806d406b20690066e064c062a060805e605c405a20580055e053c051a04f804d604b404920470044e042c040a03e803c603a403820360033e031c030702f202dd02c8027f026a02550240022b0216020101ec01d701c201ad0198017601540132011d010800e700c600a500840063004200210000)) else (if page < 14 then (0x1fe0f907a03c41d00b805b81e39815c0a8053828810c02f014df01f808003f81f40d8066032017008403c01100780380120057f83e41d00e106c02e016e078e805c02dc15e0a904400a2f80fc04001f40f206c02e00f006b0007f83c41d00d005781c3f016808003e81d00d805c01e00e006a02400a76037019a0ca06201339816c0a8053828810c037014c001fa0f107402f01600ad05201c0059c00d604001d80c205e02c015c0a0046010005a800c003e810407c0380180082800c004001f40820380168083a01b00c90630310091f20f10760384152070f107083781b00c10306e83540c205d9602b007e03c01800bc05a0270120032900c803401600aa04d0248023f01c00dd06d035013807d02ac6013006102b80e006e0190047f83f41f20e806b83540f1f20d705c028013208800c005f901a80cc06402d010807402200f007002400aff07883b81d00e105801c2800c0040010407c03c01c7f83c41c20d806b82800c1820bf051021810807903b815fa01b00d70678324110048e405a02b014a0860427f83f41f20f607403601aa078e806082a414c0a404cea82e014009904b0220031f00a804001e40ec06802c00e00600290130023e015008003c81d00d005801c00c00520260047c83a01aa0cd06482200912905a01d007803801a80900297c07e02000fa07903601840aa03cfd06e81840bb6007002000fa06102c01340417c07e02000fa07402e013408202db0038010006102f01700b10007f83e41d00d705c02640f16104c016007002000c80580112c05601b006002f016809c04800f0064a40a00300100038018008b404c01d00b003c01c00d404802000c8050011a809c04c025412408402a8067801a808003e81840b0055028011006a02000a7e83c41c20d806a82800c1c00d404001d00c205c02c01540a004401000538019c08003701840bc058028013c08c02000774035c1a00c90630264110048d00580280116088fd07083041700b505801029e0e003081780b80580280083f819c08003f81d80dc05e028013c08c03e0077882e01520a604401a4051fc0b604001fc0ec06e02f00f8070037013005af80fc04001f40e806c02e010406bfe0f107603a01a00b00387e83c41dc0e806802c00e17c07e02000fa074036018409a03c,0x1a0d19aa1947187b181817c2175116fa1663161a15b7153914a2143e13da1391134812ff12d0125211ee118b112710d1106e0fd80f820f2b0ed50e720e1c0dd30d700d270cd10c3a0ba30b4d0ae90a780a4909e50974091d08b9085507d7078006e9068605ef05990502046b040803cc03760312027b0225018e011d00c700710000) else (0x12f07301d80dc068033811804d4907201d00d806803281100490c05002300c004c02000b0038018008003c20140088030012008002800e006002000b3502800c004000e00600225a050018008001c00c0044bc0a00300100038018008b0814006002000700300113702800c004000e00600229a050018008001c00c0044640a00300100038018008bf8140060020007003001157043011804c016007002000f49043011804c016007002000f2d043011804c016007002000f2f043011804c016007002000f29043011804c016007002000f61043011804c016007002000f4f043011804c016007002000f37043011804c016007002000f4d043011804c016007002000f79043011804c016007002000f19043011804c016007002000f7f043011804c016007002000f7d043011804c016007002000f41043011804c016007002000f490420110048014006002000b350420110048014006002000b2d0420110048014006002000b290420110048014006002000b370420110048014006002000b4d0420110048014006002000b550420110048014006002000b190420110048014006002000b7f0420110048014006002000b410420110048014006002000b798b7a0a20115bc2d3827803d698afa09c00e64c31182e8075bb8d8a0da02d6c706d016b771b1f631a7f621a774f19df4e19d71117ee3009802c010407001900b0023d41a80a504e0254108014a4814006002000700300114907001840bc05c02c01400414102800c004000e0060022f80fc04001f40e806102680f005b0007e03041700b405802b014009c02000f29e050018008001c00c00450018008003f810407002f01050010007f02080f00700300178083c41920b805482980512e05701fc09e041017809801d2c05601f409a03c01800b40494006002000fe04101e00bc04140060020008203801a80b4041fe0f106082dc132040,0x15b9155514f1146713dd1386132f12d81281122a11d3117c112510c1105d0ff90f950f310ecd0e690e050da10d3d0cd90c750c110bad0b490ae50a810a1d09b9095508f1088d082907c507930761072f06fd06cb06a6068e0676065e0646062e061605b2055c050504a1044a03d9034e02f70293022201d90175011100ad00490000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0xfc05601f40f4074036017007802d0120086f20c803401600a00490230023e41e20d80648310110048bf05f01fc0fc04001fc0fa07303701b007c03c9704b015c0ac03701b007c03c01800bc05a02a9402a00d003501800a404c0089402a00d003701a80bc052008a90448063e41ee0f306f82fc1740ae04f00be300e105082600ae03800c80500110007c83841b80d004c81838015008003c81a00c205e02800e00600290130066000e106c035419a0a003070026010006102b813c07003700c8022000f107703b01d0070b0038010007d03c81840aa0500107f83c41d00cf06081c23009802b80d405202000c8016fc0fe04001fc0f406e02b80fa5c0ae03700f806002f014801e000fd07c83b01b80c105a81f2fc0fe03f81f40ec06e02f00fbf41f20c105c02b4140040c705702a014e0a204300bc053f20e106082dc15e040aa03500fa05c02c015408803500cc001f20e806c02e00fe07702bc001fa0f907983a01b00d703c4001820b805b82bc140040bf05f01fc0fc07c82000fe07d03c81b80d805e02e00f80790007083601ae0cf05001832616f425c0ba05702880fe06e01800bc05a0220074b815c07f03700ec06002f016803a9c0ce03701780a004f013801eac0d603b01780b0057027806400f7903f815c05e01f00cf0837c0fe05fbf03f81de08003f81d80bc037017cb815c07f01800bc05402600753819c07f028013c0940460075f01f808003e81e40d805c01a80b69c0ce03f81b80ae050027811805f6a0a504302100520258c02600ae05501b80d40337807c02000f207603a01a00336f0afa09e04e00840332805401a007003701800a400f1804c016007001900b0053f81c00df06d035813c07f02bff03d81c00d806b833818c09e04b01fc0ac04f8003041780b705802800810007e83e41d00d505c02640f140060020008203c01b80c00410007c83841b80c90500182000ff06082f01700b7058028230098030815408203500c8022980cc03601700a004d02200b63009802c015c08203700c80225c10801800bd38210050027a9053821004f32097042005e64112048ea03d01b80d806b028012806002a0100038018008,0x18bc183217ce177816e0164815e41580155e14ee147d14261382132b12ae126411f311aa114610e2107e101a0fb60f600efd0eb40e430ddf0d7b0d240c650c0e0b670af60a920a2109d709a8093708d3086f07fe078d074406ed0689063d05d90582051f0488043103cd0369031202ae024a01e601820153012400f500c600a40000) else (if page < 17 then (0xbc03e010007903b0184092038014cb815c08604201b809e03e01b80c005300074030410c08403f81bc05fd80b0055023010c08402080f40596007f837c19e08604202000b00500105801c008003f81840b804f0105b027813009704902181097e0b8053828013209404402100311805a026010c08403c81840aa0088003c41d00cf05802bc0e1d00b805802a414408801a00b8058028ca03d81c80cc064027012c084022a603c41da0ad02e0134088031c804301600a0049023011004c016007002000ffe0fd07b03b81bc0be03f46013005802380e0040019004001f8019c08003701840b0057028013c08c0200074c02100b004401c009004001900a0030010005ff05802bc1540a604700bade15f413c09c03080865c0ae03901b80cc06402100f806002f01680980440120050013a016e0b00548290110028cd064831410c054bc03e010007f03c819c0b0038014fa02f016e0b50538290128034fd07883b81920a90387c038010007f03c81840ae04901c00a4041de0bf05b029c1440860135840a004d01680a404000e0045840a004d01800b404000e0047e83e41820b805a82c0140040ce05701b80bc050027811807c030017809b5819007603401840b0057027812402c008ff07c83c41ae0c905c01e2c00e004001840b00570278082800c003e810406e030017808003341027812406002f01000300114006001e40c204101f00e00610007c83c41ca0d005802b40e17807c02000fe07d03c81600ae055014c6410c04601b809803200e004001fe41c20c105e02e01600409a02d00fa07402080e006a02400a7983701b00d506202500a99008603401600ae050024811804c016007002000f7807c01f40f2068030816006a019b003800fa07903081540a00208003e41e60e806c035c1aa0788003e41ec0f307403601aa078b404201d008803c01c00d4048014006002000b3605b01fc0f204101c00dc04c01698043016008c0380130080032016007002000f4907002000fa07903081540a00208c02600f205801b8080032008003c001fa0f9068830416a0408003fc1f20e806b8304132078b0813c092037014806400f6c08603b011807c03801b809802c00e004001e000c105f02d41600a002046013007902c015406a01900b7d03d81e80f306902cbf81f40f6079034812408402200f007002400aa704200dc04f0007f83c41d00d005801bc09e02f,0x1b541ae31a651a011991191318af185917e91778172116a4163415d0153914e3147213db134412ee12a211d61180114410d3107010270f9d0f470ee30e7f0e1c0d920d080cb20c4e0bdd0b790b150ab10a3309c2096c08fb08a508010790072c06c8066405cd055c04c5045403e3038c032802d1023a01e3017f013600a000710000) else (0xbf03f80fe07d03701780ae03e01bc001820b805802800fa03d016c001820b805802800fe03f017c001fe0e106b8324140060c105e81f407b2e07f83c41de0ae01f00c005e0260077003200c205c02c015c0a004f02481100400088c83801980c803081700b0050027813409204401000300116007001e40c205c02c0140083e20d806483181520880244001c20d70678324140060a804c01a00b003801b80c005202000c802000f28054010406e02f0148090011f20f107703a01a00c10384c0110070024010006402c014006002000b1804c01840aa0350148064011ac08603c81d80bc057024809802c00e004001e9c0ce03f81840a004f02300bff41e20ec0740384160070ec06e034019408c0430210099fc08003f81d80dc05e02080f80780380180082320b603f81d80ae03801b80bc0520199482100aa04d01a8090018008002d8418008002080f80780300104a015003f01c00c005e029012003c011ac09803b01780ae04f024810406e0190047f030010007f03b01b80bc04101f00e0060020b0038010006102f0124040019b0038010007f03e818409e04d0104a015003801b80d405a029004001ff81f40f6079034819808402901100780380120055041c008003081780b00500104001fe0ef06f83041780b00500102f00f803f81f40f205802b81540539c08603701780ae0500278098032008003ca015003801a80b40520260045b02a00ec03e01b80c005202400c802000fec0f506c035c1aa0c606282580ad9806c02e014009a044018008001c00c00454014009a03801a80c005a029013008001c008a802800e0060029013009004000e00600233810c06e02f014009e04601300580100078003f41e20e806682c00e1d00d706a834019e0c90620122c00e004001fc0c2058027808258119056014007803001780b404e02401000300110007c83a01b00d706082dc0f12805400f407003001680a404c00d0044001fa0f907403541920b803c5f82f80fe07e038410007f03e81e80dc06c03080f8079c20dd03e81766c0b601d80e006e035017809802df20f106082f8132040f907883041780990204b81de0bf03700f806002f013003a5006801c00bc052024003eb033810c084024811f8019008003401840bc05802a8134092008bc03e010007903b01d00b0029ff06f03601ae0c605b82580add00d70678324132048fd05802a814808c04302100597c07e02000fa06c02e00f006a02500afe83e41b80d806a8310128054,0x1c481bd71b731b0f1ab81a891a0b197418b5185117fb17a4170d16a9165315c9156514ce146a141413b1131a129c122b11c7114910bf10280fc40f530ee20e3f0ddb0d6a0cf90c6f0c0b0b810b110a8709f0096608dc0885082207be071906b5063705d3052104f20481043803ef037e032702de025401f0018d014400e100630000))) else (if page < 20 then (if page < 19 then (0xc005602000d804d02080e006a02d0148082c00ff06f835c10006102c014004180080028013408203801a80c005a0200070023001580800360104070035016808000bfe0fd07903c41d00d005802880e1fa0f306e03601ae0d504a01529c0ce03701780b6050027813401d80080027812408203801b80bc04000c0047e83c81e20ed073028bfc1fa0f1074033c1600708003fc1e40f107403981c80ad05101c3f41ea0ea07302d4145d40e405b82d41660af053828be41ee0ef075039016e0a2ff07903c41de0e40516d03581a80d3049015c0abfe0f7075039016e0a2ff07c83dc1d40e40517f83f41f60e6072028b981ac0ce0638218108057cec64d0217903a81cc0e405173035819c0c7043011b9819c0c8063821808d49028013c05e02d010003001119028013c05e02901000300112805401a007002f014801f0416e0b0054822c05d4803c81600a00490230110052008bf03f810007f03e81ac0bc03e017df81fc08003f81e80f206102b80bf11836817407f03e81ec0857807c02000fa0790328160070029b7857d060828403c01c8003c41d00d005801f40da02dbe03f010007d03d01d00b802d8003c41d00d005801fc0de02fbf03f80fe07d03c819c0bc03e017d840fe061017808003e019003df01f808003e81e80b802d0158037b81ae0d0067832811c04eaf808b9904480a3c41a204e02646418004101f00e006a02d01050018004101f00e006a02d0104b82500ae05401b807003001780b40520260070034011fe0f906082dc1600a00204001fe0fd06082dc16a0b00205f410004101f00f007003001046410004101f00f00700300104001f20f4074035c1700788003e41e80e806b82dc16a078a703380dc05e028013c02e007fd078830416a0a90500102f00f804001fc0f207402c00dc0332c05a82b01520a503e8134078030016ca015006802080dc052007be83f810007f03d01b80bc03ea403200b005002781240880078003e41d00d805c01f40ea06902afc83c418209903e810007b26042019806c028013808800d7c08003f01820b8058028010007d03a01b00b802d,0x181017861715167e16011591152e14bd143313ea1394131612cd126a121411cb1175112c10e3109a1044101f0fe30f9a0f510eed0e890e320de90d780d070c960c3d0bcc0b800b1c0ab80a5409e3097f090e08b808a0087e084f07eb078706d5067f061b05b7055304fc0498043403de036d02ef0298023401d0015f010900a50000) else (0x7f03c41de0c003f81e40c205702080f8070030ce06002000fe0610278118082038017ec02d414009904b0220031fc0c004001fc0ec05e027810407002f0107e83c41da0d40628213f81c008003f81d80dc06102f01600a003e0106002a00f2068030810406e03001780a4011e20ef03f81be8208402200d405a02400c802000b29042013409202400a002000b7e07f02000fe07a02f013c08202f8003841b00d0050017c0ae04fe006b02000fe07903081780b00570280118040016a703380da05e028013c09a046022803ba01700a9044021810803601700a25c0ae01f00c005e02a013001e580fd07883041700ac05001b009a03501680a66c0b603b00e006e035013009402c015e006b02000ec06102f01600ae05002300800320079b02d80fe07601c00dc05e016003c001fa0f207883981c80d006782c0144070fd07883a01c20ad0387f03bc1c007f03c81840b004f02080defc0fe04001fc0f206e02f010406fc00ce04001fc0dc06102c014009e046010003bd81ea0f306f03601ae09602b53819c06e030815c0a004f003f403601ae0c9062012008ffe0f1074038415e070e406a033018a084d405a027012a08401acb015807d02680d406002d01270307201c80d40660327b03cc1bc0d806b835412c0568003fc1fa0f6072037817c0a705101fbfc1ec0c105b82a414c09601b62306b02e816c07903b80ebfc1fa0f1074034015a070e406a033018a08402a8137f41f007e03c816009203500c53019806c02e014009a049002c001fe0fd07883ac1d0070fd07083541920c10305581ac07902f01600ae04601b801e580ac036013408203501680a7c416202e0164b815c06e02080dc05e00e003d240a004f02080bc04000c0045301fa0e106e81ac0a004d0220032e01680a004e026412c088042015406a018c4036815008a02c00e00340140049702b808203b01800bc05a0260076002000a004d02080e006a02d0100038011800ae03c81b80c204101f00e006002f013003b5c1700a004c8250110018a8028013407003501680a404c0200070022580ac036013407803501680a7f41e20c105a82640816c08603c815c08c03e01c00dc04c00e004001fb01b80d5066832411804ca0821009a0490120050010005a082100880350168050010005f505a02b014a0a204200d405bd80b0056829011602c,0x1ab31a1c199f194918bf187617df1755172616b5165115e0157c14d8145a13ea138612ee127011cc115b10d01087100a0f990f020e9f0e3b0de50d9c0d600d170cb30c670c040b860b230aca0a740a1e09bb0957090008b7084607e207b3074f06eb067a05f00580050f048503ee0398030e02aa026101ca0174011000ac00490000)) else (if page < 21 then (0x7883b81d00e106081c3b41680a504200b4049900a804c022410c084e605702a014e0860137302d815c0a7043009ad013809804a8210029ac09e04c025c10c016d605b027812e08600b70030014209e04e0262f00fe07b835c16e08003c81d00d0019ff07883841b80d706a8182820ae03700f806002f014801f841ae0d0064822c09dfc0f106002d81600a8051022c10c02efa079835c1aa0b705aff82c01540a6047022c05de20e706c035c1a00c90620123e81e20eb06502bc15be40f107683981c80ad0516001f40f20500268104070030016808001c008c004001fc0a004f02080e006002f0100030011ec0be05c82dc16a0a604b00daa010c068023010406e02900c803800f3608003f81820b805b02c014007f03c80e006e02600b51027813808604201240137e07f02000fe07a03b013c07dc0c0fa072036819809b2c05601f409a04101800b404980086040011808203801b80bc040016004001f0015008003f81a008203801780a4040007e706f03601ae0a704b015be41e20a90520264110028ed05a02b00fa07401c00d405a02900a00338019c08003081780b6050027813408c0200076002000a004d02080e006a02d010005c00f580a8036013407803801a80b40520260045801c008003e81840bc04d0107f02d815c04101fff03841be0da06b033813c07fa0813c09a0300178080018008ff078839816c0a8050824810c08401700a7f01820bd05d02d015809c03efa83a81cc0e4059828b0016807d03c81040700350180090040014ae05401b80d003e01c00c005e029003e002d80fe07902080e006e030013008002de20e706c035c1920880245102781380860420018009b00d6050027813208804302100a803400c53019806c030817c0b2050027813401e00cfd06803241820a004302100c0054ff05f02d81600af05502a014408e043021005d4006001fc0f204101c00bc0414006001f40f204101c00b40412805400f407003001680ac0520260047b03841b00d7067832412c056f207883bc1c80af0517402dc15e09904402181080289b02d80ec03e01c00dc052019003d200d005802a813c09a049004001ed810c07902b813c07c03801b8098010007ff07e830416e0b50205f81fc08003f81d80c204f01b80bffc1e20ef07202f81700b705a828812c036,0x1a571a0e19c5197c193318ea18a11858180f17c6174816f2168e164515c8157f152914c6147d1427139012f9129612191167111110ad10610ffd0f660edc0e860e300da60d0f0c850bfb0b970b5b0af80a940a0a09a7095e08d4085707cd077707210697060c059c050504a1043d03bf035c031302b0023f01ce014400fb008a0000) else (0x14e07783380bc050027811805f4c06e83300d805b028013c09a00c8003fc1f20f306c03541520788c811806e02f00c801e300f906c835c18009801c006402c008e004c02000c205e02c012407002000c8058011ec0f306f03601ae0be05b829812c05601b6402600d0057028012407002000c802000f9009803401600a004901c009c040019004001fa81cc0e406b83541a60a2e0617807c01fc0fa0790350160070029cc0628210092045f107083701b00d00608183fc1f20de06c035c18c09602b50018007f0308104070037006c6013005702a80e00400190040016000f907a03a01b00c005a02a013007801c4001f20f407903c41d40e406c035c144078a603b419807d02e014009a0440067883601aa0c906002a00c205900c53019807d02e014009a044016e002a010c08401c80d7f81ee0b603b815f8018007d030817809a04101c00d4061f20f704201dc0ae004ddc57d05101f40c205d02100e804401e8003e41ec0e806c01f40f00758003e41e40f107403981a00ad05101c3fc1f20f407883a01b00d703c6282d01500a505102181094408604200a4013e20c003c8167c41d60b005782a814c08e0176001f40f204f02681040700300168080010007a20458218108019004c001fe0f207883a01cc0e406802c015a0a2f205d02d0166032fe07b81e40efa80c50228017b419806d016e082e40f0039bf02080ffe41ea07d03af0033819006102f01700b004f026812408c03001000380117e08003f81c20dc068028010007f03c81b80ae03ea7052019c0c802f01740b004f026812408c00e0044001f20e806c030416e0b005382800f00408003bc1d00e106c033c1920c40500180091c009803081780b005502680e006a0190047e03000fa07903601700820350180082aa09804201600880380120064028005ff07c83c41d00d505c02dc0f17c07e01f40e8061026810405b6007002000fe06102e015c0937e07f01fc0f206e030815c07d4804c82240d0058028011bfc1fa0f107703a015a07080030416a0ad0548280081fe0f907883b81a00a90387e83e41e20ec06482c00e1f20d505a826412c08800c7c83c41dc0e105802a40e1f20e806a83341920c602449814c06601700a004e006,0x196118fd188c182817de176016c9163f15b5151e14c81448140c13b6135312ef127e11f3116810f7108710230fda0f9e0f210ed80e580df40d760d130cbd0c810c520bef0b580b0f0a840a480a1909ea09bb098c096a093b087d07d8073306a8061d059305160498043503d1036d030902b2025c020501af0159010300ad00570000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x14e084013801fe41d00b005482981320880145b82cc16009704580bad811604101f80bffc1f20e8070836016e09903c5301e20ed07583a01b00d4068026410807d0168013f81f80fb045f883ac16a08b0164001f20ea07403601ae0b505102640f1e20d0054828013208bb40420154032015002520190068030815409a04900cf883241520a401b809c00f40060020008203b01c00c00414007f83841700b7054828010004101f00e0060020a6033010c06c030815409202d00346013005802a810406a0190045201a80cc064022c0d00580248023e41e20e106f02801320609702b80fe06e01b80bc05200ed406401f40e806802c015409a04900a0022e01600a90530220050025002f4030416a0ad05482200516007c038010006102e0124040019b0814009a041016808001c008b0038010007f03081700ae055b0038010007d03081540920209a02d00fa05501e00e006a024002d801c008003f81840aa04f0107881e40820398003841b80d005001fc0c005ff107001e4082039e00640218108051df06781840bf9e0c70430210092047a4032014409e04e021810805802a813c09a0490068022900c802c015409a0490230023c419e0af0500230111d80d0066832811806102e8157f01c008003e81d00c2058026810405bde0e706b82f81700b704b00dac20c802c01540a004d02480c005a020004001f100c805a02a013008a03a00f007002400a0026402180d0058027812408c02600b003800fe20e705c02dc15208801450018007d03081040780380168082000ff07b03c41d60e806f01f80e1fe0e606082fc14e0860134001fa0fa07c83701820b503e7f83841bc0d806803040c1bbc1e20d806081fc0be04fff078830416e0a90500102000c105c02d814003f018c001820b705782640814906002a0100068028010407003001680a404000e0045802000e106e03601a00a004001700b005000ce001e40c205002080f807003000700300111902a813406a02900a002000b0007c83cc1d00b805b82d40f1ae0d505a82a41320960440062000f1074033415a0708003f01f20e807203601a80b805a01e00e9a807403401700b005702a814009a04900a002000f5606b01d80bc057024811806e019,0x1971194218df1896185a17f71752172316e71669162015d71573151d14b9141413a3133f12ce12781214118a112710d110600ffc0f980f340ec30e5f0e300dcc0d900d540d250cdc0c2a0bc60b7d0b1a0a9d0a3a09a2090b0881082b07ba074906f3068f063905e0058a053304e90437039f031502b1024d01ea01a0011500710000) else (0x5201fa0e1064022c0f206802868030414008b03c80e406fa00c10500264116028fd07082e011607902000e4033b00d706a830015008b01c8063e41b00d706a83441160390148062500c1054022c0d003801870834018c08b03f81840bf4806b834011607f03401840be0580280138092008bf03e41ee0d704582000c204f017fc83641aa08b02b5381c20ce065023810c08403701780a004f024803800fa80b404e0254116084a904581f408203da904581fc08203fa0030015208b04001f40700300107003581a008b02b811c00f2c056022c0fa06c02080c005200c002d501a807402e015c0aa04400a5f01f80f907a82000fa06c02e00f3841a00c90458150099aa0d0065023011607d0308174098045dc06a834019a0ca046013008b7c0b0053022c05d6007002000c205e0248067fc1f20c105782a413208b0207783801ac0d0063022c09d60070022c10007d027012408e019003e0822c0520270026082c0116029013801ec00e004001840b80500248066d811602f013801e5c0ae03f80c005e02d013009401c00d8003841b00cf050022c0c0056d806b03041700b60458220031c80b4054029411748064022c0d0058028013c09a008ec06a834011604cf907b03a01b00d505a82640f14e07883a019c0b804c822c108078037013c08c004ff07c83c41b00c905c02dc0f14c06a83301920c503601700a004d02570826411608400270832811c086042012408e007be03fc1f80e106f03601a00c9050022c10808003c81b009803c00250018008003c810406e0300178082d811607902b811808202f013002000fd80b5058022c059c209904582100e0004a003000fe06102080e005fdc0b705802bc11602efc07c83a01c20d806783341820bd05c02dc16008b0384001f20f107403601a00b805b82c01440780384001f20f107403601a00b805802bc1440780387e03001740b405802b41540a404e023011604101653819c0b705802bc11607f02f014008c00ea003e41800b904c822c07002f0168083c41900a804c81e409e04902080c0052026004001ef01600aa052023011602cf1068033c140099045821004e004d0050026411608403c81a4092004a4032011606802c013c00f4006001f408203e01800a4033c20df04302100be04f,0x19eb1987193118e81885182217b2175b1705166015ef15b3150114b8147c144013cf137912fb1297122611dd116010fd10c1106a10070fb10f330ef70eae0e4a0e0e0d900d2c0cc90c8d0c1c0be00b7d0ad80a7509f709bb0958087f080e07910755070c06b5066c05bb0523048b03e7035c02de023a01e40174010400ad00490000)) else (if page < 25 then (0x9603c416208b03e8134082005e004001fc0c205c028013c06002f01000300111607d02080f4051dc0d7068022c09dfc0f1077030011602e8003f41e20e006a822c082039014ff83f41f20e806a822c0f0056b003fc1dc0c904582000f20500270082c00e0064822c10007f02e0140041e20ef076836017008b03c7f83601920b8054822c0f0070f906483001720a904581c009a038002fe03001740b405802b41540a404e02301160350165001f20c9060022c0fe07001f00e006e0350107b83d41de0ea072028b4019208b03f81840bf0007c83d81e60e806c03541714007f83e41b00d006002a411608003800e0041fc0f106002d815008b0174601fa0f1070836013008b04081e00b004101c002000bfa0f9078832415a0708003e41e40f107783a01a00ad051022c0e002ef1077830016c0b0054022c0f2068030fc83c41920ad04c822c102041ff07e83e41ee0f107403401600a203874822fc41a00c10548264117f20d006403041720b0054022c083a00c805802a014009804582181095008b034014009e04d01c00c005e02d0107883bc19e08b0177f83c41c208b0275001800b0054822c0fe07902080e0060020a0822c09e04d01800b40520250106802c01160410140086500a804581a007003001780b40520089602b011607d02681040600290060016800c0054022c10007d01a80c0041f20d90458167b016008b03e810407b1807c830417208b030812400b6007c83dc1c00b704582000c20490105301e20e405802a011607d03081240580058003201600af04581c009d7c07e03801a80d004582000fa07901e00b6000d706a833414008b0307f03bc1ae0d0054022c10007903401840a004e02480dc05e029d7054026412e08b03f81e40d002f0148022000de06a834014008b0307303381900c7043013c0936808b00c805400be20e106c032418208b03e81740a960070022c0fa0790268083c416208b0165001e20c004581f40f20290128082800d006482a414008b04001f4070019ff058029811602efd06a834019208b0264581e40c2059fd060822c0f2059ee058029811602eb003fc1dc0d004582000f205002700834015208b0440184043fc0ee070034011604e,0x193418d0183917fd17c11778170716a4162615b5155f14fc147f13db134312fa12b1124d11b5115f10ad10640fcc0f4f0eec0e6f0e5a0e110da10d310ca70c6b0c2f0ba40b330aea0a6c09ee097d094e090508a108230798074106b6065f0594050a04b3045d042103b1035a032b02ba023c020001b70188014c0110009200490000) else (0x16007e03c41c00c004582000bc04101ed001800b804582000fe04101c80d4040018f907883641920c0054822e900c802c015c09e04902200222c0d0005be05b82c011602e013fe834018808b0265201ac0ce064022c0d006102868030416008b004fe022c0c205d02aeb83541700b705a8280132018d004581840be04e024811f4019208b03c8164099f80f1066830011602ce006002000fe06102e013c08203c0178082c00e0068022c10007f03c81700b0041f105802a011604c0167e83c41c208b0266402b80dc06802c012408803e01800bc04c0210044001e60b805b82d41160788003bc1820b8058029c14008b01880b7401820b8058022c0e006102c8067c81e20ef075039019e0a28003d81e80b804581e2000c9060822c0f0015002ec03401820b8058022c0f00708003f417008b03c00d402a005ff078830411602efd078830411602c8003f41aa0c906082a4116078ff078837819208b0274001fe0c904580c40530007f832416c0b0053822c0e0026ff06082a411606102c8067c41920c104c822efc10007f03841b80d006082e016e0b004582000f205702000bfe41c20d9045805400b2a08b00a80176018c08b026811400b1804c022c0f206101c00500110007083601a00a003f81800bf1808003841b00d3068031c140098045816007003700a0022f01680b0054022c059f20f5045806402a005fe07c83841a00c105802a011608003b01780b804d02200c7f41f20f107783b41c20d806082c013008b03c80d00332c08003e41820b5058028011604d02000c00491804c01e40b004100c80500110007083601a00a003e817409bc20d804c822c09a045002e0822c052025002d48294116025002c601f20e106c822c0820380040017bc16c0a9053822c05fec0ef06b82f81700ae0540258116036017ff03b81800b004580ba800f1068030015208b03f81e4061fa0f1070822c0820318003f41f20e80708354170078fd07883a01c208b03800b3e417208b02080e7f81c008003f81f40ec06e030817009e03e0107f83f41e20ef06c035c116078a003001600a904581fc0fa038,0x18151797170c16b61652163015e715ab1547150b14cf146c141613cd138412fa127c123311f7115310fc107e100e0fb80f6e0f170eb40e500e140dd80d740d2b0ce10c700c1a0bde0b120ac90a9a0a5109ed098908ca08810838077a06c9063105cd0569051304d7049b042a03e10357030e029d025401f0019a015e00c700640000))) else (if page < 28 then (if page < 27 then (0x1e20b5058022c0da02cf106a834011606d02668030411607902080e7f01d80c0058022c059fc0f1077038018008b04001f40b000cfe0770380116061028d801fc0f1077038011608003e8160041fc0f1077038018008b007d801f20e006c02dc16a09904582000fa0780248083f81e20ee070030011608002480f0019f80f1070022c01a005f907083601700a904581e00e10007c83601920b804581e00e00288003c41da0e806c03401700b004581e00e10007003641900b004582000e005802b8110041b20d7068033c19408e02b813a000e006b032016008b038013bb81a00cf06502380ae04e024811ff811608103081078019008003081600ae04f0248110040008fc078838015a08b0267c83cc1d00d806b8354170078fc07003501a00c80458133f01d80e0068022c099ea0e006a034019008b0267c83d41c00d006402d411604cac04201b008803c01800b40480140040016000e106c033414007d02e8156000f907082e011607800c805400b0006082f81780b80205201f20e106c822c0c20058003e41ee0e6072030416a08b030817409bf20c104581c0072005f907a83801aa0cc064022c0a004f012006400b0007c83bc1d00d806082fc1600a7051028010c078020009b801980c804201840aa050027813409202400c802000b0007c83c41de0ea07203801b20d5068032017008b03e81e007202000cd581ac0b604581d80bc0570248118033c00d4068031011604ce004201840bc05802a814009a0240100050018008002f882c015008b00680165c100077833c1900c105c028011607002c015c0a004f02200c004c008ef06b032018e08602b8127c41de0e006b034019008b0275201de0e006b034019008b02c0110011f20f707783b417e0b805b82c015208b0144001f20ef07682e01600a904b025011607802080e40500198003e41de0e807382e016e0b505802a412c07801b00a3bc1d00e705c02c01520a40147c83841a00c806082e014008b03c01c00c00400140017701a80d0064022c099f20e106e83401900c105f82f41700ac054822c0f00700140016000f907083641900b0056022c0e006c01e0090010005ff07c83c81e20ef07682e016e08b03c5802000f107683a81cc0e005c022c0fe078030816007202900cd3819c06e030815c09e0490076e03501a00cd064022c099ae0d105c02501160188003c41d00ad04581c00990007c83c81920c105c02dc16a08b03800a2900f9070836411604f002fe83c41da08b0264001fe0fd075036017008b03c7e83c41b00c0054022c0f0039,0x1d1d1cd41c8b1c421bf91b7c1b331ab51a5f19ba193d18f418911820179516fd169a163615c6158a150014b7145413fe13b5135f12fc1272120e119d115310fc107110280f910ed20e210d3b0cbd0c740bc30b7a0a940a3e09db095d08d30814076206ff064e0605053a0488040b033f02db0285023c01e5015a010300c700630000) else (0x3f81f808b04001fc0fa07603a01b80d806603201780b9fc08b03e81ec0cc064b0052022c0fa04101ec601c20a104c015407001900b0022d811601900b801e680b403e815407803801a8090033820b405802a011607d01eff02d010007f03e81b80bc03801b80d404e02400b8052000c9060826011608003c01840bc05c02c01400700379804001840bc05c02b814007003700c8022800f905c826411608003e8184061c008003e81840ae050026810405a0290070022b015008b03e81b00c205002080c005e0058c026011606102a8080010005ce808b8b03f81f40f60660324001f20d8060822c0fe07702bd8022c0fe04101f809e2c0f2070002cb01f80f106a834018008b02600f00600240065f02f00fc07c02000fe07d03c81d00d805c02c00fc0530007083401920a004582240fa05d02a81333010806c02e014009a04401200500100058c02600b004501c0080032008002c001c20d0064828011607d02e8136c41160790348127fc1fa08b0308146c00ff070032411608003081700b0020a083c416208b02800f006002000600174019208b03e81840bba00c904581840ba03d01d007ae011608802080fc05001fb003f41c00d0064822c10006102c014009e03a0107f83f41e20b004581c0082031b083fc1e20c005802a411607903801840a004f01c003001161028013c08202f0100030011a20cf04581e40d34007883401800a904582000fe07901c5801c00d0064822c0fe07903081074019208b03e81840ba04cd8a0f306d01980c804f026812fc41c00c1045813805dfa0f207883bc1da0af0517f03bc1c20d006002c011606ff107083781a00c9050022c0c205d026ff83841800b004580c6c010007883801920b004582000fe07003081600417e07f02000fe07a03c81d40dc06902f6c506d01c80cc06402781340977e0a703f819c0ca04001fc0fa07603701780a004f026010803c01c009003a000fc07883801a00b0056029c11608803c813009003c01800b40480200064041e20e0068030417c0b004581e409802d0100032fc0fe04001fc0f407903a81b80d203eaa03901a80cc06402100e805c02b0115802020f1070034018208b03c8082020fe07883b41c00d0045813a980fd07883b41c20dd028013408800cf107083701ae0c10500182680c105a02c014808b03e81e40700350120053c41920b0054828011716039002e082d41600a904580b3b01c00d006082c01160700267003401820b5058022c0e006d,0x1c321b811b381aef1a7e1a4219d1197b18ca1818178e171d168615fc15981580153714d3148a145b13c31311128611fc118b111a10de10a210240fa60f5d0efa0ea40dff0d9c0cdd0c790c3d0bbf0b4e0af80a920a4909f30990091308ca082507a70741064e055b04b6043803bb034a02e602680212017a0131010f00c600630000)) else (if page < 29 then (0x9704a01820ae054028813c09c045821810806e01f00e006002f01480980111807e83241820a904c022c0f0061014d801c00c904582000fe06102c0140041c20c906082a41170007c83d01d00d806b82e016ffa0f907a8340190098045816008c02000b6402600c205802b813c09204401c00dc032008fd068022c092045002d7d04e022c0c205f02780e805a00dafa09c04581840be04f01d0072c00fd07203801a80d0064022c1000610280083e41c00d006002e41600a9053822ec20c0057022c10007f03700f80600260107f834011604e024811c00f0007f83e41d00d705482640f1fe0fd04581e00c2059024fc83dc11605601b7c82c01520a604580a00311906a01d00c205802a8134092014c005b02c014c08b01758029811604101f80de920c005b82c015008b04001a00700300107c834416a08b030816409318051027813809804302100b005701a80800320080025001800b805a02c011608003f80c00414006002d016008b04001fc0700300104601b00d406882e016808b02c0104040008d806882e012808b00c7f8304160098045816008c03701a8098040016004001e000fe05c02d81680ac052822c0f00358c026011605801b80d4040008003fe83041160780308164093fc0fd077835c1a00cf06082d816008b04001e40d006101080223009804581e40b0037010002000f28054022c0d00380180098011e20cf05b82c011602eb8050026412c08b04401840ba04d00c7e82e416e08b04001e40d006102480630010c08002301040700370178080032008003d801c00d6068033c19008b040014004160070033811608003f81f40c204d0104a016a0a8052821810803801800a404c008b4e08b030817c09e03ae0064030417008b04001f40f006802c013c04160070030417008b04001f40f006102c013c092020c105c0264116078030817c09f6007003541820b804582000f00580278083fc1820b004c825c1160780205801c00c105c026411608003c016009e0208c026011605801a80800100058c02600b0035010006402c008be03f011608003f81f40d8066032017006b6107f03401920c105b02a013008b04001b80c20350184601920c105c826011607802c008001100064830411607800c805c00ff20d0064822c11004f023801e300c1058022c11007902c00a004e02000c801f841ae0c105b822c0f10006082e01600ad054828011607d01ef083401160490228017e41c20d0064030416e0b004c022c0fe03ffe06b01fc0fa07603701780b005702300f802dbc0d6068032011604ebf82600b0038010006402c008,0x1d881c951c171b991b5d1af91a6f19d8198f191c18b6181e17ae172316cd1669161315d71581151014c7147e13f3139d12eb126d11ef1164111b106a0fec0f7b0f250e5a0de90d850d3c0cbf0c420bab0b2d0aaf0a2409d80941089c083907ae074b06c0065c05f8056d04bb043d03d9037602de0295021701ce014400ad00640000) else (0x70832018008b03c01c00b2028003fc83d41e40ef07503541800a904581fc0dc03801b803800ffe0e10640300116028003d201a80c8045816009a0490230022800c0054822c0fa0790180083841800a004580a3841900c0058022c01e0078003841900c004580f807003501800b4051c20a904c822f84116009e1066830011741080038415808b03e8104052020002cd82000d806b835416c08b03c00f807002d0148094033e40ed07303341171807c83841b2098045815c0700208c038416e0a904c022c0f00410104601fe0e105b82d413008b03c00e0041800ae05401f40a004101b80bc05a02900c8038011680a804581f40aa03c01c00b404c0190044001fe0fd05702a0116078037014009a04101c00b404000e004001f84116051a0030011607f03e80c005a02000cfc83841b00c8060822c0f1f20e1060826411607880034011607d0368136680b404581f40aa03c01c00b400bc20c90458104073820bf01fcb81de0e105f822c09c03001780a400f2e077838411604e02080c00520078b038c6013007902b80e0040019004001f841be08b03f017e900e106402b011606c02c015409a03c01a80c002948064028813c09c04302100b00500278124088004b904581e0072019fd07c83d411601900afc82e416e08b02080f405b1807f83f41b00d704c022c0f006101c5801c00c904582000c205802800fc07a03a0104641c008b04001e40c205002780e806002000c803a3009804581600ae05501c0082820a804c01a00b003801800a4040019004001e300ff07e83e41aa0980458184070037ff07e82e013208b03c01840b34006002d01600a804582000700300104001fa0f9074036016a09903c4a01fa0b005502a011808604200e006a03001480980114006002641160880400168070030014008003d18080032418209804581e00b003801046013008b03081540700378c026011607903080df0417c0b6054022c05c029,0x162315b314f5149f142e13ca138e133812ad127e125c122d11af10fd10c110500fdf0f610ebd0e330d5a0d380cc70c710c280bde0b6d0b310b0f0a910a200a0b099a095e08b9081407d8078f073906bb0623057e051a0482040403a1032302bf020d017500f700a000560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1909 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (7755+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7755 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7755 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7755 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7755 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7755 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7755 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7755 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7755 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7755 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7755 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7755 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7755 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7755 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7755 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7755 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7755 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7755 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7755 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7755 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7755 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7755 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7755 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7755 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7755 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7755 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7755 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7755 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7755 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7755 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 53, refAt (1856+i.val) < 7755 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 1909) : refAt (i) < 7755 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_15 : i < 960
  · by_cases hp0_7 : i < 448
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
      · by_cases hp3_5 : i < 320
        · by_cases hp3_4 : i < 256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases hp5_6 : i < 384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases hp7_11 : i < 704
      · by_cases hp7_9 : i < 576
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
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases hp11_13 : i < 832
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases hp15_22 : i < 1408
    · by_cases hp15_18 : i < 1152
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
      · by_cases hp18_20 : i < 1280
        · by_cases hp18_19 : i < 1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases hp22_26 : i < 1664
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7755, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1909) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7755, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1909
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61103198159417c6030505108376c19ee05a502c18015409ee060302ba8041c0cf20d6906a381cf4192d0679867b801541d5a0ddb02c1815c4017205d902c08190c0bd20c4d030880c6c06ea056d00028261c170600f3049281614019a06eb02b44180e1d5a0ddb02c1815c4023e0ed902b0802e41daa057706348180a060b0305030c81b82060b030502b7815c417c60ed902b0817641d5a058103218047c0bd20ed502bb83b5c1d82064d0626818740c2606110310815d41dba0ba904cb82e0c191e0585033c83b2a132f057502b883b640ac205d9008f83b5c1d820ead02c0803dc02620ecb05608251e040601208370c0c140ade0571008f83b640ac200b902ec83ab40b02064302f483b540aee0ed7076081934189a092d02b98158c0c6a06390319818dc0aca07ed0560830fc05b200f700988059405320eab0014815f40b3a059700088299c07fa071702d5816a40ad2073304ea81cd40b0a0d79039b82f94042e0589039082504050e013b009c8251c0d8a07b08182c15c417c6011f076c81584017205d90756816040c8605e9076b81b840c32030503f682b04187e00f7071e41fb60b06036d030141b86023e0045076c815840026057102ec83ab40b02064302f483b540aee0ed70760831340c3a06130308818840aea0edd05d481d340ef6041d85c180d8e0b560c888182c3ab40b02064302b88047c0bd20ed902b081764017200450009828940b060a8505f183b5c0c9a0613030180c5c06ea0e5902b6816b418ca00fd03a6838441d5d011f876a815dc0ae20ed70756816040c6a06130308818cc0aca0567032183b640ac20edf03128047c1d6a030501b18160c150a036d063480dd40ade0a2102b68004c0dc2058706468107401ee0df902bd41b861dae0ead02c081934189a061304e38310408ca019902b5838441346004703b0410760c2605650319818440c6a0ed502bb80c14023e0ead02b3815c41d6a036302c1831a414420ed902b080db40ade001301ba815b40b02064305f1832340202041d02be8090413b20eeb004d410761d5a058102b38190c06c605830542827c40ae2011f075a80c1406ea056d06468184c0aca06330308818d41daa05770634828841db2056101b6815bc002606e103318103c09ee0edf031283b5c0c9a0c4d0533820840b5e0e11077381d3415ba065305b340d8e060a0571008f83ad41dbe062502b383b640ac20ead02c0819340c860c3b076a815dc1dae0ec10626824b40ae60563031a8184c0c2206390319818dc0aca0ddb056082884083a0eab040a832840052057d02b78005c0b2e001101fe8215406c6056d05b5800040af60733039a81cdc0b12072103f68161c191a02d9014c8265c0ad209d502c2835e417ca0217011682504051507ed82be83ab40b02064d0626815940d9a0685022d8109c09660663032981bde15da03f2820ec3ab40b02064d02b88159c0c860c3b076a815dc1dae0ec10626803dc083a0c8f07708161c0b0a0199033cc27540ed605ab02b4410760ae2011f075a83ab40b0205670321819e2060b0571008f83ad41dbe062502b383b640ac20ead02c08190c189a06350309818440c660565019181e1c0c060ddb0510810740142030502f1836940ad609e302c381bdc0026081a8182c107401ee030502b38047c0c060ead02c0819340ae20643061d83b5c1d82076b0647806640b0d041d81828184c0aca06330308818d41d5a0567008f8180c1bb60a2102c082b040c860c4d076f818940646078702b883ad41db205610326830ec1daa0577076b83b041d5608150014815f40ade09e302cb8299c0dee05e3051881dcc191e0ee102c38161409de06cd034281194096604270220826ec155a007c8182c184c0aca06330308818d41d5a0567008f8180c1bb60a2102c082b040c860c4d076f81894064607870190815c41d6a0ed902b08193418760ed502bb83b5c0b6605bd02d5815a413aa03010182816141af2056d010b83b8414520009054e803dc01fa057b00d7810741d56081502be83bbc14d605868301c3ab40b06040f06b44047e1dbe062502b383b640ac20ead02c08190c1daa057702b883b5c189a06350309818440c66056502ba8180c14420ddb06c381694020e0583027b8047c1ad2032106a38325c1932073c808fc3ab40b02061302b2818cc0c2206350301828841bb60583027b815d41daa05770083816941b0e0567076c815840c860571076b831340c3e061b031b80dd40ada0005008f816dc0332058705f1832341db6073902b48326413aa0c6680ccc3ab40b020c4d04e3831040b62056a808fc159c1db205610309815940c660611031a8180c14420ead06ed8160c06ea056d00028157c06da087302c08190c150a04f702ba83b540aee010702d2833dc1b0e0edf0326815c418760ed70626828ec192e002703f680664023e057d02bd8208418aa0c8d02c38116c08c2042702508254407dd0c558756816041bb60583027b83b5c1d82064d0626818440aca071704c28178c18aa05688646c159c0ae20be30756816040c9a0643061d83134190209250644c32240b090a3b876a815dc0b4a0d870756816040c9a057102b38190c18760ed70760803dc0ed606798646836940b0a0c8102c34180e0aea0edf03128159c1db205610756816040c9a05710321830ec1daa0577076b83b04189a061d0309818440c420ba9076e83b940b0e0ee9056082d1405b20db5007b803f402620299075582054005201230090815f40ade059b0301807dc1dde036302b6828ec0ad209d502c2835e417ca021706f0819e21ddf056f02b382f8c189a061303088278c0dee05e30384801f4043e0c788774c3ab40b020567032183b740c420613030e815d40c220ba9076f818941db205610326815c418760ed706268157c0c6a063302c1813dc0dc20a85077483bb41ad2032301ff810240f0e057d02bd81a7c0cea00150691820621ddb05610756816040c860613030880db406ea056f02b68004c1c360af903a983bae0f0e0e588774c3ab41dd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xed502bb83b5c1d5a05810626818740c420583076581fb406da012702ba835a415320ba9061983b8a0c070ead02c083134060a058704e3815ac0332064303668119418820571076c815840bb2011f02f483b540aee0ed707608376c19ee05a50029825340ee60ecb05bc801f2060b0571008f83b640ac200b9076a815dc1dae0ead02c0818d40c26) (ReplayFast.packedGroup 1 0xd8e1d5a05810626803dc0ed60ee101b1419e60c2605650319818440c6a0603051080c140b0e0571076c815840bb2))))
def a0 : List (Nat × Nat) := [(143,0x708300116028), (204,0x7f838411600f), (386,0xe106002a411607f), (433,0x8c83841800a904581e40a004d018008001c008), (526,0x2800f1074038418008b038013408203e01800a403200d), (769,0xe106002a4116005), (828,0x1c20c005b82a4116078), (891,0x3d81d40e607203781b00d706a828812c056), (1187,0x14806401e40b00500248118052008), (1227,0xa083841900c005b82a4116046), (1910,0x7c83001720a904c022c0b00460100038010007), (1911,0x97035c1a00b804582200fe04101b00a004c00e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30502f483b5c1d5a058103268161c05aa00e30301829140e1e056906bf803dc01f2029901608016c0c0a030906fd8028c09ee058307558080c03f2057d02ba8378414ce0a4d012580a2a0147000b02c2815c40c22058d05d58158409e605870301815a405d60305008f8072c00860ed7005c817a405aa070f007c8016c06120dfb0522818141af20ead02c081114058202990080803f401ee0d7f05b88038c0c9a0c4d02b2811fc126e0eaf003e8117c12aa048902c1819e4090a056f00098028a0913057102c28161c05aa0ead02c082b041c7a01f902b783784091101cb827980bac0ae2011f03088163417560561005c80c140bd20ed502bb83b5c1d820ead02c0819341bc607230393831340c72056502b58271c0b0e0c77062d836a408ae0467022f815e40b2e047d0301815a4088a095502ff8072c01ee0165033c82b041d2a002900ff807e40b3a067f86cf805620cf30c4d001a8160a0913058702c2831340fb60a4d0145815f404960489048b8160a03970633049683b540aee0ead02c0831340ad609c702c3819e40b520733063b8119c0af2057100058161405aa064d06d4813cc05d6011f03088163417560561005c80c140bd20ed70760815cc0ac606350309818e40c6e056505c182d9401da00e506ee837ec0e6a07ab039b8016c0b12015f039081cc412ae0725039481cb403960972833cc15c400160585016a813cc05d6011f03088163417560561005c80c140bd20ed707608184c0e2e06a305c1803b41bba0e2d06fd4180e0016058502b88047c0bd20ed502bb83b5c1d8205ab038b83afa0b2f000b02c2815c4023e05e9076a815dc1dae0ec107568160409ee046f02c1829641af104f387568165c0b0102eb87568160405d604f302cbc16bc0b5a019902bc815ac08ce0c908279c0bac1daa057701828002c0c6e063302c2815c40ada00cb01c58008c0b56011f03088163417560561005c817a41dae0ec1030f818740e2e0991075f8010c16fe0a6102c3410761d5a05810626816bc0b5a05790436815aa05d7011f02b680c14001606370319816140ae200cb01c58008c00620ed502bb816ac0bd20ed7076083ab40b02063f0320815ac1492007582d681dd200470ead02c0815a40c820caa8005c0c140ae2011f02f483b540aee0ed7076083ab40b020c4d031a8184c0c22063302b2827540ad205ab003a8161c00160023051082eac0ac200b9016c80bac0ada09250018803e40e2e03f382cc8016a05b30ac1016c803bc06c700f7038b80d1e0b2e00288175c15c4023e0611001182eac0ac200b90309815940c660635051083ab40b0204f3076a815dc1dae0c4d030e818840b06048f017580d94122e04bd0645815f41866040f02bd83b340aea012705d482cda05d7058302b88047c0c22002305d5815840172061302b2818cc0c6a0a210005801d40b0e0ed502bb83ab4189a058104ea815a40b5604f30182817a41dae0ec102b78316c002605ad03b581dbc014700290505830cc0107024502624008e0016007502c383b540aee0ead06268160413aa056902d5813cc060a0571008f817a41dae0ec10326818441bb60d8700198160c05d6056d02478020c0ade0c5b00208239c01f2005d005181a8c0e1e0c9702d883a34098a0561062c80914013600190011815f413da0a6702ba40bae1b0e000b076a815dc1d5a0c4d02c0827540ad205ab02b88047c0bd20ec104928032401f60dc7033f82ac411b5008387568376c0b060c4d02c0827540ad2011f00198361c1daa057702d5813cc0ae20ed703088123c06ca04bd06458325c196e040f02bd81cf4020605748005c01d40b0e0ead06268160413aa0569027980c140ae206350309818440c6605650071803a40ad60c77062d818fc08be08db0225825bc00160a2106ed8361c12f2058302b6800d606ca0b0a8005c3ab40b020c4d003a8161c0ae200e302b5818fc11b604410225831dc08ce057906ee818740c3e0aad019c8117c08ae0305062d803a41daa057704ea815a40b56011f02f483b5c1d82061102b2816340b5e0bab03b581c5c0eea06a302b08269c0172056d002d803b412d20967001a8034c109e034701b28160c15820ca1000580bac0af50075876a815dc1d5a0c4d02c0827540ad205ab0182815c4023e05e9076b83b040c6a06130308818cc0aca09c70620806640ad609a104a681dd40d460083007180374155a056f003a828841756004302b0802e4188a08b102b683b2415820eab0101800a40afa0575000b8109c096603fd043180fbc192607d1052a401d61d5a058106268271c0ad60571006e815bc18820ed502bb815a40b560305008f817a41dae0ddb06c3800cc0b06005b0683801d40df20e9f00364020e1d820ed7076a815dc1d5a0c4d02c0827540ad205ab02b88047c0bd2019903518271c0ad60c4104a6828c4134204f30182818d40c26061103198159401060a2106ed8361c0066058304928239c1a0e056d02b783a341d910083876083b5c1daa057702d5815c4023e05e900cc81a8c0ee60ead02c083134138e056b0620828c4060a061102c68010c1756008302b0802e4142600f28182c15c4023e05e9076a815dc1dae0ec1075681604189a06350309818440c660565032183b640ac205d901828161c138e06cd0232806640ad6060305108010c06c6007d007e810740ee503638309815940c660611031a8180c14420ead02c083134060a058704e3815ac0c8606cd022d819340d0a04ef0620815c4023e0ed902b0802e40bb205e9076a815dc1dae00dd0556815bc0cf203630755815f4084e04b3027480fcc0ad20abd02c2819c60882095a81f9c0c140ae20aad0756816040b0e04ef06268271c0ad600dd02b783b640ac2011f005c8184c0aca06330308818d40c060a21076b817640cf203630755815f409660427027482b040052059d000b8190c0d9a045b032681a140bd209d5022282ae40b0a0671077080fcc07fa099681b1c0c140b0e019902b883b640ac205d9008f817a41daa0577076b83b0406c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7230393818e415820a5902b481114157205ff019d83a540b2e01ff00fc8367a06770571016f83ab40b020ac1002181584017205e902b282e0c174a0c130556815bc00b6095f019d8017406ae06e1800b800a20b2f00f700b2800a40913059d00ac40c260e1200fd050b4028e023e01cb0021813cc05d6057103088163417560561005c8002c0b0a) (ReplayFast.packedGroup 1 0xcee18820221032681a1409de04f30175815c40c22058d05d5815840172000b02c2817a41daa0577076b83b041bc6))))
def a1 : List (Nat × Nat) := [(5,0xfd0708300116020), (17,0xbc05a02a011602c), (26,0x4001f20f307402dc16a078), (58,0x96814006002f0100030010007), (65,0x10007c83d01d00d803f81e00ee037), (81,0x3f81c20c0058022c040007), (229,0x3841800b004580b8040007), (364,0x3c418009803f81e40a004101f00e006002000c8030010007), (373,0x1c20c005a022c040007), (386,0x70830015208b), (388,0x30015c07f03c813c082038017809804000e), (413,0x7f83c41de0ea07403981c20ce06002c01500a6051022c0f207001780a4040007), (419,0x11804c016007002000c803c010007), (433,0x50413005802800e006002000c8030010007), (505,0x12805400e0060029012003c010007), (526,0x100058022c01e007), (580,0x14e06701b80a004f025005c01c007), (633,0x1c20c0058022c01e007), (715,0x2820ce04c01b80b0050027812807002000c8038010007), (769,0x70830011607f016808003200e), (824,0x3fc1fa0fb07883b41cc0a2), (828,0x2000f305b82d4116078), (831,0x6c50a7036819c07203701980c8050027813408c00e), (880,0x11804c025c0b00380100064010007)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec106f181c8c0e4e0639014180a1c0452027d06f081cbc047207d503db82c6c0dbe0c0b0549831840afa057500fb82fba044f008f02c18075c023e0145014e83ab40b02064d06268002c09fa0645023e818f40ad20cc705838113c0aee0c9f010580e8c070a03810141808b40ad9020b8756816040c9a0c4d0005813f40c8a047d02b48113c198e0d7b00e5815b41b0a014102f48159a0397022d0343405060ad20ead02c08002c0c8a0ed7030f8186c0c26061106c280e040ace032f05e3838b2011f0611008f82eac0ac2014507568160400160645076b8187c0c36008f00a080dcc0396056906c280e040ace032f041682f1c017205e902938016a0397008f00058050406e601d703088047c175605610756816040c8a064d0626813f408fa0a7f014e8072c194a061302b2818cc0c6a0a21020e805a4028602c500a6818f41dae0ec102b9815740c420219047e8082c074a0d7b02a7817640a9205e7007a83aac086e043503b6815f40a8a054302d58169c0d9207c301418161c0af2024f00728367204170ead02c08002c09fa014101b9819140c7a08fd03268313408fa021900478075c0c22011f05d58158414fe029d00e583294028602c507598081c0b0e09f10105810dc086a07b7044d81f1204170587062681acc15260e8302bd815f40ade0497073b4081e1d5a0c4d02c08002c14fe064d01c88138c0ade0e83058e4075e1d5a05810005813f40c8a063d0626829fc0c9a02df016880b74074a05870271810da0397000b01b983ab40b02064d0626813f40c8a047d031e829fc0a6a0537029d814e4074603a5021b810d4070204e3044d815a40b0e02d103d740506011e0611008f82eac0ac2061302b2818cc0c6a0a2100a2805341d5a05810005813f40c8a063d076b831340c6e056d005b805040aee0cdd0583815a4145a00d700d280dac06f6056f04628159a034b071301d58176405be05e700a4c2ab401e901418047815b4045a0611008f82eac0ac2061302b2818cc0c6a0a2100f78053c028a029d0756816040c9a0c4d0005813f40c8a047d031e83b5c1d82061d031083ae4193e0141073c80dec0aea0ba900cf8048404c60b11026881ebc05060e0b02b4405060ada022d030882eac0ac200b70309815940c660635051083ab40b02000b032283b5c0ace0df305e3822e4198e028301688098c0b0e094b06644023e0c22011f05d5815841d5a058100058191409fa061302b2818cc0c6a0a21020e8052c028a0143014e81934189a047d031e83b5c0c3a0621066683af41d46036b01b980dec1c26056f02b6837cc0ace0045045c81d5c0ad20cc7066f832ac1752044f064f80e84072e0e8104a5817840c12005b03028081c041602e900478176c1d0e002b00eb8220a011f056f02b083ab4189a014101178023c1556008d03d081314013a024700d24050605060285013f80b9a023f014900a183ab40b02000b027e819140c7a0c4d053f83b5c0c9a06130308818cc1bb60d8702c183aec199a0ebd02b080dac06e6037b0667815bc0ada0df302b3834bc14ea003706fa81d040122057b05eb832cc021e0e0905558196c098a03e301f5832b40afa095900c882a8200170ed70756816040c9a0c4d0308815c41daa0577008f817a4060a000b02dd817640ac20b9f06ed8361c0b0604f70208805041d7201cb00a28051c17ba0c7f04ea811f408fe0c6d01b780ddc0ade056d0229800dc117208e7040183962028305710005817640ac20ed502bb818441d5a0b9f06ed8160c08220c9d02c0819340bba04f703f58172416b60cf706c38175c0baa05bb01828047c0bd20ed70760831340ae6056302ae8188c0c720633031b8161413aa069b07468107c0ad2057b02b680324006608d30006822e4071a074103a481d1c103a009303058363c133e0141003681244044e023102f781b3c0fc604d50262817ec0cca04db016ac19bc099101cb82b88002c0bb20561076a815dc0c220ead05cf8376c0b060411064e8160409ee05bb02e483b040c9a0eb90051c327c0279000b8182815c4023e05e9076b83ab40b02064d0626818d40c260611031981594001605850051828841bb60d8702c1813dc0396047d023f8198c0676056b04e38117c0b0e0c5b016a813bc088a0ac904b2819e40ada0e8f02298032c01ee00ff075b8325c103e057a8277c15c400160585075681604189a033b02b58271c0b0e02d50309815940c660611031a8028c14420ddb02c1813dc1b0e011f02b483b4c0dc9033b862683ab40b02061302b2818cc0c2206350051828841bb60583027b819340396047f023e8198c1daa057702d28361c0016058502b88047c0bd20ed7076080cec0ed6071703ba81ddc192e06e7061b8038c01ba044502c3815bc12c6095d05bb819e4098a056102b6832a415560037041540cee189a0ead02c08184c0aca06330308818d401460a2106ed8160c09ee064d00e5811fc08fa0ed502bb8002c0b0a0eb902d28361c060a011f02b883b5c033205b102c3815e405aa00e3022e81c3c01ee00f9007d804041da60c970564831b406760453033c8121406ee056f02628158400820245024f8026c0032057c8229c16140ae20633031b815b40cf60caa819dc17a401a20033003780bae00ee005a80e5c3ab40b02061302b2818cc0c2206350051828841bb60583027b83b540aee05a506c38002c0b0a030502b88047c0bd20ed70760818fc0c820c7f02b5815a41da6007303ba800cc119e06e68051c002c0b0a030502b88047c0bd20ed502bb83b5c1d820ead02c0818440b1a0bab02b0802e405d600a3031f819040ad6056902d6816ac14b20603076381dac0b0e0ec902b74028e05d60571008f818440b1a0bab02b0802e40016058502f483ab40b02064d0626813cc039600a30620813bc0d9a0685011080cec0b060453041c815bc0cf20365068a4114e1d5a058106268271c0c22058d05d5803dc01fa0ec904d1815ba0677030503098072c0aca0ead02c083134014609c7008f81b3408b606fd02308114c0675) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11f0510810741756016900a180b140c7a0c4d053f83b040c9a061d031080e941d66020702c3827c40462089b064f82b9c154e043b06d88074c0afa042502ba82fa40af102318756831340b02000b053f8050c0c22011f05d58023c0b060645027e818f4074a020702c3827c41d66064d023e80e8c09a60227047e8086403ae014f016280a741dae) (ReplayFast.packedGroup 0 0x8c60b02000b0322813f40c2605650319818440c6a))))
def a2 : List (Nat × Nat) := [(5,0x38418008b), (71,0x29a0f9070836011607d), (81,0x14c08003841b00d006602800fa06c028013408800c), (143,0x29a0e106c022c0fa005), (160,0x94038416a08b01c00c0058004), (164,0xa002fc10004101e00e0060020), (210,0x14008003f01820bc05c02d01600ac05002700fa07901e00e005a019), (229,0x17c07e02000fa0790360170082035), (235,0x3841b00b804582040fa079), (259,0x8c03fc1c20d805f8260116079), (261,0x5f02500e104582000fa07902e0104058004), (275,0x5341c20d805c022c0fa02c), (280,0x29a0e106c02e011608003e81e40e0040), (362,0x3f81f60f7075036817407a), (373,0x2500a801c00c005e02b014809001e008), (553,0x3f01800b405802a011602c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x693053d815940c660a21020e83b040c3a0621009980a3c02ba026f00ab8055410a2034905d480eec0aee03c90371404ce0016063d0756816040c9a04fd00f4810dc189a0a7f01e98191408fa043502688160c023e0169004081edc13e20ddb02b382f1c05ce0613030882eac0d260a7b02b0803040aca0633031a82884083a008f076b83b04125a057302b1818e40c6e016302dd817140f4a073702c481c841282038d00998337c17ae022b035c824e40406029f0371809ce023601548099c3ab40b02064d06268002c09fa0645023e813440c22058306ed82eac0ac200c107608378c0e460727031c83ae4079a0afd009f81cbc0266058b057580a8c04e20273013e80a32071b0ead02c081934189a000b027e8191408fa0ec1030880f240ca209c501d7815dc1d72013c80b1c3ab4189a05810005829fc13e2056703088160c1bb60bab02b0803040c2605650319818d414420645076b83b041c7a002902b78245406c2029f013c8058c02be0df3049f8214404fa0de10144407a60b06061107568376c1756056100608047c0016016902b382f1c05ce008101ab831340b020a7f04f88184c0c7a064d032281a4c14f605650319818d414420ed707608302c0bb60c6100f08078c04f601e900f2800a41d56027d000b815f404da0a67055a82844070903578756831340b02000b053f827c40c220ddb05d5815840c2605650319818d414420ed7076081f7c188202c50605807140709008187568376c0016056705e380b9c0c26061105d5818f40b02064d032281a4c14f605610060813f40aca0633031a82884083a0c4d023e829fc1dae0ec104968161c0fbe09c706648310408ca045b0660829e4058a0c0b02ed80744087604d101c2806fc06ae005d00448253400b6008103ec817b400ca0e2b066f816a40e65035782be818441d5a0ddb05d5815840bb60c0b02c3803040c2605650319818d414420c4d02c08002c14fe064d027e8191408fa0663076b818e40c6e0e8300148081c0ade001701b0812cc15e604e901ab8132c0a660ab681c2c176c03c2031980f1807c404ef09150014407461d5a0c4d02c08002c14fe0465062081f7c0c220bab02b08184c0aca0633031a828841dae0ec100e88109c04ed02c58756831340b02000b053f81194188207df030882eac0ac2061302b2818cc0c6a0a21027e818f41dae0ec1032680b14086d02e7830883ab41bb60bab02b08184c0aca0633031a828840b02000b027e818f4189a0a7f076b83b040c9a02d1016e8161c086e07df062081194058b06c90215809de1176057c80b4c18441d5a058306ed82eac0ac2061302b2818cc0c6a0a2102c08002c09fa063d0626829fc1dae0ec10326818740c420e7901b880d9c0aea056d02b782ea4033e022d0009808c41d06043700b480b440b0e07df06648310408ca042b0023822b202d30ead02c081934001604fd01b3815bc0c22058306ed82eac0ac206210309818740aca0633031a828841cf2057505d48067c06e2056d0116808c41d06063d0009820240af607e702bb83ae4189a0645023e8047c02d204d1034980c640c3e061b013b80a8c0f5e028302b480a7611ee032e813bc3ab40b02064d0005813f406ce056f03088160c1bb60bab02b0818840c26061d02b2818cc0c6a0a21073c815d41752019f01b8815b4045a02310741818f40026080902bd81f9c0aee0eb9021b831340c8a047d008f805a409a202e7048880a7c05d205868118c184c0aca06330308818d41d5a058306ed828840b02026f057c833240b0e022781688244202d3061107568376c1756056102c08002c09fa063d07608193415ce02dd07418051603c60b10808fc18441d5a058306ed82eac0c2605650319818d41442000b031e816040c9a06450349813f41dae0ec10626818740c360621031b8226c193e0ae7021d815dc19ba0c0b016e806ac1b8a0b0701e7815ec0aea0a7b01d882ea406e203670091815b4145a056f0093809d4045a02c48047c002c0c7a0ead02c0819340c8a06930309818440286011f05d58023c0b06022700a28226c15ce0e8306e2815bc02970367053d40516044e008f03088047c1756056107568160400160645027e8184c0aca0633031a82884083a016900a58051404ee0143014e818f40c9a06930626811f414fe0ec1030e8188404620437021a8134405d2058704f881edc060a057d03e1815e402aa0157008c8046c17520575030c81b8c069203c902bb40d260ace0583016883ab40b02000b027e819140c9a0eb9011180a0c051a0df306f080d8403fe056f019dc08f40f4d022386f181c8c0e4e063901148088c1b3d030582c180b440c220bab02b08030404760193013e809b205d3000b031e83ab40b02064d027e810dc189a0a7f076081f7c19920c410364810ac15fe011702be40b9e1d5a0581000581914050608f70162815bc06ce036106f940b160b060561075681604001604fd0322818f4189a0a7f076b82054122205d9045f8161a04fb061105d5815840182061302b2818cc0c6a0a21075681604001604fd0322818f41dae022d02b680dc406c2034902b3815bc178e081502e28176400b203a7012583acc1415023181138023c0b060611008f82eac0ac201ef00a180a740016063d0756816040c9a064503498313409fa047d076b83b040c260c0b016e83a0c1622056f026880d9c06c20a7b06f9815b410de022d05eb83ae40505022780478160c0c22011f05d5815841d5a058100058191409fa061302b2818cc0c6a0a21020e807bc0286029d03268313408fa063d076b83b0403ae0227010c823f404620d7b02ec8179c1d56076d02be816ac0aee0cdd013e80a0c0456057b06128106418160b10813ec089c1dae0ead02c08002c0c8a04fd0309815940c660611031a8047c1442041d076082eac0ac2023102ec8179c0eda05ab02bb8023c0b0601430326835ec1d56057d00a7818f40c360621044d8352415ce043b01e7815ec18320c0b021280ec40aea090902bc408c6011e058300eb83ab40461) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa7f01e9828cc09a207b704f8815940c660a21020e8023c0cc60ec100ab805540776011903718088c0692065101d780a0c04e20451043381e3c02820df28099c002c0c7a0ead02c08193409fa01e9021b818e40c6a058303088376c1756056100608047c02d2056705e380b9c010203570626829fc07a60a330322811f4086a04d103db827c40c26) (ReplayFast.packedGroup 0 0x14180cf810dc0c72063500608047c0ace0bc701738020406ae))))
def a3 : List (Nat × Nat) := [(64,0xe106c02e415008b03f01f40f205c), (71,0x14d070836011607d), (143,0x3e01c20d805c822c0fa05d), (153,0x7c03841b00b904581f40b004f), (160,0xbe05382000f807883b41d00e106e83601aa0d006603241820b905802a014008b04302100fa07903801b00c00590278134032004), (162,0x8c84001c20dc06c034014008002e01600a0019), (165,0x6403041720b704c022410c084), (180,0x3e01c20d805c82a411607d), (232,0x3fc1c20df045818404c004), (244,0x3e01c20d805c822c0fa061), (273,0x4581f40f2075033013c09a04b), (275,0x17807c01fc0fa07903a016006e019), (280,0x2320f8060822c0fa07402c011806e019), (313,0x14e067031c0dc05e028013c01c007), (315,0x29c11806702600dc05e02c014009e0380100064010007), (334,0xc105802b41540a404601f407a02c), (354,0x3fc1c20d8045818004c004), (371,0x3841b008b04081f40f2026), (372,0x5381fe0e106c022c0c0007), (386,0xbc04d825011807c038417208b03f81f40ae004), (396,0x16106702600dc05e02c014009e0380100064010007), (413,0x17807c02000fe07903a01a006e019), (420,0xbe05e01f80f807082e415008b03f81f40cc05c0278134096019), (427,0x1fe0e106c022c10007f03c8170070026), (450,0x19c09804001b80c205e02e01600a004f01c0064010007), (454,0x14c07083741920c504581f40b800c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88880f4c3ab40b02000b0664818441bb60bab02b08184c0aca0633031a8288415f20047074180b1203c300e5004083ab40b02064d06268002c09fa0645023e818f414fe01e10664817840bbe05e302b480e8c16320329064a80c9203c305c502de8002c01ca0e7902ba8160c010201d7030883ab41bb60bab02b08184c0aca0633031a82884011e0c4d02c0829fc0c9a04fd0322811f40cc6063d076b83b040c6e058704f8807840bc205df02f1815a4198e0d8501d180e94160e044f022280ca40ada08f7075980ccc0aee013d0192802dc045a0395008180c3406a2034f0141815ec08da0955014783aac0afa042504de407861d5a0c4d02c08002c14fe058704f8818840c26061d02b2818cc0c22063506ed828841cf2057505d48191409fa041d031e83b040ad609490436830a40ade0b17011e8058e0d1a0b8100a0c07140dbd00e582c18020403ae061107568376c175605610309815940c66063505108002c0c7a05810326819140d260c4d027e811f40ace0a7b05e3802f401ca05e902f081794198203a301d2815ac0ad20cc702c3823dc071e044f01c0815bc0ada00130528808b40267029701414039602660613030883ab40b060ddb05d58002c0c7a05810326819140d260a7b00a0833240b0e00e505c08046618c206de8072c3ab40b02000b00a0833240b0e0c4d053f815ac08d6058303088376c1756056102b3802f4178e00810309815940c6606350510813f40c8a063d007283acc071e056f000982944047a02bf03ea403960c2605650319818440c6a0ead02c18376c14420c4d02c08002c09fa064500a0815ac10da0bab02b083b0414fe046b076b804cc0ace0bc7045d833240b0e00bd031e819340d260a7b00408075c083a047d02b98158c0aba062301d280eac1d0205d9006c8134c16e6019305c88058c023200f70147801740ed600f501058016c17e600e5010c8169c0c0a06fa80c9c18441d5a0ddb05d5815840bb20567005e8002c178e05810322813f40c2605650319818d41442041d03268313408fa0ed70760815cc0ac6055d031180594053e015f0388803d40416005b05f980394043205a70302807e40df5016382be83ab40b02000b06648161c189a0a7f02b5811ac08be04fd0322821b40c220ddb05d5815840c2605650319818d41442041d0326811f40cc6063d076b83b040c3a062105c882454175203bb001481b8c19aa0ce701e581944138a043504aa80f6c07c204b1040382dec07e10161830883ab41bb60bab02b0817640b02000b0322813f40c2605650319818d41442041d076b83b040c9a02cf015a80adc058e07690105824540b560ce700144050602660583030883ab41bb60bab02b08159c017a000b05e38020403ae05810322813f40c2605650319818d41442041d031e8313414fe0ec1011080584058202b5015d80b1c0596014100b48055c074a03ab01748176401b2070d02c34058602660ead06268160400160a7f01108160c1bb6056705e38184c0c220bab031e819340c8a0693053d8020403ae0561027e815940c66063505108107408fa0ed707608058402d203a501d58176401b204d300b182e04028206df014780174129a0c6102a38082c0b0e05ab05d34058e00160ead06268160414fe0645027e8184c0aca06330308818d40b060ddb0510810740ace0bc700998088402c2016905d581584017a008100eb83b5c1d82016303ef80b141816038480b4c3acc1125016382c3818441d5a0ddb05d5815840ace00bd0309815940c660635051081604001604fd0322818f4074a03ab02ec8038c01b200f50157824d401f20de100ff8252a02c301330756831340b02000b053f808840b06061106ed82eac0ac20567005e8020403ae061302b2818cc0c6a0a21027e819140c7a0ec100448058403ce008b04a5807e403fe014100ab80ba40b0e0de1047d80aba02af0c0b02ed807820283061107568376c1756056102b3802f40c26000b031e816040c9a06450349829ec0aca0633031a8288409fa0c4d053f83b5c170209e9036f815f4181605db063083a0c0052058702b78005c138e020702598324a02670583030883ab41bb60bab02b08159c017a000b05e38184c0c7a05810326819140d260a7b00408075c0aca0633031a8288409fa0c4d053f83b5c0af20c410533821b408d2058702be815ac0476019302f081aec03f201ff06f08047c057602b304a1832ba023f0c4d075681604001604fd0322815e410da056b02f0818f414fe0eb1075780e920103061107568160c1bb60bab02b08160400160645027e8184c0aca0633031a82884083a008f031e819340d260c4d053f83b5c0182011f00b48159c14f60bc701738020413e2035700f4810dc086a07b70099815e414ce086d02be815ac04760193000a8237c0bc206bb0550807e403fe038d06f0816ec1c0202b28099c3ab40b02064d06268002c09fa0645023e818f403d2043502688160c023e01690040810dc0f6e061106ed82eac0ac200c102b382f1c05ce0357053f827c40c260693053d815940c660635051081074011e06630760818e407a60a3300998067c19ce019b075c80f340af60141014880a7c02ae015501dd804640dc60223032880ebc08a2086705f9807fc04a20dfe80a0c3ab40b02064d0005813f40c26061102c18376c1756063d032281a4c02d20a7b00998339c1d7201e9021b8313414fe03d3023e810d409a2011f004081edc13e2056705e380b9c0ac205650319818d414420ed7076080504115a001302b780d840ada0df3037a405060282027902c1818441d5a0ddb05d5815840266019b02bd816040c9a0c4d0005813f40c8a047d031e807a4086a06130349805a414f60ce701e683ae4033e0437031c818d40182011f02b382f1c05ce008101ab829fc07a60a330268815940c660a21004783b0407760119037180d241759014182c1818441d5a0ddb05d5815840266019b02bd816040c9a0c4d0005813f40c8a047d031e807a4086a06130349805a414f60ce701e683ae40281) (ReplayFast.packedGroup 2 0x1b30ed70760815740c4607df06648310408ca045b04a8807a40ade0793058c8036409a60d7b02ec807fc01ee028f002e8049c02ba076b05b18082c1212012100aa8056405d205d3006d808640b5605a7029e807f40bf206b30595407fe0c220ead06ed82eac0ac2061302b2818cc0c6a0a21076b800a41d56001702be807e6084e))
def a4 : List (Nat × Nat) := [(64,0x1f00e106c02e411607d), (108,0x2000ff07883bc1da0e807083601a00c806082e01600a9050022c10c08003e81e40e005c02c012408c03000c803800e004), (114,0x3e01c20d8054022c0fa05c), (140,0x1e20e106f03601a00c9060822c0fe05f), (143,0x4b81c20b80458138052007), (153,0x9b83f010007d03a01b00b803c), (160,0x7883841bc0d806081fc0be04f), (171,0x16004582000f206102f01700a0019), (176,0x5fc1c20ce064822c10007d03c81b80bc05c0278104070030), (177,0xfe07883841b00ce060821810808003f81d80dc050027811807c00e), (180,0x12e077830417e06e01800bc04c00e), (201,0x14f07e038415008b04001fc0fa07902e0104078030), (240,0x3e01c20d804581f40b8031), (244,0x3fc1c20d804581e408c037), (252,0x7f83841b00d706302dc12c056)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba900abc0b0c024100e58756831340b02000b053f827c405a200d903088376c1756056100408193409fa0645023e818f4125a057302b1818d40c720633031b8159401ca03a301d28134c1d66014100c98055c0bb607a5021a81cdc113605890390825041216025080c9c18441d5a0ddb05d5831340b02000b053f8193409fa0645023e8198c0c7a06930309818e40c66056503db804640dbe043b02bc8074c18c2045d05cc829ec0846052f06928131c02c7064f00b0c120c12a90157816883ab40b02000b0322813f40c7a00d9004080394074a0141075981934189a047d01d18134c14fe09f103088376c175605610309815940c660635051083b5c1d82016105cc815dc1d720c9f00b180ab4056a02cb07558055c17790163800583ab40b0204fd0322818f401b203a3047b81934189a047d026980b440c220ddb05d58158401020ec103e58093c0afa028303e180a8402ad0161806c8002c010202d10756816040c8a04fd031e80394074a014103e783acc07460c4d053f827c40c220ddb05d5815840c2605650319818d41442064d023e8198c0d260ed70760815cc0ac60639031b815e408da05fd00b18095c04aa01930157825040e420589039b8066c0052028f00938084402c20b8480cdc15e41d5a0c4d02c08002c14fe09f10168818441bb60bab02b08184c0aca0633031a828841dae0ec1049680044122a0735014f805740e66021102e88009a032702b50163809da02c70579000583ab40b020645027e818f401b203a5075980e8c189a0a7f04f880b440c2605650319818440c6a0ddb0510810740c9a06930760818740c4202ad034680b3c1752021102ba80586193e0dd5060c4050600160eb30756831340b020a7f04f8818441bb60bab02b08191409fa061302b2818cc0c6a0a21020e83b040c6e056f01ca8004c047a086d02bc804640d12059f0346404660f6e01408072c3ab4189a05810005829fc13e2061106ed82eac0ac2061302b2818cc0c6a0a21031e819340c8a069301b580dec0ade0567053d8004c047a0bc7006f81a240f6e0118806fc159c0ade0eb3007383a0201b3061107568376c17560561004081604001604fd0322818f4189a0a7f0326835ec0a9e05d902a480b7c086e0545006c8161c01ca036b01b980dec0ade0df302b3808f401be05e9046b403961d5a058103268002c1af6061106ed82eac0ac205d900408152401b20587027e818f4086a0543021b8151405be0c4d0322811f40a9a0551053f8153c0c2605650319818d41442041d076b83b0401ca00f7014780ad400ba020b04e8823f40bce056f014181dac01ea0e070115816ac17ad00e580408002c1d5a0c4d02c0829fc0a9e0551031e8193409fa0549021b81514086a054306bd818441bb60bab02b08176401b200e502c380b7c0c8a061302b2818cc0c6a0a21020e81a4c1dae0ec1030e818841d56057d0212815e402aa091505d48046c0052057503718066c04be0267012b8186419ce053f02bd8329c17e603e100b0809c4098e09d10536815ba01cb0587016f83ab41bb605810005813f40c8a063d00b280a7c058e015f01058274411fa05e702b78064c03fe0948806cc002c0c7a0ead02c08193409fa043703088376c175605610309815940c660635051083b5c084e02e902be805741d5500818005818f41d5a05810326819140d260c4d027e811f41dae0ec1031a818740c3606130308818cc0c42056502c18376c14420bab02b08020403ae00d9044d8327c15ce043b02bb83374181605db06e282c1c089a044301e78343c0aea0a7b02b480ec41752012300988049c1d06056f04a48177c01ca0d7b00ff800a40b0e059b00e8403961d5a058100058191409fa061302b2818cc0c22063506ed82884083a0ec1076b819341b8a0c0b0310818740aea0ba9009182eac0ac205db031e81a4c14f601270741815bc129205df038d804b40586029b047e818e41bc6072303938069c0e5e058b00e98313414fe03a5058c81f1c1d66058704a2824d413e207f9003f82274137e00650140807f40ef900d982c18020403ae061107568376c1756056102c08002c0c8a04fd0309815940c6606350510810740c7a0c4d053f83b5c1d82064d030e818840c6e00e5073c815d41752019f00f0803640b0e09f10111815bc17fa023d012980e941d66039504368058c1851025382b08184c0aca06330308818d41d5a0ddb05108176417ca0be3048d838f204470ead06268160400160a7f006c8161c13e201e102c1818441bb60bab02b0803941cf2057500cf818840c26061d02b2818cc0c6a0a2105d48020403ae0645027e810740c9a047d031e83b5c1d82057302b1815740c4609490111801241af605d90071807fc19420029007c803f4026201eb014c81c5c0b9e059b0008804841622020b00428201409a209308024c3ab40b02000b032282524189a0a7f02c3827c40c220ddb05d5815841cf2057500cf818840c26061d02b2818cc0c6a0a2105d4813f4083a064d023e818f41dae0ec1031b80e8c074a07c70269823dc1d660049010880a4c053602cf00b481f640242078702cd807f4064a0de1019480ac40ad20a2d01298092c0432030703ff800a20423000b047b83ab40b02064d0626813f40c8a047d0269809441bc202110114c08a40505004982fe808e403ee004903bf805a204a3000b047b83ab40b02064d0626813f40c8a047d026980a24050e022d010c835fc0ad902238756831340b02000b053f803640b0e09f100f08160c0c220ddb05d58158401ca0e7902ba8067c0c420613030e815940c660635051082ea4010201d70326813f40c8a047d031e83b5c1d8200f7014780ad4024e01e3009082c4403ee01fd02688378403fe03a301d2823dc1d660d970144407fe0c220ead06ed82eac0ac2000b02c0819341af605d905f281c3201b301e102c1818441d5a0ddb05d581584001600e5073c815d4033e06210309818740aca0633031a828841752008100eb816040c8a04fd020e81934189a047d031e8036414fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x117008d80b1403a200e58572815f2005f0081075681604001604fd031e8313414fe064d00178156c09ca04368017c3ab4189a05810005829fc13e202d1006c818441bb60bab02b08184c0aca0633031a82884010204fd0322818f41dae0ec1030e8188401ca0259005e802b40186002f013482fe40ace056f01d180e941cf201930759815d4055a) (ReplayFast.packedGroup 0 0x64e1242056f0439807a4008e))))
def a5 : List (Nat × Nat) := [(23,0x1c20d804581fc0fa079), (36,0x11807f03841700b7054822c10007d03c8170080030), (64,0xf8070836011607d), (108,0x1c20d804581f40f2041), (111,0x1820b6054022c0fe03f), (114,0x7f83e41bc0d80630258116056), (140,0x3c41c20d806081fc0be04f), (160,0x1fc0e106c02fc16c08b04001fc0f2038), (171,0xbf83200d0058028012408c008), (176,0x3e41ea0ea07303901aa0a2), (177,0x3e41ea0ed07503981aa0a2), (201,0x3fc1f20e106c03041600a004f026012408b04302100f204f02000bc00e004), (255,0x5001c20a904582000fe07d03c810406002f), (276,0x17c07e02000fa07903601940b803c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61902078101c07fa03bf02c1815ec0afa00bd0001808ac013e011702bc8310407b2086d02348161c0852056b0168808ec0bc208310166804740d7607b9046180aca013f05610309815940c660611031a82884002a0583005e83ab40b02000b0322813f4083a0bc7001d818f4189a0a7f076b81d4c0eaa07610014817140bb2080b075981b1c111602d102c38271c11ea0cc8804cc3ab41bb60cb702c14025e1d5a05810005813f40c7a064d032281a4c0c260611053d80c7c00760d85047e8313408fa021902ba8158400560ed70760818740c42041d05e282ea4011a00210009800540ade057d01ff8383407ee020302bd804840456027501358023e05be02d1058c8161a011b05e503a981d940ec60121002a8015c005205bb02ec82a3400d5003b801583ab40b02000b027e819141dae0ec1031a818740c2606110319818840aca008d02c18376c14420bab05e3810740ac201a3001d82dac0af6040701fb815d40afa020305d480054104d003b82b68023c0062056902b68023c0062003b0015802340b06061107568376c1756056100d18002c178e061302b2818cc0c6a0a210116802cc0b02064d0626813f40c8a047d076b8187c0c360b0704ea8113c0aee032f047b8025c0aea0203001b815f407ee0b5702bd4025e0056061107568376c1756056100d18160400160645027e8184c0aca0633031a82884083a063d076b8193407fa0dcf02be800540f42028f03a980a0c022e02d106208161a011f002b00468160c0c220ead06ed82eac0ac201a30309815940c6606350510815b40166000b031e816040c9a064503498023c0c32040701fe837cc0af6057d06fa80054012b009503d04023e0056008d02c1818441d5a0ddb05d5815840346061302b2818cc0c6a0a2102b6802cc0016063d02c0819340c8a0693076b83b040c3a062102ba829ec04060ba9018e80484025e0d8a8046c15b40056000b031e83ab40b02064d032281a4c09fa0ed70626818d40c26061103198159408220c3301ff81024081e056102be815ec0aea0a7b0058808bc00120081004682c1c0aee010305ab82f6c00aa0053054d800dc1441008d80058184c0c22002b0208818f41d5a05810326819140d26040f053d80dec0ac2056d0204815ec0012022f0058830cc189a04fd023e83b5c0ad20a3f047e800c4011705bb0350402060056040902bd8103c1d5a05810326800e6113601b7068d400de0ac20ead02c08002c09fa0645076b818740c260611031081074002a0ba90017c1d4c0f41002b875681604001604fd03228313414fe0ed70760819340abe06350309818440c6605650040800bc1d760ccd075e815841d46036b01b980dec0ade087302b68159c01ca058704f88037c0326003902ed8371405a60c6106f6837bc0afa019d00cb815ec17ae082100158025c1442041d0709822c40d120569012282b24098a065b045a8297a00570ead02c081934001604fd0040800bc1d7a0ebb02b0800e401ca0587063083b041b8a0645066683a8c06d6056f0169837bc032e0bd7075c83b5c1bda057d0626815ec104205db053f827c406f6056701b9837cc0ada056505e380104199e003702b583a041be2045f01cb800ac1592002300388263a0073000b0756816040c9a06450017833340102036b01b980dec032600e502c38037c189a0a7f04f88159c1be6056d02b783aec0ac20ea3075e813f408fa063d021b810d40f6e089b0268800e4178e00410667834bc006e056b074080e5c00460219004581f54057202bd003582d24034e057a8045c0914013204c5004982aac052a06f1013f80a1200730ead02c081934189a000b027e8191408fa063d021a81344113600e502c3810dc0f6e002f06668020406d6037301bd8064c01be0a7f04f88159c1be6056d02b783aec0ac20ea3075e83b5c0c6a06130308818e40c66063702b28025c1442041d07098023c03360a2d05838113c0846008b002d800e4034e0b59014980aec014a076103ea8027c0c1a008d06f080a12034f0587075681604001604fd03228313414fe064d031a818e40aca086d022f8067c1465008b800583ab40b02064d0322800bc199a008101b580dcc06f6019300728161c01be0c4d053f827c40ace04fd02b280adc011607d503ec8377c08be057d00cfc20841591019b800583ab40b02064d0322800bc199a008101b580dcc06f601930626829fc01ca058704f88159c1be6056d075d815841d460ebd027e818f41dae0ec1001183b1411720bd70045822c402d2019982ec80e9a011f0ead02c08002c09fa0081001783af41d7605610309815940c660611031a803940b0e063d0326810dc0f6e009705108384c086a089b0626829fc13e20645066680dec0ace037306f980dac1d46008f076b83b040c3a062102b583a0410da039702bc822b400460ba9008d83b140dc60bd702d580e32032705670756816040c8a05e102f28064a012f000b004083ab40b02064d0322800bc199a037b01b5803940b0e00df0626829fc13e2056701b9837cc0ada056f075d815841d460ebd027e83b5c199e0037004b8016c117205e100c9c32ac072e0e80804bc0adc012e07d5004880914159500e58005802041d5a0581032681914005e0ccd01bd8159c06e60df302b680dac0ade0ebb02b083a8c1d7a04fd031e8313414fe0ed7066483304008200e5021b80b1409be0ccf001b8131400b60aab035a4039600160ead02c0819340c8a0ccd01bd8159c06d6056f06648010409fa0ebd06608066406e6056d075d815841d4606350309818440c66056502ed8064c144201d100724064e0ace0ead02c08002c0c8a0ed70760834bc006e08ae8072c002c1d76056102ed83ab40b02064d03228333406f6056701b5815bc199200410626829fc08ca0c4103ef80dcc0ada0611031a8184c0abe0873075e813f41dae0ec10709803641c8e01d5045640366022e011b0072400be01020ead02c08002c0c8a063d02af818d40c2606110319815941bb60a2105d580364005e058706648064c1881) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb03228184c0c22063d032681a4c14f60d8502ba8158409fa0ed70760818d40c3a063303108159414420bc7020e800541752008c8001c00ac0c22009905d581584000601a306198160a0007000b001580264178e061302b2818cc0c2206350510818f41d5a05810326819140d2604fd0626829fc1dae057302b1815740c46061d031081584012e) (ReplayFast.packedGroup 0 0x46c15f414f60d85010c823f4011a0c9b068b8025e0a560a8c8046c3ab40b02))))
def a6 : List (Nat × Nat) := [(1,0xe104581f4052015), (21,0x70836011607d), (23,0x4c02180b004601c009803201600a0038010007), (27,0x1c209804581600ae04901c0098028007), (28,0x7083501a00c804581f40ba055), (29,0xe105a022c0fa029), (64,0xf9070822c0fa05d), (69,0x5a02600e805801e00e006a02400c805001a008), (70,0x2000f907683841b20d606403041700b5058028013008b044821810807d0380160052008), (71,0xf106082dc1520a004582040fa079), (74,0x4d413005801c006402c014), (75,0x80030416a0ad054828005a029), (76,0xe106c822c02a005), (79,0x3e01c209804581f40e805802b8118052004), (108,0xff07c83781b0096045813c08e007), (201,0x3041720b605a02a0116031), (204,0x80030417c0bc0580280042019), (207,0x10007c83c41d00e606c035c1aa0d005682880f0070)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x611031a83ab41bb60a21000f8166c0056000b031e816040c9a064503498000c0ace07f1073c815d403420bfb01b382524006e002102bd820240ada0d8502ef8023c007200488047c184c0aca06330308818d41d5a0ddb05108007c0b36002b0005818f40b02064d032281a4c0006056703f8839e40aea01a105fd83b5c1af6071e8010c3ab40b02064d06268002c09fa0645023e8000c0ace06110309815940c66063506ed82884003e0b7f01b380c940ca6094900238023c0b360621030e839e40aea0ba90015818f40d2607f100d082fec14fe066301fb80f940afa0a7306958027c0b0e09f1011d8039403060e05016482f8c004100e5875681604001604fd031e8193417e20b42801bc3ab40b02064d06268002c09fa0645023e8000c0ace06110309815940c66063506ed82884003e0b7f01b380c940ca6094900238023c0b36063d05fd800ac14fe0663007b80ad4006e03f701f2815f414e6002102f1807fc0b0e009f84af826e2006f012701478023c00060567000580d9c0c420613030e839e40aea061102b2818cc0c6a0ead06ed828841752002b031e816040c9a0645034981fc403420c4d027e811f41dae057b011582cdc0aee0cdd068d82c1c089a089b0480815a2003f06210309818740016000302b3839e40aea061102b2818cc0c6a0ead06ed82884175205810322813f4083a002b031e819340d2607f100d08313408fa0ed70760800dc003e028f009381d4c02460013000a815bc0afa0367004780fdc0af60b6b011582cdc02da0d85066e808641201001f801b818840c26061d00058000c0ace0e7902ba818440aca0633031a83ab41bb60a2105d4816040c8a04fd020e800ac0c7a064d034981fc403420bfb076b8007c06f6037101b382dac0ade057b000983a0c07ee0c1f03b381d540eb2075f02be80c141d5209a8800fc18840c26061d00058000c0ace0e7902ba818440aca0633031a83ab41bb60a2105d4816040c8a04fd020e800ac0c7a064d034981fc403420bfb0626811f414fe0ed70760815cc0ac6055d03118007c0ade0bfd0009838f40eca075903b0817140bb2012101d180e9403ee01fd07598212401360325011e808dc0652058702b48271c19920465042b4007e0c420613030e8002c00060567073c815d40c2205650319818d41d5a0ddb051082ea40b020645027e810740c7a064d034981fc417f6002b076b8023c003e057b01fb80f940afa001503a8800841af605d90755400861d5a0581000581914129204fd031e8193416320cb8800fc3ab40b02000b03228000c0ace0949001b818840c26061d073c815d40c2205650319818d41bb60a2105d4813f4083a002b031e819340d2607f100d082fec1dae0ec105b5836140bbe001f0009838f40eca05d90091805b40091001f8010800dc0c420613030e8002c00060567073c815d40c2205650319818d41d5a0ddb051082ea40b020645027e810740056063d032681a4c0fe201a1076b83b04003e009f02be805c4002a08648010c3ab40b02000b03228000c0ace0949031e819340d2607f1001b818441bb60b6b06c28177c0c420613030e839e40aea05650319818d414420ba9027e81074005601a1076b83b04168a0021002481d94014b016d00914027e1d5a05810005819140006056704a4818f40c9a069303f8800dc0c220ddb05b5836140bbe061302b2818cc0c6a0a210015839e40aea01a105fd83b5c003e057d020a83aac010205d900244007e1d5a05810005819140006056704a4818f40c9a069303f8800dc0c220ddb05b5836140bbe0c4d027e811f4011a0049000f8152c09a20d8c800fc3ab40b02000b03228000c0ace0949031e819340d2607f1001b818441bb60b6b06c28177c09fa08fd0626811f40432022b0047818840c26061d073c815d40aca0633031a828841752041d00158068414fe0ed7014180a640536074f059b8007c002e0577004f8110c073201ff05008161a0093008f00018159c0016063d075681604163200488047c000c0ace000b031e83ab4011e0580804fc0e8c075602df0759800ee123a0282801bc184c0aca06330308818d41d5a0ddb0510800ac0016063d02c0819340c8a069300018159c0fe20e7902ba8068417f60ed7001d815b4016e00370052815f407ee057b0046803940f4200270009817140ade0367004f403960016063d0756816040c9a064503498000c0ace07f102b6802dc045a06210309818741cf205750308815940c66063506ed828841752002b00d0813f41dae0c4d031b803dc024e0231059b815bc0aee0cdd01b382c1c0ad20a2d047e80692007706210309818740016000302b3839e40aea061102b2818cc0c6a0ead06ed828841752002b031e816040c9a0645034981fc403420c4d027e811f41dae037106c28086411fa003b0009800540ade057d04a480fdc0bbe057b011580234013e028f009382cdc19ba008f01414027e0056000b031e83ab40b02064d032281a4c0006056703f8839e40aea01a105fd83b5c19420b1902c380b440091008d831e8226c03560d8c801dc3ab40b02000b027e8000c0ace03710322818f41b0a08fd03268313408fa021903108184c0c3a0e7902ba818440aca0633031a8376c14420ba9020e800ac0d2607f100d082fec1dae0ec103a981d3c0eca07a1065080484015a0261012e82fe403ee01fd02b780a2c16320dfc8001c00ac00160ead02c0818d40c2606110319815940076000300468376c14420bab05e381584017a01a3005280394080e03fd02bd815f404560015004f81e84022e026f0620822f40b0d00e5830883ab41bb60bab02b08160400160645027e8184c0aca0633031a82884083a0bc7031e819340d260c4d053f83b5c1d82061d0310815d414f6020305d480c7c1b0a012102f28049c025a076506508047c0026080b02b783acc129207c70110801f2014b03ff0207815f4006e05748046c00ec0056000b031e83ab40b02064d032281a4c189a04fd023e83b5c0c26061102c183aec186603ff020780dcc0119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4fd023e829fc1d820635030e8184c0c2206390319818840aca0ddb0510810741752001f05bf8166c0042056f05fe8011c0ad60cc905e8821b408be046b06148161c1d6609510168808f40d1a0bf103db8073401ca0c1f02be8226c09a2042302bd80ffc160e044d0115808c40ad2091103d080a8c16d60283001bc0dc411f900218309815940c66) (ReplayFast.packedGroup 0 0x7e189a))))
def a7 : List (Nat × Nat) := [(1,0x70822c0fa029), (15,0xf107083641a00c806082c01520a004c022c0fa0790380160092019), (27,0x10006082d41600a905001f407a02d), (29,0x7e02000fa074036017008203e01e00e0060020), (70,0x3c41c20d706081f40ba055), (79,0x1fe0ea072030416e0a9053028812c036), (82,0x2900c802e81600aa050024811802a008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5850604801240ac20cdd0663816ac0c9a0c4d023e818f414fe0ed707608034c0bce05d906bd81dac0ee600270755800a4102a057d000b8166c0ade011f01d582cbc099e038304b782b9c16d6050304ba815ea023f0ead02c08002c0c8a04fd0309815940c660611031a8376c1442041d00248313414fe0eb3010380e3c0b0e056b0073c27c400f900d387568160400160645027e8184c0aca06330308818d401020ddb051081074000605850604801240ac20cdd0663816ac0c9a0c4d023e818f414fe0ed7076080e940d2203a305fc83acc0ada04cf0573810ec0bb604e302c3827c405ae014103e3815ac0bbe009983b581dcc1c36008f82cd801f20103004902b08007c1d5a0581032683134001604fd0322811f40006058502208112c198e0cdd04ea818f414fe0ed7031a818740c2606110319818840c6e056502c18333419160c3301ff8103c0af6057d02ba8040c166e0d2b067c82ea4111e0c2901ec8288408ba09d702b5810c4196e048102ef833440fde066f01d280eac163e00d30753815b20093000b075681844173e0ddb075d8160a003f000b0756816040c8a000302c2818f4198e0c4d04ea8193409fa047d0225833740256001f04ef815b40d22012702d583b5c1d8206350309818440c660565005c800ac083a0a2106ed8160c192e0ccc800fc04b41d5a058100018161419ba000b0663816ac0c9a0c4d027e8191408fa044104ea818f40d260a7f076b83b040c6a06130308818cc0aca056703f88007c1bb60a21020e800ac074a0913036180c940f0e0331032e8335c0ad60b2100b48087c0b0d002b82ec8179c0e35001f8005818f41d5a05810326819140d26056703f882fec024e000302c28313409fa047d053f8157c0c6a06130308818cc0b060ccd064580ffc0af6069f02be819d4003e05d9069183b32003f0c4d02c18000c0b0a0ead02c08002c09fa0c8b02bd833741d82064504558193408fa044b0663816ac029e0567073c815d40206013d00d48333407fe057d031e81a4c0fe2044104ea83b5c0c6a061d0309818440c66062102b28244c1a3a06c3051080c94083a0ba9000a81e1c0ec900038005818f41d5a05810326819140d260ed7031a8184c0c22063302b2800ac0006056705fd839e40fe2001f02c180ffc0812037b02be815ec0092001505108361c01020127064b82b840bb60d1c8040c002c00060567073c815d41d5a058103268184c0aca06330308818d40c7a0645034981fc40056001f02c180ffc0afa0049000a828841c120d87000c815bc06f601a1076b833e41a8600990040401260c26000b00018159c1cf205750756831340b020a7f00158007c0b0603ff02be834ac0812057b01bd818f40c9a0645034981fc403420ed7031a818740c22063303108159401ce008f00818012419f20b3702bc80f641752043305108361c01030c97068e401260016000302b3839e40aea002b000f8160c0812057b00478040c1d5a05810326813f41d72064500248252406f60081031e81a4c0fe201a10626811f414fe0ec100bc8053c025607cd02b6836140cf208fd02ef804740f1e0d1f0767404760602090e8047c039c0092002b000f8160c0812057b00058000c0ace037b031e83ab40b02064d032281a4c0fe20e7902ba8068417f604fd076b831340c660577066e8346c160e008f02b4823f4023a056d05af81c4a023b000b031e83ab40b02064d032281a4c0006056703f88157c0c6a061305fd800ac003e058301ff815f40cea037b0626813f408fa011d053f4039e1d5a0581000581914000605670024825240c7a064d034981fc40abe0635030982fec0056001f02c180ffc0afa06750204815ec06f60e7902ba80684189a04fd023e829fc1dae0611031981594024e00e7004c8341c022605b1051082cdc0ea6057705bf82c1c088603250361804760cf20d2107674026602ee0127015a8184c0016000302b3839e40aea0ead06268160414fe002b000f8160c07fe057d0695810240af60081031e819340c8a069303f88068417f60ed7031a818740c2206330310815940af20c4101ec811a40b0e043103db8381c1a3607d5008182cdc02fe0ba900ba80264144100e7815a8184c0016000302b3839e40aea0ead06268160414fe002b000f8160c07fe057d0695819340c7a0bfb0322818740c42011f02bc8310407b2046902c381edc1c0e08fe8024c184c0016000302b3839e40aea0ead06268160414fe002b000f8160c07fe057d0695819340c3a062102b780124056a0187008e8047c0af20c4101ec811a40b0e07b70073823fa023f0187008e8049c0056001f02c180ffc0afa000b00018159c1cf20575031e83ab40b02064d032281a4c0fe206350309818440c66056506838044c15f20a20808ec00ac003e058301ff815f40016000302b3839e40aea063d0756816040c9a0645034981fc409fa0c4d0309818440ad60cc90436830a40b0e088f0072c0904039a0b008024c15bc0056001f02c180ffc0afa000b00018159c06f6063d0756816040c9a0645034981fc41cf2057500d082fec09fa0ed703c680e941d6600e502b580124185100e5800583ab40b020645027e818f400060567000f8160c06f6064d034981fc417f6002b01ff815f41cf2057500d0815bc1dae078d01d283acc105a040902bd81ea40ada063902af82584189a047d053f818d40c6e0565064a80ccc064a0395032980cf4068604e1026e8201c12c5008f800583ab40b020645027e818f400060567000f8160c06f6064d034981fc417f6002b01ff815f41cf2057500d083b5c0f1a03a50759810240af607a902b683614105a0a8d0626829fc0c6a06130308818cc0aca0431068c8380c14420113020e80124008e05df011081d8402d1004980058000c0ace0e7902ba800ac003e058301ff815f40226063d0756816040c9a0645034981fc403420c4d053f815ac1992046b02c3800e60482002180e683812003f002b0005818f41d5a05810326819140d26000302b381fc41cf2057500d082fec003d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27075582dac0afa03f702bd4047e01a60ead02c08002c0c8a04fd0309815940c660611031a802041bb60a21020e8000c0b0a0c09002481584003e0cdd0663816ac1dae0ec103268179c0bb20d7b03b583aac0052057d02ce80ff407ee057500918040c0af500d387568160400160645027e8184c0aca06330308818d401020ddb0510810740006) (ReplayFast.packedGroup 0 0x12f8510830241dae))))
def a8 : List (Nat × Nat) := [(1,0x38411607d), (15,0x14907082e0116019), (16,0x7f03580fe07d03b01b80b0057027811807c016), (21,0xa4814008202d00c8038018008), (28,0x7f03580fe07d03701600ae04f02300f806e016), (36,0x38413208b), (64,0x7082e0116078), (71,0x12e05701b807c030017805c01c007), (76,0x2b813006e02c014007c03501800bc0400190070030010007), (105,0x70836017008b), (114,0x15606b01fc0ae04f024811806e019), (115,0x25c0f107782b80fe03e01800bc04c00e), (142,0x12c05a82a414a07d02680f006002d), (143,0x7082e0116041), (151,0x2300fd07083641820b40510278138098045821810807901c0080032004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cb04fc8087c1801001f82c183ab40b020c4d02b2815ac0de6063f05ca80d9418b5000b867b8014c1d5a058103258160c189a000b02b68123c097a036501b98012200170ead02c18160418ae056902d1833dc009e005103258361c0006057f06268184c0c22000b02bb833cc181a08ab05598214c0c8a063f0006815c40ad6098503a3803240bba06db00794002e19ee00530756816040c96058306268002c003e000506658158406de004982b7801040ad606f3062d4007e0006057f0005815c40bba0ead02c18160418ae05690064817cc0b460cf70027801440c160d870626815cc0ac6061f03088007c0c2e0e8d0024826141a96077903a481d1c103a00f30109808340126006d0307801e40bda0d948024c3ab40b02064b06268043c1ce203c4800fc002c1d5a058302c08315c19ee00530027801440c960d87062681594003e010f073880434078a057b031381234113e0683023e82b7c098a036503318110412ba056f00208316a003f05610001815fc0ae205dd02b4803240b460d87075681604189a061104f781cf41a9600f3038181f74043600e902be81f8c190605868005c3ab40b060581062b815a40b460cf700278192c1b0e000302bf831340c26061102b2823940c8a0cbb0667811f4199a056101b58176c0ade004102b5821b408be096f03e4815f412b2001906598238a00070ead02c0831340c6a06130308818e40aca064d076083b5c00160a7f031e8191409fa047d03498000c0b0a0cdd0663822ac08960049000f8012c0b06037b01b580dcc0ace0a7b02b7815b4081e0031003582f1c00820ccf02b58332410da045f02c3825bc0f92057d0519825640dbe0da706598374a00d7000b0756816040006058506638007c0096058301bd8159c06e6056d00188184c0c220049031e819340c8a0693053d8103c0ac20ea3066e816ac09fa0ed7031a818cc0aca08b9003582884199e08d3053a81d140af6010f0060c106c1101006b80058007c00920561002583a8c0b06037b0756831340b02000302c28275406e6056d0326813f40c8a047d02258331c19ba0567076b822e400e609a7008f83acc006206130308818f40d260a7b020780dac0ade0193076081634083a08b704c88176c0f2a02c502668020c0b0d004b800f801240ac20ead02c08002c09fa0645076b831340c6a06130308818cc0c6e056506ed803041442006b075980d7c0ade012f0025815f4140e05790620821b40729004b8001816141d5a0581032683134001604fd0322811f40c22004900258007c00d6035f02b783a0c0c26063d03498050414f609ab04fb804bc0aca0633031a8376c144205610009829fc1dae0ec1030e8188407fa0a67047c823ac086e0b8102c3827c4115a0ba904e440506025e004902b08007c0182004b00018161400160c090309815940c660611031a83ab41bb60a21003580d7c0ade001303d083a0c1d6605810322813f4083a063d076b818740c420e7901b8815d416d60ba902bd8262c08360d8d02be404be00920561000f803040096000302c28002c1812061302b2818cc0c22063507568376c1442006b01af815bc002607a107418160409fa0645031e81934189a063905e38011c0ace056b066480dc410da058705b5815ec183e041b06c6828ca00d7061302b2818cc0c22063507568376c1442001f02c08002c0c8a006b05e382dfc0ace0bd101b382f0200d7004b07568160400160645027e8184c0aca06330308818d41bb60a21020e801240ac2001f00608000c0b0a0c090663833741dae0ec100358159c023e05d9040a826440ade036102b64047e0ace0ead02c081934189a000b027e8191408fa000302c28112c198e0cdd04ea818f41dae080b01d3815b4070e0a388069c01cc1171006b802583ab40b02000b0322813f40c2605650319818440c6a0ddb05108107400920561000f8030400060585060483374198e05ab03268313408fa044b04ea818f40d260ed704968158c0c3a0621031b839e406e2031501b3815d40ada0bd102b782ea40bbe00130741838f40f42080903b181d64113205d903d2815ec074e0737020d80e1c0b120d8d003581c84136e09dc8025c3ab40b02000b0322813f40c2605650319818440c6a0ddb051081074003e000302c283374198e05ab031e819340d260ed707608187c0c3a004b00698047c0ed605e502ef8159c0ad60315019c4047e00e20ead02c08002c0c8a04fd020e801240ac2064d0626811f40006058502258331c19ba09d5031e83b5c0c3a06130308818840bb605d9040580e9c0ada04cf01c38263c1b1a056702be839e4002a057505d481d4a01a7061302b2818cc0c22063505108007c009205610756816040016064505e382dfc0b3e056705e880d9c15f2056e8025c0574024e0ead02c08002c0c8a04fd0309815940c660611031a8376c1442041d000f8000c0b0a0cdd03268313408fa0a7f07608378c0e460727031c80d7c0ade00d305e38167c008e004b02b3815ac1cf2086d022f811ac1852057505ff8056412de01fd06d74034e0c2605650319818440c6a0ead06ed828840092056100058007c06be056f000983acc0142008902c08191409fa041d00608000c0b0a0cc70626829fc0136023d02c38271c199204650040c177c00f9001f8756816040c9a0c4d0005813f40c8a047d0001816140882044b06638337413aa063d053f818d40c26061103198159401020ddb051081074023e03a5034880e8c1d66056d036180e1c003e007100448263c0ace032503c380cc40cba0b2102b58161c13e20cd7003e4007e1d5a0581032683134001604fd0322811f400060585031e8047c074604cf0308827540c260441034881b0c0ada03a502b2818cc0c6a008106ed82884083a0c09002481584003e0693053f83b5c1d8200d302ed836340872057d0271800540d8e0587040481edc14360575053d82ffc11be020305bf80c9201a7004902b08000c0b0a0081008f82fe400160ead02c0819140d2200d30309815940c660611031a8376c025d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf700298013c00a2060b06c3831340ae605630319818840c6e057102ee80b840092056d0065830d4071600fb007f8053403d60299001183adc0af60dd902f982a5c1d720a4904bd82b440d5e0601011280a1c160e0a1d0025c21a4027d00498001815fc0ae205dd0756816040c96058306268007c0082056f01b282ebc097e058702578038c18c2) (ReplayFast.packedGroup 0 0x1261ad6))))
def a9 : List (Nat × Nat) := [(1,0x1c208b), (5,0x2000fd06c0324116078014809c010005), (15,0x10006c03401800b5054022c0f002e), (36,0x2000fc07883801b00d0064830011607d03c01c00c205c014809c010005), (37,0x5301980ca03d81c80d806603201700a004e026810804400c), (64,0x9702b80dc03e01780b404c00e), (96,0x7e83e41c20d806a8310128054), (105,0x9682a007003501680a404c008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6250314815d408fa047f05cb806740cc6065304b28334407ce0e7506a7815ec0b0a0b370093807b41c3606af02b680b84068603a302b8401060c22061302b2818cc0c6a0005051082dfc0b060ead02c083134008200470021815bc0ace092b01b78190c064500418309815940c660611031a800141442059f05bf8160c0006057f075681604189a061f030e815ac0c7e086d042d80cdc0126057902c3827c40be201c503de8059c001a0c330209810340aea057b0091800f6166e010902bb819241a65000d87568160408ae063f02c18000c0afe0c4d02b2812fc097a0b9506318192c0c92049302ba815dc0af6000b80ca82cda000b05830001815fc1d5a058106268187c0c3a061102b2833dc00160575000680014033a019500c7815840af6057d0410800f40ad6063f0049812fc097a04ab02538124c0ade0955040182afa007b0583001e80dbc06fe056f00208159a007b0583075681604189a0611025f812ac0ade080300208159c1256068a8002c00340092000b02ba8361c0b06000302bf83ab40b020c4d031a818e400da000502e5819140c86063f02b88159c0ad605dd0020815bc007a036f025f812ac0946057d02c381e7c173a08370701400f61d5a058100028190c0ace063f02b5801040ade000302bf819140ae205dd03208172c00da003d0006801240c220613000582cfc0aea0d8702c1831340ac2007102b680d94097a0d4d0654803fe020e085c8038c000c0afe05dd02b4838740192007104524001600da003d00068012400160583000183ab40b020c4d031a818740c3606130308818cc08fa047f06368024c000a056f01b680dac14f60a6f0318400160006057f0049815840bb6057503088200c01fe004102b380dd406f6056d02b8800141c3a05e3039e803dc10720e7102c2403fe0c26061105e880d341cb2037b01cd8311a00db003d0006801240016057506c38160c0006057f075681604189a06110317819240aee0107007f815840bb6085d0002832a40ada04bd01ba80dcc06ca006c807fc002c0aea0ead02c0819240aee01070323815e40c5e0629001e800340092061100018184c167e0cf706c38160c0afe0c4d02b28024c097e04bd003581ce40e76074b00918223c0d5204ab02568161c0ade01c50401803a401fe005300208037c0ad60c0702358115c18c607d502458161201ff0ead02c081a2c0acd00e98001815fc0ae20b9d072c4024e0c22037f01be80dbc00db056702b78200c00820e588035c32d40c52062d02c183134097a0ca9017b400360092061100018184c00160b3f02ba8160c0afe0ead02c0830cc007a006b0316818bc0c92064702bb815e4020e004d0206810140af6057d00d4833e4037e01ed009581d2c03be000d02e2817740ada0ca302b8401360aea0ead02c0819240aee01070323815e40c5e05830619801240c220003030982cfc1b0e057f0626815840bb60093042e80fec000a057d02b68358c1ce60cf900df815bc03da01df01b2806bc1532058502c380b6c10260570801ec33dc0c160d8702c68160c0006057f075681604189a0563030f8186c0c26061102c78013c0c0a056703c4808140c860c99072e80824064a05db05408240c06fe037501bd8009c009a056d02b8803dc007a05e3044281b9c0b09006b82c1830cc0c22000303098002c167e057506c3815fc0c3606210035815dc00da05910028839c40216040d01fd81614079e056102be806d40bb6002700f1803a200db05830619801241b0e000302bf8184400da040501fd815840af605db0003c001c10b9006d82bb8160c1866004906c38000c0afe0c4d0308815f40196012703a5801b41aa20d53020680f9c0ac206d50002815bc0ada0365066c8130c09520ece8036c184400060613059f815fc1d5a058106268111c115607e30322818fc1a52057102b5817741341006b82c18002c00d60c330024815d40006057f075681604189a0633031b8041c00f2057b0036803fc0b9205c502ed817740ac20571044a810140c8a00cb0455804ac0b0a0ca30516403fe0006057f02bd806a40aea01070619818440c260b3f004981584080a057d0065807b401d301df00df8070c1c0500cb82be8184400060613059f815d40c3a062100918349c19f20d5d04474024e0006057f02bd806a418660d8703088001c1a62073d039f805d410ba002d00be810140af9007982ba8041c0b060c3300248184400060613059f8361c0afe0ead02c0818740c42040d01f380fec0ac2057d02ed82174000a056d003c815bc0daa0e730093815e41a520123059d80f5a00f3057d03088000c0c260b3f02ba8160c0afe0ead02c0831340c6a063901b281bfc0986058703cf812a403820e03067c8356403da02db01698077c0ae20585021081f5c08820d408036c15d4020e006b0619801240b1a000302bf8184400da040502b08176c000e073d06f2401b60006057f00d4815a40c220613059f815d41d5a05810626801b40b960645031f815c40ad605dd003c81f8c15620b6104598051c0d4900798001815fc0bba0611030982cfc1d5a05810693826841a51006d82ba8000c0afe0ead02c0831340c26047d023f82ac41a4e014f05b0401ae1866004903088000c0c260b3f02ba815fc1d5a0581062682c1c0c820577023e811fc020e0449022781614035e0dd3009e8053c1a4e040501fd81584000e057a8024c3ab40b020c4d02d1816941a1605688005c33dc1b0e05830001815fc1d5a058103088192c00160c3302058104c0af6056102ed8001c004e004900278014c00a2073d02d1830541a5d005182bd8000c021a01110699401261d5a058103088159c0f12070b01bd833ea00170583000183ab40b02063503198002c0ace0d6703218362406fe037b05374002e1d5a05810325833dc0b06000302bf831340c22005100298002c0b0a0dc50024823940c8a0cbb06668158406e6036b02ed815b40ade080300208303c0ad60dad02c3811ac05a60e17043a401260006057f0756816040c96000b02c2837140091) (ReplayFast.packedGroup 2 0x57702c2801b605a60a368006c000c0afe0c4d0756816040c7e086d02bc8161c038a056102ed8160c001a0c3304538386c05a602db02b6816140ae2048f01c7824640986057d056981eea008f000302bf801040ac205db0309815940c660611031a800141442059b02cf82dfc0b060ead02c083134008e004302b78159c0c86036d019180c940e16))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x56b031f821b410b60339019b8117c08d6057902c3817c4038a015500ae8059c031601f1000683a8c00520c3300ce80644032e057502be815ec0c960821023e83b3c12de) (ReplayFast.packedGroup 0 0x6c176c008e))))
def a10 : List (Nat × Nat) := [(2,0x20008b03c009c010005), (3,0x4c02100b005502200e004802000c8030010005), (5,0xa403200c2055026812408c008), (6,0x10007c83c41d00e00550298144098047022c0f0070030811804e01900b0038010007), (30,0xa403c41c00d4064022c0b0055024811808a008), (32,0x20009904581e004e008), (36,0x80022c01a005), (38,0x2000d9068832013008b03c0090010005), (40,0xd4068022c08a005), (53,0x10006c034417009904581e002a005), (54,0xb003800fe07d030817809a020), (60,0x4001b20d506803201160780268090010005), (73,0x1f20b90580264116027), (101,0xa403581a00c80458160088008), (116,0xa0030016c0b0053022c0fe038), (127,0x98042016009a04901c009004001900a0030010005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5db0756816040c86004100028160c189a063503198159403360a21020e804541212076500bc807b4002601df02b780714038e0b2702c382c8c12aa0485024382dac02e500258001815fc00f605db0756816040c86004102c1831340c260611030a80c840646007102bd8065c004a0413020280bcc0aea0b3f02be8357c16da01bf0089819240aee01a180d481c64166d0025803d8000c0afe0ead02c08190c189a0615019080c8c00e2057b00cb80104000a0583031a8184c0c22063302b2812fc097a0d67032f8199c0cae0575059f82554031605770081805f40c5a064702bc8066c1442041d008a824240eca0785001281c7405f9019b82bb8184400060613059f815d40afe0c99069c405f61d5a05810626805f203170ead02c08313402ab064900a0c10f408f9012b8001815fc03560611030982cfc0aea0577008182b5a00e3000302bf8176c000a0583075681604189a0613030881594081a0799025f812f40b0a065f03338195c092e0955036182b241aae043f04b5818b40c8e01af03f18161c0af204570169821d40ad60a7700f58079c0b6207090551801c200f70ead02c08190c000a058306268184c0c22056502b081fc41cba037f0190801ec025601e300f6805540282040d025f812f40cbe0667032b8125c12aa06c30564810fc0c5a07e3017c8115c02ff0355053b405060b0a056102c183ab40b020c4d02bd8050402ea04bd032b82aac160a03450724805f61aca047c80bac15ec00820583000183ab40b0204130202815d40afa0d5f067c8040c0aee064906a9405560ac2004102c18000c1d5a05810626822ac0f32057702bd8051c028201550209810140aea057d06af805c602260b3680aac000c0afe05dd06268160c0f3200410756816040c26061102b2812fc097a0e8d032f8199c0cae0e4b056481b0a028305830001815fc1d5a0c3300ca8359c0ae9012b82c18158406fe07f10756816040c86000302bf83134025608ab03cc815dc0af605f300d4805040b0e014702ee80b6c03b20c6f00ca815d2028f05610756816040c22063302b88225c0c76098d05f3821c20283000302bf83ab4189a05810455815dc0ac2058303cc815ec035205f30308818cc12da06a90748815e40afa01bf00ef817240bba057107108210c027f099d02b6404ae0b06056101bf81fc41d5a058103218000c0afe0611031981614023e02d301708161c0ae20895044b838840c760871035e80d0417cd011f82c28160c0ac2037f03f88000c0afe0ead02c0831340256064b03248191c0aea057702bc806bc023e06a902be8063c025f01bf03554047e0ac207f100958161416e6011e8095c16140b06037f0756816040c86000302bf8313408fa047f0601831b418660413020681abc1aa5011f82c38160c0ac2037f0001815fc1d5a05810626818d40c42063702b2818b40c9606490323815d40aee057900d78071410ea0a950355817740afa0c330729815c4112e0919033e812fc0ada0e4507598199c0cae039502538043e14ba0954803dc31341d5a058103218160c0ac2037f03f880c841cba0003027c813ec09e204ed02b8816140b0e0be5003d803f403d6029901608042c021e064b0324811d40aea011182bb816ac1ad9010f8756816040b0604f9027d813c409da00770001815fc0ae205dd02c28158406fe07f10626818d40c260611008683714035601af02ba815ec0aee0bb506ab810340886046f036183004150e0d6f05d981e2c17da0a708086c3ab40b02064302c1813e409f604f102768042c0ae2007702f18161c17c6058505f28000c0afe05dd00028313410ea057906008119c08d2046f064a801f41aa205b9035781c5418de0c330555815d4185a04c08085c000c0afe057102ee8161c0b0a0ead02c0815a41af20d57023c811bc035e08750600401ee0ae20be305f28000c0afe05dd03f883ab40b02064306268159401e20c8103828179c19fa086a8020c160c0006057f0756816040c6a06130308818cc0aca05bf02e08170c15860a4f055d8159c0aea056101bf8192c1976041306358359c0ae20587027d813c417c6058506e282f9411a20c6e8002c160c1d5a058106268184c0c22056500028168415860abb02b381e240ac2064305be400160b06000302bf83ab40b020005027c813ec09e204ed02b8816140b0e05dd0020807ac00f6056b063b818fc08de0ddd06bc830c40bce00f0803dc000c0afe057102ee818d40c260611031981594173a070506c382f941442004302b3401061d5a0581027c815c409da04f1027d801dc0bc60040803bc000c0afe057102ee8014c0b0e05850756816041922056b023a811bc08ce0e2f06a8401061d5a0581027d813c409da000302bf813e40ae205dd0029800340b0e06350309818440c6605650027801040ace0b9d0021801be1b0e0a208029c161c0b0a000302bf83ab40b02062f023b811ec180208c706a8401061d5a0581027c813ec09e204ed0006815840006057f02b8817740b0e06350309818440c6605650049801041ae2004f02b38010c14420d6b06ba81c5a009f06350309818440c66056503c38397400a60043067b828820083014d007e803ec0ae200e30001815fc0bba05850756816040c6a06130308818cc0aca04750237827c41aa20d790618817cc035e021502d581c5c18de0599003b801ec0aea0a21003781fdc19ee09af0027814a40ace092b05aa400360006057f02b8817740b0e0585075681604001a05e30038807ac008e04770020401c60ae200e302f18000c0afe05dd038282e0c18f5004782c38000c0afe0ead02c0835cc033a019102ba815f40c960dc5043a831e20083000302bf815c40bba058507568160408ea046f06a8835e40be601af075f807ac17860c6f02ba400360006057f02b8817740b0e05850756816040ad60c77031f8119c08ea046f02bc835441af201c502f3828dc03d60ebe8002c160c0006057f075681604189a0635030f818740c260611031981594000a0a2102cc82dfc0b3e059b0020800340ac1) (ReplayFast.packedGroup 2 0x58700d3c19b412c501a58001815fc0bb60ead02c08159408c2045d00d2401c60cae057502bb8040c0c220003030982cfc0afe007b02ed83ab40b02064302c1831340aca03230038815e40c8e047d023f819740cc6046100d2c25540b0e04810242816140ada02d300d1c00240d390071832b815d40aee01030001815fc03520611030982cfc00f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xead02c08190c0082000502c1831340c6a063302b28195c00e206290189811f408fe066300d2815e403360a21020e804541212076500f68005c002601df02b78071406b6) (ReplayFast.packedGroup 0 0x7182ba815dc0206000302bf806a40c220613059f801ec0bb6))))
def a11 : List (Nat × Nat) := [(2,0x22c0f0027), (6,0x4041fc0fc060022c100019), (18,0x4001700a904c822c0f0028), (32,0x22c0f0009), (35,0xb003f81dc08b04001f4040019), (39,0x3e41600a904580bc04e018), (41,0xb004041fc0fc058822c100020), (55,0x51027813808b0430210072006), (56,0x2000f607a83501980c805c02a414a08b03c01600aa028), (59,0xb004041fc0fc060022c10002e), (61,0xa904581e0050018), (133,0x16008083f81f80c0058022c10002c), (134,0x5f02c012e08083401700a9053822c0f005c), (135,0xfa07903c41cc0e406502bc15a0a2), (136,0x3f81e20ee070033018008b040012407802d), (143,0x16008003f01520a504582000f0018), (149,0x5301980c804581f40aa02d), (151,0xb0038010006102e01600ae04f), (159,0x2e01680a004e026412c08b04402100aa018), (160,0x8003c41d60e80680334160070), (163,0xfd07c83501700a70458220080018), (170,0x4001e20eb0740334160070), (184,0x14806401600ae0550278134092008), (186,0x29010007e03641a80b004c822c0f0058), (190,0x4001b00d005c02c0116078), (191,0x3dc1cc0ae053825c10c026), (197,0x100075833416008b), (208,0x7003200c205e02c01540a004d0248118040008), (209,0x70035010007d03081600aa05002200d4040019), (210,0xf907a83bc1d40e406a033c11605802a8140088019), (211,0x3fc1ea0f107783901660a2)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5031a8184c0c2206390319818840aca01ed03b8835ac1442080f008a81d741212056f000b81bfc09460a9901c880d640af606d701ae80c34167201090336815dc1d9e06ee803dc000c0afe0ead000c831340b0207df02bc817c4197a058301bd81614001a05db03218192c19760dc50635820f403b200478205804f40af5001982c28160c001a000302bf8176c004a0ead02c0815c40bd200b9017082f84026201eb0023801ec19f600190635401ee0b06000d0001815fc0bb60ead02c08190c00820c4d030d8184c0c22062102b2815d4167e019d05e182d2c0d5e01b502bd815dc0c92047d023f80f3c0886096301d882bec07f600ca8023c000c0afe05db0012815c40bd200b902c280b8417c201eb007e803ec17ca0583000683ab40b0206430002831340c6a06130308818cc0aca0587002382f8c13e2007b02bc8191c10da056b03ec801f4144205b302dc833dc00aa015d02ba80674169606af06ec815ea02bb000302bf8371418dd007b8001815fc0ae202e102ed800940bd200b905f0807ac008e058702c1800341d5a0581030d8229c038a087505a3830cc033a0a3700da815ec0032057502bb831b41311000d8756800340b01002582c183ab40b02007b00128003609f204fb0278813b4001900258001815fc00f605db0756816040c86004102c1831340c6a0633001283a8c06fe036d01ba80dec0ade056d02b8829bc1b12057500ce8081401ee012700ae8078c0412001900b580fec0af601850324822ac19ca0e69072b82492030b012703088000c0c260b3f02ba815fc0c6a063302b2815dc020601a9059c823c202d7000302bf815d4033a0611030982cfc0bb60ead02c0831340c6a063302b2815f4037e0113046681f941ce601df012080b840b0e05850455825b40aee00cd808382a94083a0a20800cc3ab40b02064307518160c06f6037f0001818cc0c6a0a6f06c4801040afe05db01b6815bc06ea056d02ba80674040a00f701048078c030e0611030982cfc0ae20c4d0066815f4037e01130466800640fca0e7300ef8091c030a02e10262805ac03c1020982b88000c0afe0ead02c0831340af20c290323815ac08fe0b9d02308161a040b06350309818440c660565070e8390c144100cd8001815fc1d5a058103218160c06fe0633031a80dec14de0d8902ba806740c220613059f815c406da056f07518176c000a0c4d003881314019a05770324822ac19ca047d023f839a41a9e058502f3839641cae0821041c816c404420ecf007e8117c00f900cd86268160c0006057f02ed83a8c06f60611030983ab40b02064301bf818cc0c6a0a6f06c482cfc0aea019d0038813140ae2037501b680104019a02db01708161c0b0a048d0750812441d3a0e5b02bd403360006057f0756816040c860633031a829bc1b12057500ce815c40ada061103098157c10e6056f02ed81f94019a05870104803740409020983088000c0c260b3f02ba815c40ada0ead02c08190c0afe0c4d02b58303c10da030b01888307401d203ef03818081e03d6097c8102c15c40c6a06130308818cc0aca097102f18169401de0a21007b8390a01d3056902b88187c0c360633031b819dc172500cd82b883ab40b0206430001815fc0c3e061b05f18229c03d606cb007482494019a031105c5401c60ae2000302bf83ab40b0204a102568161c038a02db05f1827e413ea09f1063b4009600f60ead02c08190c000a05830001815fc189a0613030881594004a0071025f812f41ace017d0333815d40c5a062903248191c033a03210191815dc0af20657032f8255403fe04a102558161c14ee045703f1825bc087e058502b481b0c05a60aab02d580d0c166203a306bb407fe0006057f02ba806740c220613059f8176c0b06057d00e9806fc107601df00dc807a6035201e182c2812340af5007180128000c0afe007b02ed83ab40b02064300208160c189a06130308830cc00e2057b020580f9c07f60575059f8130c0afa0d5f0089806fc03a6083b00ef806e40b0a08ab02bb8062403a201d782c38090c05b6057100eb8331a0313061100018184c167e05750020800140c6a063302b28062402460107051081074002a076680ebc16ac0afa000302bf806fc0aea011303088184c167e05db0756816040c8606350319815940f760b010510815bc020e094900eac253c19f101d382be8000c0afe01bf02ba8044c0c220613059f8176c00820583031a818cc0aca01e300f6807d4024601d102c38090c0f760a2106c38374203a3057d0251812941a69007182c1830cc004a000302bf801ec0bb60ead02c08190c189a007103258100408160cfb023f815f4027a01b700e68077c18c201bf00e18330c0b0d01cd8756816040c96000302bf817cc0be20d3301de82f2a036f0ead02c08192c0006057f062683714033701a900c5c161411560576809ec15f41d5a058103258000c0afe05db0020800140c6a06130308818cc0aca01e306f282884083a0e1305ef81d7200e305830619800940006057f003d8176c1d5a0581032180104000a0c4d0309818440aca0575059f801c40c920b0704558062c08fa047f02b481614088601ab009e8105c1aa603f5048c8040c0b5601a502bc805e403b201df016980b84038e058702b88119412c60cc90334816c40bbe04e900bdc1dcc02d1017983088000c0c260b3f02ba815fc0c6a063302b28078c03da0de50752404f61d5a058106268192408fa044304558161408fe018b02ba8160c1866000302bf8176c0c36062102b280f9c07f603df01ee834dc0986057d06af80f3c1d2e096502ac806fc02260187069a401c60c220003030982cfc0aea05830619815fc00f605db0756816040c86004102bb806a40206007101fd815f411e60d5e8038c15d40aee01030001815fc03520611030982cfc0b060c330012801ec1d5a0581032180104189a0635031981594082e03f5048c801c4064a03210314811f408fe064f032e8198c12aa01a50240812140af2058502b683ae40f9a017900bd82ce40279) (ReplayFast.packedGroup 2 0x30756816040af20d5f03238061a0417000302bf815d4033a058300068176c1d5a058103578229c16960d5f0494815ec030f03fb0666401ee0b06001901bd816140006057f02ed83ab40b020c4d065e81f7c0af2007b02ba8389c02d705750001815fc1d5a00190626816040fbe057902f880094199205e102d8832f40b06037b02c28176c0082))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1c502ba806740c220613059f816140b06000d075681604189a063503198159402fa04bd03248191c092e0577069e815b4035e0a21070c81074022a09e504844061e0b06) (ReplayFast.packedGroup 0 0x41b))))
def a12 : List (Nat × Nat) := [(6,0x8083e4116019), (12,0x1f80c0054822c0f0019), (18,0x54822c0f0028), (35,0xb084001f20d906b03241820b004c022c0f0019), (56,0x3e41ee0d706002a4116058028013c070020), (61,0x3fc1f80a904582000f0019), (102,0x14e0a4040019c0c8058028813c09c045821810805e02e816009e04d024811808a008), (116,0x1800b4058029011602c), (158,0x5842000d6064830416009804581e00aa019), (174,0x160068032411608003f81f40a0020), (181,0xb083fc1f80c8054822c0f0019), (188,0x2c20c804c022c0b00550278110040008), (189,0x77830417e06e02800c005e0260100038018008), (194,0x119066032011605802a813c040008), (195,0x10006a83201820b8058022c0f004e), (196,0x55c2000c8058022c0f005802b813408c019), (197,0x8003c41d00b004581f00e004c), (205,0x2000f107402c011607c03801840ba055), (219,0x2000c9058022c0ba055), (230,0x3bc1b20d606a0324116051), (232,0x2ac0ff07c83dc1ac08b02f012408c019), (233,0x2c20f706b032013008b03c016009e019), (234,0x6401600ae050027812408802f0168080018008), (235,0x15607f03f41ee0f106b032015208b04081840b00570278134032008), (240,0xf907a822c0f8054), (244,0x3e41ea08b03e01840ba04d), (255,0x1ee0f506b032013008b03c013c09a019), (258,0x8c026011605801b80d4040008), (259,0x14107f837c1ae08003081600a0020), (260,0xa004001900c0058022c09c038), (261,0x5801900c105c02c011608003f81f40f0019), (262,0xbe05382900fc07003601aa0c805c02c011608003f81e00cc064030813c048019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x585000c8159c0b06000302bf831340ae202e1006881b94050600bb0483400fe0006057f02f8800640ace004100028160c1d5a058106268186c0c4204f104558111c18ae05cb0322818fc0fc60b3302b4815c41a02056b00ef816c4044201e500f38248c1b71002582be8000c0afe01bf02f8815ec031a0d53068d8032c0d620718800cc01040b06000302bf83ab40b020c4d0321800640ac207f101bf8050c0aea003f00128300c02fa0c330206810140af6057d06af806fc0226016b02bb8015e11560d528012c00fc0286057502c1800640ac2037f00208000c0afe0ead02c0831340c92064702bb815e4004a079902bd8065400ae05dd00c2804341232040502478392a021b000302bf815d4032a05790309818440afa088f00df805aa00af0c4d001f800640ac2058301bf800940f32057b031681fc41d5a05810321818d40c2606110319815940ae2014704c68225c0fa60cc70193815b41306099d048c8130c0f1603530538400961d5a05810323815e40c9205770316800fc0c22000303098050c167e057502c1800640ac2037f03f8800940c8600410002815fc189a058500d78015c1cc6057d04478063c037e00af02b88225c16320e2105e6833241d660bbb035e817840b62057b00ba821041552010300a7811940b760adb03f1402be1d5a05810323815e40006057f00df815d4031e064902bb806bc0c6a06130308818cc0aca05dd02f480b8415520d59020e8041c1441005782c1800640ac2058500b98000c0afe0ead02c0819240aee01af0323815e4004a064302c380b4c022204710086817740bd20be3002b821d4042a01eb05d0803d4015e056c8086c161c1d5a058102c1800640ac2058500b98044413e2000302bf8191c0af201c50169819240aee01af031680dfc189a061102b88225c1d66011f0165807c4021a02af01568083c1bc206070306833dc1761011f82b883ab40b020583000c81584112e003f0321800140006057f06268184c0aca011f035581afc18660d3a80b9c3ab40b020be50482815c202230ead02c0819240aee05850626800fc0fc602170001815fc0c8e057902c38071405a601af00a1815d40b06001902b080dfc0c66063702b2803ec00ae0895008682a540d56057d0619806541ca60919025f815ec0712049302418129c14b5010d82c2800fc0b06001902b080dfc1d5a0581032183134054201ed014182aac097a0c330206805d200af000302bf8161405a60579001f818440c260143059f8160c0032056101bf80094189a05dd02f482f8c10ea01eb0150807b401ea0283002b82aac12320cf0807dc161c0006057f0756816040ae20c7702ee8338a007f014302ba800941d5a058103218160c0006057f027c813ec09e204ed02b8816140b0e05dd02f482f8c17ca00f100f58042c007e0649023a80442007f0ead02c08160c09e204fb0276813e40b0e057105f18000c0afe05dd0012817a40b0a0be50078807ac00ee0165007e818440c260143059f815d400820005031a818cc0aca003f00d78354408de0c0106b6835c4038a021d06b581c241442052d008a824541159003f82c1800640ac2000300a1815d40afe0ead02c0813e40ae205dd027d813c40b0a04ed02c382f8c004a05e905f2803c403d60b4b02bd810340c86010b014c803f401f6037f03f8831340aca0875054a804340af20c0102be80c9c08ba0455023783554007e0d5104aa80c0c0e0d014382c1800640ac2037f03f8800941d5a05810321800140006057f03258104c19760c030635805f40ae20587027d813c40bd20be302c28371417ca00f1007e807ac02ba0875003b816e40af20c01010f8119c00f900198756816040c8605830006805cc0c96001901bf8104c02f90019801283ab40b06001902c0805cc18ae056902f280034189a06430455815dc0b560a890225836240c96000302bf817cc0bb60041031a8184c0c22063302b2829bc198a0e7d02bd8050c0ed601b703c78107400a300510510405ce0006057f02ed800941d5a05810321801040b06057500ce805cc1d46037f018d80c5c06da037501bd803a41cb2056f02b6815c401ba09270102405ce0006057f02ba806741d5a05830006831340b020643000c822ac0aee05f302ed800940082002702be8357c037e011300c4805ac0af6079902468130c03a601d100eb8076a02d705750001815fc00ab05f300d04009e0006057f00ce817cc0b06000d02ed80104189a0919024683a84091e049102bd815b4020601a9034c805cc02ee01f304708077c0d5201cf02c3400660b06000d0001815fc0bb600250756816040c8600410626816140032037b001380b8405a601b902c3832f40fbe057902f88015402d601df0712806fc038e057d025082464097e03fb02bd801ec0c5a0649058c806140ade00a90742401ee0afa05750756831340b02058703ef815e40abe06350309818440aca047d023f8193c08b60963060e819ac0cd203ed027480e4410e500558001815fc1d5a00190626816040b0a002701698161c0fbe057902f8832f40372058301bd800340bb60643065d831ac107a040b02be815ec037e0047809e8077a004f0583000c80dec0b0a000d0756816040c86000302bf801ec0b0e00270325832ec1b8a0c610666833540d56040100234009e0b06001901bd800341d5a058103218000c0afe0c4d0309818440aea0b3f00ce801540af6002702bc8357c0c8e0919023e811fc1aa6066300b7c193c020601a48013c16140006057f002a815ec03560ead02c08190c0032058301bd801ec0b0e020b00f680a840aea019d00068176c004a00410626838a400ae020100fd83784004e050900ba82254120e050701444009e0b0a000302bf806ac03c602a102ba806740bb60ead02c08190c0c22002706f2805e416d6016f049c8361200ab0ead02c08190c0b0a001902c180dec00f605870105807b403e202a10001815fc0aea019d00068176c004a0c4d00c3838a400aa020100fd80834081a03fb01f38074c0985020d8001808340afd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb9005d82aac0ac20413025e4032e1d5a0581027c813ec09da046f02b88034401f500258001834cc0aee057d02bf806fc0be2057b00c6801040b060ead02c08044c0212002501e1800fc0b0a0d5706a8837140ad2044d00ef807ac054201e300f68049402220571006580b9401a204ed0237803ea022300410756816040c8a0cbb070a833320197) (ReplayFast.packedGroup 1 0x65c077c03d602a100658047c0c8a0cbb009e81582023f0585000c8159c0b06000302bf831340ae202e1006881b940506))))
def a13 : List (Nat × Nat) := [(12,0x2a4116078), (18,0xd606a03401160780278130092020), (19,0xfd06b82e01160780268124052019), (31,0x7e83601a00cd064822c0f005e02c015409e020), (35,0x10007003581920c1058026011607803081780b805802a8140040019), (40,0x1a80d0051027813808b043021008a006), (42,0x38019006102f01600aa04d0248118040008), (43,0x8003c41d00e006a034019a0c8058022c0e004c), (61,0x8003d81ea0de06803201820b004c022c0fc056), (87,0x4001a20c8058022c0fa0570230104052008), (101,0x7e03e41e20ed070035819208b03e81e00d806102f01700b0055028013c05a020), (125,0x7f03b818008b040017009e03c), (134,0x6b033819008b02a8134040008), (136,0x11806c03401920c104581e00b0020), (143,0xbe05002000fc0648300116078036017005a020), (181,0xc804581780b00550268118040008), (183,0x1f20f507783b41d40d4067822c0b00550280134092019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63f02b5819140c4e001902b3817a40006057f02ee800940afa004100028160c0c6a06130308818cc0aca02db00288161418ea070f000ec03e41172005b02b6800cc144205ad05ef81d34002a001d05438158200a3000302bf815f4038202db0756816040c820569031f815ac0c8a062702ee831340c26061100688050c0e0a057900f5828dc0aee0051059f817d40d6d00518001805741c6100238012815f4003205830001815fc1d5a058106268184c0aca047f023e8008c0be201bf0028801e40b0e02db0075815ac14ca045f00a3815a408920ac9033c8114a028f0663000c8159c0bd2000302bf817740b060ead02c0831340aca014702c28053c0aee0443076782594090606790262815b4186608c1061a4053e0006057f02ee800640ace0041031a8184c0c22063302b2837a4146e041d00f5828841b0e06e480a3c000c0afe05dd000c8159c1d5a0581062681594115604490225831d412de057704bf819e40ad900eb862683ab40b02047f003c8161c13e2000302bf80b6c00a2002302f8811f40032056702f481774004a057d0020803ac028605850455831d40aee05ab052b4050e0006057f016d817c40bba00d10382807ac114e015d00c7815d201d7058700718000c0afe02db00df817740032056702c183ab40b020569066f811240b0a045300d7828dc092e0c8500f58090c173a00bb0668401e600a2057d0001815fc004601bf02f8831341d5a0581023f800640ace05e902ee800940b0606130308815940de60465022d815ac0b62007902c280b8401d6056902298337c15920679051b815bc03ce00dd043e403ae0006057f00128008c0be20ead02c0831340de6056b02d8801e40b0a02e1023f8116c08ca046102be806fc08fa0663000c8159c0bd205dd00208160c0c6a06130308818cc0aca093b06f4815dc1aae044307678379c12ba048305108131417be0c33034b401e6189a0ead02c0811fc08ca06f3023e8000c0afe05dd000c8159c00820583031a8184c0c22063302b2822ac089209770246831d40aee0569024e83b0c098a0a210205800cc00f100518001815fc004605f1062683ab40b02047f000c8159c0bd205dd00208001400a202e1016d803ac0b0a058704558331c0de60cc90232815dc0b62013d82d58032e0ee6007c8028c008c0afa004102c18000c0afe005100be8321c06fa036b02b081f940add005182be8000c0afe002300df817c40bba0025000c8160c189a0c3302068102c07ce01db02b08074c189204c28011c31341d5a0581023f800640ace05e90001815fc0bba002502be8160c0af20d5f04368118408d2040b02b58161c02fa02db00e08038c190e005106ef80dcc074208d702b6803240045005182b58038c0006057f016d8160c0816001902b3817a40bba00050756816041cce0da3001fc064415b1002582be800640ace05830001815fc1d5a05810626815ec004a0579001f81584001a005102b88032c017200f700f18050c08fe086d02308047e0ad60b9d02c3401460b06056100068000c0afe05db02bc815f4031a0ead02c0831340c8a07df06af8161c036e013d00e082d3403be02d302f98062a007f002502c18000c1d5a0581001f815c40c8a04f9065d8357a007f002502bc815f40006057f02bd806340032056700028160c1d5a058102ee817a4007e00470322818fc0c82056b02b48050c028e005102c38300413e200e3073340146028e057b0001815fc1d5a05810626811840fc6005100d5806a41a0a05848028c0a8403d6001902b3817a40006057f02ee815ec008206350309818440c6605650028816140dca021906c38047c14420575059f82cb41aa5005180f7800640ace00410001815fc1d5a0581031a8184c0c22063302b28372c088e044b0028815da028f01ef0001815fc0bba057b000c8159c00820ead02c0831340c6a06130308818cc0aca02e1016d816140b0e0dcb023081f8c088e044b02bb806a400a3084703c7816b400a101438001815fc0bba057900c683ab40b020c4d030e8188400de02e1016d816140b0e0dcb023081f8c07aa044700e1815dc035201de8037c15e40006057f00c683ab40b02061d0309818440c42006f023080f540386087703558372c19d9006f8001815fc1d5a0581030d8184c0c22062102c383004169a047300d4806b411b100478001815fc0bba0579075681604189a047f06af821b408c20469065d815ac0b0e00e3016d8399c1b45003f8001815fc0bba057907568160409f204fb0278813b40b0a05870600806ac169a047702378119c03d60c310382815aa004b057d0001815fc0af6018d000c8159c0082000502c183ab40b0206350309818440c66056502f8806fc004a01a9001f8011c09f204fb0278813b4001a05710355816140b0e056102ee817a403d601f100f38050c1bd6061702098393c028e08470372816bc00dd014782c3815c40006057f02f8815ec1d5a05810626818440ad20ce505d08111408de09b3063b835c4078a021d03848044c0a6207ac8023c15f4007e000302bf806a4037e05f100c6800640ace004100028160c1d5a05810023815c40bba05e900ef807ac03c601e500658104c0286017d064380ddc0ada0e8f045c831440ad101438001815fc0bba05f10756816040c7e064102b5815a4024b05ab06dc4032e0006057f02ee80634024a05608023c15f40006057f00c683ab40b020645065d815840bb60046801fc000c0afe01bf02f8806340082000502c183ab40b020c4d02ba8044c0206016b059b817240b6a05c502ed8177402ce012d02b0815c406fa04f90472834b415fe0d110235815aa004b05830001815fc1d5a05810626815dc004a05db02ee815840ae20645027c832ec00ad002582bb815f40006057f00df817c40af6018d000c8159c0b060ead02c0831340c3606210012815d4019604f104558111c007e064505998104c0ae201df02b08078c024b00b9074b4032e0aee057d0001815fc037e05f100c68160c1d5a058102c28355c1aa20dc502b4811340195) (ReplayFast.packedGroup 2 0x6307498053e081a0e8c8031c3ab40b02064102b4818fc0ad6001902b380104000a06350309818440c660565002e8022400b600330031827841441014782c183ab40b020c4d0075c0d940dfd001d8756816040c820569031f815ac0c4e002502be800640ace004100028160c000606350309818440c660565000e401e61d5a05810011819040ad2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8b9006e801740ade06ff025182e3c0d82056103ee830cc1ca1015d800183ab40b02001902b3831d40b06048d031f815ac0c8a05e902bf81774189a014702b78037401e6) (ReplayFast.packedGroup 0 0x57618ea001d00ae815b4124a))))
def a14 : List (Nat × Nat) := [(14,0xa083581a00b104581e0070030), (17,0x4001ac0d0058022c0f0041), (18,0xd606a0340116078), (31,0xf106c03541920c005401840b2057), (35,0x4001ac0d005802641160580270104060026), (40,0xf906b03541a00b104581fc0fa041), (49,0x8c82c411607801f00f4070030), (55,0x16006802c411608002b815409c020), (60,0x4001ac0d004581fc0f0041), (101,0x2b80dc05001f00c005e0260100038018008), (117,0x7f83e41e80f107402dc16a078), (143,0xa003f81800ae0458184082038), (146,0x161028013c09a04101780b4040008), (158,0x5701b80a004d01f00c005e02d013008001c008), (161,0x1a00c004581fc0fa057027810405e02d), (163,0x1fe0f405b82d4116078), (167,0x8003f41f20e806a82d4132078), (174,0x2000ff07e83e41e80f107403801ac0d506803001620a8051027813808b04302100f005702080c005e02d0148098040008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ca8012c160c003a0613030880064004600090001818cc0c6a0a6f0349829ec0802017d075681604189a047d023f8198c0aca05690224820cc08a6034b02628127c15b90023875681604189a047d023f8198c0012001d000c8160c0aca040505b7805f40ada002302b48112408a5002382c180dbc00320567005a815c40bd2000302bf81774008200050756816040c3e061d0309818440aca08b90064803e401e60b8f0556815ac14320a648004c00740b060ead02c0819140012037d0202805f200130ead02c081914003a001900208160c0006057f0626818740c3606130308815840bb600230044817c4004a057b00cb80024080203f502ba829ec0c620031048c8353c0352010300bc8077c038a01c7003d400c61d5a05810322800640b060373003c80e7c1955000982b08000c0afe002502bd8065c011205db0756816040c8a001d000c8159c0082058306268157c0c6a06130308818cc0aca08a300be815bc10e600bf01b9801e41d0a056d02b48337c19560009058382a7c072e0b0d00c283184038e0e8105108161c01b20af88012c00940006057f0044817c40046056102ed83ab40b020c4d0322811f40b0608e5000e800640ace004100028157c0c6a061303088159407f608210451805f410e600bf01b9815b4032600a902b4801e41172003100ce801cc01be057704c8827040b62058506d5815aa01bf0575062683b3c0cb60a828054c3ab40b020c4d0472819140006063502b2820cc15920963032c8196c0f3a05868012c000c0afe008902f8815840bb60ead02c0831340c8a047d02c182394003a001902b380104000a05650436811740ad605e102d88009407f6082100be83b3c159200bf01b9815dc0ad208b102b6400961d5a0c4d02c081f7c0b0e064504368160c11ca008900ad8158408fa001d0001815fc0af601970012805f4123204010054400960ad60561000c8159c004a05828044c15841d5a058106268191408fa0583047280074003205670001815e41b5a086d03ef811a40b0e008906198100407f6057b005482464004b00bf01b5800920153057b03088000c0c260b3f02ba8198c02de0d4e8012c00640006057f02b78037c004a0e848044c3ab4189a058102bc81f7c0b0e058304728117408d2064504368000c1b5a057f02b08176c08fa0663000e800640ace004102b28228c02fa056f006f802fc06e6056d001283a14040a057b00ce820840aea095501d6822a2004b001902b38178400820005031a8184c0c22063302b28017401120e7e8011c15841d5a058102c18313411ca0645000e800640ace00410001815fc0c26056500118161c004a057906d6821b408ba06fd00548044411460ddf02b7823540da9011182bc818740c420d608054c00640ace05e10756816040b060c4d04728008c0b0e09f10001815fc03220645023e8198c003a0005031a8184c0c22063302b2834fc155e00a906898288402fa056f00f38107407ea03e900b480d62004b0ead02c08160c189a08e502b08008c0b0e09f10001815fc0382019102ed81914003a0041031a8184c0c22063302b2800941a7e0aaf0510805f412320117020080fec1a9e005180b5815ea004b000302bf81584032205db00208160c189a0025002e83a5c0daa057b02b780fec114500258001815fc0be201c102b0806440bb60ead02c08191400320567002080014189a06350309818440c6605650012815ac10da08bb05108326c00b605b702f28331c19be0585016981abc0d2e01e300c0800a2004b000302bf81584032205db000c8159c00820005031a8184c0c22063302b2817840b62005b064d82884022e0015040c4008e0006057f02ed800640ace0041000283ab40b020c4d031a8184c0c22063302b280092003b001902b380104000a05830001815fc1d5a05810626818d40c2606110319815940afa001d02b8813e411ca005102b08176c004605870012c1f7c1992046502bc817840b6205f100df822ec14420d8700248326c115d00238001815fc0afa005102b0806440bb60ead02c08160c003a0571027c831340c8a047d04728198c004a056500e08008c00f2017d020580f9c0aea0d5f02618044c03a60243071180b4c0b0a08ab0220815dc12ca0189069a401e60006057f02b08176c003205670020800140b0600bf01b980dac0ada056f045c80174040900518756816040b06001d02b8813e40c8a0025020680df402f900238001815fc003a0571075681604198e058501698191400320cdf00d7817cc0b0604f902b4820cc189a08e504f8815f4038206350309818440c66056500ee8078c03de01f10028815d41abe0c2b0011828840ad6086d04e540146003a05710012815f40b06000302bf83ab40b02040b065d80444032205608011c00640ace05e10001815fc0afa01c1075681604003a057103228337c0be60cc702c2806bc05a601dd00f38160c189a08e504f8813e400820005031a8184c0c22063302b2816c418fa016900248225c1442056105ef800540eb9001d8012815f40032056702c18000c0afe0ead02c0831340bba05e9000e813e409f604f10276800340b0a058702b08070400a2040d0011807ac05960c3502b682ecc0486007905d0811bc18020c7700aec0874028700e303ea401e61d5a058102c18007409f6000302bf813c40b0a000d02b0800640ace05e902be8009409f204ed02c380144004601eb06f5807c40bba0c4d031a8184c0c22063302b2803440dca070506c3815ac18ee0a210233811ac17be0bb102bc4008e0006057f02c3807040b0a05dd07568160400ee010b051b8050c1b220bb4800ec00640ace05e900128160c1d5a058106268008c0c8a064102b4801e40b0e015d02c2805d4003a00bb0053805ca02eb00d10001815fc05c2001902b3817a40bba0583075681604189a06e503cb802ec02e70a9902b74057600f205870756816040046064102b4818fc0ad60645000c8159c0bd2000302bf81774004a057d0020800140b060c4d031a8184c0c22063302b28123402b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x502c1831340c6a06130308818cc004605610537802e40d260a7b020080094003e056d056f822e4019200f9002e82c9411c201e0800fc160c003a0613030880064004600090001818cc0c6a0a6f0349829ec0802017d02b88159c0ac200b9062683ab40b02047f02f4815fc0bba001f01b280d2c0ade0ac70262803740b0e04ad04f88318405b6) (ReplayFast.packedGroup 1 0x8e117200c9007c80174124a0b2505ce803740b0a058702b7826b41a06036f074e4007e0006057f0004815c40bba001d000c8159c0082))))
def a15 : List (Nat × Nat) := [(4,0x1000680304116078), (14,0x6b0340116078), (15,0x10006802c0116078), (17,0x10007c83c41d00d806b830015008b03c01c00c204101c00d405e02d0148098040008), (40,0xd4064022c0bc0580268118040008), (60,0x30417209804581e00b002d), (161,0x17e07f01fc0fa076037017808202f), (174,0x17e07f01fc0fa07602f013c08202f), (186,0x14007f835418008b03e81e008202d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x611001981614198e0e4102d58009c0afa088f00df820ec03be02db02c3833240b6209a1038882a92004f000302bf800941d5a058100048192c0aea003302c283904198e064902bb800640ace005302b0801e4004d00538001815fc004a0ead02c0800240c9605750019816141c8205dd000e8191c0af20583062680df410220d5b070f400ce004a000302bf81774003a0ead02c0800240c8e05790324815dc0c96057502e68160c189a00328018c00940006057f02ee800741d5a058100048191c0af2064902bb8192c0aea05cd02c18313403ca003102c2800ce05c201af051b821d4178601bf02c3815841022057c8018c079400ba0025000c8159c0bd2000302bf81774003a0ead02c0800240c9205770325815d40c5e05cd00208160c0c6a06130308818cc0aca0cc70720816ac00a606a3020e82884193609ed0617832d4004e0d0c8012c009403ca00768012c00941d5a058100048192c0aea000302bf800c41cc2001902b3817a40bba001d0323815e40c9205770317817340082000502c1831340c6a061f030d8184c0c22063302b2802a40ada048f00a3815bc014e005b03d5822140b560033051081074022a071b059b81dec0af6001b0639402a60012062f000c8159c00820005030f8186c0c260611056a83a2a00ef00250756816040012064b02ba8000c0afe00310730800640ace05e902ee8191c0af2064902bb81734008205830626818d40c260611031981594025200530369815ec03520b39059b8077c02a206a28029c04a402be001d0756816040012064702bc819240aee064b02ba818bc0b9a00410001815fc0c6a06130308818cc0aca057d0447806fc03be00cd067c400c6004a001902b3817a40006057f02ee800741d5a058100048191c0af2064b02ba818bc0b060c4d02c380b6c038a003105a38229c1192057b06198063c1ca605610246831d4097a04c502be83a3c06de04ad0160815bc14060c5a8018c000c0afe0587016d800940032056702f4817740012062f03098184403d600530018815b415aa0e4c8029c000c0afe0587016d817740ace0ead02c0815bc18b600a70387400c60b06048f0001815fc00120ead02c08192c0aea0e53000e8191c0af2064902bb80104189a0365048b83344021a057b03cc8074c0ac10025800c8159c0bd2000302bf817741d5a058100048191c0af2064902bb8192c0aea062f02e680104000a0583030f818740c26061102b28161405c201af00128014c0062056b05cd828640ade03930053803bc01f201eb002d80764187a0e530229400c61d5a05810004819240aee058506268007400a607e3010b800940006057f00d780b840bba064702bc8192c0aea062f02e6800640ace004102c1818d40c26061103198159400620569022982dc4088a0e5304ae81abc03de01ed06dc826bc16720a2102bd80454092e00af05f58131200630ead02c0800240c8e057902d8800940006057f02c280b840032056702f4817740c9205770325815d40b9a004102d582d3c106e0b4b00184014e004a0585000c8159c0bd2000302bf817741d5a058100048191c0af2064902bb8192c0aea062f02e68010408e2046306bc815ac0b5605b103b6820dc0256003180ba815ea004b000302bf83ab40b0200090324815dc0b0a01af0170800640ace05e902ee8191c0af2064b02ba818bc0b9a004102c18161c038a087500f580a84059601ed061a815b41ca60bb70100807ec1bc209eb063b811c418620d79010a80a1a003b0ead02c0800240c8e05790324815dc0c5e05830001815fc09f204fb0278813b408f2047502b881614186201af007d400260032056700028160c0006057f075681604189a06350309818440c660565000e8002409f204fb0278813b4001a057102c2815840bd2040500128361c01760ad505fb8029c1442056d02bd815bc035602ed025581304155604950242800c40ad60a0f063b400c60ade000302bf815c40bba058702c283ab40b0205650071816b40062056905b88190412aa010b06bc807ac03ce046f0382830041bf60709019f80c3c06b500318001815fc0ae205dd02c283ab40b0200d1007880a640d5a028302bb811341aa10025800c8159c1d5a058102c18002409f2057102f48000c0afe05dd02768161c09e204fb000e80104000a06350309818440c660565000f803e401fa01eb002d801dc00a600e30085800cc144205ad0011815e418f2046704f881f62004700e302ee817c414ae021d003280212003f000302bf815c40bba058702c283ab40b020b9d0372831dc134a046f06bc40026003a001902b3801040b06000302bf83ab40b020c4d031a8184c0c22063302b2800240ae205dd02f48007c0c7e064102b5815a400460c3302008101407f60575059f815840af600b90012815bc00620791057b837940ada0a21048b816b40b3a0d4d0031c16ac0e360b368018c0024003e0583000e8008c080a03fb02bd800940ade0571000c8159c0ac200b9020083ab40b02064102b4818fc0ad6004100028000c0afe00f7014780174173a08b902c3815b4028e0d4d024d8123c152e05848012c15c40032056702b0802e41d5a0581031f815ac0bd2000302bf8177401ba0e85007b8018c01e50023875681604003e064102b4818fc0ad6000902b8800740032056702c1831340046056d0044815bc014e0c4d02c18007400120ead02c08007c0c7e056b0320815a40046056d0044815bc0032056702b8817a40006057f02ee80104000a06350309818440c66056500188161405c200d10592803dc01f200fd008080b0400b600330510816b4004a09a305b780ddc08b204bf035482fb418010089825580d94097d002582b0800640ace000302bf815bc01ba0e850012400c60ad6002302b6800640ace057102f480104000a05830001815fc1d5a0581062683a34091e056105638245c0b0e056f051a82e7401ee00f9008083a1400b600258768815ea0047000302bf815c40bba001902b380104000a0583075681604189a0613030882b540045) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5e90020800141b0e0c9b002d400ce004e01ed00128000c0afe05dd000e83ab40b0200090323815e40c9205770325815d40c5e05cd000c8159c008206350309818440c66056502be8223c031e0cf900578041c0b0a0a21066381074169d00278012800640ace05e90001815fc0bba0ead02c0800240c8e05790324815dc0c96057502e6801040c26) (ReplayFast.packedGroup 0 0x53809b815ec155207b101fd838ac0b0e0ac7006382f62006300310012800640ace))))
def a16 : List (Nat × Nat) := [(4,0x340116078), (14,0x404116078), (15,0xa004041fc0fc060022c100038), (17,0x4b818008003f818409e04101c00c005e02d013009401c008), (18,0x60022c0f0041), (19,0xb0022c0f0041), (24,0x4581e0082005), (25,0x6b022c0f0041), (41,0x2d385f029c0fc07c83c41d00e006b833819008b04001f40f006c03081700b0054028013c09a0490230114082030010003801a008), (49,0x6401600aa050026812408c030016808001c008), (68,0x8003e41d00d806b82dc16a078)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x611031a8376c14420c0b06d183184059607b502b7812ac0afa0bdf04ed400ce0006057f02fa800340c2605650319818440c6a0ead00028376c1442041d02ed8302c0b020c4d008a800cc0c960553023f8155c009206970630806fc0079004980028000c0afe0ead02c0831340aca02d7016e8161c189e05848019c000c0afe05f502ed815940c260611055d818cc0c6a0ead00028376c14420033013280b5c04c605870578812840af900338001815fc0bb6056503098184415760633031a83ab4000a0ddb05108302c0066004105c28078c04d200488026c000c0afe05db02b28184c0c220abb0319818d41d5a000506ed828840b020b4501718010403c60049874183aac1cbd00418001815fc000a0c0b041d8229c007b057d02508161a006700050001815fc024e01ed07418006e185a056e8004c000c0afe05f50756816040c8a000d02ed815940c260611055d8001418160c4d000d800640012057b02a080b8c003a01ed047781f840335001b8756816040c8a000d00028000c0afe0c4d02bc8191c0fbe047f02c380b5c0036002701fd8357a004f0ead02c083134001a05790323811f40006057f02fa8176c000a057b0013807b40fc205850220839aa004f0ead02c0815e40c8e000d0001815fc0bb6056503098184415760633031a800141bb60a210605800940b3a00270674809a415e9002782bd815940c260611055d8000c0afe0005060583ab40b020c4d05b48015c16b9002582bd8000c0afe05f500028302c166e01230084834ca00370ead02c0815e40c8e0003020080f04179500098001815fc0bea000d02ed815940c260611055d818cc0c6a0ead00028376c14420c0b02c0804540032057b000d800740c96040101e1815f41a6601bf000a800241411001d82bd8184c0aca06330308818d41d5a000506ed82884022a000302bf817d418160581001e82422003700050001815fc0c2606110093807b41d06086f02b78006c05ae02dd02c3828140b09001b8756816040c8a000302bf80014181607e1045381614123e0586800cc184c0aca06330308818d41d5a000506ed82884022a000302bf817d40bb60abb06058102c07f6057d00df800540012083f012c82bc20013057d0001815fc000a0c0b012a8098c0dd100058001815fc1d5a05810626818d40c2606110319815940b060041000c8159c001205cd0325819240c8e057502bb815e4003a002502b88006c14420c9b0002834e40af60d3d0013812f4081a004c8013c3ab40b0200090325815d40006057f0002806740bb6064902bb8184c0aca06330308818d400360a210083800640ace002502b88326c003a004906c3801040b06037d01b98306c10b900058756816040012064902bb8192c0aea061302b2818cc0c220635000d82884020e001902b3800940ae20c9b000e801241b0e06470314818b40082000502c1831340ac2037d044b83acc00660027044781b44132604050451832d4097e056f03a1800c20067002502b88160c06fa0ead02c0800240c9205770325815d40c2605650319818440c6a001b05108041c00320567064d8007400920d870317801040006057f0626830cc1ca601950720812f400d6056d02bd816140932074906f980242004f002502b883ab40b0200090323815e40006057f02c180df41c4a064902bb8192c0aea061302b2818cc0c220635000d82884020e001902b38326c003a004906c381734008200050091804a40e96005b003581714081a0050800dc00940ae2001d0756816040012064702bc819240aee064b02ba818bc0c52062d0020800140b060c4d0309818440b1a041d008a8009c0066057b059b8059c0eca005302b080df4176206d102be8006c0ade092103e38161c10f6056a8029c184c1d5a058100048191c0af2064b02ba80454000a0041031780074083a00270324815dc0066057b059b81d9403da000302bf806a4004a057102e6818b40b0605db05e18004c02d601cf02b7824840b0d0033801383ab40b0200090323815e40c960575008a818bc003a041d0012815c40082000502c18000c0afe061300198176c00a6005d01b980dac0ada056f04178390a00bb005300198009c1d5a058100048191c0af2064b02ba804540c5e001d020e816340c92057702c18000c0afe0611002e80fec07ce057d0668806fc159e018903dd40176003a00090317800940ae2062d01d18000c0afe05db0756816040c8e05790324815dc0c9605cd000c8159c0082000502c1831340c3e061b0319818dc0aca04bd025f81234092e04830249807fc0b0a056d05dc8129c145a00b104c88296c065900538001815fc006605db001383ab40b0200090323815e40c960575008a818bc003a041d0012815c40c92057702e6818b4003205670020800140b060c4d030f8186c0c66063701be81034112a04bd071281e64092e049302c2815b4177201af0516802c41322032d05548077c08e205e104078301c1546056e8019c3ab40b0200090323815e40c960575008a818bc003a041d0012815c40c52062d000c8159c0082000502c1831340c6a061303088158406fa040d035e8225c097e078b075980d4c14e2075902b782fd4006304ad004d4009e1d5a058100048191c0af2064b02ba804540c5e001d020e800940ae206290316800640ace004100028160c0006057f06268184c1866018f00ce806540afa056102bd8228c06fa0811044b82fd40ade04bf03688161c1d660245040640096003a0ead02c0800240c8e05790324815dc0c9605750317818a40b9a062d000c8159c0082000502c18000c0afe06350309818440c66056502ee80094004e0031051081074022a075d0423800cc1ca6019d00ca832ac0ac2078b02bd80e840d7900338001815fc004a0ead02c0800240c920577000c8159c0bba004102e68009c0c5e001d0309815940c660611031a800c41442041d04238331c0b0a02e10496817a40ee205a903998191c0af2064b02ba80454006601ed00f880a840b060c4d031182424166e0ae9009d8266c00a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa210605831841b4601e300fa83a0c0ade04ab02be82f7c0067001500c1400261d5a05810322800340006057f02ed80014189a056502fa80024098e003302bc836b40c8e07df023f811f408ba003d06af8127c0956096f0767815bc0b0a057707418078c182d003d82c380124189a0ead00068160408fe000501248000c0afe05db0309815940c66) (ReplayFast.packedGroup 1 0x7b0ead02c08192c009200050124800340006057f02ed8184c0aca06330308818d41bb6))))
def a17 : List (Nat × Nat) := [(2,0x116078), (4,0x7c83d01820b804c022c092019), (12,0x7c83641aa098045813c092019), (13,0x2c00f907b8380116080030812406c020), (14,0x5201a80c8045813c092008), (18,0xa403501a00c8045812408c008), (19,0x1f20d406402c013008b0400138092019), (24,0x26c0f907b835c16c03e01c00dc04c016), (25,0x15606b01d80bc05802b8118032007), (30,0x7c83dc1920b004c022c0fe019), (32,0x5801f20f7045820009e020), (36,0x1f20f706802c0116081), (38,0x3e41ee098045813c082019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5db00028302c1d5a05810626800640af2001b03ef819140b0e02d706d140066000a000900618000c0afe05db02b28184c0c220abb0319818d41d5a0ddb05108302c0be205af000c815c406f6037301b58159c0ada056f00c982f1c1c86001304748028404aa0263004d802740bd60e98800cc184c0aca06330308818d41d5a000506ed828840b5e000302bf817c40b02064b0008800240186000d02ed82aec18160c4d0171836cc11de058706e281bcc0b0a056b062b836fc0bc60569006d8031401ea00f7007e800a40b3609988008c0014001200c30001815fc0bb6056503098184415760633031a83ab41bb60a2106058160403d601e300f283a0c0052056f02cd80db406d6036502b3815c40ada05e90171822e4182a0e8e8004c00340006057f02ed815940c260611055d818cc0c6a0ead00028376c14420c0b02c08313400120571053782d1405c6001103258006c0be2004d000c807ac03c601e50650800a41d56059b02be81004098e0ea102c2830440ace05e906098016a00370ead02c08192c0006057f0002815c405c605db0605815e400360db302c38372408c20dc506388372c0b09001b82bc800141d5a058102b882d140006057f02ed815940c260611055d818cc0c6a0ddb0510807ac03c60eab02be831e408c20467008f4006600120571002683ab40b02001103258000c0afe0005017182d14001a05db02b28184c0c220abb0605831341b6608ef041d8161c1b8a057d0379816140802056b06df8131c0bc60ea105b2803dc196100118001815fc000a000902b880b8c1d5a058105a2800340bb6056503098184415760633031a8376c14420c0b0496815cc0ac60639031b815d4167e001900988049c03da0e830650800a411de08c902b7800440bee05d1039681ccc0e520735039281cdc12ae0589039081cc416ca05cb02f1808240ad608a705cd8118c0b0d001982ba800141d5a05810004815c4168a000d0001815fc0bb6056503098184415760633031a8376c14420c0b000c8006c03d601e300f280824005205cb0321837340b360e3a800dc00640012005703088000c0c260b3f02ba815fc000a0571017183ab40b020b4500068176c0aca0abb0605831341192006b00908373404120d5f0013803dc07f60e83000d8131a00330009002b815d40ae2000d02b28184c0c220abb062680134003a00190263401ae0c2605650319818440c6a0ead00028376c1442000302bf81604022a007a802bc184400060613059f815d40afe000502b880b8c0bb60565055d818cc0c6a0ead06ed8288418160581002b8232400d60b850090801ee0af206470674401ae0ae20057003d803dc000a04b902ba8000c0afe02e3075681604168a05db02b28184c0c220abb06058080c1b9a0567003580244114e001d02c381234014e0c5c803dc000c0afe00050605818440c260b3f0477815d405c60ead02c082d140bb60565055d818cc0c6a0ddb05108186c0c420ca1001483a840b3a0585009181f84182e01b502bd801de0aee064905e94015e000a023303088000c0c260b3f02ba815fc0ae202e3075681604168a05db02b282aec0c66063506ed82884181601eb01508078c194200290750816740b0a012103728080c1b9a056906bc8159c1aae044f05f281a020013000d02b28184c0c220abb0319818d41d5a000506ed828840006057f060581604189a064500048015c0aea0b3f003d8078c03e201ed0741801dc00f2056f004882e14022a001d01018125c0926056704a4802a408fe047d03318258c12aa0587022e823720153056700028000c0afe0ead02c0831340c26061102b2818a41b6e0b270190823740d86096b02c3401ee00ae000902b28184c0c220abb00028000c0afe00a90093801ec04ca02dd065883a840b09007b8001815fc000a0009002b802a4024e0e8302b7815940c260611055d801dc02ce0b3f02ba812d4001a0633031a83ab41bb60a2102c081914083a05db06058313403b208c9004880454114e083b00e38161c00f607df066480e440c5a0649027380e940aee046504d0802be027201588054c15d4000a04b50756816040c8a000d0001815fc0bb6056503098184415760c0b0035801e411920091045380074107601c70246801ec014f058503248305c0aed009182ba8003400060ead02c0831340aca057906af8009c0c8e0c790249811f40cc60cd2803cc184c0aca06330308818d41d5a000506ed828840006057f060581604189a02d701318161c170a07df02bc401ae0aea0565030981844157600050001815fc0902048302c28007405ba0026802bc00241d5a05810322800340006057f02ed815940c260611055d80014189a064b023f811f40c9e005703ef8258c0af204810241801dc0be2058502bd8017603c60822802bc00241d5a0581032283134001a064b023e8193c08fe06630002812d40972000302bf8176c0aca0613030882aec0c66063506ed828841816063902c380b5c18c20da300f1807d400ae006b002e8005c00ee095501dc81174085e03ee803bc00140006057f030981844090604850437815ea00bb000302bf800141d06056f0004800340bb6056503098184415760c0b0756801740051006b8001815fc000a0e8302b780024001a05db02b28184c0c220abb0319818d41d5a0ddb05108302c002a0eab002ec386c017a056d02428342200af000d0309815940c660611031a83ab4000a0ddb05108000c0afe0c0b0626815f417be0015001ec1f2c030500098756816040c8a000d0001815fc0bb6061302b2818cc0c22063500028376c14420c0b0626800240aea064b023f800f4098e04010205815f417be01cd02bd80054036e005302c380b5c18c209e68029c184c0aca06330308818d41d5a000506ed828840006057f060581604189a07df0232815e41396004980df81a3a007b0c4d0756800340b0206450325811fc0c2605650319818440c6a000506ed82884083a000302bf8176c18160049001e8161c0fbe04a10232815e40afa0bdf0028c17c410bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5750001815fc0bb60611030982cfc0022000506058076c00d6000900618159415760633031a83ab41bb60a2102c0815e40c8e0e31063c811a408ce046102b58161c0b5a002702b883bb4173a05e30071829a40acd002782bc83ab40b020647063c8119c0ad6046100028000c0afe037b01b58159c0ade001b81018308a0033001100068000c0afe) (ReplayFast.packedGroup 1 0x2982c0831340c8e015303ef811840de605710776811fc09ce056b02f18159c1b9a0aad05134009e0032))))
def a18 : List (Nat × Nat) := [(4,0xf905c0260116019), (8,0x16107c8260116019), (12,0xf90648260116019), (13,0x3f81de0d706802a011608003c81840a004e02480dc05e029), (19,0x1f2098045820009c019), (20,0x2000ff07c83d81bc0cf05c826011607e03c81c00be058027812408c0380100038010007), (30,0x15608003e41d00d806b02e00fe05e02c015c08c016), (36,0x14f07001840b805802b814009e020), (40,0x38019c08003701840b0057027811804000e), (41,0x7f83bc18208b02e015c0a0020), (46,0x8c83800fa07903081540a0020), (53,0x45817c092047), (59,0x7883701aa0ca046022c098045), (60,0x2900f90640304116081), (87,0x29c0ce03701740a004f026811801c00d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e300088131c0c9e0955024181204090a057b02c2815b4036e0a9c8008c00240ac200050001815fc1d5a058101bf80dbc0ace020306294003e189a0ead02c08192c08fe047d03318000c0afe000500048158419760571017181774168a061302b2818cc0c22063506ed828840c2e0e11020980f1c0ff6065b01e88194412a60955024f8003c098e037f01bb8159c0ada0ac50561817a401d20e8f007c8024c1171000f862683ab40b02064b023f811f40cc6000902b08104c0c2e03c7032d815940ff6065104aa8000c0afe0cbb02b881774000a0611024181204090a057b04e28161419ca056d00db81134001b05e7054e400260c2605650319818440c6a0ead00028376c1442000302bf8302c0b020c4d02ed8003400120011032180dfc0c2a050b020e80c840646050500078192c19760413028d8362411da047f023e815c405de05190330814940cc6065305a280b8c12aa001502f88147412a60697028f801c40a4609cd0263400561d5a0581065d815c40c96000302bf8001418160c4d02bc8221c10da004702f1815aa001f0ead02c0800440c86000d0309815940c660611031a800141bb60a210001815fc0aea0b3f000a815c4168a02e300078045400d6020900f5819ca001f0005075681604002a057105a2800240022064306268142c06fe0615019181414001a061302b2818cc0c22063506ed82884083a0003030e81884001e05790614808241abe064702b5803f4125e0019023083bbc0b0d000f8001815fc000a001502b880b8c1d5a058105a2818440c260b3f02ba800240022064306268142c06fe06150191814140642000d02b2818cc0c6a0ddb0510810740bb60abb0605800a400260511000c81d4c0eca075903ae800b40ad60909000e8206c11de004104648003c0616051700b6810340b0e052102918131c10520b230022c195c12a900298004800140a3a000302bf800540ae202e3075681604168a0611030982cfc0022064306268142c06fe0615019181414001a05650319818d41bb60a21020e8176c1576056f04f182834164e05e304fe8161c0946002906e08036c008a05770324822ac0d26047d06a980bcc18be0ece8022c000c0afe000502b880b8c1d5a058105a28176c0aca0613030882aec125a06330022838ac0376073307448015e0b5207168022c000c0afe000502b880b8c1d5a058105a28176c0ce60a3d00f583a220053057102f18000c0afe0005017183ab40b020b4503088184c167e057502b2818cc0c6a0ddb05108107418160c4d04ca82c3c01de08010098807ac0c9209090477804ec0aed001583088000c0c260b3f02ba8001400120ead02c0800440c860c4d028580dfc0c2a03230282800340aca0633031a8376c1442041d02bf8176c18160c4b028a8191c112e0579028980454002a002902b781c040b0e02d7010e8273a005305750309815940c660611031a83ab4000a0ddb0510816040022000906258191c0af20115028a8225c0a26064306268142c06fe0615019181414001a041d055d8000c0afe0c0b00568004c0a220b29012a82032002b0ead02c08190c0aca0613030882aec0c66063500028376c14420c4d04a48332413c6058700568004c047a080c8008c0024001a061302b2818cc0c2206350756800141bb60a210001815fc1816058102b380044002a05750101800a40c8a0bc7028a818ec083a004502b5836b40f8e011506fb82ca2008b0ead00028376c0ace000d000a800a4178e057501018184400060613059f802f40aca0abb0319818d41442057f06058178412960129003c8048400d607e88014c159c000a057501018184400060613059f802f40aca0abb0319818d41d5a0ddb0510815fc181605710171817a40052056b00218252c0fd201290035804820053056702b8817a40006057f000280b8c0aea0203005e8176c0c2605650319818440c6a0ead06ed8288418160581031f810741852011505c28294c1caa056e800ac0024001a000302bf8176c0c2605650319818440c6a0ead00028376c14420c0b02c0831340c960cbb02098185c0a36057101e380b8c0a32001502b5818fc0de6041d0436811fc0b0e0579029283184004f05f1034b40056000a00090756816040c96041306268185c0a3603c7028c8159c1976057102f48000c0afe02e303fd80044017a000d02ed8184c0aca06330308818d41bb60a21031b81434008607d1000c815bc004e0785000a815f407660a230255815e4098e035b01ac827f40caa050f03368144c0b0e096304b582adc12aa00ef03f1815a4091e049700a682dd40b0900278309815940c660611031a83ab4000a0ddb0510816b40006057f02b880b8c0b02064b02ed82aec1816074d03ae82e7416ca083500768161c01c20dc306e4400660006057f0002815c405c605db02b28184c0c220abb0319818d41d5a0ddb0719828820023000502b3802f40012000d0001815fc0bb6056503098184415760633031a83ab41bb60a2102c08313406fa036f017f80bd405e2057102b780b8c0bd200130022828940b0e001103258146c0de603c702b581464148d00118309815940c660611031a83ab4000a0ddb05108159c008a057102f48000c0afe0581030d815d4171a020302bc827cc166a056a8004c15940c260611055d800140006057f07568160400120019000880b5c05c6026302c3815c406f6037301b58332400f2056702b6815bc025207f28008c184400060613000c82cfc0aea0011000280024096e04bb0061815fc0bb60565055d818cc0c6a0ead06ed82884181601db00358009c0b5e08a7041d8071c0b0e0029002b80dec1dd9005782be8184c0aca06330308818d41d5a000506ed828840b5e0003059f815d40afe05db055d8302c0c3e061d02b38080c170a0aef0594804a4002e005904a580fbc0b96056b042d801360cc20c1c8014c000c0afe00050605800440bb6002704538161c0c220613000c82cfc03b601c702b2818cc0c6a0ead06ed828840b5e0575003580024096e00c3000682aec0051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75d04cc800420033000302bf800140ae202e302ee83ab40b020b450605803e403ca0b650008c20d41d3600ec8007c000c0afe000507568160400120561065d815c405c605dd0309815940c660611031a8376c1442064b030b83844082605af02f88302c189a047f023e8198c001e055302ab815540d2e0c6100df8161c0afa06f302508116c0ad6) (ReplayFast.packedGroup 0 0x460ada09fb03c581d840e9a))))
def a19 : List (Nat × Nat) := [(4,0x3e4116019), (6,0x1f80c003e81e40d805c02080d405a020), (7,0x2000f906482c011604f), (8,0xe006c03241800ae0500264116088043021010007903081600a004602080e006803001780b404c02000c0038010007), (10,0x8003241600990458138090026), (12,0x2520c9060022c0a0030), (19,0x38019c08003701840bc058027811804000e), (34,0x1ea0f2075039814a0a2), (38,0x3381900c7053821809e049), (43,0xa0814009a030010007401c008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63502b28293c1d5a000506ed828840006057f0605807b40eca0bcf035581e2c1c6d004f80028000c0afe0587016b801040af201c502f8815bc002a023d0756816040ad6063f00048184c0aca06330308818d41bb60a2106058159c14ca0ac30055832ec009e05748020c00140006057f02c380b5c1d5a058102b5818fc0012061302b2818cc0c22063506ed8288418160c4d030f818740c360647071c821b408ce056f0600831dc066a023d02f88071419de039d059a82ff400820567000a832ec0f06004f808a8080c008f07fd043f40056000a000302bf800540ac1004180028000c0afe061503f8800561d06000f80f1819ca00130003075681604001e057903238005418020009062140056002a0ead02c08003c0af20647000cc118415150009875681604001e05790323800240ac200150625815c40bc6004100278184c0aca06330308818d4000a0ddb0510816b4168a000302bf8161c18020be304f88119c13290015802083ab40b02000f02bc8191c0012056100028376c0006057f06268184c0c22056502b382b0c002a04f9065d80df40c760dad03ef82394178e047d04368357c0aea0b3f05c38161c08aa045d053c8101405ae0c21000d815bc095604c701ad8193c1455001582b380104001e061302b2818cc0c2206350756800141bb60a210001815fc0b02057105a28177405c6001502ba8080c00320a4504a58161c01f204ed0104400660082000f02bc83ab40b020c4d02b5838e410da04ed062d400560ace057102f4800141d5a058105a280104001e05790309815940c660611031a8376c1442000302bf800540bea0203000c81e8c12960e3902b7400560c36061d002083ab40b02000f02bc8191c00120561030b818c40826056706268157c0c26061101e380ed4002a0e3905178316a002b0c4d0004815840826000f02bc8185c0d8a057d02b8817a4000a0ead02c082d14008206470309815940c660611031a8376c1442000302bf8010c002a04ed02c38300401c609fe8020c3ab40b02000f02bc8191c001205610309815940c660611031a800141bb60a210001815fc189a062b0313819140c86063f032082e240ae2056702b5815a4168a05dd017182b0c0b5a001f020980104078e06c501db815f41746036f017c81e2c0e9a075d0381801bc143d00418309818440aca0ead02c08190c0ace0ac30002819140ae20b450320815a40c7e056b02e58000c0afe05f506e6800641871001f8309815940c660611031a83ab4000a0ddb0510816040c7e056b02d68190c0ace0ac30001815fc0c8a0571017181774168a064102b48172c0af206470605815d4167e0dcd05898291402420e6502c34003e001205610309815940c660611031a83ab4000a0ddb051081604001e057505278007c0b9606450321818fc0ae2056702b5800a600860b8c800fc184c0aca06330308818d41d5a000506ed82884001e0575008a8293c0b5e000902b08000c0afe0c0b02c08007c06fa063b002082254112e0eb3001481854008e0a41072e81e1c10e2034102b68270c0d7a078b01a782ca40eb2056f0134801c604aa009a8023c3ab40b02001f00048158400520c4b0324815dc0c2a063b01be8184c0aca06330308818d4000a0ddb05108003c0aea01150527816bc0006057f02f88302c04060bc7059481e2c0da206bd017d815f40af6050100df822340352025b0581400a6003e0ead02c0800240ac20041044b83acc0c6606130308818d40aca000f02ba8293c000a0ddb05108000c0afe0c0b0496815cc0ac60639031b8159c04060bc705c280b0c0252002902e28216400b207f5039b809940156025902b6816240ade098d039081c040b0a058704a0829320053000302bf800141816000f0309815940c660611031a83ab41bb60a2102ba8159c04060b850094800a4003e0581002382fcc0bca0cc7066f8305c0b0900478020800a4003e000902b08000c0afe0005060583ab40b02026500558229c0ade070102c3401060052001f03198184c0c22063502b28003c0aea0a4f0004815841d5a000506ed828840006057f0605816040bba02e304538161c199205e300208159c178e0b8c8020c3ab40b02001f0001815fc000a0c0b017181774005208a702c3833240bc6083b02be817c411de000902b0818ec06fa061302b2818cc0c22063506ed82884001e0575008a8293c0b5e061506258013c0da2064903b281dec0aee013b0484400a600120561000f818ec06fa061302b2818cc0c2206350756800141bb60a210007815d4022a0a4f02d78000c0afe0c0b00f682e14003a020302068159c12560e5d017c81e1c0f16075c800fc184c0aca06330308818d41d5a000506ed82884001e0575008a8293c0b5e000902b08000c0afe0c0b02c0815c4168a05dd01718007c005a037f030a800a403da0b85000e8080c081a0e5d03c381d740f1606bd0316836d418ba05868014c000c0afe000502b880b8c0bba05f1000481584181608a70477801041076058702be810140051002d8001815fc000a05710171817741d5a058105a2818cc0c260611031a815940aea0a4f06ed828841816056702f48080c171a0b8505bf8010c1caa0e588014c3ab40b0204ed0001815fc000a0571017181774168a000902b08313406fe0c5d0263819240aee0c1700f44007e0006057f000280b8c0bba061302b2818cc0c22063507568376c1442000f02ba80454149e05af02f8800240ac20c0b02c083134026201eb05c280074114e0041041d8076c0406040d02c3815f4085a0567072e813b41646037f03c38131c0e9a0483024981e2c00230a4304aa4003e0006057f02f8800240ac2061302b2818cc0c2206350756800141bb60a210605816040c960cbb02098185c1c22057105a28177405c600110007813c409da001f02c3807ac1cf500118001815fc000a0ead02c08158419760571017181774168a06170309815940c660611031a8376c144205af02f88302c0c5605cb0321818fc0c82056702b5815a415860043000c822e40021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc4d065d80de40c760c4b0324815dc00de0bc705bf80c8a00df05790309815940c660611031a83ab4000a0ddb0510815d4022a0a4f0001815fc0be2001502d7801bc003a007b0048c1e14002606bc803dc15e40c2605650319818440c6a0ead00028376c14420575008a8293c0b5e000302bf8302c0eba075b003cc2a940d55006f83198184c0c22) (ReplayFast.packedGroup 1 0x9384e9831da00df000302bf815e40be20015030a8184c0aca06330308818d41d5a000506ed828840b02))))
def a20 : List (Nat × Nat) := [(4,0x1f208b), (7,0x8c838010007903081780a0019), (8,0x1e40ea07203781b00d7053828812c056), (10,0x13008b04001780a0037), (12,0x3fc1f20f1068033c152070), (15,0x6402c411604e), (20,0xf106402a0132079027812408203001780a4010007), (22,0x3201800b0054026411604f), (32,0x7f033c11602e), (35,0x1f00c804001e40ec06803081600a004902300e0052008), (39,0xfe05b02a011602e), (55,0x6703041600a904582000bc037), (56,0x26c0f905b01e40d203e01c00dc04c016), (60,0xb005382900e0067032010006102f016009e04d024811801c008), (61,0x148067032011608002f013404c016), (72,0xd505c028013208804200dc02e007), (73,0xfe078838018008b03f81e40c2058027810406e02e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ab01d2811bc1b0500b38756816040af206470677801fc0036005b002c82dcc0b0a0003060081174000a057f06268049c03da0e8306c98305c0ade047d02bb802c614c60ece8055c000c0afe05f50756816040af206470677801fc003605610009800141bb605e105e38080c017a00b10094802ac1b0a0e3a8058c3ab40b0205790323833bc00fe001b000281584017a00ad0001815fc00b60587016b800241096057d01018376c178e001302f0817d41816012105f7836240fd100ad82b0801640b0a00050001815fc00b60587016b8184c0aca06330308818d41d5a0ddb05108302c0b3a06a705e4402ae002605e102bc83ab40b02000303238016c1802046702c38184c0aca06330308818d4000a0ddb0510816b40252012d038d82efc1121001b80028000c0afe005b02c380b5c1d5a058102bc8191c180200130309815940c660611031a8376c14420c0b065d818ec17120c4b05fd815d4167e0d2902f08080c0036056f01b4802ac0ada00ad0675802f40fd2094b009482fba015b061100018184c167e0575002c81614000a057f002d8161c05ae0ead02c0815e40c8e0c0b02bd8354c102e06d88055c004c0bc2005902c2800140006057f002d8161c05ae00090605802a6016600a7811681ae200ff005b002c82dcc0b0a0ead02c0815e400060647060081174000a057f02c380b5c00260633031b817240b8e05db02ee81a4c0ac2092b030a81e0c19760d29000d815bc00fe057706c18355c1aa6046f07678298c145a079a803fc000c0afe05db02b083ab40b0205790323817240d26092b030a8016c000a078302c380b5c00260c0102e3832ec1a52001b02b780da40406061106ed82e240b8a0cef002c8161408ce09f100048302c035e007f0059815b41b020ceb02bd81b640206022b014d809d41bae0cda803fc15e41d5a058100018191c00b60c0102338161c13e2000502bf80b5c002600090309815940c660611031a8376c14420c0b04a581aec144e01e50035c0aac0d55005980028000c0afe005b02c380b5c1d5a058102bc8191c18020ddb06268184400d605c902df817140bb605dd02b0815c4131a0cbb05c48312c17f60645027a8331c0ada057506948080c08fa08ab0558802cc1c7e00590224815dc1c6a007380398277a00d70ead02c0801fc0c8a006a803fc029c0af20ead02c08000c0c8e005b06008119c0b0e09f10002815fc05ae061302b2818cc0c22063506ed82884002605ad0605815c401260b4502f18038c1b660ce10098826540aea0b3f02c98167c004a07170091804ec0aee03b10679401ae014e0ead02c0815e400060647002d8300408ba045502338161c13e2000502bf80b5c0c2605650319818440c6a0ddb05108004c0b5a0c0b0626815cc0ac6055d0311833bc1b260cc7023e8368c115605df0558825bc0aea0b3f02bb817fc03b601d902d580724037a006b00d881dcc0e360123009081efc020a013500fb81b3c00c207810154801fa014f005b02c383ab40b02057903238184c0aca06330308818d4000a0ddb05108004c0b5a000302bf8313403d600930322833bc09ea0cc704558177c0aee009d82f9821120127001300028000c0afe0ead02c0815c400ef0b4505ce4016e1d5a058102bc8191c0c2605650319818440c6a000506ed82884002605ad0001815fc189a061d031081f7c08c2057101ea8177405c60b3d0027813ac1b96096d04da81f8c180a064302b48111c0ace0577056182d3a009f001302b88178c0006057f000280b8c0bba05850020807ac1dc2002c8020c000c0afe000506058184c0c2201db035583714167d002d8309815940c660611031a83ab4000a0ddb05108004c0ace00430561816140ae205e30001815fc05c605dd02c082d1401da0c13067f8005603ca005a8009c3ab40b020c4d030f818740c42056b031f8010408c603350009815e40c8e086d026b80f520027004102b583ab40b02063f030e8187c08c6033501c98000c0afe00050664815c405c605dd05a2800b4002600ef0365836f417ca05848009c18cc0c260611031a815941d5a058102b58010408c60cc902b88000c0afe00050605817c4009e08ef00168024c0aea0a4f06ed82884022a02e302ee820ec0afa001502d7818fc1736056f060782dfc0012061b0310803dc02620e83030a824240e9a001d03c28004c0dba0b0902b6826c40b0a0c17003b4024e0006057f0756816040c96084d06e281612005b000302bf800141d5a05810020833240ae202e3060581774009e083b02be815ac0c7e061d030f8118c066a039305cd815bc168a0c0f0309815940c660611031a8376c144205670376817a4106a00f7007c83a0c121a002d01018185c08060a228027c000c0afe05f10020815ac1d5a0581031f818740c3e0463019a80e4c000a0cc902b880b8c0bba0b4500f5803bc0b7a05c102f4836ec0acd00158001815fc0be20ead02c0815ac0c7e0041023182e6c0ade00050664815c405c605dd05a2818740c3e033503088184c0aca0633031a8376c14420c0f05bf8302c09b201c50453832fc002a01eb02ba800b415c60a4f06dd401061d5a058102b5818fc0c2605650319818440c6a000506ed828840006057f0605831340b0e02d70020815e40be205af00e28013c173609f10049815c4168a05dd045381a5c03d6011b008b804540afa05750325836d40ace009d0050c1e0c0d29009382c383ab40b02056b031f8013c173609f10001815fc0082057900e28001405ae061302b2818cc0c22063506ed828841292038f02b3833d41586009d065d8024c0aea05e905c6402760c26061102b282b0c0c6606350756800141bb60a2102bc816bc0006057f02f88302c0ac205db0339802f40d2e009b80f1821820127000302bf815e4038a061302b2818cc0c2206350756800141bb60a2102d7817c40b02063f0605832ec0c760b1502ba811d4022a0b87034982a4402ce0b908027c000c0afe05870020815e4038a0005016b83ab40b02056b031f8302c0ade004f00378024c0ae1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b02c380b5c1d5a058102bc8191c1816061b031080764182e0bd48059c01fc00b2058500028000c0afe005b02c380b5c03da00b303f0815ea016b001302ef8000c0afe05f50756816040af206470677801fc00360561002c8161400b605870600827c4000a02d70309815940c660611031a8376c144205ad02cf82f24015a01e703b882d0402d2) (ReplayFast.packedGroup 1 0x25805a802cc02460025005c8078c0ee20e8302d5815bc0aee00b106c1402e600b2058500028000c0afe))))
def a21 : List (Nat × Nat) := [(9,0x11602e), (10,0xb082a00700300148098048008), (13,0x1820990458138040008), (18,0xfa07303801ae0d006403041700b5058028013008b03c81c00c20580280138092030016808001c008), (22,0x2800fc06002a011605e), (32,0x5801a008b04001f40bc020), (39,0xfc068030011605e), (44,0x3f411604e), (45,0x3fc11604e), (53,0x16007002000fe07703081700b003f), (57,0x9483f41e20c105c02b014006c02680d405a029), (59,0xa003c418007f03c818408202f), (63,0xc1058022c09c021), (73,0xa0030011607f), (77,0x16104c016008e0380100064010007), (78,0xb0818409a030016808001c008), (80,0x3a01ae0d00648318132048), (83,0xf805402000fa079034016007003501800a404c008), (84,0x7c02a010007d03c81a00b003501800a404c008), (85,0x6082d41600a00458138092029), (86,0x4c022c09c04902380e0040008), (92,0x5801aa08b028013808a020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2500f58229c0b0e05f1047780594002e001302f18184c0aca06330308818d41d5a0ddb0510816b40b020c4d0016813ac12da09b50547822ac0c96022102bb815d4149e01150057820da005b002500f58000c0afe057102ee800141d5a058102c28305c1aad0025800b8004c0ae205e30001815fc000a02e302ee83ab40b020b450000824b40c3e061b0309818440c660b650076800940ad208790224816141dc200d50736800b2004b009302c38000c0afe057102ee8004c0bc60005075681604168a02e3007682d94002e000102f88184c0aca06330308818d41bb60a2102d68302c189a092d050a8033c0b0a07330275825b41c5608ab00ed815dc03e20b4f05618293c0b2a056702ba8007e15fe084c800bc004c0ae205e30001815fc000a02e302ee83ab40b020b450000817c40c2605650319818440c6a0ddb05108302c0c86064102b3815a415860043000b8076c03d601e506dc8006e114200ec800bc3ab40b02064102b48004c0ae205e30001815fc000a02e302ee82d140002092d03198005c16ca00ed07158033c0e6500178309815940c660611031a83ab4000a0ddb05108004c0b02064302b38010c1586064102b4818fc0bc6000302bf81774000205f102d6824b401fa071704cc839ba0003000302bf83ab40b02057903238016c0b0e0059000081914003e0c6100274000600b2058502bc83ab40b02000303238016c1802046702c3827c4000a057f016b8184c0aca06330308818d41bb60a210009816b400120c0b0000815c4012604ff05a2817740bc600e30098807ac1b460995060b815d4167e0d5302c98167c017201228000c01640b0a00050001815fc00b60587016b83ab40b02057903238004c0c2605650319818440c6a0ddb051083134125a057302b18187c0c360639031b833bc00fe001b02b08005c0c4a002501508078c1266006102b48355c035e006502f08159c16a6056d005b808b419620001049e81cdc0b12072104a0801a4051900658001815fc00b2058507568160400c2056906ab806bc0be6007f02bc8191c19de001b02b08005c0c4a002500f1801040026005b02c38184c0aca06330308818d4000a0ddb0510824cc03ce01e5016580a841802046704f880b5c0b5a092d02b98158c0c3e061b031c818dc0f66007d03b8817b40b52093d039b816240e42094103988255c0e4a0729039581cb40b1601bd0159808e4046a0a4b014380a3411ee022d012580934065e056d0180838ea00c3007f0756816040af2064706778006c0ac2001703128009403c6004100098016c0b0e061302b2818cc0c22063500028376c1442000302bf824cc03ce027b0150801640b0a0c010233827c405ae05ad00048302c189a092d02b98158c0bbe07bf03d98018400ca00bd0428824fc1d560aeb06f0815f40b160acd0498824e40ee2022b059f817d40af6006781fc81b1200cb001302ef8000c0afe0ead02c0815e40c8e0cef003f8006c000a002500f183a0c0ade00170312801640c2605650319818440c6a0ddb0510816b4189a0567042a801940ee205f306ab801640b0a00030756816040af20647002d830040026061302b2818cc0c22063500028376c144205ad02ef8161c13e2002500f3801fc19de001b02b08005c0c4a01e30020805a408ce007d0071815fc1d06056f02b380d9c189a0855003281dc40be60d9906a2823dc1b0605770221817d4064606c301838366a00cb0013002d8161c0af20ead02c08000c0c8e0c0102338184c0aca06330308818d4000a0ddb0510816b40bbe002500f3801fc19de001b02b08005c0c4a01e3002081ecc0afe0e8302b7824cc059602a1002c82dcc0b0a045d016b824b40ae60563031c818dc0b4e05ab003380194127a057706c18309c14fa073707678298c0b12057d039082504128500418309815940c660611031a83ab4000a0ddb05108000c0afe0c0b05e38383a004b00170756816040af206470677801fc00360561002c816140006005b06008119c0b0e09f10002815fc05ae061302b2818cc0c22063506ed82884002605ad00048302c125a057302b1818e40c6e0d9300208305c1b4601c900de8355c1aa60575059f81cb40ad200b905e482d440e5205df0091806cc0e4a012d049e8255c0f8100178756816040af206470677801fc00360561002c81614000a000302bf8016c0b0e02d700048302c0c2606110012815b4016e022d0055815d4167e00ad000b8076c182e0d5706a9835f40ad200b9006b8048c053602750145802c6054a026c800bc02ac0aea005902c280014004a056d011683ab40b0205790323833bc00fe001b02b0802dc0006057f002d8161c05ae001300048184c0aca06330308818d41bb60a210605815cc0ac6055d03118187c0c3602a100f1809ec12660cb104128000403ee01fd04028005c0bbe056906ab806bc1c32006981448085c11ee032a800bc184c0c220ead02c0815e40c8e0cef003f8006c0d2600ab053d8000c0afe000500f183a0c0ade0367002d8161c1816005902c2800940ada022d016b81584016e0009013d809b4047e05650319818d41bb60a21070d8005c0b3601e7059f8300408ce09f10009816b40c6e077103d9801f402d20be301ac80ea4074a03130516811bc00d209808055c01640b0a00050012815b4045a057907568160400060647002d8300408ce058704f8815fc05ae001300048184c0aca06330308818d41bb60a210605831841b120dc503558159c1be602a1013d8079c0bc2088b014480a9c0fb100258756816040af206470677801fc00360561002c816140006005b06008119c0b0e09f10002815fc05ae001300048184c0aca06330308818d41bb60a21060583604004a05750630836241b8a06ab02b380a840596027b00f28079c0bc200bd042881f64127e094b06eb837841b4100258756816040af206470349833bc00fe001b002d8016416e600030600811740c2605650319818440c6a000506ed82884002605ad02bf8302c0bea00ab02b38186406e20d8506948177c0049) (ReplayFast.packedGroup 2 0xbc07ac114e058702f88076c11de00fd000b8004c0bc6061302b2818cc0c22063507568376c144205ad02c083134125a04eb0455815dc036205ab039981c5c1c560ac305278164c01b6005f02b3815d413320085004382132005b000302bf80014181605710171800040bba))
def a22 : List (Nat × Nat) := [(0,0x11604e), (11,0x14107e838018008b04001e40c2058027810405a020), (13,0x28012806002a010004101c00c005a029013008001a008), (15,0xa703f41e20ce06482a40e005e028013c08c02f), (18,0x50018008b), (22,0x30015a08b), (32,0x8c030416008b044009c040019), (51,0x3a01ae0d50678324110048), (88,0x2f00f804001fc0f607903a017c0b0038)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x16c3714079e057501d882422002f002d02b48000c0afe00050605815c405c6000102ee8005c0049
def a23 : List (Nat × Nat) := [(11,0x3f418008b), (22,0xa403701aa0d0066832811808b03e81840ba058028013c098007)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 1912 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 1912 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 6, outRef (128+i.val) < 1912 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 134) : outRef (i) < 1912 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_1 : i < 64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · by_cases hp1_2 : i < 128
    · have h := routePg1 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
    · have h := routePg2 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 134 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 134 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 134 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 134 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 134 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 134 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 134 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 134 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 134 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 134 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 134 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 134 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 134 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 134 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 134 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 134 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 134 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 134 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 134 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 134 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 134 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 134 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 134 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 134 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 134 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 134 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 134 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 134 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 134 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 56, newAt (1856+i.val) < 134 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 1912) : newAt (i) < 134 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_15 : i < 960
  · by_cases hp0_7 : i < 448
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
      · by_cases hp3_5 : i < 320
        · by_cases hp3_4 : i < 256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases hp5_6 : i < 384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases hp7_11 : i < 704
      · by_cases hp7_9 : i < 576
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
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases hp11_13 : i < 832
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases hp15_22 : i < 1408
    · by_cases hp15_18 : i < 1152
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
      · by_cases hp18_20 : i < 1280
        · by_cases hp18_19 : i < 1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases hp22_26 : i < 1664
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7755
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7755 < 134 := by omega
    have rr := routeEq (i-7755) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7755+(i-7755) by omega]
    change Replay.Sat f (wantedMask (i-7755))
    rw [ne]
    exact good _
