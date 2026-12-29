import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x11a046912184712f38bd02f34bc772bc3750dd839c0e14b42274ca3327209c728dc262097025b0968a3028b4258095ca24275c121277011d046c9cf2738118272c11727248140c503160ce83251d4c6541928649195822e193c64d08a8229089c22603f85d3173c5ce03bc0ee03b40ec else (if page < 2 then 0x322cc8a2181006219cc9e2184ec13b008643224c953ae8c883f64c943ae47c51dc87711f00b3d1dbc7a31e88b1f1daceb41e80b1e3d2876d3d14e9c1e71cf0738dcc572cc612184dce27355cc472c858b16349b4167c58e16505de1770e3638b4e2b7351cc372c44e514004ef7309cb0 else 0x73d1cc972dd1be143c511149c51c15211e1151454415011dc7411cf37399cd97321cb645d4496125c4a412744cc132c4ca466d2c54b112c2477c29c0a6c143050414073edcf17391cd77319cb423508d623708d9410d0034008d773d30d65225c8962240f512248d663f70f4b3b10865)) else (if page < 4 then 0x37ecdf337b4e17585ce16586964d58593c436613c04eed3bd4d60cbb4d5d3514d5161e58a4b922e395f82e4160322213b8226c8994ead3b14ea534e21b53414d013474d1933e539d203204c805200dcb918a862d527d3ed7475cca72e05a416945a616b05f5469d3f04fad3e97471d05 else (if page < 5 then 0x5408ff83fd4ff13fcd51c4039013546cfdf3f814fd3f85d39749dd217429d0173e1cdf7339cbc3e2cfa03e34f9453714e1536d63153694e058cdd335190f663dd14b53d94f733d90f7052c4f6e3b64ed83ba4ed73b80ee85164ed63b9cee67499d207425d0073ddcea7379ccd72ecdeb else 0x6480a586b7191f6b6dac627e09f76335acc63309f627edac763289fa6325ac3654070c1c3471d1c58824209c822643867b683190c19e9a08681c60818099ee62c19ea18058ae62b51385c051305c1113444d970274edd0c7409cbe40dd03440c504d5d2554974f1d3a7489d0b73e5cbd))) else (if page < 9 then (if page < 7 then 0x68d1a393f15af768c9b6468e1af668edafa68cdb7568e9af96d81a376bd5b5f6dd9b74686da156864f786b9cf7a6868e913a10e7f3bccef567c99f767d59bc34f4d3436d1b106b80c4d3184c59335cbe72f99b0c6c2cabe2afcace2b18bb36b20bb62ec1ac1648ca5a6b8d9222955ade else (if page < 8 then 0x521548a6889bd56885431509d41c5091a0067fdc286f81bb96ee1bcd6f31bb364ad92a6f391b563498d16eeda7d43350d343450cf454515240e9a676cd5b3769adb386999b7969a1b346cd901e69450216c7d023695501d6c91a504081b686c79b236e18fa33e98fa53e91a3568f1afb else 0x72417c35f2db835eb57a55e917a05e8d7a15ee57ba5f017bb6e217bf6e25b8d721174b5d35b7c6df97526e09c49726dca05c8571f6da5b6c6dadb6d5cd9b7170f9c76726566e6cfdb415921b2b6cb5aff6bf1bea6bf5bec69c5c43541d528696dc3853c1a436901be56905be76f8d48f)) else (if page < 11 then (if page < 10 then 0x719dc6154e5c595429c4a5345c3f70c943870993e67039bff6fc125b472dbb26e9d0ed6e8103c6e610013ea1b726d78e976d3cd586c64c772f19aef6b68a1f6899a0619005be74f9d407505861619dbaf6ec1bb1729184d61218477199c9260117ff5ff57fa5fedc5c6e71c5d6e7dc5f else 0x7dc1f504880fa03cc0c503080c00ab015301115625585560518d3fd4dbd2ec45a50743c2ce5a3418c252a1d5b626506ca55d8565112cd873230b2a2c8cb192bf4afc2bb4a3920087df1e4078c1e287861e147741db076672a184f729980672957c55ebdca15cfdc9e72516715931c7f) else (if page < 12 then 0x65a59b5674d925644590f633d8b462c98774fd571b590d5fc4fd14fc4fcd4f92f68e3a3f74bd838e4bd73f60e072c50c87358475421687461d2489819615003f908a021d4fde227889521c886621613e124f04030ff04c512d83f514bc3f612bc53c14b821613044b3035826308d822d else 0x68c59dd362c399280d7943e6873e13b82c10cbc32e5e009734094f285f58c582b4d0ce2b3c58c34d592f450012650bc71437643862c9dc316d71c3070bdb166ba5aec6f6dbda6f21bc771d1c7171bdc8b71f5c7571c9c6e70b9c2d714dbe26f85bde6f7db116c4da1167c1a5c6d21a85)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x16c05c016806201780610164068017c55757bc98453d543757355ce75c5d7075b9d6d75add6a759dd647581d5c31784780aec2c53bec2c81c948c126ac9a634ac8b22cb17902c28af32b5874d3ba85934444a0822ed2564d309de195549b31597f35e9d55e37b0c2734104193df57a8 else (if page < 15 then 0x2c0477b1d2824a3fac27808846f915b418950c940c308d0d04e9c6f727490ca2b0c7272b2d87b3b1834d16b44560d80a21294d7b325d89743898bbe4af0bbc13504d61168459116018a01142ca0b102c20b0c2c70b002cc06801a206641970660196067819a06741a3065419b019805d else 0x57ccac70e50ebe378cf1239e0d2411f0104041832335e102d09bc10a15f10bd26b8e1430042470ce57ab63c179f2bc5b0726a8767377d0c20990c80325d44b1c0987939f98830ee4eaa42b8cb73040dde144c35031518901ef47b61824d100b48f8a13481bd666079e15dc7a90824024)) else (if page < 17 then 0x74c0990e3c3910bec1c35c9d78e5e4cdea0e883a618414224954eda58bcc13525d9b660d0d2a3a64ab521789c02b14c44254c36262ad87801c90c6280401c233d7720c799510b9cb2d16617f9620861c07650ea0ef450606481b006cd0c8431421c3af10ba29187ab42d0b1015b886e else (if page < 18 then 0x20d9aac6aa898041591614581aa847218860b602720bc5ad93d103820e4c4ed20ec7c322bd0cb4325a7a3f8d6094aed79e08dcf5a0a0545637554b92eed0c169dc761431079d540d01842d8ea52114838729c2de69ed41d43006245ec508401182ff0af8e113a0cd41373086a01f08da else 0x434819061d09b326c854902cc57f57a95e92a9cdd314a53c234fc8cb105859a381934234c8c3d3afca0e37e0c7e340d3b409f483130885043104aa3284940a0ee9a7660a58ba3b159bb607827f34ecd2f62f86e62818715365047a6468af80ea50a60ea19282bd18400c0459057d18e6))) else (if page < 22 then (if page < 20 then 0x2cd087718d8d442378dbd20c9a031cf0f5032e88ae19386fe640058a42e00ae28d8d27338831a3d54f54637c1e3093c82d1a24dba086c50c20d448a118c22458a02760cc13fc12b9a36213430426d826040e484f25986154629d620954aa030f01aa09f93b90600ab628bd81b09f1173 else (if page < 21 then 0x4a80ca22f849c1e00a543e0c8b622dc22261e9058081457e09a8201372883a2ffc1ff1538d052335a8709b06e940100b114141ad373406e211851826955590d18124233999915c0c205570e6b68ad9df32d82063710238623824831150e85c01620281c74269e407f348dabe02183c5 else 0x1be175e6a8d7ac259c2e92b3195b04142dc38a0bc527a4a3a411d72f41f48c0239da7442c10b5457189b2ba09bd285ca1963785b716f463c18fd3e54f9024907394e502c1254027c32b21e82dd28a0208538910f0bb8b7c3760c26409c9ad3140494122cf6b1610c82186c1cb0afcf40)) else (if page < 24 then (if page < 23 then 0x41c0571ccd76315e00900b917263fb8c983d8542d026831f5da8a1b0e851121da0230528c8d331d4aa50d60aac2a18ad41bac6da62147100c090a30604ab008c8a1822fcc525df00e10cfc0a6450c0945c74a9c372cdbb36584a71e7d7750d0db0823a8a160c1c8b8028cfa20bd98e0 else 0x7a39f3682f9e9879760bf8079f067c05f04797de497769f6982d5e0e7969e4f8075e4078fe0c382de0b8761ddd9792e0c682f1fcb7c8a08a82c9e837ab9e2381a9ed57ba4392320cec841488e15e200875e897610c19b73083053f378875b0b50df90b588ba022c46432e008a5db4ad5) else (if page < 25 then 0x8c2e253898a2a389962e88b4e2a2893e2ae896a2ac8b9a2cb8c723248afe2308a0e27b8a5223888762668a2a28f885e15d860e20b861a12583d60e9837a15c83820ef84661bd83ea1c87709fd47e0606b7c75f2f81cdeda7b65e50789dd7f782a0927d21e248359ec47d320568219e31 else 0x8cce2508aa230889ce2b98cc22358ada2728922232892627989062cf892a29d88de22a8c4a31e8b1e2438bca22c89f631a88622d98c1e2928b1630e8a9226989b22198b362ed8cae2448be23008c2a2b18abe2988a5e2e78ae223d89b624b)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0xc4387380c0645c0308d14063cc218f221a1f82b1120b00201b04a056afc990cb0723f94f88e24e178aa8ce02621836abe0ba4a8d70c8023508b08e222618c4f82d2d60405d8b618466c5108905e0a09e93c210284ba001 else 0x2be2c0d003a0f6064049c50705908b8ae25a5a4cc97b1184d03004f3ec4307d8a418225c619871883f45587d0a42c46c8af0eea71089b0116444039181104fc070030166a90a8120347e00a0720a03e85f98e3fa074a28bc) else (if page < 3 then 0x2204d83f8f903e5044c02e4161a8409391c83b868062104198220450ae4a02fae107a014531052d84e11180206224c0510b1b44cc9610a1b01ccea92b25e05c4381b0d0010380e32520785a10f04c348930f75940c0a00c5 else 0x12c2b01f0992283341d8150f40fc8d8712423789b8dd39c6706d8b301e1242996002c4b9c20ca14e300918641524d463029030000068743c65649838d2b60704289c))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xe6eda7f0e97c2777f02df0f0f03b9f8207b810f02bf0cc06f087f0f0f0f0f0f0bb8a42c2904b7acb92d7e8491f4c170edb51c93c4f9d792e553fa68e50a000ca else (if page < 2 then 0xbd3260f07be7f0f05bf0f0c89648e48df0f01df0f0b6f08ff0aef0d012b0396da9221bf0f0f0f02fab31f0f0d95ff0476cf0f0f0f02cdaf0f0f0acad35f0f0f0 else 0x45f0f0400df0f0f0f00cf089dcf05e7e5c74f0ee61f0cff0d3a5f068f00902f011f0f0c0f0f0ecb966eff0f09ef0f0f0f024f06f57f00853911ec1f0f0afb5f0)) else (if page < 4 then 0xf02662f06946bcf084f0f0f03634f0f0f0b2f0f0f0f0f0f03df0f0b38c14f0f0f0e2e0f0dd9b5d97f0f0f0f0f08638b1f020eaf028d4f018f0cd8063650b67d2 else (if page < 5 then 0x52f00504f0f0b4a2e1bece6e9a29f0c593d67399941a8baa2385f0f0d1f0e3f0f0f0f0f0e5f0f05475f0f0eb133056bf883e336a9c98f003f0f0a4f0f0f0f0f0 else 0xf0f0f0f070f0f0f0f0f0f001f0f0f03af0f0f0a30ff072f0f0f0f076f0f015d87ff0f0f0c3f0c6f0f0f021f0f0f0f0f0f0f0f0f0f0f0f0f0f0f041f0f0f0ba81))) else (if page < 9 then (if page < 7 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f058f019f0f0f04ef0f0f0f0f0f0f0f0f07df0f0f0de0af071f0f0f0f0f0f0f0f0f0f044f0f0f0f0f0f064f0f0f0f0f0f0f0 else (if page < 8 then 0xf0f043f0f0f0f04af06bf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c7f0f0f0f0f0f0f0f0f0f0f0f0f095f0f0f0f0f0f0dff0f0f0f0f0f0f0f078f0f0f0f0f0 else 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a1f0f0f0f0f0f0f0f0f0f0f0f0f04df0f0f059f0f0f0f0f0b7f0f0f0f0f0f0f037f0f0f0)) else (if page < 11 then (if page < 10 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 else 0x2a1cf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f025f0f05af0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0) else (if page < 12 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a8f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f083f0f0f0f0f0f0f0f0f0f0 else 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 else (if page < 15 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c4f0f0f0f0f0f0f0f0d5f0f0f0f0 else 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0)) else (if page < 17 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 else (if page < 18 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 else 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0))) else (if page < 22 then (if page < 20 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 else (if page < 21 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 else 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f016f0f0)) else (if page < 24 then (if page < 23 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 else 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0) else (if page < 25 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 else 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0)))))
  (v >>> (8*(i%64))) &&& 255
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x12c03600f006002d01500900192c05600f006002d01500900192c05601b007803001680a80192c05601b007803001680900195a0ab01680aeac07602f015d581ac05a02bec05e02d015ca42332803400e006002901300900112805400e006002901300900112805401a007003001480980112805401a007003001480900115206901c80a6a40d2029012d481a4052027a9014809c04ba4052027012d4829c052027a701b809c00fb80bc04e007a7014809c00f9c052027003d380dc052027ce037014809f7014809c00f780a404e007dc05e029013d48294052025a501a809400b4a03501680975016809400b4a02901280169406a029012e501a80a404ba80a404a005a501680a404b680a404a005d405a029012ec82640b20198c016007002000c80580280088c026007002000c80580280088c02600b0038010006402c0088c02600b003801000640280089901c80840333205900c805e6404201900bd9010806402f3209700c805eb80dc02e0079701b806402f5c06e01900bcb806402e007ae01900b801f700c805c00ff00c805c00f2a05500a8016540aa01900aca80d4032015aa03500c805654032015002d500c805400ba806402a005e806402a005,0xdfd0d990d350cd10c6d0c3e0c0f0be00bb30b9d0b390ad50a710a0d09de09af09800951092308f408c508980869083b080c07de07b107840757072806f906ca069d066e063f061105e405b50588055b052c04c804640400039c036d033e030f02e102b202840255022701f801ca019d01710142011300e400b600870059002c0000) else (if page < 2 then (0xbd01e80d405bf407a035016fa0350168076f40fa04101efd02080f403bf408203d016c101e80b403b7a04101e80d7e810407a0358203d01a8076080f406a02dfa03d01d80b7e80f4076035f4076035016fd02080f40770407a03b016c101e80ec06b7207901c8066e407202900cf901c80a4033e408203900cf902080e40530407202900cdc80e406a019f203901a8067c80e406a029e406a02900cf902080e406b0407203500cc101c80d40537207901c80df901b80a4033e408203901bf901c80dc06bc80dc06a0199b84d66e12f9b84a66e1199b02d807c03801b80c804c0169b02d80ec03801b80c804c0169a84be6a12d9a84a66a1199a01d007803801a80c80480149a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803801a80c80480149a02d00e803c01c00d4048014b501a809402be80d404a015b301d80dc067cc06e035019f603701a80ce5e12d9784a65e1199702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9684a65a119,0xc9c0c6d0c3f0c120be30bb50b870b590b2a0afc0ace0aa00a720a440a1709e909bb098d095e092f090108d308a508770848081a07ec07bf079107630735070606d906ab067d0650063a0624060e05f805940530051a050404ee04d80474041003ac034802e402800251022401f501c7019a0184016e015800f40090002c00160000) else (0x29e135a784a69e119a703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ede05f027803f7817c09e047de04f025803ef813c09600f9e04b023803f7813c096047a685069a135a684be9a12da684a69a119a603300d805c0280134094044a603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800cda05d02680376813409600dba04d0258036e8134096045cb0278134097ac09e04d025db02781340977c0ae04f023e7027811c00f5c09e047003e2813408a005ca04d0228016a813408a005a084de82135a084be8212da084a682119a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00e0060020a0030010004101e00e0060020c1040810407f8204101f80f60408203f01eff01f80ec05ffc07e03b01bfe03b01b80befc08203f00fff02080fc03f0407e02f00fff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec06f7a07d01e80d7e80f406a01d,0xd120cfc0ce60cd00c6c0c080ba40b400adc0aae0a800a520a2409f609c809b2099c09860970095a094408e0087c081807b40750072206f406c606980669063b060d05df05b105830554052604f804e204cc04b604a0048a0474041003ac034802e402b502860257022901fb01ce019f01710143011500e700b9008b005d002e0000))) else (if page < 4 then (0x5c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500184081c40d20318103881b40d3c40de069018c081c40de0698103881bc0dbc40de06d034f781c40de04fe206f02780bff81c40de04fe206f033813f881bc0d604fed03881b409bc40da04d016fd03881b409bc40da065026f103681ac09b0207903881a7a40f2071034f903881a4053c40d2065014f903881a40cbc40d2067014f903881a40cf5e06f01f80c005f02d015803dbe07f02f813ff817c09e01fbe057027807ff817c0ae04ffe05f02d813ef816c0ae04fdd03e817409bf40ba04d00eee81740aa04dfa05d02a8137740ba05b026fd02e816c09b740b6055026fc83640f2059ac03600f006002c81580a8048d903c8164033e40b205500cd902b81540335708cd581ac05e02c015c0a404600b5581ac07602f015c0a404600b7702f81640af7c0b2057029d5429b55094d542335406a01700b005502901100295406a01d00b005502901100295406a01d00b805502901100295406a01d00b805802a8110029d40aa04500af502c815408ba607302b814f4c0b6055029e9815c0aa053a785369e141,0xd530cef0c8b0c270bf80bc90b9b0b6c0b3d0b0f0ae00ab20a840a560a2809f909cb099d096f0941091208e308b508870859082b07fd0799076a073c070e06e006b206840655062705f805ca059b056d053f051004ac047d044f0421040b03a70343031502e702d102bb02a5024101dd0179011500e700b9008a005b002c00160000) else (if page < 5 then (0x5f01f808003e81e80e806c02e5f01f808003e81e80e806c01e5f01f808003e81e80d805c01e5f01f807d03d01d00d805c01e5f01f808003e81d00d805c01e4081f40ea05dfa07b02e80f7e81ec0ea03dfa07b03a8177e81ec0d603bfa07b03980efe81ec0e605bfe07d03d80eef2171bc853ef214dbc8506f2137bc84d6f212dbc84a6f2119bc02000f207603a01a00b0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903a01a00b0038f903c81a40b3f208103c8166040f206902cfc81e40ea069f20750348167e40f207702cfc81e40ee069bb8566ec0f603f01e00ee072033015bdc0ee05701bfb81fc0ee037f703f81dc0affc0ee05701bfb81e40ee037f207702b80dff81e40ee037fe07903b815fc81dc0e6037f503a815406bf40ea05501afa81e40ea035f207502a80d7c81d40ca035fa07903a80d7e81e40ea055ea07302a80d7e81d40e6035f207503980d6e214fb88536e2141b884dee2135b884bee212db884a6e2119b803c00e206e03601a00a0030,0xc170bb30b4f0aeb0a870a2309f409c60998096a093c090e08e008b2089c08860870085a0844082e0818080207ec0788072406c0065c062d05fe05cf05a005720543051404fe049a046b043c040d03df03b003820354032602f802c9029b026c023e021001e201b401860158012a011400fe00e800d200bc00a60090007a00640000) else (0x5b82a414e087af054829c04fce0af054829ebc1520a7043db82bc1520a7b905a82a414b6a0a50428096b414a085012f282b414a085e505a82b414b6a0ad0528216a414a085012da82a414a025e505a82a414b6a0a90528216b41520a5012d682a414a085b505682a414bb00b8050026412c0940445c028013209604a0220031b00a004c825812808800c6c02e014009904b0220031b00b8050026412808800c5c826412a019b904c825c0333209704a80675c13e097043db826412e017d705b826412f6e09904b821e7c13209700beb827c132097b704f826412faa0b504a8056d412a08500aea82d413a095b504e825410baa0b504c82566412a08500ada826412a0859d04c825410b0104081c40830104081e40e30207903881060208103e81c6040fa071020c081fc0e20418103f81f40e37f0b8dfc2837f09bdfc2337e07f02000fe07a03b01b807d7e07f02000fe076037017807d7e07f01fc0f4076037017807dfe08103f80fffc10207f03bc081fc0ee05fbe85e6fa171be8536fa141be84d6fa119,0xc2b0bfc0bcd0b9e0b6f0b400b110ae20ab30a840a550a2609f709c80999096a093b090c08dd0887083107db0785072f070006d106a206730644061505e605b705880559052a04fb04cc049d046e043f041003e103b103810352032202f302c40295027f02690253023d01d90175011100e200b30084006e00580042002c00160000)))) else (if page < 9 then (if page < 7 then (0x6082e4152099f905c82d4133720b505480e7e41720b5054dc82d4152099f906082e416b820b905a8267041720b5054fc82e416e099f905c82dc153720b70548267e41820b905be082e416e099c105c82dc153f20b905b82d6e416e0b504cdc82dc16a0a9c105c82dc16bf20f705c82df0417e0b905bfb82fc16e097bf05b829c12fee0b7059825ee416e0a701bfb82e416e0a7bf05c82dc06f7e0b905b825fd01780b805a82c8148034f405e02e016a0b204a00d3d01780b805a8290128034b905a825406b720b505280d6e416a0a504ade82e416a095b905a82cc12bdc0be05802bc1540a60477702f81600af055023805ddc0be05802bc14c08e0175f82bc14e02fef05f82bc1577e0af055829ef01600ad055029011802cec05e02c015a0aa04600b3b01780b0056829011802cbd05682ac05b760ad05580aebc15a0ab015f582bc15a0abbb05782b4157700b005482981480880147402c01520a60520220051d00b805802a414c0880147402e01600a90520220051720a905280a7a41720a9052dc82a414e029a90538294053720a905382979c15e0a7043db82bc14e027e705b82bc14f6e0af053821ea414e087013f382dc1520a7,0xdbb0d8c0d5d0d2e0cff0cd00ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09e009b109820953092408f508c60870081a07c4079507660737070806d90683062d05d705a80579054a04f4049e0448041903ea03bb038c035d030702b1025b020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x1ec0d806b834818c09602b7b03781b00d706302580adee0d7069825fdc1ae0d3063ef835c1a6097f406e03601aa0d20620153d01b80d806a8348128054f406c03541a40c404a0153d01b80d806a8310128054f506a834c12bba0d50698257cc1ae0d5069f483641a20c9e9068832418bb20d10648317a41a20c9063ec83441920c7d1064831c18bce0c9063821f5c1920c7043f3835c1920c7c9062821408bca0c90628217541920c5042f283541920c580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02c014004080030417c0b805802800810006082f01700b005001030417a0b9020e082fc172041c005f82e816c0ae04f00fbfc17e0af04fff82fc16e0afff05f82ec15ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057e082fc1760affd05e82b407bfa0bd0568277f417a0b501efe82f416a0adfd06082f407bfa0c105e82770417a0ad01efe830417a0adc105e82b413b820bd05a80f7f41820bd05ae082f416a0adfd05e82ec15b0107c8304173800b905b02d015009801c7c03001720b605a02a0071f00c005c82d816809801c7c02e416c0b40540260071f20b90548267e41820b904cfc83041720a9,0xe350ddf0d890d5a0d2b0cfc0ca60c500bfa0ba40b750b460b170ae80ab90a8a0a5b0a2c09fd09ce099f09700941091208e308b4085d080707b00759070206d306a4064e061f05f005c1059205630534050504d604a704780449041a03eb03bc038d035e032f030002d102a202730244021501e5018f013900e3008d005e002f0000) else (0x7e83ec1ea0edfe07d83c81d40da05d01ebfc1fa0fb03dc001f20f607a03a01b00b88003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c8364172079f907482e40f30107c83a40f3f20f505c81e7e41ea0e905cfc83dc1d2079f907b83a41730107c83dc173f20f707a83a7e41ee0b703bfc83dc1ae077f907b835c16ff20f707382dffc1f20f703bff83e41ee0b7ff07c83dc1affe0f907b83ce020fd07c83d7f01f00f50790390168074fc07a83c81c80d405a01d3d41ca0d505afe83d41aa0b5f907a835416bf20f507282d7f41f20f503afe83e41ea0b5fd07c83d41abfa0f907a8397f41f20f5079ff03c01de0ea07303380ddfe0ef07382bffc1de0eb057fe03c01da0ea07203300d9fa0ed07282b7f41da0eb056fc83a41920a9e90728324153f20e90728327a41ce0c9054fc83a41ce0c9ff06f835c13ffe0df06d835ff01c00dd06d033013805cfd06e83540bbfa0dd06a8277f41ba0db06afc8364192059f906c8324133b20d50648267e41b20d5064ec835c192099f906c835c193b20d706a8327d81bc0d806b834812c056,0xdeb0dbc0d660d370ce00c890c320bdb0b850b2e0ad70aa80a790a490a1a09eb09bc098d095d092e08ff08d008a108720843081407e507b60786073006da06ab067c064d061e05ef05c005910562053304dd04ae047f042903fa03cb039c036d033e030f02e002b10282022c01fd01ce019f01700141011200e300b4008500560000))) else (if page < 11 then (if page < 10 then (0x1e107077c1bddf02f7741b9dd02e7641b1d902c75c1add506a7540a9d306974c0a5cf067734199cb065724091c7023714189c1060704081bf05f6fc07dbd05e6f4079b901c6dc16db505a6d4069b30596bc05dad0566b4059ab0156a4151a705369c04d9904c65c12d9700b6540290007f83f81fa0fc07d83e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d035c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a034c1a40cc06583290107e83041030107e83e41030107e83e41830107f83e41830107f83f41830107f83f41f30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07eff07d83dc1bffe0fb07b83be000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07a83b41bb0107e837417bfa0fb0768377f41f60f505efe83ec1ea0dd,0xe790e630e4d0e370e210e0b0df50ddf0dc90db30d9d0d870d710d5b0d450d2f0d190d030ced0cd70cc10cab0c950c7f0c690c530c3d0c270c110bfb0be50bcf0bb90ba30b8d0b770b610b4b0b350b1f0b0909110719052104f104c1049104610431040103aa035302fc02cd029e024701f00199014300ec00bd008d005e002f0000) else (0x13802400f7004801e2809400b1402a0059402a0058a009002ca009002d401200587003c280178017f81c007e0307e03800f8060f807001e00c1c00d6030015b801a806002a7003380c004ee00660180099c0060021f003000c0040e005b018006dc00b403000d38015c0600177002b00c002ce00540180051c00a3030700180047c0098030006380126060e0030004f800c000bfb06082bc0f6041017e082d415a04101a80b7e416a0a903c80d4053820b5054810406a029c105982a4082033014e082b415204101680a6d415a0a901a80b4053820ab0548104056029c1056829c08202d013fc834c1320790298067e418209903c8104033820ad04c810405a019d305582640a602b00ce082ac1320410158067e415209903c80a4033ee0a904c81dc052019c1054826408202900cda82a41320350148066b415209901680a4033008403fe07efe83f3fa07cfd83ebf607afc81e3ee0f6fb81dbea0f4f883c3de06ef681b3d20e8,0xb390b190afa0ad90ab80a980a770a570a380a230a0e09fe09cf09a009710942091308e408b5089308640835080607d707a8077907570735070606e406c206a00657060e05c5057c053304ea04a10458040f03c6037d033402eb02a20259021001c7017e0135011e010800f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 12 then (0xd1044e882374411f8e0a7043e3825c10f4e097043e2829410b8a095042d2825410b0e085ea073029f981cfac0d7ca065f605b029fb02f816ef816c0a77c0ba05bf603b015fb01d80cfd80fc077f80ec057f80ec067e80ec057f80f4077c4082031e2031014f101880b7880c405f040420198202100ec201d00cc201f00cdf01f807ff00f805f6c0b77603b9f00fce8076d80eed807fb00fdb00ef601df8077440a3880871004c2009c401b0803740130803fc013e00d9e02f007cf00f803e7803c00f3405a00d9a01d006cd00680163809c00f1c02e0079c02e007,0x6d806c306ae0699067706550633061105ef05cd05b805970582056d05580537051604f504d404b30492047104510431041103f103d003af038e036d034c032b030b02eb02ca02aa02950280026b02560242022e021b020701f401e201cd01ba01a701940181016e015d014a01390128010700e600c500a400830062004100200000) else (0x7403041520a60520267e41920b8050026412c094a703380e205e028013c08c02ff805402000f207403401600700300148098011e00ae04001c40d805002780f806002f0134001fe0f9074035c1920b803c5e01fa0f505a82000f206802c00e35c1920b705482801320189482b80dc03e01800bc04c00e9481400600200070030011680a803a01a007803801a80c005a02900a0022d015007403400f007003501800a40480140044001f20e806a83241700b503c54c0e406a0330190084022bf03f81c008003b01c40c005702780fbfc1ec0b805b82bc14c09601b4001fe0fd07a03b01cc0e405e021c0f9fa0eb05e02c015a0a404600b3a01700b505682a4110028ff06082f01700b00500103e41920c105802a414c0880144b416803c01c00d406402400a7f83b81820b0057829811c02eff07e83ec1cc0e4043f80380102079020ca015006801c00d4060029002ee03601aa0d206202d40a9b00b7050026412808800c5c01e008003e81c40d004d01850415006801c00c00520240045e01f008003e81e40d005801a80a7ec1e60d3f707982cfdc1e60d3f5079834fb41d60abe7063829fdc1ce0a7f7073831fbc1ce0c7f50728317b41ca0c5f50768397d41d20e5ed0748397cc1d7e60e7f3072f583979c1cbf60db069ef836c1a7f60dd06df88344193c20d1064e88334193a20cf064dd82cc1577e0bb055df827c12fba09d04aed827744163a20a1,0x1053100a0fb40f500eb90e2f0dcb0d5a0d040ca00c490bb20b1b0ab70a6009e2097f0901089e084807f2078f072b06c8067f064305df0589053304cf046b03fa03d803b6039403720350032e030c02ea02c802a6028402620240021e020901f401df01ca01b501930171014f012d010b00e900c700a500830061003f002a00150000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x4b41080440120050018008002cbc1080440120050018008002ca41080440120050018008002d3c1080440120050018008002cdc1080440120050018008002d341080440120050018008002c641080440120050018008002dfc1080440120050018008002d041080440120050018008002d922b48248025c0c1d40e607201a80cc064bcc5bd051008b761b0c1b405ad8c69d06a0153811bb41c0060dde0e00306ee363eec362ec434eec234de9c33ae9a339e48310e202fcdf82e8da42bef6030416a0b005682a411802c9603f41820bd05601b006002d0120032b00d805001e00d406002d014808001c00c0045040a00300100038018008ff07b02e016e0a604b00fc06d4f02800c004000e0060023601ae0d505b82d413208800c50018008003f810407002f0104b015807d02680f006002d0124b015806c026810406a0300168092ec16e0b005782b414c08e01750018008002080e006a02d0107202d01500a5051021006a029ff07c83d01d00c105b81e39815c0a8053828810c02f014cb015806c02680f006a03001680a7a01700b705782a4110028a0030010004101e00d406002000cc001f20e806c035417007d03a80d7f016808003e81d00d805c01e00e006a02400a5c01e008003881b00d0050020cb815c07102780f805e026a0030010007d02080e005a020e806c032418c0c40247a03601aa0c404a01f40ba04de005482940c002d012cb821c032017f507983781b00d7063015bb01760b0056829011802c8003f41f40ec06e02d40f9fe0fd07c83a01ae0d503c70026412a08503c81d40c17007801fc0e206c0340140061f80f007203301780b0056829011806c0167002f81600aa05302380c002ee406a03301900b404201d008803c01c009002a800c0040010407c03c01c7f83f41f20f607403601aa078,0x14c7146313ff139b133712d3126f120b11a71143111110b81086105410220ff00fcb0fb30f9b0f830f6b0f530f3b0f230f0b0ef30edb0e780dfa0d630d0c0ca90c520bef0b8b0b270ab60a5309ef098c093608d30862080c079b072a0693062f05d80574052b04c8047f045003fa03a4034d02f702a1023d01b3015000ba00630000) else (if page < 15 then (0x4b815c06e02780f806e03001780a6f00f804001f40f206802a80a40337104f01fc09e03700f8066e2086027811806e02900c801ef80fc04001fc0fa06c02d81540792805401a007003701800a400f71043011805e02900b001f5c1920b8050026411008700c46013005801c006402c014d7063029813e088043801bf41e80db06c035c1aa0c402a7e83d01b00d5062027410a054fd07603801820b005202300c002cfd06082f81700b00500103f81ec0e006c035c19c0c604f02580fe056027ec02e016e0a004c822010e018e005a82940c0029012c001820bc05b82c0140040c105b82c015e0a90520220051ae0c906082dc13208800c6082d415a0a90530220051aa0c905a8290118088042de01f008003c81a00b005502080d63009802c015408203501000640115407e83e41ea0d402e01600aa04400a53019806f036014009e04d022003c0191804c01600ae04101b80640114e084014009ea414e084013c0418208103cd7c0e406a0330190084022ac81c80d406603201080457907901e80ec07403981480651907501e80dc06c03581280554d06d01e80bc05c02d81480954105d01e807c03c01d80c80551904f017807c02000f805801d4104f017807c02000f805801d2d04e017007802000e80500192904e017007802000e80500191904e017007802000e80500190c05002300c004c02000b0038018008003c20140088030012008002800e006002000b7102800c004000e00600226a050018008001c00c0044b40a0030010003801800897814006002000700300114d02800c004000e006002232050018008001c00c0045f40a00300100038018008ab821808c02600b0038010007b8821808c02600b00380100079a821808c02600b003801000796821808c02600b003801000797821808c02600b003801000794821808c02600b0038010007a7821808c02600b00380100079b821808c02600b0038010007a6821808c02600b0038010007bc821808c02600b00380100078c821808c02600b0038010007a0821808c02600b0038010007b8821008802400a00300100059a821008802400a0030010005,0x185317e21771171a16b6164515e1158a152714d0147a141713b4134412ee125711f411ab115410f1109b10450fef0f7e0f0d0e8f0e110dad0d7e0d4f0d1f0cc80c710c0d0ba90b450ae10a7d0a1909b5095108ed086307d90782072b06d4067d062605cf0578051404b0044c03e80384032002bc025801f40190012c00c800640000) else (0x3f41e80e8072831015a0a40327403041700a905202200512805401a006a03001480980117c07e02000fe07d03981b0078035b803c010007f03881b009e0308003e41e60e805f02e016e0a603c00dbe41e80c105a82b414809401a7f83b81a20b7057821c05de00ac04001f40e2068028010405a0240065402600d005701a80c005202000c80163009802b80d405202000c80163009802b80e004001900a0022fc0fe04001fc0fa06e02b80ec05f7e07f02000fe07a037015c07d2e05701b807c03001780a400f2805401a006a030014806400b7104e01f409a03c0100074029fa0f906082e015a0a00204b017a0a503e813406002d0127403801700b0054822010a07103000c7041780b805802bc15a0a705202801180400164a015006801b80c0052019003c6013005501c00800320160044001fa0f907983a01b00d703c6b832416e0af044021fe41ec0ed07403941b00b803c5e02d01600ad05502a014409504600d4058029fa07703b01d60ca0554b015807102680f006002d0124a015006801b80bc0520199483c010007f03881a009e0308003041700b705782800814e06701b80bc050027809c00ff00f004001e40e8071034015c0a004d01c00c005b7c07e02000fe07d036017007602dbe03f010007f03e81cc0d805c02aec02dc1520a004c821c031aa0c90520264118088042fa02f016e0b50520250069aa0c905682a4128088042ca015a0a504281a007003001480236603701ac001be0c105e02c014009f0205c01e007f03881a00a004d016de02c015a0a404601c40da04d0165c01e007f03c81c40d004f01853819c07f028013c0940460077c0260100079034015c06e02000c8023b01820b505802b414808c0166a832416a0ad0440216f00f803e81e40e206802a80e00337807c02000f206802b80dc0331804c01600aa035014806402dfc0f0073033817c0b0057829811c07f03880bae205002780c003e0190060022f00f804001e40e806802b80e2e209e02f00f803e01900b003a3009801c007c032014004001f701780a004e82501191804c015c0aa03701a80663009802c015c06e03500c8052f00f804001e40d005501a8066e20a7043011806e019007001f100e406a03301900a80480228108044004,0x19aa194718f1188d181c17b8173a16d7168115f7157a151614b2144113dd1379131512b1125b11f7117a10e3107f101b0fb70f6e0f0b0e740e2b0dc70d700d0c0cb50c510bad0b3c0acb0a750a1f09c90973090208df087b081707a7074306df066205ff05b6054504e1047d03e60382031e02ba0256020d01b6015200ee008a0000))) else (if page < 17 then (0x26c12808c02d815009801f00e006e03501800a4040019004001e500a801c00c005202600a802000b2803400e006a02d01480980112805400e006a02d01480980115005002680e006a03001680a404c02000700233810c06e02f014009e04601300580100078003f41f20f607403600f00758003e41d00d806b830416e0788003f41f20e806a83241700789683c00e206e03601a00a00309401c40ca03801a80a404c0089401a006e03501800bc05a0290044d816c03b01c00dc06a02f013005bd01b60d806a8310128054e806b83541920c60620122000fc07c83d81e40e807203601a80b403e81e00aa035f907481c40d3f80f007203301780b0056829011807d02680b3fc1e60de06b83541920c602b7f837815e0a004f825811d0007f83e81ec0de05781fbfc1600af055029811c02ea0030010004101d80e006e035b705782a414809904400a2580ac03e81c406002d0120077141680ac0528288049d00b705802a41480880147602f016a0b00568214059c00c004c00863009803c815c08203700c8023441880a404a021710148094046022010b1902200d4052014006002000bfa0f906082e016a0b005001033815c06e02f014009e04601f00c005e026e005102100c004201100480094006001fc0e204101c00dc0600208003f41f20e806c02d41520788c01e40ae03801b80800320140046c030417009904b025011141038813c06002f01000300118a0b40540294144035014cd01820bd05a02b40e803801a80900290007e83e81d80d505e01f31015a0a904a022010b3605b01fc0f204101c00dc04c0168c02600f205801b8080032008003c001fa0f9068830416a0409402dc15e0a703400e006002900478033810007f03881b80d005e028013c08c0300075b02180ec04601f00e006e02600b00380100078c829c10c04601b805801c008003cbc10c057023009803200e004001e000c105f02d41600a00204001fe0c105e02bc140040a804c01a00b003801b80c005201900a001ef80fc04001f40f407903600ec06b820be05b82d415a0a002053821006e027bc03e00fa07903881a00b003500cc001fe0c105b82a4140040b803c00fe079038813c0600299b04d016c0b403a00ec07003701a809802c014e006a017409a01d,0x19ce19021891182d17c9173216a8164415e0157c151814b4144313d2137c13261274124511ae114b10f5109e10480fe40f8e0f2a0ee10e8b0e350e060da20d660d1d0cb90c560bcc0b690af80a940a2309cd096909130895083e07f50784071306bc064b05a70510049f042e03d7038002f60285022f0200018f013800d4003c0000) else (if page < 18 then (0x1bb8afa0a202d010807402200f0073fc1f20f70750390145fe0fd07d83981c80a2ddc5930510108045fc0f807802c00d006002801200819d0c96042ce46490217903a81cc0e405173035819c0c7043011b5c1aa0b8050026412c088042c640a004f01780a404000c0044a015006801c00bc052007ac05401b00d003c01c00b40520240060023d81dc0e8073831814d7807c02000fa07903981600700379402bc14e08701c00dc0600290120022500b5052821407002d01480980112e05682ac0dc03e01800bc04c00eddc57d05101fc0fa07b021008803c01cf807002d80c003900cd0018004101f00e006a02d0107f83e41820b70580280081fa0f906082d41600a00207f83f41820b705a82c0141fb03e80eee00f004001c40dc06c03453819c06e03381780ae050027812a000f907a03a01ae0b803c53819c06e02f014009e017003df81fc08003f81b80bc05702080de500a8034010406e029003c001f20e806c02e00fa0750348156e00f007682000e206e0280134061fc0f707903981ac0b603f815e5c0ae037013c07c03001780ab041780b805b82bc1400408003041780b805b82bc1413605b01e40ae03e01c00dc04c0198003fc1820b80578280081f009803c81a00ae05501b80d40337c07e030417a08003e81d00d805cc105e81f407bfe0fd06082c015e0ad0500102f00f804001e40d005802a80dc06b6f0afa0db00f00732515f41740a201d008803c01cf683f7380e205e028013c08c0300178080018008ff07e83041780b805b82c0141fa0d806a834818809402a7f83f41820bc05802bc1400409b02d80fe07601d80e006e03500b78038010207d03cfe03e01e00e006082d415a0a905002000813004401c009004001900b0050018008002dc40a004d01680a404000e0046701b80bc050027811806002000700300114c06601f40d605c0278134063e80c105a82b415209401a7f83ac17c0b005782b411c02efc07802000fa07a03881b00d005c02800f00617c07e02000fa074036015408201d9482100aa04d01a8090018008002ff030010007f03b01b80bc04101f00e0060020,0x182117ae1765171c16dd166d1648162315e7159e153b14d7148013f613ad133c12be124d11dc115c111310af105910030fad0f8a0f330ec20e6b0e070d960d3f0cce0c5d0bfa0b960b400ae90a780a2109b10940091108ae083d07fe0798078206f80695063f05dc056b052f04a5041b03b7032d02c9027302100179010800970000) else (0x1fe0fd06082ec1600a002054021808c03801800a404c02400b0038010007e406a033018a084960380158071030013407803001278038015808003701800a004d01e00c0049c00ae030013c01f29042015409a035012002000b800b404001d008203801a80b405202000a70303901a80cc064e060e403901a80cc064e805b82c0152099044021c0517007802000e206b028013c09a030a703380e206b02f014009e04d0075f02c015e0a604701c40de04fff07703041600af055023805d40040010407803b01c00dc060020d4066032016808403701a80cc04401e00e00480153407e830417a07401c00d4048014ff07e83c01820a80500100063c80d40660314108055026f702ec1600af053023805dfa0ec06082c015a0a404280b3b01c00a9042818008203d01acb81c00ae038818009e03e0135c01fe0f007782000e206802800c2580b805802b01520a604401b009a03c01a80c005bc00a9053821c0c002eff070037c0c005f027cb81c00ae037018007c030014801f7715f414405a02100dc06a0330110078039d80e005e02c014808c03000b33810007103581a00a004f026811806000eec05e02b41520850167402d41600a904c8214051de0b6055829c10a026f406e03541920990428152e20ad05282140d003801800a4011fe0fd06082e016e0ad0504001fe0fa07b035c17c09f03f7e835418209d04c8216e20f804001e40d005802a810406bfe0d7060827c13208e8003fc1f40ee06b82dc13808503f4a015007103400e006e029003ff83b816e0af054823805ddc0be05782b414c08e0177f836817e0b704e0217541920b7050026410a018f005702000e2068028013c07c02f0136b82e014009904a02200317007802000e2068028013c05fe00ac04001c40d806802800f005a0240067f835c17c0a004f821e580ac038813407803501680a7c015008003881a00a004d01c00d405a0290044001fe0c105b82c0132040ac05401c40d004d01e00e006a02d0148023fc1fa0dd06a830417e0879602b00e204d01e00d406002d014c001fe0fa077035c17c07ec0040014009a04101c00d406002d01000380113405a010407603801b80d4048014fd07603a01ca0d506202900c98c0af0548258110087,0x19791923188c185017df1755171916b5162b15ec15a0153d14cc145b13f8139513241281121011ad11571101109e103b0fd70f660ec10e780e2f0dbe0d310cce0c440bfb0ba50b5c0b060a950a3f09db0992092108d80867080307ad0757070e06b8063b05e5058104f704ae044a03b3035c02d2027c020b01b4011d00ac00490000)))) else (if page < 22 then (if page < 20 then (0x12e07002b80e2060027810406e029ddc57d051016808404101e80e805a02200f5581ac07602d81600ae055027805bfc1dc0bb05782b411c02eb805002000ff07d03d81e00c004001f80e206802801040700300107c03c010007f03c81c40d0058028013c0700370186ee2be82cc14405a02100dc06602200f0073541920b805a8280132096d506482d41520a004c8063b81c00a9043818008203f01bdc01e008003881a009a02da002000fe04101c00dc06a02d0107003580c003700c805f601820b704c822010e018d7064829813208e043cd016807b01d80e006a0320120053fc1fa0c105c02c015a0a00207003441920ae03881800a003e0180098040008002d3821c052027ee05f02bc1520a604700bbf81e00e606702c015e0a604701fc0e204101f80bb580f205e02c015c08c03801b80800320140045f81fc0ef04001fc0ae04f02080defc0fe04001fc0dc057027810406fae0c9053025811c088043ca410c0570278098032008003c600b005702a810407003500c801f7715f414405a02100bc05a02b0110078039d00c105f82dc1520990440214050018a0030010007f02080ec07003501846015008502c015c07002000c805000f4e067016c0ae050027812808c00eddc57d051017c0ae04f02100e804401e00e5c02580f005602000e206c02800fc07803001780b401941070035013805502680f006a02000e80326c0b603f81d8070037017805800fb00c906303100f2071034fc02a00fe07903881a00b003801b80c0052007b405401d00d004101c00d406002d0148050011c00c9052026411808804281800a94e06701b80da050027813408c00e006ff83f41820b70568266be838014407203501980c806002100e804401cf004001c40d005002680c005a02000700230016808003a010407603801b80d4049700b00548290110037013801f0017e0b605702ac13c03edd857d051010807402200e6ec2d2828813a04201d008b0016c08002080ec07003701a809802dd00d8064831810a048022e4a2f3f402a414808802000dc050027003f402dc15a0a90440214051fa0ec06d02b415209e04280b25208602b813c04c016007002000f2e08003fc1c00c105e02c014006e0300100060029003f002b80e206f030013f8010a0600037403041520a404c8220051fe0ee06082bc11c037014809e000ff07e83d81ae0be05d027813808503f4a016c0ae05401a0070030014801e980cc03781b00b8050027813408e044,0x1c211bb01b231ab21a5c198318df185217fc17a6174316ec167b163215dc1593152214bf141b13ec139612f2125b11ea1179112310bf104e0fc10f440ed30e550de40d570ca50c1a0ba90b530abc0a2509b5093708ee085407ca074d06ea0694063b05e20565050f04f70487043103ce035d02ab0262023301dd017a00ef007e0000) else (if page < 21 then (0xd280a400b6808403e81e408804101a80a402800c002ff030010007f03b015c09e04101c00bc0414c06601f40b6050027813408800c94038016c0ae05401a00c002900ce4831815e096043809e500e005a02a01440840340180082038cc06002000fa05c028013408804101c00b4041e00c004001f40e2068028010407002d0105402180d004f02300e006e030014805800f880b50548264118088042ff03e01e00ce06603040d00600240102a010c06802300e006e030014805801c007c005a01f40f204101c00d40600240100052b815006e03400f807003001780a400ff80f0066021810007d03a01c40d0055027813407802600b003800ff80f004001f40e8071034015409a03c0186ee2be85f01f80a204001fc0fa074036017008402200f0073f01e00e406602c015a0a404601f40d804101e80b2a010c06802300e0060029013005801c007e006702140c000fff07703801820b005302380c002ef006001fc0f2071034013c08203801b80c0041ec0f207703a81d00e40630298145e00a804001c40d005002780e006002f014801f5c1920b705a826410a018e005a01f40c004101ef802a0100071034013c07003001780a4040008002e702000fe07103601a00bc050027811806000eb604301d808c03e01c00dc052016007002000ffc0f004001fc0ec071034017809e03e0185402100d004401c00d406002900a0030010005afa0e005101a80cc064030010807403701a80cc04401ca703380dc05b028013c09a04600778038015808003701800a004d02080d406002d0127803801500790348182d8150076034010407003701780a402c008f005402000e206802680e006002d0148017f818008003f81d80dc05e02080e006e0300107e835415a0a004e82641193405a00fc07803801b80d404801700a7e83801600aa05202300c002cd106481c00c1e80bc05a82a413208501a7f835c15e0a004f82675c1920b805b8280132094a603300d605c027813405b6e0af05382180d004601c00c0052016007001fe01e008003f81e40e206802c015c09e0380185c02dc14009904a02200ae017003f402e016e0b505802bc152088042cd816c07601f00e006e02900c801ff41d80b505802b410a02cff07e830416e0b50207f0380102079038e082dc152099044021c0f2071034ca415c07102780f805e026d5064830416a09900c4001fe0c105e02e015e0a0ac05401b00d003c01c00b405200c0040017b81820b7057821c05de80ec07403941880a494838019c0cc03000c004000e00400178015c0a803881a00c004f02080e006e008,0x1d701d4d1cc31c391bc81b571b0e1a9019f9196f18e5188f1812178816fe168115a9151f145e13ba133012f4128411ed117d10e6109010470fa30f0c0e750deb0d540ca00c2f0b8b0b420ab80a2e0997094108c30860083107db0792073c06e5064e05b7054704d70466041003c7038b031b02c4027b0224019a01510108008a0000) else (0x3e41b00b7050026411008700c4001f20e806a832416a09903c7c83dc1d40e406b828a000ff07c83d01d00d806b81e32415f414409c01d008b0010007f02781340820380178080018008e805a82c01520a604400a3a016e0b505802bc1520a40445041920c605782a013008703400e0060029010006400b8008003f813c09a04101c00c005e0200060023c81740b605980cba81740ac05580aa9410a035012d3821c05c027bf02080ffe41ea07d03ac001f20e806c030416e0b005382800f0040f006001fc0e206c028010407002f0105000fe07d038810406e0350104001820be05a82b41520a080030416a0ad0548280081fe0f906082f81520a00205481a407202d01580a6042d5064829012808c042f2832415a0a905300a3901680a80528210049cc0b6054029c10c026e605b02b814e08601363029812c08e044021ed013809804a8210029a80b404e026012a014d605b027812e08600b6b02d813c09804b805bc81b40d6069814bc81b40d4069814a6c0b603f81d808203801b80a40320079402a00d003801800a402e008003f003601ae0c003c8167a01c00d106482a414808703881800a004101800a0040008002f283601aa0c906302a40912808c032418c0af054026010e06801c00c005202000c802000b1804c025c10e0380100064028008ddc57d05101f40b404202080f407402200f6002000fe05002781040700300178080018008e006b832411c088043818006c029013d402180d004602080dc052019007001e640f2059b803c00f207103601a00a0041f004001c40d005002780bc04000c0045c01e007d03c81c40d004d014dc01e007d03c81c40d004d0187e83801820bd03000b2fc0fe04001fc0f407602780fa580ac03e81340820300168092ec16a0b005782b414808c01653019805f02d814009a04a0220032980cc036016c0a004d02200b4019c0c0f207703501980c8037b405601d00d804d01e00e006a02d01480900292c054829410a07102680f006002d9b02fc16c07602080e006e02600b5e410c04f02300dc052016004001fc010007103701b00a00300100038018008a0030010007d02080ec070037,0x1892182f17cb1782171e16d2164815f2158f14dd1446140a13ce139f1370134e131f1294121711b3115c110510af1058100f0fc60f7d0f340eeb0ea20e590e100dc70d7e0d420d060c880c170bce0b030aad09e1097008e3084c07cf0752073006cc064f05eb0587053e04da0476041303a2033102d8024101d0015f00ee00640000))) else (if page < 24 then (if page < 23 then (0x6002d00fa07902080e006a030012006400ba808403a01700ae055022009002800c0040017e41920c104c8250031fa0f907403541820b804c81e23009803c81600ae03700c8053c010807103701a00a004d02200b40520140040016000e206c034014009e0300178080018008f907b03a01b00b803e81e00eb7c07e02000fa06c02f81700b603cbe03f010007d03a015409a03c016de01f007d03c81c40d005802a80dff41d40e607203701b00d706a831014405494046015009803400e0060029010006402c008002c6013005801b80800320140047f83e41d00d706082640f1f20e906482d814e0860134a01f20b904c81a00600290130022e00f003c81c40dc0680280106800c003e810407c0300148067601ae0a004c825011003700b801ec915f40f205902bd0018008002080ec0700300106ee05600b3a01820b505482140511804c01600aa04101a8064011d00c105b82c015208804380a3a01c00c1052026411006001474030416a0ad0548220051648afa0d506482e014008500c5c02d814009e04c825011008500c6202d415a0940440216fc17009f04c8250110018cc03881700a004d02200c005a0200070022000c105a82b4132040e0043018000dd00c705c02c01520870146c02e014009904400dc02e007e905b02a014e0860137803000fe07103401400820380178082ec16a0af056829011802c8003e41e80d806b82dc16a078d406602100e806c02e01600aa04d012005000b1805a825410a038010006402c0088c02600f205501c0080032008002fc83241820a905302200f20418c815409a03501480500100058003f01f20e807203601a80b805a01e00e9d00c405682a41320970440214051f80f004001f40f2071034015409a03c0187c03c00fa07903881a00ae04d01c00d40617007802000e206802780be980dd06601b00b605002781340197807c01e40ec07102a80e006a0198003fc1f20f306c03541520788c03e41b20c9060026007001900b0023b81d80eb06f836c155e00c003f81c40d004f02080e006e020c705b02a014e0860134a40e204d01800b404000e00450018007d038810407002d01046013005702a80e00400190040016000f907a03a01b00c005a02a013007801c5602a00d806802080d405a0290060023dc1ce0c904b0238110087,0x1a4f19c5192e18e51882181e177a16f0168d161c15ab153a14b0140b13a7135112fb128a122611c21152111310af108a10410fdd0f7a0f170ec10e5b0deb0da20d4c0cc20c780c490bf30b900b470aca0a740a10097909080897083407d0074506d5064b05c1056a04f90488042403a6035d02e00297023301cf015e00d300560000) else (0x35817e09804b80dc02dd80dd06d02c015a0a404f024811802cda06082f415a09e0496c02fc1700b705802a41440a004c8248050018ad014e094033815008603701a00bc05002780e00600290057e836817a0ad04f024ba819c0cc065813c09bd00b805b82d41600a90510248110028e805c02d41600a90510214051d00b805782a414409204380a2b4032418e04f023802b7715f41b40a204f027012405a011007803801200556806302dc15e099044002800dd40ae055828807602fff07e83ec13c09c0495680a782a008803801b80c005202400a0030014008ad012805402940d003801b80c005200aad0119063821809e037018809803200ada067033019604f026d6801480280135a003200a004fe83681820bd04f024b681820bf0578270125b40c105f82dc138092ad00840050012b40218014006af8092009002ba01700b005482981480a20497f83681820bf04e024bfc1fa0da06082e01600a004e0248081d40ba05702ac0554409204302136817409e04e024a680b403a010407603801b80d4029b00d505b82a41440a004c82480311802c010406e01900b00500110007c83d81e80c905b82640f140060010407603801b80d40600209602b00fa07101e00b40480219682a007003501680a404c0089602d41520a503e8134078030016df01f808003e81e40d805c02080d70417e03fa0030017e08002080e0060020fd07c83a01b00d705c02dc0f1600aa04d01c00d405202000c8058028008002fe83e41ec0e806c02e00f10007e83e41d00d805a82640f12d028013406002d01000380110007c83d01d00d806b82e016f2e05701fc09e04101780a401c007f006602000e206e03601700a004d022003ee00f003f81f40e206c02780c2680b403e815407803801a8090033e00ac05402000e206c02800e006002f01680a40480200060022520f004001c40dc06c02800c25a0f005402000e206c02800e006002f014809004000c0044b418008003e810407002d0106602100d805c028013408802400a002000b4009602b010004101d80e006002d01200800197007802000e206e028013405b5808403601100780300168090028008002ff83f41f20ea07403901b00b805101e3e41d00b505682a4110028,0x1986193d18c0187717e0171f16d6168d161015ad154a14fe145713f113a8135f12b8123811b8116f113d110b10c2107910300ffe0fcc0f9a0f370eee0e710e350e060dca0d590ce90c850c210bb00b4c0ae80a770a0609e40980091d0887083107cd076907050694060a05a60535046a0406034702e3025901c1015d00d300560000)) else (if page < 25 then (0x7c83dc1c00b703f0183441920a9053821c0c00410180098040008ad00a905380bc04e00af906883241820be05c02b00dc06002000c0049bb8afa14c06602880d8050026811008403d01a80b404401e00e0032000e006082e015e0a003f0180081f20e8070034415207103000c77704b015807d02680d4060024b2457d08c02600f20580208050011bb82580fd06082f415807102680d40532807e83e41c00a805001e40e2068030010006a008e8068830416e0ad0548288124028b803fc1fa0f00700280100071034018009e04d0207e03e01e00e003c81c40d006002b81340700350187f83f41f20e806a83241700788003fc1fa0f606d835c15e07eff07e83441820a904c810005d2d053821808c03700b0038010007fd07c03441920b5054828813209203c8063541920a4046021402b1907e83c01600ad0520230100071034013408203801800b004150086034011807003701800a403200e003dc410804401a80a403200c00400177715f42980cc05101b00a004d022010807402d011007803800cf807802000fa07903881b00d005802800d4060019ddc57d0510168084033015808803c01cddc57d06a02d014408403a01600aa04d02100e006a0240110078038014006002000bbb8afa0a203e816808403d016808803c01ce805c02dc1600a904401a404f4a0a204a824810df20e806082a414808801456808c02600b005702a80e00400190055401a00a003801800a4040017006002000f1804c016008203500c802000b5a015006802b813c07003701800a4014004ddc57d051016808403f015808803c01ca682100880350148064018008002c601f00d1064821c0f0037018806400b1806b83441920a604380e004001900a0022000d106082e008003f8c026006e0350100064028008003ff83f41a20c105f02b4081f00a803e81e40e205801a80a400bfa0f906082b4132040f406282f016e0b504280d2000f907683a81d00d806b82e0144078f005702000e204f02680f806002f01680aa000fd07603ac15a0a4051027412a07c0167e83e019209904381e6800fd05e82b410004101c00c00414008003f41f20ec06e02d410007c02080e0060020ad012805401a006e02d01480640151804c016008203500c8050011c00a203001080440060024b817e0ae038813c06e02f003f402e016a0b00548298144092042df01f80bd04001f40e805502680b75819c07603701780b0057027811807001900b0050011fa0f907a83a81cc0a2ba057d051008803c01ce807002d41600a904402140c00360174001fe0fa07b02dc15e07e037ff83f41dc0de06b82dc15e07e9402a00d003701800a4048008,0x1e3b1df21d681d1c1c851baa1b391ad61a7019fd197d18d8186817c3171f16bc165815f5158414fa14b113e5135b12ea121c117810f80fe90f5c0ef90ebd0e670de70d5d0cf90c6c0bec0b7b0afd0a720a2809b7096108f108a8085207d4074a06bf06760605056004ed0489043303cf035f02ee023d01f401a8012b00c700640000) else (0x6ee2b403c01c00ac05401e40e206002b813c06e00a0027c83441920b60300060011f20d106482e01480600146883241700a403c81a40c14e06701fc0e205b028013c09a00efd07c83b81d00e407003601ae0d1057829013208503f01e00c002cff07903bc1c80af0517c83441920b905b02d01320600250090010007a605001a20c905202000c005c025011008203801800b29c0ce03f81c40b6050027812801d0007e83e81ec0d106482ec16c0a404f01f80cc064030016808203801a80b005202600b0038011f20d106482e416c0b404c82000c002500a002000fe00e006002d810007103301900c005a028013c09a03801a80c004c0160070023501a20c905a029010006603201800b604402080e807003701800b0029e00a804001c40dc06802800e006e029003f8033010007103581700a004f0268128088030ddc57d060028810005a028013408404101d00e006e035018008803c00e0046ee2be85001800a2040016808404101d00e006e035018008be41a20c905c82d813206002b80d4010007d106482d80c0018004001a000ff07e83e41ee0e806a83441880af05682ac14409904b021c0f80648003fc1fa0f907b83541a20bc05782b41560a204c825810e07cff07b82c015e0a6050027c12c08e01778038019c0c005a02a013807d03881980c806002b814009a04601c00dc0480140060023a40e20690247403441920b805482000fa06002200a0030006f907403441920a904c821c050018fd07c83a01aa0c104c81e2d010804402080ec06e0350120050018008002df81fc0e003881800bc057027810406fe40d6069816c0afbb8afa0a202e815409a04201d008803dfe0f706882bc14c07f0177e83e01c00c904c821c0c1fa0e006882d40e206d030013404b4c07e83441920b5030017008802500653019807d03881540a004d0220032e20c50420134048014006002000b7007c83441920b80340180080030b803c00fe071034013c083fa0dd06a82e813c09c0494f015c0a004f02080dc06001f00b0030011a20c903001278016e0b0057829811c07e03881bc0c004fe005f82dc15e07e0305c01e007d03881a009a041014dc01e00e807003601ae0b803c01c40d00600278134082029a003e41ee0e006b83000e206002080e0060020a003f81c00c005b01c40c004101c00c0041f20e005c02800e206d0300134081c00b505802140f8071036818009a02cff07c83dc1c006000b801e520f0070037c19c07103401800a004d023011406000e006eee054829410a0710280134082035018008001c008,0x1d2f1c7b1c251bcf1b791b081a3019e71950189e182d16f916551556147113e71350125b119a111010ba0fd40f080e8b0d720d430cac0c3c0be60b4f0ad10a950a1509bf096908f9087b080a0799072806d1067b05f105c2053804ef048b03cc033402a9023901bc016600a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1654 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (9012+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9012 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9012 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9012 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9012 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9012 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9012 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9012 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9012 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9012 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9012 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9012 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9012 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9012 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9012 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9012 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9012 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9012 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9012 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9012 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9012 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9012 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9012 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9012 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9012 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9012 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 54, refAt (1600+i.val) < 9012 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 1654) : refAt (i) < 9012 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_13 : i < 832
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
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases hp13_19 : i < 1216
    · by_cases hp13_16 : i < 1024
      · by_cases hp13_14 : i < 896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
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
    · by_cases hp19_22 : i < 1408
      · by_cases hp19_20 : i < 1280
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9012, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1654) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9012, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1654
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc105e78307c0ae2057302b38077c01ca09ef05328155201cb054302a28151c0a96055b02a681b8411f206ed05e781574045e0560805ec184c0a8a054702a58156c0a9a06e1047c81bb40a8600c305ec8153c0aae05490308815741456037f007281594154600bd02aa8283419d60c5b02b0815b40ae2057302b38077c045f01b7010d82cb201cb061302a7815240a9a054702128096c196e0bc0805ec184c0a8a054702a58156c0a9a06e1047c81bb40a8600c305ec8153c0a92037f02d08155c0c22055d0515818540bfe0601005e8039416760c1503b8815d40ac6022f012c81094196d0259860f83192045f0613059d8153c0a920c970515832ec03b20cb7065c8307c0acd00e583098155c017a05490551815140a8e054b02ad815340dc208f903768150c01860bd902a780dfc0b420bcb0308815741456060302ff818040ad6083905a3815840442025b00728076419ca05ef057380b7c168a091d05a982d040ac601e101178094404b207c7035c803fc0795025b83098153c0a92037f06738088e0bde0b7a8072c184c0a8a054702a58156c0a9a06e1047c81bb40a8600c305ec8153c0a92037f030082f2c0ad6083905a381584154605a102ab818440aba0a2b030a803940ace0a9b013282daa01cb061302a28151c0a96055b02a681b8411f206ed02a18030c17b2054f02a480dfc0c020bcb02b5820e4168e056101108155c19d6057f02b7802f40b42061102ae828ac0c2a060302ff8169401ca02d305a28247405b203e701f182d040ac60b2103b282d4c0c9e07bc8072c08840c260557005e82a8c0a9e037f0308815740c1e055f0515818540c0605ff02d2818040bde02b303fe80c74083e0ac9038d827d411520569012f8096c04ca0c6700fd827ac03ba039c8061c184c0aae054902a28151c0a96055b02a681b8411f206ed02a18183c0abe0a2b030a817fc0bf606010662815ac10720ce902b282a8c01ca00c3005781a34043e037301bf815540a9e0a39011080874044605cb02b0824e40ace09b5061d8102c07a2093101f8810440ad20563016b80fdc178e04a1049680fec04bb0be3024c4087e0c26056502a6815140a96055b02b5820e40c1e055f02c68155c0c22055d0515818540c0605a502ac817340c9e021502aa80ddc0a9e0a3904618081403f609eb03238321a042b061302b2818540ab2064f0515817340d1a055700618325c0c22055d03708183c0bfe05fd02d280884043e021502b08102c0f6a0ae701a080e2c0f62031305a98162c03c200eb03e382464025a01cd012e402be0c26056502ab8030c1546054d02a28152c0ab6056b041c8183c0abe058d064b8151c0a860bcb0308815740dc20a2b030a8180c0bfe05a503008007419760a3900ea80744039a01d901bf80ddc0ab2055502e6802bc04a2022901178158c080e025d00988083c12d2096f03718098c0b6209a705de80ba40566031b05ac8016419a5026384d0816ac0b4e0cca812ec15640b9a054502a38152c0ab6054d0370823e40dda054305e5815740abe08530664816ac028209a10371825bc12d201e50109805cc02ea05dd05f58266c199900af82ac817340abe058d02ab8151c0a8a054305e58152c0ab6054d03708097c04ba026301328214c12d20cc902d580504134206e304b78024c0452025700bb8160c0b0a00ae812bc17a40bbe05e1039f4093e0b1a013b04e0400760c260565006182a8c0a9a054502a58156c0ad6083902a38150c1796061102ae8183c0abe06e10515818540bf605a503008093c04be0257013280aac06fe037702ac815540b9a064f055082d74193a085303238246c13d601e300f6815a41992056702a98154412a605b903418264c15c60a2704ec8158c00b2001d016140aae1252054e8127c184c0aca00c30551815340a8a054b02ad815ac1072060f02af8151c145606150301817ec0c02024f0126808bc045a0231032780aac112e0a1302b1815640ace092d01bf8256c12fe054f03ba802340b86055300f58304c131e070981cf826120b87060303008226c05830c6105ea403960c2605490674815941546054d02a28152c0ab60cc502b5820e40aae054702a182f2c0dc208f90308815740c1e055f0515818540c06060105a38158419d60555005e8088401ca05ef015983394058205cb02e182dac049a056703278284c0e360559032c81d940aa6039b01d08304c16a6008f04854170e009a0a2b02e5833940c260555005e815340a8a054b02ad815ac1072061102ae8183c0abe061503018180404be0257012d8099410d60775043d82014153a055102b48159c073a09df02ac40e760c26055102aa802f40a8e054502a182f2c0c22055d02a58156c0a9a060f02af828ac0c2a060302fe816940c9e0bbd055082d7412d201e300f380ca412a60c1d004f8170c147d02c18309833a40aca054d02a28152c0ab60cc502b5820e401ca05ef067281b8411f2060102a38150c17960b4702b08155c19d605550110802f40a920aa303078157c0b1a056f030881574145606150301817fc0b4a054f04d280c5c063a03e7020f80b54166e0ac901618158c0582071b0454809940e1209eb009e81544073a05cd05508191c03c601dd02b38264c12aa05b9066940e760c260a2b0308815740aca0ce5030a818040e3609eb02a88183c0abe058d02b78325c0c0605fd02ac829a40fae0c6701ce829840acd071b832780aac142608b302ac40b0e0b1a056f009d808bc0e12024e8072c184c0a9a054502a58156c198a056b041c81b8411f2060102a38150c17960b4702b0833a40aca0557067581554044200bd02a482a8c0c1e055f02c6815bc0c22055d05158180c0bfe02d305a28247405b203e701f1816d4058605630421804ec045e0a8502a780c64164207d9002c82d4c0e3607150544827ec01ca00fb807d823fa150b056f00ea82a14049d0ceb8309815340a8a054b02ad820e40a9205470370823e40dda054303078157c1456061502ff817f40c0202b101698247407c6056305a1829ac19d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64f0300808bc0ada025b02aa8098c0a920aa305e581694168e05610672822a404be02650090807ec03c609528131c0b7c16a606b50075804b41511025b8309815140a8e054b02ad815340dc208f903768150c01860bd902a78155c0a9203770675408be0a920aa302ac815140a8e054b02ad815340dc208f903768150c17b2054f02d08167c0aba) (ReplayFast.packedGroup 1 0xace0b3e05a102a28151c0a96055b02a6823e40dda054305ec8153c017a055902ab802fc0c2a))))
def a0 : List (Nat × Nat) := [(14,0x3e01a20c905c82640e806803000dc010007), (87,0x1f00d106482e416c09903a0180010007), (94,0x1a20c906082d80c0018), (97,0x1a20c905b0180030008), (114,0x3801a80cc04201f40f206c0300160048014), (125,0x1bb8afa0a202d010807a03a01a80b404401e), (266,0x7c03441920c005c82d813208503a818006a00e), (271,0x1f00d106483001720b604c81d40c0007), (273,0x3e41920c1052826410a018), (279,0xf807003301920c005002100f207103000e0030009), (295,0xa703380b6057028013c094007), (299,0x5e40ec074039817c0b6032), (300,0x3e01e00e0064826410e07903881a00c005702680e006a030), (301,0x68832416c0b503c8180030004), (302,0x2000ff07e83d81bc0be04f027012407e), (305,0x6ee06002a414a08504001c409a04101c00d4060020), (341,0x12807002a00e206803000e006e007), (345,0xddc0f807003441980c905c02d80f20710300134030009), (352,0x4001fe0fd07b035c1820bd057827812407e), (353,0xf803c81d00d005802b813c0700370130058010007), (737,0x8003fc1fa0f606b83441820af04f02480fc040), (900,0x8003fc1fa0f606b830417c0bd05d027810a07e), (909,0xf007002e015e0a004081e40e2060), (1346,0x1f007903b01d00e205802781180700370148058010007)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54502a38152c0ab6054d0370823e40dda061102ae8150c0c1e055f0515818540c0605ff030082a8c001e040d005f80dbc15fe064902e58075405aa0bc105e680b24058e02bf049080ac40d1a02af02b1815840aaa013b00668030c01920559064f81d940ee6021f81d68154a0193061303078157c0a8a054702a58156c0a9a06e1047c81bb40a860bcd009d828ac03aa06150327803240aa60773058d403260c26061503278183c0abe054502a38152c0ab6054d0370823e40dda054305e6804ec17820a570515807540b96060302fd81694144200c9064e8325403f900d581dd825920193061303078157c0a8e0a2b0301817ec0b4a026501098094c08b2022b02b480eec093e0be304b28215c129201708061c15140a8e054b02ad815340dc208f903768150c179a01d502e58159c03be08970323806dc14be028903b982eb402060553045c81562001f061302a482a8c017a054502a38152c0ab6054d0370823e40dda05430515817fc0c0200c901f3819240186000f02b082484056a0bbb05e082f3c0aaa0c1f06158159a001f00c30114817fc017a0601030981524019203e70324815140a8e054b02ad815340dc208f90376818440aba0543006a82f04179e0761060f8161c026a000f01b08159c14fa0554806ac0b4c045200c3006a8184c0c2a064f0515817340bfe00bd030081524019203e703248075c043e0aa303078157c0c0605fb02d28262c0562068d0527815540cf2055300d88015412ca01e9064940b4e045200c3006a8184c0c2a064f0515817340bfe00bd030081524019203e703248075c1546054d03078157c0a8e05fb02d2819c40f6e056305e08287c0562056902aa806c4049b01eb00f68249c0aa500c38114817fc017a0601030981524019203e70324828ac03ae0aa302a68183c0abe0547030a816940a9e00c305dd82f040ac202b102f78155410a2098d00d8408a60bfe00bd03008184c0a9200c901f381924145601d7064b818440aba054d02a3818540c0605a502ac823dc06ce03b104f2824440cb2076505e081d140ace09210346817bc115a0561052f8171c0b96055303ad8153a019300bd030981524192e061102ae828ac0c2a060302ff816940c0200c902aa80d8404be022f00ea808a411ee0559048881964141a08d103a280e5c0ac20b1f02b3408be0a9a05470301817fc17e2054e8114c087c0c2600c902aa817fc145600bd02a480d8404be0229030a8193c1546054d02a3816940c0200d500ea82d7404ca02050126808bc17820761060f8102c056705670130c086c0ac1022f805e8184c0a92036102ff817f40c0202b1016980f8c14d6084103af8019a045300bd03098152406c2054502a38152c0ab6054d0370823e40dda054303078157c145606150301817fc0bf6060100f4807ac03da056902a981fc4124e03bb04b282f04179a054f051c8015414ae0a4d01588035400d20563050e826420193021f030981524154600bd02a28151c0a96055b02a681b8411f206ed02a18183c0abe0a2b030a8180c0bf606010117815640b9a064f0064808a403d201eb00f6815a40aa607f1049380eec12ca0bc105e68153c147200550490819e404b3022102b0408a60c26022f02ac80324145605cd02a482a8c017a054d030a817fc0b4a060101148075403620b5d012c81584040a05630205824840d7e06710539408a6145605cd005e8184c0a92061102ae815340a8e06150301817fc0b4a054f04b58212c178202df0114408be017a061302a4818440aba054d02a3828ac0c2a05ff02d280d9c0eb20563012f808bc0c9e00c9013080964147201d506728284418d20bc10114c0ba40451025980648184c0a920aa3005e818440aba054d02a3828ac0c2a05a503008096403620bc104908158204c30613005e815240bfe075902b18087c0c22055d03078157c1456061502fd8169403d201eb00f6815a40aa6092702a7828e412260b1d02a8826b40acd022f82ff8184c145600bd02a480d9c04be075902b1818440aba060f02af818540c0605fb0300808bc03d201eb00f6815a40aa6092701d88153c1472076500668319204bf05c702e58154c04b706ab02a7408be0c2600bd02a4817fc0eb2056301b38325c0c22055d0515818540c1e06030300808bc019a01d5058e829a40ace025181d881d92045f00bd03098152406ce054d02a38180c0bfe054f04b58212c18d20bc101748271c01fd021f805e8184c0a92054502a38152c0ab6054d0370823e40dda061102ae8150c0c1e055f0515818540c0605ff02d2818040b420bd902a780dac01860bc1010f80c64062e0bf10355826540bde02e902aa8154c05b201eb01aa808a401fe05588114c1b8416a6064f051d403fe0c2606e105a9818440aba0a2b030a8180c0b4a060101e581d94078e00ff02b380a9c12ed021f830981804017a054902a3815340a8a054b02ad81b8411f206ed02a182f640a9e00c305e0824840ac20bcd02be815fc06d605950551818440aba060f02af828ac0c2a060302ff817f40b4a01d701f280f9c14d602d305fc815540bde068d04288154c03d601b102ac80f2c0eca03c702b380a9c115a0a6080d8c193c125e0b5c8061c0dac0c0605ff030081d8407ce096a805ec184c0a8a054702a58156c0a9a06e1047c81bb40a8600c305ec802fc017a0564805fc184c0a9e054902a68151c0c0605ff030081034084a0385016980c5c196e0c44805ec184c017a0559030a8193c0aae00bf02a482a8c0a8a054702a58156c0a9a06e1047c81bb40a8600c305ec8153c0b42059f02cc82f2c0d9a061102ae8183c0abe0a2b02ff817f40b4a06010117815b41316057f02be8096c0aaa099d013180acc0f6a021f02b0806c4041e025f04b48093404a201d100e6808a412de06e304d08267c01da09ba80d8c15640c9e00bf02a3815140a860bcb02ae8152c0ab6054d03708048419920953007680504036201e304d0805440dc6026101088093404a2096900e880734151902b385158184c0dc2061102ae80acc0185) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5cb02b28012c0ee60a59064e810940ad200c9822782e8a0187061303078157c0a8a054702a58156c0a9a06e1047c81bb40a86060102a48003c0aca00bd02ff8103415fe0bcd01b780b54058e0563009d80b24145600bf02e5818440aba06150301816940ab20c8903b282354075a035702b48154c174601e903b98217c0401000f805e8184c0a92) (ReplayFast.packedGroup 1 0xafe054601c3040e4094e06de040d0301817ec089e03bb024f82edc174603350314808a608660cde8066c15140a8e054b02ad815340dc208f903768150c179a))))
def a1 : List (Nat × Nat) := [(7,0xd106481e40c0018), (94,0xd106482d80c0018), (95,0x1f20d10648180050018), (97,0x1fa0d10648180080018), (100,0x7f83f41f20e806c02e016e078), (102,0x7e83c01c00d806482e016e08603c01c40d0060027811808203801780a402c00e), (106,0xff05b82c015e0a604701c40de04f), (127,0x6883241820be05c02b00dc06002000d4060024), (216,0x7c03c01c007903881b80d005802a8140082035), (271,0x1c00c105f82dc0c002e), (276,0x7f83f41f20f5077839015e0a2), (279,0x7403801a20b805b82d40c0028), (294,0xff07002dc15208e03881bc0c004f), (296,0x7f83f41820b805b82c0140040), (297,0x7f83f41f20d106482dc15e0a605102640f002e), (300,0x1c00d403c81d40c0035), (301,0x7403801700b705782200c0028), (303,0x7403801700b704401c40c0031), (304,0x1c00d403e81e40ea060), (345,0x1f80e006a01e40ea060), (351,0xf006701fc0e206e034015c0a004f023010406000e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ff016f81ed40f3a098b000780d5406c20a2b0308815740ace01df02a1815140a8e054b02ad815340dc208f9037682f5c17960615010780a240406020b014580fec06d6040b82038159407020ce68203c033c112e021d013b809f4013e01b302ec81e3411fd03fb81328099c05be060f03098295c131605ed005f815840ace000f064b815140a8e054b02ad815340dc208f90376818440aba054302af828ac0c2a060302ff817f401de010302ac824fc10ba06270567826541886055702b2820240f0601ab05f582ac204cf05ff03098003c017e056101aa80d841456061102ae8159c03be054302a28151c0a96055b02a681b8411f206ed05eb82f2c0c1e055f02d282f3c0b0e026702b281024072e021101c580fde05c200e703c980a2c11fd03978309818440aba0a2b030a8191c054a055901c08327a071704250309818440aba054302a28151c0a96055b02a681b8411f206ed05e78161c1782000f05eb8325c1456060302ff8083c06d60381062182ce40715036b82ac81714054a06a88133c184c0c22055d02a1815140a8e054b02ad815340dc208f9037682f3c0b0e05ff0007802fc0ac2035501b0828ac0ace01df05eb82f2c0c1e055f030a81694019e0897054d8083c05120211017081e4c051608ff00738203c04ce05d7034181562051705b302e0804040fbd026783098159c0c2a061102ae80d8414560a9b01448225c0a8e054d05e08077c0c1e055f02d28203c04ce05d702b480dac0516055301818247a05c3014100d9805420517061302b3818540c22055d01b0828ac15360265010e8225c001e00cf0301817fc05160563032b81e4205170acf02ff81d5c001e061303078157c0c22055d02a1815140a8e054b02ad815340dc208f9037682f3c0b0e0a2b02b38077c0c2a089701b082f5c0b4a036b02a982dcc0b8a0a9b010580874019e0bc102b7802fc0ac203550301817f40bf6040301ec8278c0eda0397021280f94163a028b03128111c05c2085d01cc82fec07e30ac5043240b860c060601018980b841056065881b5c184c0ace061503088157406c20a2b054d8080c112e000f00678151c0a9a0bc102ff802fc0ac2035500ef8150c0a8a054b02ad81b8411f206ed05eb8180c0bf605a5017c80ed406d60c4f058e806ac0ac603d9061981714072e028b01cec10b406730321019c40e5e0c26061102ae8150c0a8a054702a58156c0a9a06e1047c81bb4179e0587000782f5c192e060302ff80c6c0717069d01708328206d705ff030082c9c15a903618309802fc0ac20a2b0308815740ace01df02a1815140a8e054b02ad815340dc208f903768003c17ae0c9703078157c0c2a060302ff817ec0b4a05a302e68171c0b9605c9016a815640aa6054f02a88159411ee00cf044b80874076a035501b082f0405f2096504668080c04ca0c3303c88158a06c305ff03098003c017e056105158172c0a9e05c902a880d540b8e0553064b8180c0b9a05a5030a80b5411ee05fb02ac80ed41112056702b28225c0b46054302a28151c0a96055b02a681b8411f206ed05eb8183c0abe05fd02f68262c05be03d103ad81ed40aae07a106178158c05160403034e8265c17b9035582a5815140ab6054d00018002c0f6208388145c184c0ac6055102ac8159c0c22055d02a68151c0c2a060302fe8180407c20423020f823c410b6041b020c82fec0cb20313042e402fe145606130308815740ace01df02a1815140a8e054b02ad815340dc208f903768003c17ae0c97030a80024036e0225005f8168c0b9a05cb02ac8153c05aa056500d48225c051502d58309828ac0b96054f0212831ca051700cf0301816940c020809047b80a2c04aa027700148040c06fe0658805fc184c0ace0225030881574036e0a2b00ef8003c0c2a05a5016a807ec14be02890132803bc02060101013f802fc0f0a0564805fc183c0c26054d02a28152c0ab605a50308828ac0aba061500ef80b5403f60211016b820e414ae05ed060a806dc001e000902a38150c1796055f0370802fc0ad208db01a0c15640c06060102da800440ef601c702ab81e3c06d202d985d580f2a017f061302ac8003c0c06060102518196401a200be816bc161c026a0ca2816ac184c0c22055d00db8003c00120a2b00ef8150c0a8a054702a58156c0a9a06e1047c81bb417ae06150301817fc0b4a0601044b80a84054e02a502b2815a40ab208d502ab802ec017e056f02f683054026a0b8b0022800e405a7054f0164c1094188500bf8309818040c060559046a8155c0a86054502a38152c0ab6054d0370823e40dda000f05eb818440aba060f02af828ac0c2a05a505e082f3414ae0013005f80e0c0702054f053380aac00de015b0102800b40402059b0061c059402a100bf8309818040c060559046a8155c0c1e055f05158327c078e08b30104802f6182605528007c325c0c26054502a38152c0ab6054d0370823e40dda061102ae8150c0c1e055f0515818540c0605ff030081524017a000f02b281034017e036f057f819240b9602d505e082f340be202c7049080ac40ac6056102aa804ec0186056701128033410be02c9052f80a84054a0569046a81562059306130007815940c1e0c97005e81524081a036f0300817fc15fe054702a682f040c9205f1016a80b1c124202b102af815140a96055b0370823e40dda054305e68158c027600c302aa815840ace02250066810840bde061102ae818540c0605fd007e8040c057f085d02a8403360d3a08ef03118187408a6044502384030e0c26060f02af815140a8e054b02ad815340dc208f903768150c0c020549000781594017a05ff020682bfc179a036f016a80b1c0ac6013b05e0819240be20c9705158030c1976069d05d1803160c6608ee8061c184c001e0565005f815240bfe00bd0300810340c92054702a682bfc178202b102aa8030c018a060f02af815140a96055b0370823e40dda054305e680dbc05aa02c702b1804ec14ae02c905158172c0c2a05a500668154c1442025302b4807a4057d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x54502a38152c0ab6054d0370823e40dda000f05eb82f2c0c1e055f030a817fc0b4a060101aa80a2c04ce058b007e81e4c05c2036b047f80e2c0aca00cf044b80874101e05d9004f814fc1129038b8309828ac001e020f01b5817fc06aa042502048310c05be038a81cbc184c0c22055d0515818541536039702b24099e0bfa02670309802fc0ac2) (ReplayFast.packedGroup 1 0xe2e16a60c71007e801040d32036b041c830540f6a0755062c80a2c0815026783098159c06c203970105808440512020f005f815841456061102ae8077c0a86))))
def a2 : List (Nat × Nat) := [(7,0x6883240c0018), (94,0x12e07002fc15c071030013c06e007), (95,0x3f01a20c903401800aa035), (97,0x2980cc03781b00b8050027813408e00c), (98,0x1ee0d6067031c10c046), (102,0xfc07c83a01b00d606a03381920c405c02dc16808603c01d0090046), (307,0xfc068832415a0a9034018006a028), (325,0x5c40fa04d01a8074032014), (351,0xfc07803901c00cc05e02c014808c03e818009a02c), (356,0x3e41920c10548290110028), (361,0x7c83801920c105202200c0028), (362,0xf906883240c0031), (363,0xa603300fa07102a814009a005), (364,0x3041780b8058028008003f), (368,0x14c06601f40d805b028013c09a00c), (412,0x7703ac17c0b005782b414c08e), (416,0x17107c83801a20bc03f818009e04000f806401c007), (426,0x1c00d506482b415208803000d4032015), (432,0x3f01a20c9034018006a031), (437,0x2800e006001f40e206001e00d4060019), (453,0x37715f42f81710a004d025811807e03c01c00d506883241580a9051023011007d03881b00c004d02100d40600280110064024008), (459,0xb803441920a903e81a00c0030), (462,0x7f83ac17c0b005782b414c08e), (504,0x3d01b60d806a831016809c04c02100a8014), (507,0x37715f42e214c06602880fa06c028013c09a04201e80d406002200c8050018008), (515,0x37715f42f813408c03f01e00e005a028813007d03c81b009a04201e00d404401c00c8050010007)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61302b38014c0aaa054f002f8081c04220a2b02e5818440aba01df02a1815140a8e054b02ad815340dc208f903768003c17ae0bcb03078157c0bfe05fd02d2804640f3a075505a981d7c0b1606bb042781e4c05c20c48808cc184c0ace005302aa8153c00be02050108809940406020f05158172c0c22055d00ef8150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd7064b82f2c0c1e055f030a8180c0bfa05a5030082f04179e058703c980b8406c2011902b28225c01b200670034828d40af6003f02bb8276c0aa2014f03cf80e4c0376085d047f8189c088603cf02b8823dc0cb2035d02ab81e640ac605758201815ce07b2069c82b8c184c0c2a089702aa8150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd705e58171401c60c3300938158c020a0b5702ab831bc075702b503d940d860b96054702a28150c1796054b02ad815340dc20559006981714054a012105aa82aaa02330613002981554087e054302a28151c0a96055b02a681b8411f206ed05e782f040ace054f002f8081404060a2b02e58003c17ae061102ae81854023200d302e280a9400ce0069051a800fc0aee09db02a881fcc186602b503f48158a023305a503088184c0c1e055f02ae8159c145601df02a1815140a8e054b02ad815340dc208f9037682f3c0b0e005302aa8153c00be021101708003c17ae05cb03c982f04040a029f05e5818540c0605ff02fd8180406c20553053b8164403d607c5046a81ca40ad205c10150823fc0fce011902b182a9c0ced036183098014c0aaa037502d2818440c1e055f02ae8159c145601df02c38153c00be021101708003c0a86054502a38152c0ab6054d0370823e40dda0bd702e581e4c040a0bcb030a8180c0bfa060101b080e4c117203cb02ab80eac183200c1060082f7c0af60349042e8053c0c4201bb04f982baa06c3061303078157c14560601005f815a403d2054f02e58003c0a8a054702a58156c0a9a06e1047c81bb40a860b53060c800d40aae03ad063c4099e0a9e054502a38152c0ab6054d0370823e40dda0543030181804078a07c101c98155c18320b52805fc128c1165005f85158172c0c26061102ae81854153a0c9102b28156406ea0c9e8029c28ac0c26061102ae8159c03be054302a28151c0a96055b02a681b8411f206ed000782f5c192e060f02af818540c0605fb02d281804017e056101b08017c0a9e00cb0133815940812005305e082f3c0b0e000303f0800e4148200830102831c40272068b06488191c0402056902ac8327c054e01eb00f680e0c06ea055303298204c0bf2010301cc81a740cd20ac50231809d4082f0865020b80fba00a70613005f8158404ce056502048017c0a9e03610515818440aba056700ef8325c0c1e055f030a8180c0bf605a50300817b4131603d1002981a2c1922020102b48156403d601ed046a8154c0ca60055059a82c340d39005383078184c14ae098b005f8158404ce056502048003c00be054f006580d841456061102ae8159c03be054302a28151c0a96055b02a681b8411f206ed05eb8325c1796055f0301817fc0bfa05a5030080a240406021101028019c0ff607750474800f40076058502c08014c0aae055303da83164005a076f01458166c0b7e05c5042380b8406d208d5047f81f040ad200e7015381fe4148e01c304a080fb60e8201ac8133c003c0c26005f02a78032c06c200bf02b0828ac0c22055d02b38077c0a86054502a38152c0ab6054d0370823e40dda0bd705e58183c0abe061502ff817f40b4a0a9d01448080c0422020501058019c0fc207fb001e820e4182a058103da81d5418b2002d01458166c0b7e040701708029601ce08fe802fc0d840c2600bf02b0828ac0c22055d02b38077c0a86054502a38152c0ab6054d0370823e40dda000f05eb8325c1796060f02af818540c0605ff030080e5c0512020301048081c0416026701c580d54051603ed0052810940812052502b8814f40072005f041c830540bda03d1020381a7401de010305f5815640ef2038102ab80f2c1172040185d582542014b061302b3802fc0ac20361013380fb4043a0615044b816940c2206e103078157c0a9a055b02a5815740a8e054502a182f2c001e08f9037682f5c145601df01cb817fc040e038b01aa8102c051600cb01058099404060289064b8180c0bfa0601032182c74154601ab02b182ad4014a05ed04c580b7c0f3a040700778040c11ee085d032c82ac406ca0beb03bc8155a014b0613030881574001e028b00658082c040a021105158077c0a86054502a38152c0ab6054d0370823e40dda0bd705e58183c0abe05ff02fd8169417820bcf02c3800e40f2602e10036823fc154e00e700488029207db06130370818440aba0397010380e2c0426054302a28151c0a96055b02a6823e40dda000f05eb8325c0c1e055f05158180c0bfe05a502b28109408120571001c800f400be0839060a817b414ae03d103d881a7417d60779038c8155c002e001501b68158c17920455017b811c40aa603ed033d810040393094900e4815a20ae304250309818440aba000f01cb817fc0dc2020701c580d54051600cb010280844145601df02a1815140a8e054b02ad8153411f206ed05eb82f2c0c1e055f03018169400da005b029a803bc01ce055901c082f2405be0bcf02c3815260f26053f8170823fa0a6b040902128184c0c22055d0007817fc06aa028b010580844053e020f05158077c0a86054502a38152c0ab6054d0370823e40dda0bd7064b82f2c0c1e055f03018169406d6038105e480b7c05ba0bc105e78026c01460587038181a9c0f2602e1009c80a9c094608ff034e815a40bb205d301ec807a4088f07e502b14102e0516020701c58032c0416021102c5800cc0a6a00fd03c980b8400fe03fb86268028a07170b530019831c204cf061302b380d84072e020b01038080c0512020f005f815841456061102ae8077c0a86054502a38152c0ab6054d0370823e40dda000f05eb82f2c0c2a05ff02fe8099c0715) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d704434110e0726035d02e58203411720bab02a9807ac0fc502678309828ac0a9e05cb02b38014c0aaa005f01028003c0a9a054b02ad816940c22055d0108804640ac202d7060a81f540aae035d03078151410720a5700db8081c03be054302a381b8411f206ed05eb8185416a6058b0448803a40b8a007b00388176c0aa6088701538099a0233) (ReplayFast.packedGroup 0 0x15c6024e))))
def a3 : List (Nat × Nat) := [(41,0x1f80d106481a00c0035), (47,0xb803441920b503e81a00c0029), (82,0x1bb8afa0a203e816808403d01a808803c01c), (95,0x3fc1f20c105c02bc140040), (140,0x3f01aa0d106482a00d0060), (228,0xe006f81800be04f), (307,0xfc06883241820ac05401a00c003b), (432,0x2800e006001f40e206002d00a403c019), (453,0x37704b015807d02680d4060029), (469,0x7a03541780b705a8290132034), (502,0xd803c01c80d406603201800b205602a0120084022), (509,0x37715f42680b4051016808403c01c00d40560240110078038014), (512,0x12e070030417e0ae038818009e026), (517,0x37715f42e20cc05482880fa06c028013c09a04201a80c005a0290110064028008), (523,0x3f01e80e006c03541980c404e02500b8054), (545,0x12e070030416e0b505682800e20600278100052007), (547,0x2fc0fe070035810007f03d01b80c003e), (666,0x5c41f20d5068832415a0a905301f40c003c01c00d4060024), (671,0x37715f42980cc05101f40d8050027813408403a011007803800c), (676,0x1bb8afa1710a6033014407d036014009e04d02100e806002200e0064018008), (696,0xa003f01e008003e81c40d806802e014008203c01d80e0060020), (697,0x3a01b00d7064831010e048), (698,0x3a01ae0d5064831010e048)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7f00778159406d6036d01c2804a40aae002d06198279a00b70a2b064b8014c1976060302ff8086c00b60af2810dc28ac192e0053065d8184c0c22055d02b38077c0a86054502a38152c0ab6054d0370823e40dda000f05eb82f2c0c1e055f030a8180c0bfe05fd02d28262c05c6075505a882fbc127a084b02b081564108e037901bd8155c0b9a02a502b280744039a01a9010d8208c025202810101809541502088504b48238c1355005b85158325c00a60cbb03098150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd70308815740b4a0bc105e781d1c05f2058702a98171c00b6037701b880bd40ab2084705594016e1456061302a98171c0c1e055f00f581644192e0053065d8159c001e061102ae81b840c2a060302ff816940c02065b018b82d4c05ce005b015080a9c054a056902ac830c40cb20085008cc023c0fb50113809a8017e000a0b84802dc154c0b8e01eb02c88157403be054302a28151c0a96055b02a681b8411f206ed05eb82f2c03fe067704bb808440f26057f02e7814fa00a7061302b38003c0a9a060f02af828ac0c2a06110301817fc0b4a005302aa8044c00b60119021280de417de005f018c404660c2605670089828ac0dc2011905a981724072e020701448083c00b6005302aa8003c192e061102ae8183c0abe06150301817fc0bfa05a5030081594112e053901b8815c411ee0659045682ebc063a005f03aa815840b2b021b0607415c614560613037082d4c0b9203970308815740b16054302a28151c0a96055b02a6823e40dda000f05eb8183c0abe06150301817fc0b4a05c503f781ca40d320a57002f80c720a7305590211c171401ae069e808cc016c022606130029815541456061102ae8159c03be000f03078157c0c2a060302ff817f40b4a0601016e801c40aca0897008c81a8c0b9a05c5006b8083c04ca079b02b081e7400be07570567829bc14b60120808cc159c0aca0897044a8156200e3042505c04017e0aba01df02a1815140a8e054b02ad815340dc208f9037682f5c17960bc105e781d1c05f2058702a98164403d605c70100808440412079302bf80b84010a0c3900444016e022606130029815541456061102ae8159c03be054302a28151c0a96055b02a681b8411f206ed000782f5c1796060f02af8180c0b4a060102e58017c041e021101048081c00e20bc105e78161c0f2602e101b080dc402ee0393008c80bfc00b602f902ab8154c13fe059100f580b640109017782e582d4c006a06bb0427831220233061300298155402260a2b00078159c00be020f02d2818440c1e055f02ae8077c0422054302a28151c0a96055b02a681b8411f206ed003882f3c0b0e02e105eb8172c0f26036101b8818540c0605fd030080b7407260bc902128108c0aca0689044b814dc1129007183098159c00a60555002f808240406020f05158172c0226054302a28151c0a96055b02a681b8411f206ed000782f5c0c22055d03078157c0c0605fd02d28262c14ae02e300bb801c40b7e089102a88099c02320393054980cb40aa6032500f580d76009600888133c003c0c26098b0008816fc145605cb02a1815140a8e054b02ad815340dc208f9037682f5c0c0605ff02ac82d6c01a6010b008782cac180e03e505a1405de0c26056703088157400a6055502ff817f4022602e303aa81584036e060f052b8262c00be021301088080c05120a2b00ef8150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd702af81694028202e100ab8166c07aa0a6b042080aec04ce0559006980a941656002902c18062c02ee02b782f0809fa04cf06130029815540bfa05ff008980b8c0c22055d05158159c03be075502b0806dc00be021102d28183c0abe014100ab80f54108202b701708162c0aa20a5701098338c0ad205b904c58082404ca000f02a38180c0c02037105e3804640726035d054980f2c13fe05568038c16940c26061102ae8003c0a86054502a38152c0ab6054d0370823e40dda0bd705158172c0ace005302aa8017c0c1e0a5702bf817fc0bfa0113017181d540ac201b7010380a24041e01df05e5818540c02036101b8823fc0b6e011902c58224401d205c50133801ec00e205db02a98221c054202a7063a4099e06e2056703018180407260ad7032c80a9c0f760568808cc184c00a60555008980dc405c6098b02f68159c00be02090308815740a9a060f02af8151c145606150301817f40c020551036580e4c10ba032d0310818740c3e06270315830440692005b008c8110c0fae0ac8808cc0dc40c0605ff0299814e417860a1b05754044e0c26005302aa8159c0a86054502a38152c0ab6054d0370823e40dda000f05eb818440aba0a2b0307816940a9e05cb002f8084402320561016b820e414ae057100898099c0aff05c102c481ca20227061305158153c0b96056700298155400be02050007815340a96055b02d2818440aba0211008c8158405ae0c1503ea8155c0c1e0545041c8295c0bda020901098080c041e054302a381b8411f206ed05eb8157c0c2a060302ff817f40c0205bf0008822440aa202eb008980e4c0886079f042e8034c0c5a0b2b05a14044e1456061302a78172c0a86054502a38152c0ab6054d0370823e40dda000f05eb8183c0abe060302fd816940ab20b5b00698043c0b7a011300348154c17ee057d802a825920ae3061305158153c0b96005f01028003c0a9a054b02ad816940c22055d010880b5c182a07d502ab8183c0a8a0839052b806dc0412021301328080c03be054302a381b8411f206ed05eb8157c0bfe05b900a08338c05c2015702b48166c0b1603d502a882d0c056e092301ae8156401a6006902c082caa06bb0603030080d740726044301e680a940946077d02b24099e0c260a2b02a78172c0ace005302aa8017c040a000f02a68152c0ab605a50308815740422011902b080b5c182a07d502ab806dc0412020f00ef8151c0a8a054305e58183c0abe06e1030a8180406c208ff01338110c01a605c501528038c0ae1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbcf0001818440aba058705e0828ac03be0bd703078157c0b4a031d0053805640406071f004d8027405c2096902c78040412bd031d83098150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd7041980b9e18660562810dc184c0a86054502a38152c0ab6054d0370823e40dda0bcf02aa80114061a000f00688000c17820bd70515815640b8a) (ReplayFast.packedGroup 0 0x72f0615044b8003c0a86054502a38152c0ab6054d0370823e40dda))))
def a4 : List (Nat × Nat) := [(41,0xfc06883240d0060), (45,0x3f01a20c905a82a40c0028), (47,0x5602100d805502200f006002d0120064010005), (56,0x3e41920b505682a4110028), (137,0x5602100d805502680f006002d0120064010005), (140,0x9782f414a07d02680c005a024), (187,0xddc57d09602b014407d038816809a042014808803c005), (269,0x3441920c005c82d01520a504201f40c0030), (307,0x14008c03441920c005a82b415208503e818005201f), (347,0x17c07e02000fa074036017c0b805b), (371,0x11807003441920a604381800ac0380100064028008), (398,0x4601a20c9053021c0f206001c00dc040014), (430,0x12e05701b806002f01500a401c007), (459,0x1c00d106482d014c08403e81e40e8066032018007003701a80c0048020), (529,0xa0030010007d03c810405a019), (668,0x140070030010007d03c818005a019), (702,0x17c0b005782380e206f02780a404e007), (703,0xb8814009a03000e806401c008), (714,0x17c07e02f410007d03c815409a02d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d701e282eac0aa602a7033b402b60ace01f502ac815940c06060103528026c054202a70056815a411660adf01e38154c1826055680fac0a94014300ef03524016e14560c970029832ec0c26054302a28151c0a96055b02a681b8411f206ed000782f5c0c22055d0307817fc00b6055500fa8262c14ae015d00fc8162c0aa20995005080e1406fe00af810a802ba014305fd03098003c00b6055500fa818440aba01f902c58154405be042b04c5828ac192e0053065d817fc132a055700098180c0636005902ce8028402ba060f052b8150c0a8a054702a58156c0a9a06e1047c81bb417ae055f030a80ba4185e098b02f68159c03be054302a28151c0a96055b02a681b8411f206ed05eb804a40502070701b582fac0276038102b181594112e021d013b806dc0ac203d1043140ba6001e061300fa8262c14560c970029832ec0bfe061102ae807e40b16055104ca8155c00260603016f80c6c00b2058902ce8028400b6055500ae803440c1e0a5702f68159c0a86054502a38152c0ab6054d0370823e40dda0bd705e58157c0c2a05fd02d2803bc020600e702ac824fc10ba09a101c0817940c5a06e302b282104112e01cd0005830bc040602550383825a417d6096f034e806ac11c501f980508003c0c26005b02aa8057401a2060f00fa8295c13160a2b064b8014c1976056702a1815140a8e054b02ad815340dc208f9037682f5c1796061102ae8157c0c2a05a500fc803bc01fa00e70080815640aa209a101bf80e0406ca02df0371815940aae0407044b80744039a056100db8002403520c2f00ac809540e3e08e30446825ba03f300a100078184c00b6055500ae803440c1e01f5052b8262c14560c970029832ec0c22055d02b38077c0a86054502a38152c0ab6054d0370823e40dda0bd70301817fc0b4a02e904258155c0026040702b0806dc0012022500fc800b4070a00ae80fcc0a040e3e01f9013b4101e001e061304c5817fc0c06084b02ab8004c0bfa07b5020340ba605be02e905a9817240a7f0725035d4101e07a2060f03098295c131605ed02a1815140a8e054b02ad815340dc208f903768003c17ae0c9702af8180c0bfe05fd02d280c6c18b20059061781c7c0e0e0bdd009d81a7404db040302b1409ae0ab6054d02a58151c0a8a054305e5830240d9e06d10369823cc0daa06d902b381b8404ee027d00d9823fc04da026b04b781b8c0dba06e7036d8229c04d306d70374823d4133100a180078184c00b6055500ae8034403ea098b0515818440aba056700ef8150c0a8a054702a58156c0a9a06e1047c81bb417ae0bcb03078157c0c2a05fd02d28166c0b4605bf02e2817040ab2037f01c080d940aca0557044b8087404d201ff01448080c0422020b0170823fc01ce0091013b8101c014201b7000580ba405070ad102b0409a60c26005b02aa8159c02ba000f02e28156407020565010e828ac00a601cd00e881854112e036502ab80dfc0b8205bf02cd8034403ea098b03088157403be060f02af8180c0bfa05fb02d2807a403ca01eb00f6815a40aa6065301868016403ce00e70048809a40506009f0215c002404ff0c5902b0409a60aaa055700488159c01ce098b000980874112e054302a28151c0a96055b02a681b8411f206ed05eb82f2c04ee027d00db8175c0ac200b1062c802cc0172040680f3c159c0a8e054502a182f2c0aba054b02ad815340dc208ff04d0806cc05c206e30143825bc04d2027e80aec183c0c2601f5052b8262c00b6055505158325c00a60cbb0308815740ace01df02a1815140a8e054b02ad815340dc208f903768003c17ae055f030a8180c0bfe05fb02d2818040fb20317016f80ba416a60c7102c5803f4025a015d00558081c0e4a036b017082e5c0b7e05c502e0815a400ae00ff056a8079403d601e700f6815940aa60927006780744043a0557010dc257c01410057830980ed40762055302ab8015c072d01f583098016c0aaa0a2b064b8014c1976061102ae8159c03be054302a28151c0a96055b02a681b8411f206ed000782f5c0c1e055f030a8180c0bfe05a505e082f3c0b0e021b00fa80c6417da0747017f8154c0b2201eb02e380e5c18fa09dd054181564054e0c3081cbc003c0c260557005d828ac0aa605c703078157c03d60591064b8014c1976061102ae8159c03be054702a28150c1796054b02ad815340dc2061502d2816fc0b8a05c102ac809cc112e02a10153815940ad20c31033a802140ac6015f005b8006405c20867047f409ce0b8e01eb00ef809ca043706130308815740a86054502a38152c0ab6054d0370823e40dda0bcf02c382f0414560c970029832ec0ace01df000782f2c0c1e055f030a8180c0bfe05a5042580c6c0aae0747017c8154c03d605c7010d816fc0b8a05c102ac8310c0aca08970139c19dc03fe01150108814fa04370a2b03098151c0a9a0bc102ff8180c192e0053065d80c6c05f2055302e38183c0abe01eb02c8818440aba054302a28152c0ab606e1047c81bb4179e058702b38077c001e0bd7030a8169415660a8302ac8225c1886056480fac003c0c26005b02aa803440a86054502a38152c0ab6054d0370823e40dda0bcf000182f0414560c970029832ec0c22055d02b38077c1796060f02af818540c0605ff02fe80c34008a021b02d1817340b8e05c900fa80b540ab2055302a881594169a0acf00e880734043a0557018e8029c02b2009b004e8040c01ce01010049826840dc6096d02f3822340286042b013980cac0646073c810dc184c0a86054502a38152c0ab6054d0370823e40dda0bcf002d81554008a030d0007803440006061102ae8161c17820a2b064b8014c1976056700ef8183c0abe06150301817fc0bf605a5010d80e04169a056502ab8225c03a201cd010e80e5c0b7e05c102b88082c0fee01ff02b4807ac03da0a5482b8c15540aba01df02a3815140a860bcb02a58156c0a9a06e1004d8027401fa00e700498154411fe09a1056780b840dc6021104b4825b2072f061302aa80874072d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55f030a816940c020385005682d4c0716058b007e804b4040e072501b582e5c0b8a0569002b82b52015b06130029828ac00b601d502b281034070a000f028f8262c00c6006100328172c192e0cbb0308815740ace01df02a68183c0abe0547030a8180c0bfe05fd02d28180405be051d05e4810ac0f6a056100db8089403ea055900568040c0796) (ReplayFast.packedGroup 0 0xad83768003c17ae))))
def a5 : List (Nat × Nat) := [(43,0x7f83f01a20c906082fc17006001a8084018007), (45,0x1f80d106482a40c0028), (80,0x7e02d010007d03a01b00b804101c00d4048014), (86,0x37716481f80f9070034419c0c9054826412408503e81c40d806002680d40600290090038014007), (87,0xf806883241800b905b026410a06001a8038010007), (174,0x3f01a20c905c02a40c0028), (243,0x7e038019808003a01b00d406603201800a004f01d007803800c), (250,0x7e02d00fa07403881b00b804101c00d4048014), (269,0x2680b403a01a80cc06402d010807803801b80d404802200f007002400a), (308,0x69c2de8288084022), (309,0x17c07e038010007403601980c806002680f003c01c), (310,0x1c00d906a83240c0056), (313,0x37715f41e00cc057028810007d038814009e04d02100dc05e026011007803800c), (319,0x70032414808c04281800a8015), (321,0x70032414809404602140c0054), (459,0x3f01a20c905c02d815c06001a809804200c), (515,0x7403541a20c9054829010a06001a80a004000c), (533,0xe0064829011808503000d4032015), (671,0x5601f40a004d01e00c005a0240100038018008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5528081c184c0a9a054703018015c0aaa0a2b064b8014c1976005b00ea8159406f2054502a58156c02060839060880b8c0c1e0a57060a8018c00c205cb0308815740ace01df02af8185405d202f702a980c3c12f20c79004780cce175606a08187c180c0b4a060101c982b5c079602a705d5819da05ef061302b3828ac00b605cb00298018403aa0565002b8155406f2054d02a58156c02060c1503078151410720a5701718151c0c060c97065d8304405d2061102ae817fc0bfa075502b0806dc00c601d300e78077c0a8606e1047c81bb4001e0bd702af818540b4a0601005f815a405420b9704bb80a240422057f01c981f5c0eee07b901a08288c0f7606848174c28ac0c26061102ae8077c0a86054502a38152c0ab6054d0370823e40dda000f05eb82f2c0c1e055f030a8180c0bfa05a50300822b40cb203cb02b482eac172e03410109808240afe0ce3010e823fc0aa600e9019780a06065a05508081c184c00a60a2b002d807540aca005702aa80de400c205cb064b832ec0c22055d02b38077c0a86054502a38152c0ab6054d0370823e40dda000f05eb82f2c0c1e055f030a8180c0b4a060102b58161c167602730081822b40cb203cb02b482eac172e021101048081c0f2602e100bb80b74179202f904a8409ce03d6094b01264040e0ada06130029828ac00b601d502b28015c0aaa03790031801840b960c97065d818440aba056700ef8150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd7030a8180c0b4a010305e480b7416a60977008980a9c0263066702b04040e0c26056b059d818440aba058702a1815140a8e054b02ad815340dc208f903768003c17ae0bcb03078157c145606150301816940c0202ff017c8155c0aa60591008180a9c078e0c31056b80874011e09788081c164403be01ff03c9815fc04e5005783098014c1456005b00ea8159400c6006100e98073c00ca05cb0308815740ace01df02a1815140a8e054b02ad815340dc208f903768003c17ae060f02af818540b4a005705e082f3c0b0e013101c080ba405ee059100f58040402060281054180bfc05f203968081c184c0ace0a2b002d8172c00a6006500308018c03aa056502a38153400ae0bc102a1815140a96055b0370823e40dda0bcf00e78074c026202e901c0818440aba0587000782f5c0b4a0601015080a9c0ad208070618802fc072e09dc8080c28ac0c26061102ae8077c0a86054502a38152c0ab6054d0370823e40dda000f05eb82f2c0c1e055f030a8180c0b4a060100818039c0202065902b482e5c04220548817bc0e04001e00030309818440aba058705158077c0a86054502a38152c0ab6054d0370823e40dda0bd705e58183c0abe061502d2818040aa602f9005f809340ad202a105cb80a04042203f68174c184c0a86054502a38152c0ab6054d0370823e40dda000f05eb8183c0abe0a2b02e280a9401de0c7d0140807ac0499028185158184c0c22055d00ef818540b4a01ff04bb808440a6a02d702b0409360aa6060302fd807a403da065302b4404c6001e00030309818440aba058705158172c03be054302a28151c0a96055b02a681b8411f206ed05eb8183c0abe061502d2815640b8a02a500778048418fa012900988058c041e06c50417830cc05c20b9700ff825a40b1e055302b1815a403da016b03f581fc402a2051f02ab803f6037600ad84af8028a00af0053002d80194145605cb0309818440aba056700ef8150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd703078157c0c2a05fd02fd81694131600ad002b81564108e02a50131803bc0242042b00948083c185e0b9700ff8155c049a0568802bc184c00a60a2b002d807540aca006102e58325c1976061102ae8159c03be054d03078157c0a8e06150301817f40b4a060101c08015c01de00fd008181544079603c5016f82eac054e0bc903eb807e60cee0552802bc184c00a60a2b002d807540aca038100568183c14ae098b02f680184192e0cbb02b38150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd702af8180c0bfa05fb002b81714054a053b00fc807a403d601ed02b48154c124e04a3033a8194c0aae056301878004c0276042b0383830ba03f300ad03098262c00a60a2b002d807540aca006300328172c192e0cbb0308815740ace01df02a1815140a8e054b02ad815340dc208f903768003c17ae061502fe8169403fe097701018082c05be0b95021581584185e002d004d810240aae00150570811c401ff045502b14015e0c26005305158016c03aa056501c08262c0bda006300328172c192e0cbb0308815740ace01df0007815140a8e054b02ad815340dc208f903768150c0c1e055f030a8180c0bfa0601002b80f2c15aa056900f482e5c01fe020b016f80e4c1792042b004d82e5415c2056101e8810240d3a047105f5818dc0ef208ef022a8155a00af06130029828ac00b601d502b280e040c1e0a5704c5817b400c6006100328172c192e0cbb0308815740ace01df02a1815140a8e054b02ad815340dc208f903768003c17ae0bcb02af818540c0605fd02d281804175601f9016f82f2408560057010a815a403d20b970109808240416057f0671808740aa607d7017b80ecc0726055703bd825140145021d819980212042b056502a1815140a8e054b02ad815340dc208f9037682f5c094600bf033a8154c0ac601eb0042804ec102d005782fe8184c001e005b0029828ac03aa056501c0807e405be042b00568183c14ae098b02e5818440aba056700ef8150c0a8a054702a58156c0a9a06e1047c81bb417ae0bcb02af818540c0605a503008162c08160b9702b48235400ae0557038f830ba03f3060f03098295c13160a2b02e5818440aba056700ef8150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd702af818540b4a0b5301c58162c040e072505cb8015c0ad100ad83078184c14ae098b0029828ac00b601d502b28172c0c22055d02b38077c0a86054502a38152c0ab6054d0370823e40159) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3790031801840b960c97065d8159c0a86054502a38152c0ab6054d0370823e40dda000f05eb818440aba060f02af817ec0c0201e900f5807b404e6056902a98249c17820bcd025180ed40aae0a570505819d415b20013007c8158c12f2013b038a4040e0c26005305158016c03aa0565002b8155406f2060f02af81804020601e900f5815a4017e) (ReplayFast.packedGroup 0 0x174c015c0aaa))))
def a6 : List (Nat × Nat) := [(43,0x1f80d106482a40c0035), (86,0x2680b403501980c805a02100f007003701a809004401e00e005002400a), (126,0x9a02d00fa06a03301900ba05a026810807803801b80d404802200f005002400a), (127,0x1f20f707002dc0c0056), (128,0x3441920c105c01f40c004001e80d406000c), (129,0x3f01a20c906082a40c0040), (152,0x2000f907403801920b805a81e00c0054), (252,0x78038015c08003881b00c005002780f8060026), (266,0x3fc1d00e006483041700a004301e00e2060027810007c030013006401c007), (270,0x12e05f829c0dc03e01800bc04c00e), (294,0xe0068830414c071037818009e02e), (313,0xe0068830415208703881bc0c004f), (320,0x7002f01600aa05202300c002c), (372,0x1f80f907003441920c105481e00e206f0348180082029), (409,0x97030417e0ae038813c05e026)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d02b38077c192e0053065d8185400ae0a3902a78172c039e01d3006980a94006201ff01cb820e400c6054302a381b8411f206ed05eb80814038a006b01788295c0afe0209010980a24041e006502e2815941796060302fe81804020e00ef007c8038c023a05550196823fc11ba0ce302a9803d40ad1010782b28159c0a8e054502a182f2c0a96055b02a68157c0dc20127013582b84020e08ff00a0806cc16de01728083c1594061e010701e38155a038b05a50309818440aba000f02a1815140a8e054b02ad815340dc208f9037682f5c0c2a0a2b02b38077c054a005702a78172c006201ff03078157c192e0053065d828e4039e01d3006980e5c10720a5702bf8171415060c15010980a240aca0bcb01338158c009a058503df8155c02ea01c300df8071411fe014902b48038c04ee0ae1035840e5e042202890107817140aca056702a1815140a8e054b02ad815340dc208f9037682f5c1796055d02c381e4c05c20397047f8038c061e012701358155c020e0ae101e3c1ac40ad1039782e280cde0b660001007b81f7a04cf061505158184c0c22055d02b38077c054a05a5002b8153c0b96003100ff808440406020f00078171401a60053051c81594192e0cbb02a1815140a8e054b02ad815340dc208f9037682f5c1796060f02af817fc0bf604050133815bc13b60aa70619830540002057902c3829e40f2608ff0187c038c12c1026782b38077c054a05cb00ff8084c051205c502b28150c0a8a054702a58156c0a9a06e1047c81bb417ae0bcb02af82f04179a0a570026816140f7e0a8302bf8155c02ea0369043881154029204a30238815a415c201c7052e400c600ca006303098185400a60057051c815941456054f02e58325c197605670007818440aba054d03078157c0c0201e900f5809340ad205530251803d40aaa026700188158c080a087100c68155c105a0051034e80f641619003182aa803bc0aa605c502a78034c0a86054502a38152c0ab6054d0370823e40dda0bd70174815ac0ada0003059d80c1415ca055700358006400de00a904b9800bc005a009b02b0800c4070606a68174c153c0a86054502a38152c0ab6054d0370823e40dda0bd7041c830540bda005504e6801aa04cf061303008185400a60057051c8159400c6060f02af828ac03d2056900f58154c01ea055500328003c0b8a054f00698325c1976056702a1815140a8e054b02ad815340dc208f9037682f5c0c22055d02ff817f400ba0039001e820e4182a05ed052b810ac031a0563009d800540e0e002f00168069c1361018d8251818540c22060302fe819d4080a044d01e1811dc03170329031582172025b013b000a81cb201eb04a301ba801fe07260a0a8032c018c1456061302b380a94001e05c5030a8014c00ae0a3902b28153c0b96061102ae8077c0a86054502a38152c0ab6054d0370823e40dda0bd703078157c0b4a060102c5801940066003502aa820e406ea0393052b8224415060b9700f5815a40aa6007782518282a00cb061302b3803d40c22055d02c58018c145602a500078171400ae054f00698172c03be054302a28151c0a96055b02a681b8411f206ed05eb8183c0abe06150301817ec0b4a0065003f801dc020601ff05418083c040a05910093801ac1756053103434040e0c0605fb00f4807ac03da056904b18154a00cb06130308815740b16006305158159c054a000f02e28015c0a9e00d302e58077c0a86054502a38152c0ab6054d0370823e40dda0bd703078157c0c2a05a500418081c171e006b00ff814c40499006385158184c0ace02a500078171400ae054f00698172c0c22055d00ef8150c0a8a054702a58156c0a9a06e1047c81bb417ae060f02af818540b4a0b5302c5803d400c60121003282e4c05ee0977004181c94049a006b02c68276c167500658007817140c260567037082d4c01ea0a2b01528015c0a9e00d302e5816940c1e055f0308815740a86054502a38152c0ab6054d047c81bb417ae006300908049c1756058b00ef818540c0605ff02fe817ec00660035001b8155410720a5703aa8224415060725038e81c7c0e42056104de807b400f60ca305b68154c066e018d00c58149c00510063837082d4c0b16054b02ad81534025a06c5017b8163400b70035060a4015e00a6061302b38003c0c22055d0370828ac00b605cb00328018c0206055902e280a9400ae0b5305c680bda00af0a2b03098159c0206055901528003c0b8a0053002d807540aca005702aa80de400c2006502e58325c1976061102ae8077c0a86054502a38152c0ab6054d0370823e40dda0bd703078157c0c2a060302ff8169405ba0bc9063e82f04179a0a570133807fc03d6055306038004c05d20827018781c1c06cb0beb009d81a74080a05628174c003c0c26054502a38152c0ab6054d0370823e40dda054305eb828ac00b605cb0081815640b8a005300308180c192e0cbb00ea8159400ae055501bc80b7417920c7d05e6817fc1782060f02af818540c22055d02b38077c054a05a50133807fc03d60c07000981e740ac201b7052b801940bfa03d301ea82cfc0d1200f900908058c130207048133c183c0c26054702a68150c0a8a054b02ad81b8411f206ed000782f5c1456005b02e58040c0ab205c50029801840c060c97065d807540aca005702aa80de405ba0bc9063e82f0414ae0bcd02b380a9400ca061102ae8157c0c2a05fd02d28083c0406021304488048404ce00f901b08212410ba014106718093c0c56056902b181014089a04708081c184c00a60a2b002d807540aca005702aa80de400c6006502e58325c1976061102ae8159c03be000f02a681b840a8e06150301817f40b4a010302e280a9405d201ff01018081c05ee0537016e80e4c0d96085d019682f240c72062b02998222c0692030f01a0c18341785030f82a1815140a8e054b02ad815340dc208f9037682f5c0c0605ff057880be40aae0bc105e68004c165502f7854a82d4a05d3010303098014c1456005b00ea80ba40ac9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf002b8153c01a606150029828e40aca01d300e78172c192e0cbb03088157403be054302a28151c0a96055b02a681b8411f206ed05eb8183c0abe05a50032800c403fe020501cb820e4182a05ed052b8071400d602f10083816d400220719009d8158c031a056900e3804440f1d01078309815340a8a054b02ad816940c22060f02af8003c1456) (ReplayFast.packedGroup 0 0xcb03bb02ab400c600c60a2b03098159c054a))))
def a7 : List (Nat × Nat) := [(24,0x1f80d106483040c0041), (43,0xfc0688324152060), (45,0xe0051018008402d0148094044006), (49,0x1f80d106482b00c0041), (50,0x1fe0e005f82bc0c0036), (59,0x3fc1f20c105e02e015e0a0), (63,0x8003fc1820b805a82bc15a0a0), (122,0x3fc1f20c105a82bc15a0a0), (129,0x7003441820aa03881bc0c004f), (150,0x43015c0a004f01800980400190070030010007), (197,0x7e03d41e00cc05e02c015a0a404601f409a02c), (372,0x3801500a7030015c09e0380180090032004), (379,0x37704b015807d0268104060024), (391,0x14004001f408203b01c00dc060020), (411,0xb881f409a0410100074032005), (416,0xea05982b815602a), (434,0x2b403e41d00e006483100c004f024011c014007), (483,0xf907a03a01c00c105b81f80f0060)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fe807cc003c0006061302a1815140a8e054b02ad815340dc208f9037682f5c0fd602e6807bc17e411c20095834e804e40df5006583098185400a60057051c815940812060f02af816440aa6054d02a58156c0b1a0c15059d8295c0b1e05970018815641456054f02e58325c1976061102ae8159c03be054302a28151c0dc208f903768003c17ae0bcb0301816940c0201ff014f8080c040e0177004a8155c01820065002e82b9401ee055501ba80e4c087e00f501e5811c40ad20bab011b8198c052e0563046d80004186500f780078184c00ae054f00608082c040606150029828e40aca040900188156414560c97065d8159c0a86054502a38152c0ab6054d0370823e40dda0bd705e5818440aba060100018314c05160c33009c823fc0ac6069d0073802440fd605f700518038e06e609f0804ac184c0c1e055f02c88154c0a9a054b02ad81634182a0b3b02cb800c40ab2061500298015c1472056502a78003c0a8a05470370823e40dda054305158180c0bfe05fb030082354075a030503e78281c0ad2080d03ca8158c0aaa063105f381faa00cb0a2b030981b840a9a055b02a5818440aba054702a28150c17960567002b8153c0c1e055f02c6830540b1e061500ef816940b9601ff0103805dc040a0053051c815940812059102a9800c40ab20c97065d823e40dda000f05eb817f40c0200c10035800d40072057b001f815541732037501c9810fc166201bb023880d24117208ff031f8018e012a0aea8018c28ac0c26005702a78172c0c22055d02b38077c001e060f02af818540b4a02a500188041c00ca05930031807fc041e021100e24018e0c26060f02af801940b22055302a68152c0ab6058d060a82cec14ae05930083800c41456056701528003c0b8a005702a78034c00a601d300e78172c0c22055d00ef8150c0a8a05470370823e40dda0bd705e58169403d201e500f6805bc02d6056903f88155c00c6080b00718048416aa0361007b8268403ce05b900d980b840dc6027104b7817ac0e7500e380958058c00d6057b00a94018e0c26060f02af828ac03d205690032816440b1a0b3b02a9807b40fe2055702fd8018c13f2016b02a68152c0ab60c1502c98041c0062056701528003c0b8a005702a78034c0c2a0053051c8159403a601cf02e5818440aba01df02a1815140a8e06e1047c81bb417ae0bcb03018169412ca0855057180c8c16b6012900b180a1405c20151016b8054c0376056102bc804e411fe040906198038c0ac6026b000c82b8404de002d034d81ce4056a009102aa40196020e003105158184c0ace02a500078171400ae054f0308815740a96054502ad815340c1e055f030a8169404ee0587041c8049c04ce01e902b4816940c26060f030a828ac0c22055d00078159c00ae054f0152800c4020e054d02a28152c0ab6055f02e2809dc0b0e083900938099c182a060302fd803e4009600550026801940aa5027782e58157403be054302a28151c0a96055b02a681b8411f206ed05eb81b140e4201c5817080d8201f3010700188018c1456061302b380a94001e005702a78034c0b96054302a28151c0a96055b02a681b8411f206ed05eb818440aba06150307816940bda098b0093807140ac60267007c80bc405d6006b02aa804ac01df00ef01b54099e0b9601df02af807fc041e0213051e80d82038b054302a28151c0a96055b02a681b8411f206ed05eb8157c002a070f038280d84023b01410127403e60c26061500298015c147205650226810140c1e055f051580794024e098b02f68041c0062056701528003c0b8a054f00698074c039e05cb064b832ec0c22055d00ef8150c0a8a054702a58156c0a9a06e1047c81bb417ae05ff02fe8169401f203d30420804740026055700c68155401de036b0215804a4050a06c502c4809ac15c202170112811c40e8201ad01b78305a031b0363021e811c201f300310031828ac0c26056701528003c0b8a005702a78034c0b96061102ae8077c0c2a060302fe803e402420b09052d403e60c26061500298015c147205650226810141456060f02af807ac0aa601e500938262c0bda010700318159c054a000f02e28153c03a601cf02e58325c1976061102ae8077c0a86054502a38152c0ab6054d0370823e40dda0bd70301817f40bf605a5009480a140d8a070502c5816240026068902ab803e40776026b04448259415c203070238823c406c6036f02f4815540e82042b060b808940359012783098262c0062006305158159c054a000f02e28015c0a9e00d3030a8014c1472056502e58325c1976061102ae8077c0a8a054702a58156c0a9a06e1047c81bb40a86060f02af8180c0bfa05a505f5804ec0ac60405034e80f440be603d301ea81584036e0a710344803e40242016301078055c021f016500ff4041e0062006305158184c0ace02a500078171400ae054f00698185400a60a3902b28172c192e0cbb03088157403be054302a28151c0a96055b02a681b8411f206ed05eb8183c0abe060302fe816940b1e01070085816f40222055702b48113c021e01ff05418083c0426020504488161c02420171041c8305401de00f902c2804ec0aaa006b02b181d7c06c60849020281f3410b9010f83098041c021e055305718018c0c0605fb0088815a41112010b02ab816ec0ab6054d02a3815140a860bcb02d38152c0b5a09a103718183c0abe058f0018828ac0ace02a500078015c0a9e00d3030a8014c1472056500e98073c0b960c97065d81b8411f206ed02ff817f403ca01ed04b281fc40612030705e082f340dd602ef01e98210406ca011d82a28151c0a96055b02a681b8411f206ed02a182f34178205c505eb81c1c0e0a0b2b052580482020f061303078157c0b1e05b50018828ac0ace02a500078171400ae054f02e5818440aba01df02a1815140a8e054b02ad815340dc208f9037682f5c0c2a060302fd8169416b6020f036282e5c03fe058702b4807ac10720c1502a9817b40022073500b681c1400aa004d0032c019412c9) (ReplayFast.packedGroup 2 0xcb056502a78172c192e0cbb02a1815140a8e054b02ad815340dc208f903768003c17ae0bcb0301818040b2e058d02c88163c14ae0b3b060a8154c05ae0561020480194054202a702b48204c017e08d504568036c06ea038302ab8155400060039007b803e4010200a700bb8028c013603990048809d40e5e))
def a8 : List (Nat × Nat) := [(24,0xfc06883240c0041), (49,0x1e40ba05b02cc076037), (50,0x2980fc070034419c0cc064830415007d03c01c40dc06903001680a004f026810001e00c), (74,0x12907403601920c6042013409002400a0030010005), (113,0x3541920c105a8280132096), (119,0x2800e006001f40e206002080d4060019), (123,0x1d00d806482bc14e087042013409003801b80c005202400a0030010005), (124,0x8c03441920a604c021c0c003801a80a4040005), (135,0x2e00f004001c40d8050027812c08e030), (142,0xa703380b6057028013c09a007), (198,0x7c83d81d00e506c02dc16a078), (315,0x1c00cc06001f40e2060028013c05202000f006401c00c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15900ad8057c04220b9700ff815a4054e08d504c78027c0aae0393006d80e0c009a001302aa801ac005a0ae70215400de0c26003102ac8185400a60057051c815941456054f02e58325c1976061102ae8159c03be054302a28151c0a96055b02a681b8411f206ed000782f5c1796060f02af8180c0b4a0601001b8056402b6015f00b08060c04220b9700ff815a4054e08d502ab8030400ca0bc105e780254013e037501c18155400060039061b801ac026a09db00248158401f2055302048165c0b7e05c1040981a74115a03d905f58028c0ac601710048826fa013f055903008180c11aa0557005f830c40efe0552804ac184c0a86054502a38152c0ab6054d0370823e40dda0bcf0018815640c2a0053002b828e40aca054f05158325c1976000f05eb818440aba03e3009c830dc0aaa03750333811b40ac2062f04ac40196001e0613002b8153c0c2a0053051c815940062055903008180c145605cb03078157c0ace061102ae8077c006e021105cb815a411aa055700608169403fe02a700c18058402be019b01438074c039e0c97065d8150c0a8a054702a58156c0a9a06e1047c81bb417ae05fd02f68262c14ae098f00268004c0e4208ad0385816fc0b820beb009d804040ac603d102f980f4c07aa03e30226819d40ac2047701ba806dc15c20555013c811140856069500c88027c039205e304b38257a006f0613030a8014c00ae0a3902b28153c14560c97065d8159c001e054b02a28156c0a9a060f02af818440b4a0095041c830540bda003702ab803a4020207790032403a60aba03d101ea8328c0ac1006583098159c1456061503088157403be05a5002b8153c0b9601ff01538183c0abe0b9702b4803a40aaa000f02a68152c0ab60095060a800dc0aae00130026803040a8a083902f68019405c2003102ac8014c1472056500e98073c192e0cbb02a18151c0dc208f9037682f5c1796060302fe818040202072d038881c3c0e26071702df8170400d6017504c7823fc15ce01430456802440856009f013a80894042e078100a7403a60c26005702a7815340a96055b004a83054006e055700268003c01820545041c817b400ca003102ac8185400a60a3902b2828ac0b960c97065d818440aba056700ef8183c0abe05a5030080dd401d20561065180f540202077905cb807fc0ad202a70618808520203054502a38152c0ab6054d0370823e40dda054301b2403a60c26003102ac8185400a60057051c8159406ea0a2b02a78172c192e0cbb0308815740ace01df02a1815140a8e054b02ad815340dc208f903768003c17ae05ff02fe816940f3a0755033382d4c054e0b91046f400de0c26054d02a58156c012a0c1502a2820e400ca05a503088183c0abe055d02b3828ac03be02e10018815640c2a0053002b828e40aca054f02e58150c0a8e06e1047c81bb4001e0bd705e58180c0bfe05fd03008235406d20569015082e5c1506028901048081c0f26057f047f8236c02020555022182d4c01d207bb05d9806dc006e075502b0404060bda06130018815640c2a0053002b828e40aca0a2b02a78074c039e05cb064b832ec0c22055d02b38077c0a8a054702a58156c0a9a06e1047c81bb40a86060f02af8040404d6027b057080894037a056101e8810240d3a03f5023882fac0c66016f81fc823ba012b006502d2818440c26060f02af815740ace0a2b00ef80b8400620559030a8014c00ae0a3902b28153c0b960c97065d8150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd705e58180c0bfe05fb0300815ac05ae0b3b02b081024012a0557046a80da40ad202a105cb80a7c040a0207010581e4c0afe0177047f8236c02de055500658000c0072010100358028c154e05d30223405be06d2043f0406811c417560459054b402560c26061500298015c1472056502d2818441456055d02b380b5c0ac2040900328183c0abe01df0170800c40ab2054f02e58325c1976054302a28151c0a96055b02a681b8411f206ed000782f5c1796009502aa80dd4087e0667023880a9c094601ff02b480a7c0f26057f046d808dc11fe0127808b80a5a012b000f03098015c0a9e00c1030a8014c1472056502d2818441456055d02b380b5c0ac2040902b582cec0ada05cb064b832ec0a86054502a38152c0ab6054d0370823e40dda0bd70001800e4024e080b02fc8025400d5012783098015c0a9e003900078000c018206150029828e40aca05a50308828ac0aba0567016b815840812006503078157c03be02e10018815640b960c97065d8150c0a8a054702a58156c0a9a06e1047c81bb417ae060100938040402de0a83039381c94020e02a701c582cf402ff06a7004d405be0a9e00c102ac815940b96056702a1815140a8e054b02ad815340dc208f9037682f5c179605bf02e0823fc022a00bf02b480a84172e0117046d80a24053e0a97013e808dc16e1011582a78172c0aa60049008a8283c00d5012780078000c09620613002b8153c007207ad00608133c0c2a0053051c815940b4a06110515815740ace02d702b08102409ea04ed02b582cec14fe056d00328183c0abe01df0170814140062055902e58325c1976054302a28151c0a96055b02a681b8411f206ed05eb82f2c06ea038301b480e3c099604b702668041c0b7e05c1047f8233c01ce009102688028c014e017f0054802ac041607010035805dc172e01390024814640ad204dd034e80f640bee0beb02788158c096a04df00b8805d40f0e01c900a38067c033a04fd027b8142c09d2055302628146c0976061300188156409b2061500298015c1472050f025e828ac192e0cbb0280818440aba056700ef8140c0a2e04e103078157c0a0e04e50273813fc0c0605fb030080ed410aa0813026b822240646032705f9812fc098204e302574041e0c26056b059d828ac0b96054302a28151c0a96055b02a681b8411f206ed000782f5c0b4a071f007c401960b4a061103098183c0abe055d02b3828ac03be02e10018815640c2a0053002b828e400c9) (ReplayFast.packedGroup 2 0x306088a05e9031d8027e0cca0ad2804ac17b40a9e05f301788040412f900658309818440aba003702c5815440a9a054b02ad8161c182a0545041c8166c00620559030a8014c00ae0a3902b2828ac0a9e05cb02b38077c0a8605470370823e40dda000f05eb8183c0abe060302fe816940c02))
def a9 : List (Nat × Nat) := [(27,0x1f80d106481b80c000c), (50,0x29a0fc06883240dc060), (74,0x1f20e8070032415a0a805282140c004f02400e006002600b0038010007), (79,0x1a407203501980c805a02b014c084022), (96,0x1f80f5072035016807403501980c805a02b014c084022), (128,0x1f20e80700324188060027812008e007), (131,0x68832414c09803000e006a0290100038018005), (138,0x38015c0a8038818009e03b01c00dc048008), (147,0x17e07f02000fe07a03b01b8076037), (183,0x3dc1cc0d3067031c10c046), (191,0x26810007c83a01b00d505c02d00fa03c01c00d4048014)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c500018161c00720c370395832cc0b1e016b06568055201d7000f02e28184c0a9a054b02ad830541676054302a28151c0dc208f9037682f5c145605a505598153a006f061305158183c0abe01eb02a9807a40ad201ed02aa80f940062054302a28151c0a96055b02a681b8411f206ed000782f5c0c22055d0301817fc0bfa05a502b581634107203d102f980f4c07aa042b02b0800dc0a9e0317042580c6c01a20557017e80bec002608fb00758159418e6049f062180e140ab2084700e2800b40e3e056302c582424065e0a2c8075c17fc0a9e060304258155c002601eb02a980c6c05fa0555018b803440ac201e902b4807b40a86054502a38152c0ab6054d0370823e40dda0bd705e5806a401d60559062f81284188603b503b78126c04aa0231058b403ae035202210009816340ade05c505dc8029c032e070705de8063c02da0cad02da8042c0e6d00378309815340a8a054b02ad815ac107203d102b0817cc0aaa0a2b001b8156400da019100ea803aa032305fb03098183c0abe0a2b00f6807ac0aa601e902b4816940dc2061102ae8150c0a8a054702a58156c0a9a08f903768003c17ae058d02e28015c13f200cb02b5820e407a2056101ea817c407a605f301f180f7407ca003102b280644033e05570026807140ac6044d024f817ec03da01eb04fc8172c03d2047700d980ef418c20bf500de82efa038b058d02b7804ec034e070704e5406f60c0605fd02d2818040c0a078b024482ff403720b3e80ddc17f40c0204830240806de0f160be280d9c172c03da01e90301817f40bf605a504b28126c06220483023f821dc0651019f824f807a40c0605fb01dd8113c12ca0c0500cdc0c1c11f5019182b481594093e054d02a28152c0ab6056b041c8151c0bfa0601000b8004c002a0c8502ab8158c07fa0c610602811dc0776041b04c282fd40902078a8075c1694145606130370818440aba054302a28151c0a96055b02a6823e40dda000f05eb815540c1e055f02c6815640b8a005700658172c0bfa056b041c810ac03d6055300f4815a403da003105e5818540c0605fb0110806a40c9e0971062b800bc18de001302c08155c124e036f033c401b60b4a0a2b030981b840c22055d02a1815140a8e054b02ad8153411f206ed000782f5c0c1e055f02c6815640b8a005700658172c0ad6083901e8815840bfa05f30215817c407a601eb02a9807a40ad203e301f2800c40c2a060302ff8180400da0a2d0190803ac0e3601a900ea8315c169e002f000b80b6a01d7054d05c18159200db05cb030181694120e00330585807cc00da0067006dc01541791005782e582d4c0b1601e1007581b1a006f0a2b02e58184c0c1e055f02c6807ac0aa601e902b4815540062054302a28151c0a96055b02a681b8411f206ed000782f5c0c22055d02d2818040942003704598282c0b8a039b01d082d4c173e0914801bc184c1456060f02af807ac049a01e902b4800c40942054d02a28152c0ab6056b041c80f4c0aa60037018380d3c00a708fb0602400de0c260a2b03078157c03d6024d0188801540aa601e902b480ed4006204a1000781554019605cb02a6815140a96055b02b5820e407a2056102fe817cc0856058d02b7807b407c603e502a18151c0dc208f9037682f5c0c22055d030a8155c15960635024d800dc00a6056501c3828e40442001c8029c0e0c08ee0a3900d482042006f04a100658150c0a8a054702a58156c0a9a06e1047c81bb417ae060302fe816940c020483023f8204c0b8a087704a1400c6001e0c970309818440aba054b02a28156c0a9a060f02af828ac0c2a060303008159c00a60cbb002b8153c147205cb02b2800c40ab2003700f4807ac049a056902a98128c11aa00bf02ab8036c06ea038300288155400ca03e300ab815ac0ade0839056580f4407a60623031a821840ac1015782a1815140a8e054b02ad815340dc208f9037682f5c13160b3b060a8161c00060039007b401960a9e055700288150c0a8a054702a58156c0a9a06e1047c81bb417ae006504c582cec182a05f9001c81a7400d6040904b98158200cb054f02ab801440a86054502a38152c0ab6054d0370823e40dda0bd702b78163400260101058681c1c0d3a040f020481e5c0ac100378309800c40ab2061500298015c1472056505158153c0b960c97065d818440aba056700ef8003c0a96054502ad815340c1e055f0301817f40c02003702c38162c10720c1502a8817b400ca0375017580e4c0cb2085d02b480f4c172e0101010481de4088605568032c184c0c22055d001b8162c0aa2054d02a58156c0b0e0c1502a2820e40b26003102ac8185400a60057051c815941456054f02e58325c1976056700ef8150c0a8e06e1047c81bb4001e0bd705e58183c0abe060302fe816940aaa00cb003280a9c094601ff02b480a2404260ce300ab8160c0b0a0101004a80f4407a6056100b0c2174036e022504574055e0b12059303d1805c4029201c7047f8236c01cf00e7013d40196001e0613002b8153c0aaa00cb030881574006e058b02a8815340a8a054b02ad8161c1072059b0018815640c2a0053051c8159414560c97065d8159c03be054302a381b8411f206ed05eb8183c0c060601003280f14115a039900ab80584081a040f020481584044a00090561800a4108600a701788026a02c3055f02b2815340a96055b060a804040a8a083902f68172c0d3a046f0319823bc10e2067502ab815a40ef20b9680abc184c0c2a0053002b828e40aca0a2b064b832ec0ace03d101e980f8c0ac208c1059140196001e0613002b8153c0aaa00cb0032815340a8a054b02ad818440aba003702c3820e40bda058b02a8830540b3605930018815640c2a0053051c81594145601d300e78172c192e0cbb02b38077c0a8605470370823e40dda0bd703078157c0bfa05a501c180da40aae004d00098025408560c2f00cb8080c0e0e013b00808158c07a203d301ea80f8c0ac201b701128055c0322014100a180304172e04770074c11340ad1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13900018161c131603e301ee80f940a86054502a381b8411f206ed05eb8325c179605ff02fd816940b8a01b3041f8055c02da00f9056381584059e086e80d9c003c0b8a02d5005d8184c0c22055d02a68152c0ab60c15009c8000c0b0e0b3b01ee80f940a86054502a381b8411f206ed05eb817fc0a9e0bed007582404070a0045000d8224a02db) (ReplayFast.packedGroup 0 0xb6c07ac03da0553001b82cec0fe20557005d818440aba054d02a58156c182a))))
def a10 : List (Nat × Nat) := [(24,0x7e0344192060), (27,0x3441920c505a01bc0c0007), (41,0x4001fe0fd07b03981c80b705782880fc06f), (43,0x1bb81580710280134082035014808001c008), (50,0xf907403801920c405b02a014e098030013c09a04801c00d4060019), (54,0x1a20c9062830017006f03000d4052007), (109,0x1d00b805802a41480a204900a404e007), (115,0x17c07e02000fa07a0360170076035), (116,0x1f20f7070035c0fc060), (117,0xe8068832414806002080c0050006), (171,0x7403801b00c9057829c0c004d02400e006e03501800a4032006), (176,0x17c07e03c01c80cc06082c015a0a404602000fa06c02a813406a02c), (182,0x2000ff07e83e41c00d1064831416807803881bc0c004f02080d4060019), (200,0x3441920c505c81e00de06002080d4052007), (205,0x7f83f41f60e405b82bc14e0a2), (207,0x3fc1fa0f9072034416e0af05101c40de04f), (217,0x3e41a20c906282bc0c004101b80d4050006), (219,0x1fe0fd07d83701780a004f025012408c), (221,0x7f83f41f60f50688278128092), (222,0x3f41ea0d106602f015a0a404f0274128092038815409a044018008001c008), (226,0x15c0aa04f02080e006a02600c8058010007)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58d02a3815140a860bcb0308815740a96055b02a681b841456060302d281804195a08ff00a78050402be0183066c8263c0ad1024382a6802cc016e0789046e8158c0aa607d1057d80cbc06620a50811bc056c016a017d011b400ce019605a305eb800cc10f20be100ad802d4046f01e70118c0244016101c7837082d4c0066087900ad8020c038d022581cd80e8416a60bb1048a4085e0ab204a502aa81b840c06060103ee83224078a0b5301d0800cc15160221010ac089c08d9009d80078004c009a00cb0309817140ab205a300188150c0a8a054702a58156c0a9a06e1047c81bb417ae0c970515818540c0605a503008159403aa01a9047b81dbc0942006f0045821ec1532098e8043c184c001e05c502ac817f40aaa054d02a28152c0ab6056b041c810ac0a8e054305e5818440aba060f02af81b840c0605ff02d28153c1886084b02b2823640aae022100d48004c132e076f0053802cc02b2017b04018079a0037003703098155407ca003102a1815140a8e054b02ad815340dc208f903768003c17ae0bcb0308815740c1e055f0515818540c0605ff02fe8169416760c1502c38000c0272016d02ac8006c0a9e0b4d02ab8021c008a0041018d8310c13120a2d02a880be40aca039b02a980ca40b2205c700f18109c17ca009d02df8170411fe014100a98084402af020100ec807fa013b071f039482a0c16ca024701004021e001e061302aa817fc02da0559059d80f940c06001b02a782d340aae00bb0308815740a9a054b02ad830540272000302c38262c006e03dd02a1815140a8e06e1047c81bb417ae0bcb03078157c0b4a06f3037c81bd4010e009d00f38055c0e5501e782cb816fc0b8201e5047f40276001e0a2b03098168c0b8e02d5061a8154c05f2031c8043c003c0c26055502a68152c0ab60c150001818440aba058704c58150c0a8a05470370823e40dda0bd7009c81c040dfa06f302ff805b40ab20b3b01f28180c0036054f05a68155c0176003700188183c0abe0a2b00488028c013a03a102e88173c010e055302e3801d2010f061302a78156407ba03e500188003c192e054d02a3818540c22060f0301817fc0c020bed04808226c059e0381034b829a40aca024303b7401d611760552800dc184c0aaa016d02ac818440aba054d02a58156c182a013900078000c0b0e098b001b800c40a86054502a381b8411f206ed05eb82f2c0c1e055f05158180c0bfa05a503008172c019600390629830dc0dfe06fd037c8006c0aa605910395816fc0b8201c701cd8079411fe01e700f1807840652032b0416801d4062a00870105c2eac0ec901e785158172c0c26055900188150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd703078157c0c2a060302d281804040201ff00ea812a40aca03c503ae80e04022a055680f2c05041522017280e3c151c0a8a054305e5815740a96055b02a681b8403c9001b8309815340a96055b060a818440aba058702a1815140a8e06e1047c81bb4001e0bd704c5804e40aaa0003001c81bfc186e0a2b02e582f2c0b4a01c702df81704003601e585a9825e403c20c76800dc184c0aaa016d02ac800c4006e098b02a68152c0ab60c1500078000c0c22055d009c8150c0a8a05470370823e40dda0bd702c38314c03ca056502528071c0b8205bf02cb800e40df60701037b81be401960a2b02e582cec07c603dd01f282f2c0c1e055f02d2818040fba039b01c080da41026006b02ab815a414ea001b0671823fc01220899004e808dc10e501e585158172c0c26055900188150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd70308815740c1e055f030a8180c0b4a06010402807540ad20b75054c8226a038f061302aa818440aba054d02a58156c182a058702a1815140a8e06e1047c81bb4001e0bd70001804e4107e00390065805b40ab20b3b01f2800c4038e02f9007c819fc19520c2904264071e0c26054d02a58156c182a098b00078000c0c22055d009c8150c0a8a05470370823e40dda0bd702c3800e40df6083f0065828ac0b96016d02ac82cec07ba03e500188290400d601d504ed829d40aca0c33007c81a5c0ac60cb50017806ce034e056080b6c184c0c22055d02a68152c0ab60c15009c8003c00060587059d8262c07ba03e500188150c0a8a05470370823e40dda0bd703078157c145605ff02d2817340b8a00c700b6800e4107e072b037781bec0b22055300e38290400d601d504ed829d40aca0c33007c81a5c0ac60be70167800bc034e055702b082de4036501c783098183c0abe098b02a68152c0ab60c1502a1815140a8e06e1047c81bb4001e0bd702e2818440aba058702d2828ac0b9a0003009c805b40072072b02c88154c0dde083f006382cec07ba03e50018817fc120202f9034b830cc01f2002f02b18148417ce0ca9016782a8c034e055702b0806ce106e0c6302b4405b6001e00c702e2828ac0b9a06130308815740a9a054b02ad830540272000302c382cec131603dd01f28150c0a8a05470370823e40dda0bd703078157c0bfe05a502a7803ac008a072b03798055e0b22055305f682404059e0aac801bc184c0aaa03e500188003c0c22055d02a58156c0a9a060f02af8151c145601e900f5807b40ad20553001b8262c16760c1503f8804e40aae00bb00b68071c0b9a05c500ab8153c17da01b30139832a4071101578007802ec0c26061102ae815340a96055b060a804e400060587059d80f8c07ca054302a28151c0dc208f9037682f5c192e083f00ab80c72038f000f03098183c0abe0a2b00f4815a403d601ed02a981fc40aae00bb0001818440aba058700188150c0a8a054702a58156c0a9a06e1047c81bb417ae061503008156404e6054f04ad828e41481016d80078184c0aaa060f02af828ac03d2056900f5807b40aa60037059d81fc40aae00bb01f180f9400620c970308815740c020565016a8127c02da05590459809340702015702a7405b60062061303078157c145601e902b481594093e02d50007805b40aa9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d102b08021c019605c502ac817040b7e05a302fe810ac07a6060f02af8163407c603dd00188150c0a8e06e1047c81bb417ae0bcb0308815741456060302d281804009a0013004e81294042e038101b48089407920bab00e3800cc12aa0a2d00f18109c046e07d500af807540122024300584057e0c26000f02e2815640b8205bf02d18183c0abe) (ReplayFast.packedGroup 0 0x19c003c0c26055501f2800dc0036054d02a28152c0ab6056b041c817cc07aa))))
def a11 : List (Nat × Nat) := [(13,0x1a20c906282d00c0006), (25,0xd1064831416809803000dc04200c), (27,0x1a20c906282d00de060), (58,0x12e07002b80dc06002780f806002a), (67,0x1d00d106482d014809803701800aa0440140084018007), (171,0xb803c00f207103701b00a0030), (182,0x3441920c5030010406a006), (217,0x1c00d403001640ae019), (242,0xa7053019c0cc037016c0a004f026811001c00c), (243,0xddc57d0a7053019c0cc05101b80a004f026811008403a011008403200c), (261,0x3f41820b8058028008003f), (266,0x10007c83a01b00b803c01d40aa035), (267,0x7e83e41d00e006c03441700b403881800aa04d02000e0052014), (274,0x37703f41820bd05401c409a03801a80a404c008), (280,0x13605b00f807603801b80d404c016), (283,0x1bb8afa129067033016c0a2037014009e04d022010807c03801b80d404c022010806402c00c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x201064e80ab408ee01e300a5815a40652017301d48120c0392018380928053615c60498809fc00dc0036061302a6815140a96055b02b5820e40be605fd000781554085603d102b0800740b36059d0308815740b1600cb0013815640b4a061505158091c013a055101ea817c40c1e055f02c680f8c07ca003103018180403060201064e8076c03c601dd00a68052c065203a90135804a402f601970092805cc02ea018f00ca807240b7a013f009e808640bbe074300e5409ae0a86054502a38152c0ab6054d0370823e40dda0bd7001782d3c002e0013033e8099e06de055680c1c15640196054302a28151c0a96055b02a681b8411f206ed05eb8083c04060205001782d3c0b020b5f00c1402760c26055100188150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd705e5818440aba0a2b030a8180c0bfa05a500ea806a40c9e0033062b831bc040a002f029282ada004f061302a6815140a96055b000d815ac107203d102b0800dc0aaa000f0515818540b4a0027004e8091e0aca01d500d4806c2013b00270309818440aba001d02c5815440062054d02a28152c0ab6001b02b5820e40be6060304aa8109c0736000f02aa8032c0b3603d102b0817f4085603d3001b80f8c07ca054302a381b8411f206ed05eb8183c0abe0a2b030a816940c0204a5004e815a411fa012d02ab80134002601c501238158c006607d1033a82d8c08ee08f101e0830bc08fe008b024d810bc13fd024782a1815140a8e054b02ad815340dc208f9037682f5c040602090617827fc046f03830505404b60c06060101b48227a013b003102528009c0c26061102ae800740b16055102a6815140a96055b000d815ac107205f3030182554084e0a2b00f180e6c0b3a059b01e8815840bfa000f02aa810ac0c1e055f02c6800dc07c603e5030a816940c0202a300ff8080c041a0209004e80da4116e0b9b02a9402760196054302a28151c0a96055b02a681b8411f206ed05eb8155c009a0013061780714104a038306128158a004f06130308815741456054d02a28152c0ab6001b02b5820e4003a058b02f9800c40aa2060304aa8078c0736000f02aa8032c0bfa0a2d02c4816740b3603d102b0810ac0c1e055f02c6800dc07c603e502a38150c179606e1030a816940c020027025280274048e03c902ab8022c0166017b010182eac009a001304c7807fc143200b1046e815a401220553067180a3411fe03b3039b4009e00620c970515818540c26060302d2818040aca01d5047b808040942020904c7400760c26054d02a28152c0ab6001b02b5820e407a2056102fe8003c0aaa05f302158183c0abe058d01f180f940062054302a381b8411f206ed05eb8325c0c22055d0515818540c0605a5000e8009c0b9600cb038f804b4046e024702b280754035208f70017800a409420911012ac004c0aad024782aa8032c0a86054502a38152c0ab6054d0370823e40dda0bd7010b802740706024386178155a046f012d02d2800740c26060f02af8006c0b1a054302a28151c0a96055b02a681b8411f206ed000782f5c1456003101f280f8c0aaa056b041c817cc0bfa042b01e881584004e05cb039481c7c019605f101e9815bc006e061102ae818540c060601002b800cc073605650252808dc0a56038304aa819f4174603cd02138005c0c120357057d82b02046f056502a1815140a8e054b02ad815340dc208f9037682f5c185e002d02ab8005410e205628096c184c0a86054502a38152c0ab6054d0370823e40dda000f05eb81694003a060f02af8006c0b1a0a2b001880f9407c6055502b5820e40be605fd021580f440ac2002702e581b040e52071f0065800dc07ba061502ac800cc0aca012d0617800b40aae0017000a8231c0ac6022d80e48088608aa03fc8096c184c0b4a06150515800dc0c1e055f0007800c407ca03e302aa8006c0a9a054502a58156c0ad6083902f9817f4085603d102b080074004e058d02a18151c0dc208f9037682f5c0b96072902ac800cc0aca061102ae80f540e4206c100f281b140e46071f0065817c407a60bcb0300804b40306036f02ab8331c009a0bb5041b8332413fe0563043b8071e0ad202ad067081f4419bd018382b2815640a86054502a38152c0ab6054d0370823e40dda0bd7033e82e8c002e0c8d00178057e034e05628096c15940ab205a502c68150c0a8a054702a58156c0a9a06e1047c81bb417ae05cb0362815bc0c06038505e482e8c00aa0c8d00968158a006701d505ae4009e0b1a054302a28151c0a96055b02a681b8411f206ed05eb8180c0bfe05a502a780c6c062e084b00688155c002600590011815640b9a01c5038f8158c185e002f055a80e140ac9002382ff8153c0c06084b02ab80c5c01a2054302a28151c0a96055b02a681b8411f206ed05eb816940c020c4304c481594185e0255038f82c5c0b9a05c702e4808b40aa605510455815a2003b061302a6815140a96055b000d815ac107205f301f28003c0bfe05c502ac800cc1696000f00198009c0c2605c502ac815340a8a054b02ad8006c0ad6083901e8815840bfa055502f9810ac07aa003701f180f940062061102ae828ac02be001d01c18085a003b061302ab80134001e00230013817140ab205a300188150c0a8a054702a58156c0a9a06e1047c81bb417ae0c9705e5818440aba060f02af828ac0c2a060302d2818040aca01d50110823dc003a04a1032c822cc1862039b02a9808dc10d20b5280afc184c0ab2054d02a28152c0ab6001b02b5820e407a2056102fe8003c0aaa05f3021580f8c07ca0031064b818440aba0a2b030a8183c0c06060101b3802740eca056501d88021e03aa0a688019c184c001e05c502ac8168c0a9a054502a58156c0036056b041c80f440ac205fd02aa817cc085603d5001b80f8c07ca003102a18151c0dc208f9037682f5c192e061102ae828ac0c2a060302d281804010e00cb00198155c013a056500ea8088411ee04a101d88201c0eba0c2d01d0819ac16a5009d82ac80da4042d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a901d3811dc090601950571804940256018100ba8160c0b0a0b5f0016406561266098480c7c184c0a9a054502a58156c0036056b041c80f440ac2000f009f8069c0ac6003702f9817f40aaa042b000e8166c0b3a061102ae8162c0196002702ac816940c2a0a2b0123802740aa2060f02af8163407c603e500188180c0252017b01018315c191a) (ReplayFast.packedGroup 0 0x72e03fa0c8f00f18052c0ad202ad034980ca4089a))))
def a12 : List (Nat × Nat) := [(14,0x1a20c906282d00c000c), (17,0xfd07403801a20c105201c40c005501a80a004001900a0038018007), (19,0x3441920c506082d00c0029), (25,0xb803c00f20710370140082029), (67,0x7f03e01e00ce06603040f20710300120080029), (78,0x7c83441920a403c81b80c005502080e006002c0148080028007), (150,0x3fc1fa0f906883041780b7), (159,0x68832418a0b403401800b0029), (166,0x8003fc1f40f606f01f808203f), (175,0x1c00d603001640aa019), (193,0x14008003fc1f40f606f03000fc04101e00e0060020), (199,0x8c83441920c505a01a00c0029), (202,0x4001fe0fd07d03d81ae0be05d027010a07e), (227,0x7e83e41d00e407003601ae0d1057829014409904282040fc078038818008202c), (229,0x2e011807e83e41e00e807003601ae0ce06002c015a0a404602140fc07803881b80da068030014009e04d02080e006002c01480800320140070034010007), (272,0x7c83781b00d706302dc12c056), (278,0x3e41c00d806b831816e096030017c0ac04f), (283,0x8003fc1f20c105e02bc140099), (289,0x4601c00b604c018006a02000c8050010007), (291,0x7c03c01c007103701800aa05002080d4052019), (298,0x1c00b6030006402e007), (307,0x1f20e005c82640c0036), (309,0x8c03e41c00c905002500c005802a81040700350100064028007)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f501818172403c2055304f880094072a0037041e81d940cb2056505d58284c0ced003781818184c0a86054502a38152c0ab6054d0370823e40dda000f05eb8171418f9002581818184c0a86054502a38152c0ab6054d0370823e40dda000f05eb81564108e0c7c800ec184c0a9e001b01f28150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd705e5818440aba060f02af828ac0c2a060302ff81694062e084b01b880de406f6037702ab815640aca084702e68193c01d6056b02c6820e407a203d502b0806a41046012900ac81c7c16aa012302c58162402160cad047f8050419b5001b81f2800c40c26054302a28151c0a96055b02a681b8411f206ed000782f5c0c22055d0515818540c0605ff02fe816940aaa0037000d815ac107205f30215800740b36059d02c581544004a054f04258155c004e0c2f0101802bc0ab20c4304aa8159403c601568057c184c0a86054502a38152c0ab6054d0370823e40dda000f05eb800740b36001b02aa817f40ad6083902f9810ac0bfe002502a78180c07ca084b02ab8009c185e0203009480c6c0062061102ae8162c145a0059049d8004c062e00d102a88167407a2056101e9800dc07c6060f02af828ac0c2a01c502b18072c055202ad0151815940fa2056906218323408ee021901948109c08fe08f1024e8242405f6041b0044c2b8c1345002782ff8184c0a9e0603042580c5c0a9a054502a58156c0ad6083903078157c0b1a054302a381b8411f206ed000782f5c131203850057400960c26061102ae800740b16059d02cd815340a8a054b02ad8006c0ad6083901e8815840bfa000f02aa817cc085603d502f88183c0abe058d001b828ac0c2a05a503008032c004e05590123804fc03a601cf00e3802240292056300c3804a40302026b0012804bc03fe014b00ba81614032e01bd81b782892032f061302ac815540a86054502a38152c0ab6054d0370823e40dda000f05eb818440aba060f02af828ac0c2a05a502ab8334c133a0cd08097c061c025e061302aa800dc0036054d02a28152c0ab6056b041c817cc0be203d102b0800740b36059d0308815740b16002702ac8071c0112014902b1817f4001e042b0065816940c2a0a2b01238027407a603e301f2800c40c1e055f015680a8c0fa20569033a80dbc0aae09ff066f83382030f061302aa800dc0036054d02a28152c0ab6056b041c817cc0be203d102b0800740b36059d0308815740b16002702ac8071c0112014902b1828ac027e01cf00e9817f4001e042b0065816940c2a0247004e815440b1203d503078157c0b1a03e301ee80f940062054302a381b8411f206ed05eb8323403960ba3015680a8c06de02cf023b815a40aae03fd01ff808640486004d020d81064030e01bd00dd82efc0b5e0cd680a4c17f40c26000f02a6815140a96055b02b5820e4085600cb02d28185414560247004e815440062054302a381b8411f206ed05eb818440aba060f02af81804002a01a700e2809ac00aa004d0025804a40aae055300e58094c011702a302b440226038e013f001b8006c0c26054d02a28152c0ab6056b041c817cc0bfa000f02aa810ac07a20561000e8166c0b3a061102ae8162c0196002702ac816940c2a0a2b0123802740aa203d503078157c0b1a03e301f2800c40a8605470370823e40dda0bd700448158c0276001500d380714005a00610094805ec032e01cb00ba80ab40292074f0582402260b4a0613030a828ac001e0555001b815340a8a054b02ad8006c0ad6083901e881584004e055901238032c003a059b02fe817cc085605f101f180f740a8605470370823e40dda0bd703078157c0c02008900948060404d60c2f00168231c034e0557000b808b2011301c7001b8006c0c26054d02a28152c0ab6056b041c817cc0bfa000f02aa810ac07a20561000e8166c0b3a061102ae8162c0196002702ac816940c2a0a2b012380274006206030516815440b1203d502f880f4c0c1e055f02c680f8c07ba03e502a18151c0dc208f9037682f5c0c020c8d00e580ab4054607d1023b815a4043203290213811fc091208f103c58090c005a008b00bd8022415c6060b01378215c128d027181a581824077d026f820d81064177d0243800b80054002203fd00c380ffa0397060302fe8169403fe0c1d03d34061e0c320bcb024f8106c0fa2047705fa82aec037a018705f44071e0b4a0613030a828ac001e0555001b815340a8a054b02ad8006c0ad6083901e881584004e055901238032c003a059d02cd817f40be6042b02f880f8c07ba054302a381b8411f206ed05eb8183c0abe060101078080c0426026b00d38158c191a01c700168005c118e01c901fe4071e0c26000f000d817f40aaa054d02a28152c0ab6056b041c817cc0856001d02cd8032c0b4a06150515800dc07a20561001381564048e020302ce818440aba058b004e80f9407c600310107818040be2026b00d38158c191a0ba300c780824040a03d302a18151c0dc208f9037682f5c0c1e055f01b780e140aae006b041b827fc038e0cd480c7c150c0a8a054702a58156c0a9a06e1047c81bb417ae026e809fc00dc0036061302a6815140a96055b02b5820e40be605fd000781554085603d102b0800740b36059d0308815740b1600cb0013815640b4a061505158091c013a03e301f2800c40a8605470370823e40dda0bd7009f8069c0ac6018f00e58083c040a0c8d05d18090c04df004d02c08155c06de002c8121c032c0a86054502a38152c0ab6054d0370823e40dda0bd7003482d7c06da02428044c15a40a9a054502a58156c0ad6083902af816340932049b00ca80724085e032503df802240aa5021981d480e44074e0483009282b8c032901cb80c78184c0a9a054502a58156c0036056b041c80f440ac2000f009f8069c0ac6003702f9817f40aaa042b000e8166c0b3a061102ae8162c0196002702ac816940c2a0a2b0123802740aa2060f02af8163407c603e500188150c0a8e06e1047c81bb417ae06030100832740395) (ReplayFast.packedGroup 2 0x8782ad8153418c6046d02b48129c03d20977054181fdc01c200f302c78084418a10025800e8006c00620c970515818540c22060f03098180c0c020559046980e5406e20565032c8021a003b001b01f2800c40c26061102ae815340c1e055f03708151c145606150301817fc0b4a060102a7800740be602dd017280bd417820b5304bd80c6417da))
def a13 : List (Nat × Nat) := [(13,0xd10648314168060), (14,0xd106483140c0028), (18,0x1a20c906282a40c0040), (19,0xe8068832414809903000d4050007), (27,0x6883241520a70438180082030), (67,0xddc57d07e83e41e80f007403801b00d506603241700ac03c01c40d8060028013c09a04402080c005a0240110080018008), (68,0x30017e0b605702ac13c041), (69,0x1fc0e004081c40c0041), (199,0x8c03e41c00b903000e00520270100064028007), (222,0x3e41ae0c905b8280132094), (229,0xb805001fa0f006882b414808003881b809a04101c00c0058020), (268,0xa004001fe0fd07b03d41ae0c005e82b410a07e02080e0060020), (311,0x1fe0df06b82e8138092), (312,0x30017e0ba05c82b812e03e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2583098021c13160a2b000e8172c0036003100078325c0c1e055f030a8180c0b4a060102ac8234c004a039502b28036403aa08f7044d8128411a2055301e48155c1306008d06094021e1456001d02e58006c0062000f064b8184c0c1e055f030a8180c0b4a060100578021c0ab208d301ca8159403aa08f7044d8128411a2055301e48155c14ee059100f5801241756066e8043c02bc0c26054302a28151c0a96055b02a681b8411f206ed05e782f041456001d02e58006c07c603e500188003c17ae05c50069804fc0872008704ed803dc04d6027502a9804e4060a020f01028155c00d6083702b48127c04fa0476813ac03dc0c26054702a682f04003a008704ed800c40036013f021c8003c01a605c50057818440aba054302a28152c0ab606e1047c81bb4179e058705158172c07c603e505eb8183c0abe06150301817f40b4a059100f58280c0e46006b001a8329c007e05510541828b4055a08dd023680424036b036302ab404e6006203e501f18006c027e00f701358184c0a8e054d05e080074010e09db021c8003c01a605c50057818440aba054302a28152c0ab606e1047c81bb4179e013902c3828ac0b960bd705e58183c0abe05a502a980c140aae027502b48127c08ee027d047081bec02b600b500418280c000a058f02b0805b4079e01b4813ec15340c0605fd001a800fc0aa20a2d01d180c8406520429047e409ee0252012b013cc21f40059027580078007401a605c505158172c0036003103098150c0a8a054702a58156c0a9a06e1047c81bb417ae061102ae8183c0abe061502d2807a40546083700ff804ac194e006a8135c10e406ea02478252811b2036b055702a9815340c0605fb034781a040ac60451047e80064150e088880b6c161c0b960b5300f0800d4151e00790070827f201ef061302a3815341782001d00438276c027e000f006981714015e061102ae8150c0a8a054b02ad81b8411f206ed05e7804e40b0e0a2b02e58006c07c603e5001882f5c192e0bcb03078157c0c2a05a50300807540c9e0a490034828d40aa6012b00ad80814140605510182800cc100a06a306488163c02d6055702b48078c194e0155007b8127c01ea0c1b00da8000402c70b55047f4021e001e001d006981714015e061302a1815140a8e054b02ad815340dc208f9037682f3c145605cb000d800c417ae061102ae8183c0abe061502d28021c02c601d50327800cc149206a300ab8329c0c8901638043800c40036013f021c8003c003a00d302e28184c0c22055d02a1815140a8e054b02ad815340dc208f9037682f3c0b0e0a2b02e580f8c07ca0bd703078157c0c2a060302fe817ec0b4a016305d1811b4094a04a7024f815a403d20aa903fb82e1c0aa601e302a880e8c0652032b017680c8415f60563011a8070c11020ae3008681e5408a6055680b1c021c0c26054702a682f04001e05ff02fd80f74158e069700188006c027e0439000e8034c0b8a061102ae8150c0a8a054b02ad81b8411f206ed05e7804e40b0e0a2b02e580f8c07ca0bd703078157c0c2a060302fe8169406ea036301be8155c045a016d02b4807a40546083705c3807fc02520163014e81b140aa201e300ef800b40746032b00028001c0652031f01908158405da0243012380fcc0916048d022e8186c0c820bbf047880b2c11ca09d302b14091e0aba0547020881054177e01550165805a4196205628121c17f40c02041303c5405b60b4a0613030781844001e0031000d80074145605cb02a1815140a8e054b02ad815340dc208f9037682f3c015e05c505e0815bc02da00d3009f817fc0bf603dd056381a5c06c6055701218157c17ae055d02c3808b406fa0439009c80f8c07ca0603024f811dc089a044b02b182ffc066a0495066f80f3c0c5a0561000282c1c0de60159065280b5c037206908121c15740b0e054302a28151c0a96055b02a681b8411f206ed05eb8157c0b2208eb00248280c030e006a8116c172c0aa609ff00cbc16440e45008783098151c0a9a0bc10007817fc0bf603dd056381a5c027e001d0069815bc02da05c50057818440aba054302a28152c0ab606e1047c81bb4179e013902c3828ac0b96001b01f180f9400620bd703078157c0c2a060302d28083c040602050394816440aa60187003381c0c03aa0005000381584079e0197004380dd406c60557041b815a40d1e068105ff8112c038f0cdf019a4021e08720ba302368021c18c604a501d1815a4068e083701a98155a032f054502a38152c0ab6054d0370823e40dda054301be82f9c16f20c6306454061e0872054302a28151c0a96055b02a681b8411f206ed05eb800d4007e057702a8800b40746037d016680d12027f000f000e8034c0b8a00af03098150c0a8a054702a58156c0a9a06e1047c81bb4179e0bc105158172c003603dd001882f5c0c1e055f030a818440bfe05fb02d281594195201d50327829240aa60aef009f82b1c0d2e015700198080c040a0b6680abc154c0c0605fb01268052617520964809fc159403aa05cb0069815740c9e0a3502a880e8c0a86054502a38152c0ab6054d0370823e40dda0bd702e28157c149205530654804e40b0e09db0185801a400de015b01028280c165200330351820141922056100b58078c0ad203cf0220805540ca204150246402be0c26054702a682f041456001d02e58006c07c603dd02a1815140a96055b0370823e40dda000f05eb8183c0abe061502ff817ec0b4a002502e2800dc01a60ac7034b802bc06e2037901af80ddc0aca055700ea8193c161e07a102b48158c156a002b00948080c025f01230068c253c13d900af83098151c0a9a0bc10515800740b960025001b8003c0b8a061102ae8150c0a8a054b02ad81b8411f206ed05e7804e40b0e001b01f180f9400620bd705e58183c0abe061503018169417920047016e80b9412f6044100578021c0ac900af85a9807840b9601d5032782a841232021103c98038401e60c508043c15740dc20b5300f08151c0a8a054305e58152c010d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55702c08309c0132002e807bc0de40a7a03448057c003c003a00250069817140c26008701e8815840be205f303078295c13160a2b02e58006c0062054302a28151c0a96055b02a681b8411f206ed05eb818440aba06150301817f40b4a056500ea8193c035209a902a88285c07460c5700f182a8404ca020503a9819cc0f6605570155828a41045) (ReplayFast.packedGroup 0 0x13309a902a88285c07460c5700f182a84040a00f703ea801a400ce))))
def a14 : List (Nat × Nat) := [(18,0xd106483140c0040), (67,0xd10648314108060), (76,0xfd07c83d01e00e006282d41600a404a023010a08003c81c40d006002c014009a04101c00c005202000c8038010007), (87,0xf8068832418a060), (104,0x5c01fe0f007002a410e08003881a00c005002080fc06e030), (123,0xf907a02f016a0a905202500f2029), (151,0x2e014007f83c01c00c0054821c10007103401800a004101c00dc060020), (164,0x2800c005802bc14c08e04001c40de04f02080e0060020), (171,0x2800e00688298100071037818009e04101c00c005c020), (177,0x1bb8afa140060028810005a0210104070030011008003c01c), (182,0x6ee2be85302580cc05602880e20500268110084041014808803c005), (195,0x4601fa0f907002d412e06001c00d0052025010006402c005), (203,0x97814009e0300178080018008), (218,0x1f20e005c82d40c0036), (227,0x1fe0f207202f81600af053028811c02e), (278,0x7002b80e2060028013c0820370148080018008), (289,0x1fa0d506882f013a094), (291,0x7e83e41e80e806c0304170078), (309,0x3f41f20e806c030416a078), (316,0x12808c02a013003801800a404c02000c8058010005), (317,0xa082a013003801800a404c02000c8058010005), (318,0x7f83f41f20f7070034416a0af03000a404a005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60f02af823ac0aa6003f003780b5400d6014701358276c040601290515818540c0605fd00ab82e1c0242010502a8801b4074a01e3017680cac0642014480a3c184c0c22055d02c38150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd701ef8103408120a7502b081a5c026a00050449405160c26054d02a58156c004a0c15009c8150c0a8a05470370823e40dda000f05eb800c400f605c502d2818440aba058703078157c11d60553009482cec01a60439016a8006c192e06150301817ec0d3a026b01ed8048c15c6033502188050e093e065e8082c14140c260025059d8150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd7003780b540062007b0069800fc00d609db025d828ac182a01590101816940c22055d02c3817140e3e010b00e78074c097a013903078157c11d6055302628163c034a017b0040829fc099e043902878006c192e04e105e5818540a0e04e502738180c0bf601ff015280ab405460569042a804140af201350258813b40ac2040903478318c15fa04f5034e809ac08ee04f102b180d8c096e05f705f580f6c09b6045102ab812d409be001900a3813dc02a2014100a18051402d204e3027d8068402ce0411020980614113a018904b781b8c0dce06d9036a823cc0da60af70368816a40d9e0c0880c2c0a8c0ad20451028580d8c099a051901568146c054a05150280810e40a1204dd04518153409fe033f019d80d0c067a03eb02638132409a604eb00c28144c09220639047e810a40986097902558046c09a901858328812141205016782fd8180407de02b9019e8123c092e085905f14051e0c260561000d800c40c22055d03078157c0a8e05fb02d281804028e041500bc80fbc039202b9019e82164029f0be302474041602b2055d02a68152c0ab60c1502c38262c0a86054502a381b8411f206ed05eb81bcc029e00050003815840812005d820a80fba007f02d500078184c0062007b0069815340a96055b00128305400de015901018150c0a8a05470370823e40dda0bd702d2818440aba058702e281c7c021604bd009c814040c1e055f04758154c098a058f00d2829fc099e043902848143c003604dd04518325c09c20bcb0515818540a0e04e50273813fc0c0605fd0300800d4194e003902bd800fc0aee005d0652813040aa20a2d00a981324096204b901d180c8c028a016b00b3805a409a604bf02718141403fe04df027d80a94055a02a3028a8146c0a320569007a809f409b6050d023a811dc06c6037d020781014081204cd02ab812dc09e604f102b1813bc0ac2001900d1806e4195a04b300c2813e4091e01050275811ec09aa051102564042e0c26061102ae8161c0062054302a28151c0a96055b02a681b8411f206ed000782f5c0c1e055f0515818540b4a010a809cc184c0a86054502a38152c0ab6054d0370823e40dda000f05eb8169405aa061102ae8161c0062007b02e281c7c0406015900378034c0c1e055f05158185410be04250085c019c194e057b0043c1d340401002580078184c0062007b00698171405aa001b02a1815140a8e054b02ad815340dc208f9037682f5c0c22055d03078157c1456061502d2815ac0b1a0025041c8217c084a03e7021080264010e0b2b00378080c0faa00670474832740aae0ca702a9815a4033e02008043c034c0872054302a28151c0a96055b02a681b8411f206ed05eb81604010e0069024f80814015f0c9d02b4402660bfe084305a180bcc16a60b0b00334021e0026001502ab82cbc0ac5007b83018180411a605588012c003c0c26002502028158c002a040902b08103c081a060f02af8325c0036010102a6815140a96055b02b5820e40b1a056f0018810e405aa054302a381b8411f206ed05eb818440aba0a2b02d28171401a60c4100948080c0e3e070702c580154009a004b02a88155c05d60363003680ab405460c7f023a401b60c2605510007817140062061102ae8183c0abe0a2b030a8055c0395002583098183c0abe0c97000d804040a9a054502a58156c0ad6083902c6815bc00620439016a8150c0a8e06e1047c81bb4001e0bd7030881574145605ff02d281a7404d6055902e28034c003a036302ab8013400260707039682cac0b160b4302a8400760ab200d302e2815bc1746046d03198127c11de0569022a8323408ae0557009982ae20037003103098150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd703078157c1456061102fe8169407ca03e3000d800740b96008702f68262c14ae03d102f9817c407aa056100128171401a600af021c8026404d6007b00c8810ac00da013902ab8147c009a0013009f830ba00f7026b021c8151c0a8a054305e5815740a96055b02a681b84074603a505a98162c03c20b3f039281b1400f60121009280ab40baa046d065680d8c02160556809cc003c004a05c503078184c010e0a57000e8150c0a8a054702a58156c0a9a06e1047c81bb417ae061102ae828ac0b4a0139002b4064604d604390069817140b96054302a28151c0a96055b02a681b8411f206ed05eb81ecc068a055701be80134002607d3009fc04a40e0e0837009d815a40ac6049f057c404e601320031000d802bc0872000f000e8009401a605c503098021c07a2056101e9817cc0c1e0a5704c5828ac0b9603e301f28150c0a8a054702a58156c0a9a06e1047c81bb417ae061102ae8157c0c2a060302fe816940856006d02ab801340026087700e28285c0ac60427057d82e8c08ee037d00c88129c005a0203045f401b60bfa061300078021c0be6042b001880f9407c6001b00578026404d6001d00128034c07a2056104c58150c0a8a054702a58156c0a9a06e1047c81bb417ae060f02af80d8c1746006d02278115408b2056902b1804ec002a01c300d38303201330031000d802bc0872000f000e8009401a605c503098021c07a2056102f8817cc0c1e0a5704c5828ac0b96054302a28151c0a96055b02a681b8411f206ed05eb818440aba06150301817f40b4a01d50327806a40131) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9db00858055c00da01df00824042e05aa000f0309800c400f600d302a68152c0ab60025060a801bc02b2020302a1815140a8e06e1047c81bb417ae05a50308815740b0e05c5038f8042c145601f700f98041200db00310309815340a96055b0012830540272000f003d8171401a60b3b02a1815140a8e06e1047c81bb417ae05a50308815740b0e) (ReplayFast.packedGroup 0 0x1fc00fc00d6))))
def a15 : List (Nat × Nat) := [(13,0x68832418a060), (14,0x1fa0f907a03a01c00d8067031c1800b803c01c40c004601800a4032007), (18,0x7c83441920b503c0180052007), (31,0x28012808c83e41c00d106482d415008703c01c40c004f026810407003001700a4040008), (46,0x7e83d01b00d506202500ba054), (61,0x3f41f20e006882d40c0040), (67,0x2e014c07803300e206c034014009e04d02200c001e00c), (76,0x37703441880b5054025010a0710340134070030014808001c008), (87,0x17007f03c01c0071034018009e041), (156,0x11907c83a41a20c905a8180052005), (159,0x4641fa0f907a03a01c00d806002180f0071030013c08203801b80c004c02000b0038010007), (161,0x1fe0fd07c83d01d80e607202f010e07c), (163,0x7c83641a20c9057821c0c00380138090040005), (167,0x2000ff07e83d01b80bc04f027012407c), (179,0x10007f83f41ee0f406e03601aa0d106202e416a0af04b02480f8054), (200,0xfd07c83a01c00d805e02d414809404301e00e206002a813c082034014806401c007)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54d0370823e40dda0bd7064b82f2c0c22055d03078157c1456060302ff816940ade05ed001b80684182a00eb018c8158c0b0e0003002280db4070a038102ab80064005a0893009481c7c026a0bb5041b8163c0ac205690204810dc0d02044b001a800fe195e08ff02d9803b4158a005d0397400d6113a03f50012c181c15890001816a800c40c26054d02a38180c0bfe007b00008153c06f2042505f780c64006e0bc08000c003c0c260031003d81714087202d5000d8150c0a8a054702a58156c0a9a06e1047c81bb417ae0c9705e5818440aba060f02af828ac0b4a00d3001282cec182a0587001f8011c054a02ad0151815a4006a01a102b1806140d3a046d05d0811dc0bf205f705f580d8c160e044b02ab81584045a001903a58059c08220413001680004000e089d065782af4033a08a100708326417d100e18301817ec0c020cbe801ac184c0062007b05158011c05460569015680a94007e054d02a58156c004a0c15059d8003c01a605c5021c80b540a86054502a381b8411f206ed05eb818440aba060f02af818540b4a085f021280f9c07c20421020e81944028a049102478078c006a0427047e811cc06c6037d02ab82804155e055d02c38157c02b6020505018080402d6015300a8804d4082a0560801ac15740b0e054702a28150c1796054b02ad815340abe06e105a9800d400ce08e700ad8280c01c200f3058c805e60b1e08fe80a2c161c074603a505a98050e03c20a088023c184c004a0b3b0018801ec0872061102ae8183c0abe0a2b030a8180c0bfa014500c38078c03c201df02a880e8c065202ed00238217c083a0c9d00a14011e0c260a2b030881574030e01e102a8817f40c0601e3001880e8c065202ed00ef800fc0a9a054b02ad80094182a0587059d8003c00f600d302e2810e405aa001b02a1815140a8e06e1047c81bb417ae0c9703078157c0342056300c281a7404d603db002382bb40287014302b44011e0c260025059d8325c0036000f0018801ec0b8a00d302a68152c0ab60c15001f806840ac60185034e817e41456061102ae8061c194e0145002380b540a86054502a381b8411f206ed05eb8183c0abe061502d2805e400ce01fd00958055a02f306130308815741456018700f1807840bfa060302a8800c40746032b02a980c84004a0b3b064b8006c001e007b02e28034c0a9a054b02ad83054007e01a102b1806140d3a03db02fc809ac065202ed0653807740c1e055f02d280b540c2a014504b48161c1316054302a28151c0dc208f9037682f5c179605fb00e7807bc0dd606e300bc80a7416aa012304d082b8c000203350378810c4026a08fd03408158202f306130308815741456018700f1807840bfa060302a8800c40746032b02a980c84001e007b02e28034c0a9a054b02ad80094182a003f064b8006c167601a102b180614065202ed021c8183c0abe0179023b8127c0311018780a2800fc0c26054d02a58156c004a0c15059d8003c0062007b006981714087202d5000d8150c0a8a05470370823e40dda0bd7064b8183c0abe0a2b030a8180c0bf605a500fd807fc0fee0cbb00f5807b40ad201a102a981fc4093e056302ab806140032069d05d0800b40bf20b07000380cd412ae056101f782194077a041305df40516008e003f0309818440aba054d02a58156c004a0c1502c382cec001e0031003d8034c0b8a02d502a1815140a8e06e1047c81bb417ae060f02af828ac0b4a02050394816440aa60145042f80f8400d200670326829d40d2e018680a2c184c028a055103078157c0b4a02d50308815740a9a054b02ad80094182a05870007800c400f605c502a1815140a8e06e1047c81bb417ae072902c88154c053e020f001f82cec01a60439000d8325c0c0605fb00ac806840ac60185034e809ac034605f90091805e415c601a5819081a1a030b054302a28151c0a96055b02a681b8411f206ed05eb8061203470613064b8006c004a0b3b00d08158c0c1e055f02d280b540c22055d02a68152c0ab60c1502c38003c0062007b02e28150c0a8a05470370823e40dda0bd7039481644053e020f001f8034c08720a2b034e811dc0bf2049f00ab806220343040502b9406260ad205c502a1815140a8e054b02ad815340dc208f9037682f5c038608c502ab80d8c17460185820681024160e056080bcc184c0aa6054d03078157c145606150301817ec15f608fd02b1815a403d201c3011a80a54118a0ae302ab80c1402d3045303ca405660bca02ed03ff405160c26060f02af8169405aa061102ae815340a96055b0012830540b0e000f0018801ec0b8a054302a28151c0dc208f9037682f5c0e52059102a981e4c040a021301078011c167600d3000d8325c17960a2b030a800d4146a006b065d8276c028e0157034e809ac07b20beb009082d540ac600f3047f80416028201bf00bc4011e007e06130308815740a9a054b02ad80094182a0587059d8003c0062007b00698171405aa001b02a1815140a8e06e1047c81bb417ae0bcb03078157c1456060302d2800dc06f2042505e48011c05ba0b5300f080414041e0211010381e4c1712097900b6803cc0af20135047f830cc0ac20b1902b1810240c96013985d18042e0c7a0cae8082c28ac0c26061102ae81b840c0604250018801ec004a0b3b016a800dc0a9a054701bc82f2405ba0b5300f0800fc001e00d302a1815140a96055b047c81bb417ae060f02af818540b4a0b8703fb807ac03da027302b48154c0fe2049f033a8155c106a0563000c801b6081a0b12801fc184c0c22055d02a68152c0ab60025060a8161c1676000f0018801ec0b8a02d502a1815140a8e06e1047c81bb417ae0bcb03078157c1456061503018169401020159010181c7c0b1e0139001f800dc06f20bc9016e82d4c02da01e1009a8158418c6086f02b48129c0fed003f83098150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd70018801ec0b8a05a5030881574004a0c1502c38183c0abe08eb0037804a4167600d3016a800fc1455) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc7800983172008f061302a78109400020555016a8006c0a86054502a38152c0ab6054d0370823e40dda000f05eb8325c0c22055d03078157c1456060302ff817f40b4a05c5002382f04179a0a570080832040636084b02158009c0aae0c2f000982062008f0613000081554001e00c702e28153c084a02d5000d800c40a86054502a38152c0ab6) (ReplayFast.packedGroup 0 0x3ce0f1205628069c153c0c0605ff03558311c12a1))))
def a16 : List (Nat × Nat) := [(0,0x1f20d106482d40f0060), (18,0x1ba0b404c0254108014), (26,0x3f41e80d806a83481880b404c02100a8014), (31,0xddc57d08c83f41e80f206c03581aa0d306202d0144098042015c0a804202080e806a022010007802800c), (35,0x3e41a20c903c0180082028), (54,0x11807c83641920c001c006402c008), (99,0x12d053821808c03700c8038010007), (105,0x9703a01c00d105c02dc0e2069030013c07c028), (112,0x7f83dc1a20af053027c12c02e), (121,0x118070035813006002a80dc06a019), (130,0x14e06701b80b6057028013c09a046), (133,0xf706b034c0b6057), (156,0x1fa0f907403601ac0d305c01e00b6057), (161,0x5602a00e206802680f007002d0148030010005), (162,0x37703f417a0b505401c40d004d01c00a4010005), (172,0x3f41e80e8072831016a0ad), (180,0x1fc0f907b83c019c0be05b82c015e0a604701fc0e202e), (188,0xddc57d051016809e04201d008803800f), (194,0x4601f20e006c83240c005701c0080032005), (208,0x3e41d00d7064831010e048), (210,0x1d60e005f02c015e0ad05302380c002e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9705e5818440aba060f02af828ac0c0605ff02fe81694094a006102b5815b40b0e0003001c82cec021a086f00d0815840ac6013505928069c186e06ff00dc81714182e072b00c2800bc0b22058f034e811b40d2e055300b680f6c1816083101cd80c840a5607ca8086c184c000205550021801840072056d001881294008e000f006580b540a86054502a38152c0ab6054d0370823e40dda0bd70308815740c1e055f0515818540bf60601042f80f9c0842064d00868081412e605c5064e8158414060569021b8164408e6055302278112c19be0a0b02ab8261c04490061801881294008e00430309800040aaa02d502a1815140a8e054b02ad815340dc208f903768003c17ae061102ae828ac0c1e060302d28180410720c1502f68295c00c2085f01f380f84021a05c5002b803e407360017000980f340aae093501d78005403e7056902af8158c03bb045503b140436006204a500218184c00020555016a818440aba06e105158180c0c020c8903ee80f14193e0b5301d08081c0d5900f980078032c0062061302a1815140a8e054b02ad815340dc208f9037682f5c0c22055d03078157c145606150301816940c0205c5002b80e6c079a0ae3007c8161400d2008d0102832740ad20a0b04a8403e614b20a6d00258155c116e05528030c183c0c26054d02a28152c0ab60839052b817b4182a003102528003c0002055500218032c0036054302a381b8411f206ed05eb8325c0c22055d02af828ac10de010102b08002400c200f902b1810140cea015305d18085c0ad20557022b8043400260a44807cc003c0c26000102aa80024008600cb0018818440aba0a2b000a8069c0176079702068085a00c3061303078157c192e054d02a58156c182a001b00808151410720a5702f6800c4094a00430000815540a8605470370823e40dda000f05eb818440aba0a2b02d28180402a2055700a98158c002a070700258154c0f8208b702e280e6c00ad004780078184c0002055500218032c05aa001b00188150c0a8a054702a58156c0a9a06e1047c81bb417ae0c970308815740c1e055f0515818540c0605a502128011c0aae036d00a98158c01f2006f010180774094a086f02b080024164a0839060a817b414ae0101000a81c1c00aa004b003082f24049a020103d78078416a501dd807c8184c0062042500238155c06da015302b18010c00020555016a8006c0a86054502a38152c0ab6054d0370823e40dda000f05eb8325c0c22055d03078157c1456060302d2815640b8a01dd041c830540bda0a57008080054190200db038340776001e061302ac8171401f2012900238155c06da0425000081554008600cb016a8006c0062054302a28151c0a96055b02a681b8411f206ed05eb8325c0c22055d03078157c145606150301817ec0b4a056b02c38000c167608eb059280bfc0aa6056102048318c10de069d02b48129c07b6018985d481e5201f30613001881094008e055701b68054c0ac6000f000081554008600cb016a8152c0ab6054d03078157c145606150301817fc0bf60189059d8305405fe01dd02ac8171401f20185016282e8c1602044f0291815a403d202a300e1829ec110201ef84eb8154a03bb06130000815540086054d02a58156c03120c15001c8003c0006061102ae8161c1316003102128011c0aae036d00a98158c05aa054302a28151c0dc208f9037682f5c145604a5043781584026a01a7037f806e40a420c3c80dcc12940dc206030300832240fba03c500d1c1b2416a501898309800c4084a004702ab80db402a60563002180b5400360c9703078157c1456060302d2818040202018902ac81d9411aa0bab01d6815a40aa601e900e1806760096083a80c4c003c0c26003102128011c0aae036d00a98158c002a054d02a28152c0ab6056b041c8183c0abe0c97000d804040b1a056f000081554008600cb016a8150c0a8e06e1047c81bb417ae061102ae828ac0c0605fd02d28171419020bc9021580c0411de069d0206800b202a7040505d3402ee034e09ca8023c1094001e0613000081554008600cb016a8006c0062054302a28151c0a96055b02a681b8411f206ed05eb8325c0c22055d03078157c1456060302fe8169402a601670023817140176018902b5815bc0b1a010100098013410720c81038981c1408560bc904ff820dc185e02fb02b481034093e0675047781a7203130613064b8003c0062001b00008155400860a2b03078157c0c22055d02128054c02ce0047005d81714019602d502a1815140a8e054b02ad815340dc208f9037682f5c16760c1500d0800dc000600f902b18103400320ba30017808e4034e05610631821bc0ad204a700f48061e03860a3280b3c150c0a8a054702a58156c0a9a06e1047c81bb417ae029900a882cec182a01a100018158c164a05610631821bc0ad204a50253807a4038608c502ac4054e084a000f0309800040aaa0043006580b540036003102a1815140a8e054b02ad815340dc208f9037682f5c192e0bcb0308815740c1e055f051580c54070a031101c081564108e00f30094820dc176a0569024f8054413160b3b060a806840b0e000300838158c164a058f02b081024086e0035058a800fa02a3054302a28151c0a96055b02a681b8411f206ed05eb815bc0b1a01010009801340e0d00f383098150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd702fe8034c0ad60c2f0215820e201a7000f00658184c0a96055b02a682cec01f20c14805dc1714084a054302a28151c0a96055b02a681b8411f206ed05eb81484094a086f02b0800240f120c2f0047c158c03420b3a8023c003c0c26000102aa8010c01960031030881574145605590252821bc0ac20009010b81034080a00f28021c184c00020555016a800c4001e061102ae8183c0abe06e105158180c0bfe060102a781094008e0559062180e04094a07dd01e2830c410de0b5301d08158400860979000480204011e00ab01038327c01a60557005d82574044e046d04648103401e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa57059d830540aa601a102fc800e40ac6010d02538127c0ad201e900e1808d403f7079500fbc2b8c1101010d82aa8000c0a86054502a38152c0ab6054d0370823e40dda0bd705e5821bc08da0561021d804d4034e0b7d04008312a00c3004700078184c0002055500218032c05aa001b00188150c0a8a054702a58156c0a9a06e1047c81bb417ae) (ReplayFast.packedGroup 0 0x10d830a8180c0bf6059302c6816440b1e))))
def a17 : List (Nat × Nat) := [(33,0x1f20d106481e00c0028), (35,0x1f20d106482a40f0060), (48,0x3e41a20c906082e00f0060), (71,0xf907403801920c40300158090006), (93,0x8c015c0aa04101c00d4032007), (105,0x2300d1064829813006001a80a4040006), (121,0x4601a20c9053029013006001b80d4052020), (124,0x8003441920c105c02a010c068030010406a030014805801c007), (134,0x7e83e41ee0e807303801b00d1067032418e0c406002e01680a203c01c40c004f026812008404101c00d4060029011008003200f), (168,0x11907c83a01c00c9062018009e04801b80a4032007), (169,0x7e83e41d00d706482e016e078), (179,0x2320fd07c83a01c00c906202e00f0071030013c09a04801b80d4052019), (195,0xfe06002000fe076037015c09e04101c00dc060020), (196,0x2800fe078039819c0c005802bc14c08e04001fc0e204101c00c005c020), (206,0x6702b80dc05e028013c08c03e01800bc052007), (209,0xddc12c07e830417a0ac03600c004800c), (220,0x2580fd07c83801a20c105c01c40c004d02000c004800c), (238,0xfe07c83801b00d7067031816e09e04b01fc0ac04f), (247,0x1fc0f0073038019c0b005302380fe071030010407e02e), (249,0x3f81f20e006c033818c0b704f02580c0056), (251,0x7f030017e08003f81d80dc05e02080e0060020), (253,0x7f03c01cc0ce06002c015e0a604702000fe07603881b80bc04101c00c005c020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4302a68152c0ab60c15001c8003c0006061102ae8161c1676098b000e8025c0ab2036901c1800c4094a056900238032c05aa001b02a1815140a8e06e1047c81bb417ae0c9703078157c145605a5003782c9411d6064d0035815840aa60cbb00a3810dc006a01a1034e811dc0c7a056301ed822f2012b061302ab8011c001e000102aa8010c019602d5000d8150c0a8a054702a58156c0a9a06e1047c81bb417ae0c970308815740c1e055f0515818540b4a056b02c68004c009a0ccf041c821dc1976009502a84025e0c26060f02af828ac0ad201e9000e8011c001e000102aa8010c019602d5000d8150c0a8a054702a58156c0a9a06e1047c81bb417ae0c970308815740c2a05a501518025c0aae0111041b827a40706055100e5815ac0b1a001300268333c10720cbb004ac019402a2009500794072e0c260569051580a8c012e05570007800040aaa00430065816940c1e0615030881574192e054302a28151c0a96055b02a681b8411f206ed05eb8006c05aa011104f481544003a083701c182b6c0abe01e90023800c413160b3b060a8161c0072022d00e58078c085201ff05668080c040a08e100794072e0c260551000e80f0c078203830018812940c1e055f0515815a403d200470007800040aaa0043006580b5400360c970308815740a9a06150301817f40bf60329019581acc063e0321031081874084204350218801940922048b04928150403030617023e404460ad202a302af807a4041e029d064e81fdc19760181059d8068413a20562804bc184c0ad20a2b01518183c0abe01e9000e8011c001e000102aa8010c019602d5000d8150c0a8a054702a58156c0a9a06e1047c81bb417ae0c970308815740c2a05a501b4801841976009702a982bd415ba06bd02c38060418290097800e80da406de061302b4828ac0546000f000081554008600cb016a8151c0a8a054305e5818440aba054b02ad815340c1e055f037081694012e030700e58083c0406021304e280484024600d30076804440b1a01cf8671823fa03970307030e828ac192e0613030a8183c0abe000f016a800040aaa004300238007406d20061065d80dbc054601e900658006c0062054302a28151c0a96055b02a681b8411f206ed05eb82f2c0dbe061102ae8180c0bf605a503fb82e1c0aa201cf035e827140242012300e581adc01da0ae3008881acc124a08ff04528295c0c6208f5067181a740dae017b0207810240ea206e480e7c010c0c26000102aa80b540036054302a28151c0a96055b02a681b8411f206ed000782f5c192e061102ae8183c0b4a012900c08034a012f0a2b00218184c0c2a060f02af8003c05aa000102aa8011c003a056901b480184039e01d3064b832ec06de02a300f48032c0036054302a28151c0a96055b02a681b8411f206ed05eb818440aba05a5004b81fdc046a012900c082cec060a00d280c0c06040abe058d0080826bc0d89023583098183c0abe0a2b02b4807a40b4a06150151818440aba009705c3815440fee01e304b4800c40a8e054502a182f2c0a96055b02a68180c0bfa05fb035e827140242012300e58307401da0ae30195826840f2a0321037180c140dd60167817782f02012f061302b4828ac0546054702a28150c1796061102ae8152c0ab6054d03078157c0dc206150301817ec0b4a020f010981af4138a01210091803b415c60111047f81e5419c60305052b82f0200c302a300658150c0a8a054702a58156c0a9a06e1047c81bb417ae0c9d01078080c040a012103268019c00d20c15004b8063a003b000f0309800040aaa0043006580b540a86054502a38152c0ab6054d0370823e40dda0bd703078157c145606150301817ec0b4a006102ac81714003a085f020e8059c0ad202a3064e82c3c1666020f01028155c0aa60123040f8275a02cf001d020e8108407ce0a2b042f8003c0c26006102ac81714008e000102aa8010c019602d500188150c0a8a054702a58156c0a9a06e1047c81bb417ae061102ae8183c0abe0615024f823ec02ce0557050082c3c046a045b02258114411fa044d066f8158c1876001902b68161c0072064d051b801bc040a097303f5832440ac2023905a98099603c20b02811cc180c0bfa05fb03008109c111209f905188124c077a0c9a811ac153411f6049f02aa8032c0a86054502a38152c0ab606e1047c81bb417ae055d02af811cc10ae0437021d810cc18160561066f8002413660551021380c840f920b1105ed4059e003a041d0210800c40c26054d047d8127c07ce0a2b042f8003c00c2055902e28011c0002055500218032c05aa054302a28151c0a96055b0370823e40dda0bd70308815740c1e055f030a81694089e0473021b810ec08660c0b02b0800241366055100b38154c0b2201eb0108820e4182a05ed0025823a414c606af0037827340ac60227050081b0a044f00170163800b202cf060302fd8169407760cdf044482ccc0935001d80078184c00c2055902e2800040aaa004300658006c0062054302a28151c0a96055b02a681b8411f206ed05eb8325c0c22055d03078157c1456060302fd81694003a040d0207810140812056302b0831040012017b00b382c940aae0839060a817b414ae0101000a81c1c00aa004b02a9804340ad203bb019a8085e093e03bb0227811d40fea0133821a8337a021b01e900e181efa003b000f0309801840ab205c5000081554008600cb016a8006c0062054302a28151c0a96055b02a681b8411f206ed05eb8325c0c22055d03078157c145605a5034e82e8c17d6063300868007410de056100048084410720c1502f6823bc191a067500a98115c02660569055c8155a0423056d02c3800e4026a072a800ec15140a8e054b02ad815340dc208f903768157c0a86069d05f5815640b8a0bd7024f811240ad2001d00f482cec182a01a102c38158c03fb01c3044740436192e001b034e800c41746063300078184c00c2055902e2800040aaa0043006580b540c22055d02a58156c0a9a060f02af804341455) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3006981fac16ca00650028817d40bf2056302078117c044a03fd03d581d8a03970613000e8025c0ab2036902ab80e0c0c1e055f0515815a403d200470007800040aaa0043006580b540036054302a28151c0a96055b02a681b8411f206ed05eb8325c0c22055d030a80254182a003900888034c00ca0051042f81f0c00d501118309800040aaa) (ReplayFast.packedGroup 0 0x111859d830540222))))
def a18 : List (Nat × Nat) := [(14,0x1f20d106482e00f0060), (48,0xf907803801800b905401fc0e2068030013c08203501800a4040019), (74,0x3e41a20c905b02601000780370180040007), (75,0x7f03e41a20c903c0180082020), (134,0x14e06701fc0e2057028013c04e007), (136,0x6ee08003f81fa0f9070034419c0c906203041720b605802a01440a004c01fc0f0071030013c09a048021010007003701a80c00520220100064010006), (153,0x7f83f41f20f507903bc15e0a2), (179,0x1ca0ad0528288124086), (192,0x3f81f60f2075037417407a), (229,0x7f03e41a20c904001e00c0020), (231,0x37715f429c0ce05101fc0e2050027813408403a011007803800e), (254,0x6701fc0dc057028013c08c0300100038018008), (264,0x1540a004d01a80c005202000a0038010005), (267,0x7f83f41f20ef07402e016e0af05302880f0036), (275,0x2300d705b825c07002000c8050010007), (306,0x2b0150071034013408203501680a4018008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54305e5818440aba054b02ad815340c1e055f0370828ac0c0605fd02d28235c16b6012502a8803c401da08ff058c8078c00e70329019581acc19820421023b401960ac2055902e2815540a8e05fd030082b8c069a03b901de8235c071a05510168828c4007f086505df400ae00620097024f80074008e000f0309800040aaa0043006580b540a86054502a38152c0ab6054d0370823e40dda0bd705e5818440aba060f02af828ac0c06060101b48155c005605870001800e4007e059702e281704012209a1037180194044a006b044d80f24011a04008032c180c0c02097f02aa81b840bf600510027801240aa603b5044d802e4130e0855061680e840126042d05a982ba403c208e700398074c12dd003f8309800ac0ad60b3b00008155400860039000e80da40aae0383004b8011c001e00cb016a800c40a86054502a38152c0ab6054d0370823e40dda0bd70308815740c1e055f05158180c0c02010702c88154c076a0065003582384007e00d3044d830b401020c6c8032c025c0c26060f02af80b540002055500218011c003a038301b48155c0056010702c88154c076a056b059d800e4001e000302b6804540062049f00658006c0a86054502a38152c0ab6054d0370823e40dda0bd7064b818440aba006f04b98034c0fd60b6502b080194061605630207810dc006a03e90210823ec014f0cdf0484400fe0c26060f02af80b540002055500218011c003a038301b48155c0056010702c88154c0b1e056b059d800e4001e00030308815740b0e056d004b8032c0036003102a1815140a8e054b02ad815340dc208f9037682f5c192e0bcb0515817ec00a2014704c38034c085a042f00378029c164a0c0b0326824140ac20cbb001a81a3c0d02063d001f8158a012b006f0054828bc0059002b808a8184c003a036902ab80e0c012e00470007800040aaa0043006580b5400360c970308815740a96054502ad815340c1e055f0515820e4182a05ed052b80134042601cb02e2802cc0056011f008480934012900b380078032c0c26054302a28151c0a96055b02a681b8411f206ed05eb802cc016a00f30058c00f400d5002b82ab80134002600cb02a1815140a8e054b02ad815340dc208f9037682f5c143200b102288024c0466006f038882734005a002b009e80024081e023b011e806b20467055700658150c0a8a054702a58156c0a9a06e1047c81bb417ae02ab043f832ec02a101cb85158184c0dc2061102ae8150c0a8a054702a58156c0a9a08f903768003c17ae0031000081554008600cb00238007406d20557060a80134044a00130307820e414ae05ed004b8127c05aa001b064b8157c0c060601044d80f240aa60bab00f58304c14c6071300e0c32ec0201011583098007406d2055701c1800c4012e049f00238003c0002055500218032c05aa001b02a1815140a8e054b02ad815340dc208f9037682f5c192e061102ae8183c0abe0a2b030a8180c0b4a060100f48045410720c1502f68295c0026004d011280704012a0ccf02e2832ec131e01010389407060aae0603030080a8c051e029104c7802dc1431011583098007406d2055701c1800c4012e049f00238003c0002055500218032c05aa001b02a1815140a8e054b02ad815340dc208f9037682f5c192e061102ae8183c0abe0a2b030a8180c0c02056b008a8165c0b22055301da8070400de020500698019400a2085f011283274079101c183098183c0abe011502c88154c0b2e056b059d800040aaa0043001c8003c0006001d01b48155c0706009700238032c05aa003102a1815140a8e054b02ad815340dc208f9037682f5c192e061102ae828ac0c9a006b0470832ec028e00d3065581a04164a0560808ac184c000205550021800e4001e00030308815740b0e001d01b48155c07060031004b8127c008e00cb016a8006c192e054702a28150c1796054b02ad815340c1e055f0370828ac0b4a00910083816fc022a011782e0823fa022b056b059d815540006056d00658157c19c6017d0326832ec034202348083c00e40c26061102ae8161c001e00cb02a1815140a8e054b02ad815340dc208f9037682f5c0c1e010705018014400d5009182aa8150c0a8a054702a58156c0a9a06e1047c81bb417ae05a5004880454017205c5039382412017303b502aa8180c0c02089b061680e840caa0978804bc0074001e0613000081554008600cb000d800c4192e054702a28150c1796061102ae8152c0ab6054d03078157c0dc20a2b02d2815a403d2009702cb816fc0b8a05c102ac812940706036902ab8070413160b3b060a8000c007201cb00d08158c003201c30119808d411fe0091008b82264053600b904f080a4a046b056302aa8157c19c6017b03c481e1c0ac2040f021b800d40216047680e5c184c000205550021815340a96055b00e0830540072098b00078025c0b8a055902b48011c019602d50018818440aba0a2b030a8180c0bfa05a5042f810840c9a0acd010281a2c0f5201e303b3407060c26001d00078025c0b8a055901b48155c006204a502e0816fc0b2e060f02af828ac0ad201e90023800040aaa0043006580b540036054302a28151c0a96055b02a681b8411f206ed05eb8325c1796061102ae8180c0b4a0601000980134044a03c905d5807040202085f03ea802d402fa00b10671825120383056f043a81c340382011184a2802c2012f061302b480074008e000f000081554008600cb016a8006c0062054302a28151c0a96055b02a681b8411f206ed05eb8325c0c22055d03078157c145606150301816940c02009702ac812940706036902ab8072c0222056f02c68004c009a022501e482eac046a0cbb0080805440e22070d043f408d60b1a01e903ea802d402fa02050336828640d16014b0146805ca04270b610032404460c26001d004b8156406d2055701c1800c4094a056900238003c0002055500218032c05aa001b02a1815140a8e054b02ad815340dc208f9037682f5c192e061102ae8183c0abe0a2b0301818040221) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x601060e803c417ea01f100518245c10b2009302b1807241196096e8059c04ac176a0cc9047f8046c0e610073800780074059e0031021b81024012e049f00238010c0c26000102aa818440aba054d05158180c0bfa01e300ef801ca0123000f000e80b3c0062043702048184c0056055902e28025c093e0047000081554008600cb016a8151c0a8a) (ReplayFast.packedGroup 0 0x49c076c001e05c502aa800c40c1e055f02a3817ec0b4a))))
def a19 : List (Nat × Nat) := [(21,0x1f20d106483040f0060), (31,0x1e80d806a831017409e04e0250124054), (50,0x5001fe0fd07a03801b00d1062030017e0b905a02bc15006002a00e006e019), (57,0x1f20d506883241780af056826410e08403c01b40c002c), (72,0x14c0a003e41ba0d5068832415e09904382100f006001f00e803c00c), (73,0x381853828013407f83801b40d106482f817a0b405782b412c08703881b40c8060026812808203801b80c0048014), (74,0x12905a026007e03c01c00dc06a0240100064028008), (75,0x1fc0f906883240f0060), (83,0x2000ff07d03c81c80d705f02bc14407e), (88,0x128054029407003501800a404c008), (89,0x37715f42520c005102700b805a021010407e03801b80d4060022010007802800c), (136,0x37715f426c0b6051016808403e01c00dc06a0260110078038016), (139,0xddc57d051016808403a011008403c019), (224,0x3e41c00c906201c40d2060027812008e007)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47000e8025c0056055902e2800640aae035b01b7800ec00120039041c8305414ae004f0037805f4005a0c17005d8005c0b06040f02b18004407c2042101fe8072402e2067b00cf8154a002306130007800040aaa00430065800ec0056055902a68152c0ab602d5002381714003a001902ab80dbc00720c150027801bc0176056302a1815140a8e06e1047c81bb417ae0009060b8103c005a05830008818440aba05a50307820e414ae066d02c4828ac161600a900be8015c06b60031004b8127c00360c9705e58157c0c0605fd023b802440d3a07d1021d810d4007a03d7004d823c401e200df0213823fc0656014101908263402e9004f82d2828ac0c2606e10308815740a86054502a38152c0ab6054d047c81bb4001e0bd7001581564008605c50000815540c1e02d50023800740032055701b7800ec00720839052b8015c182a000901ad800c4012e049f00658006c192e055f030a8180c0bf6004f00358012c00aa058500c78154c02f6020301dd8222412ca033500b8805d4085e01c900a58302c040201ff065d80a8c093208fb0049c0bbc00fb04290502401ae0c26061102ae8013c0b1605a5051581b840a86054502a38152c0ab6054d047c81bb4001e0bd7001581564008605c50000815540c1e02d50023800740032055701b7800ec00720839052b8015c0bda0c15000480d6c00620097024f8032c00360c9702af8180c0bfe05fd0034801ac19760ae700808210401220707000a8158c080a007c8048c184c0a9a054502a58156c05aa000102aa8010c008e000f0015815640b8a001d000c8155c06de003b001c820e40bfa05ff000d821040b4a0a2b0370818440aba054302a3823e40dda0bd703078295c00ae0c15000480d6c00620097024f8032c192e0603060b802ec081e0563003ec1a7408ee068101eb8302c158604270030c0e9c0651004f82d2828ac0c2606e10308815740a86054502a38152c0ab6054d047c81bb4001e0bd7001581564008605c50000815540c1e02d50023800740032055701b7800ec00720839052b8015c182a000901ad800c4012e049f00658006c192e055f02ff817f40e3e002d060b8063c01760011061f8103c10ee006b02b1809dc19760ae7034e811dc0d02084101eb8302c158604270610400e6001e000900658184c0a86054502a38152c0ab6054d0370823e40dda0bd70308815740ad6056d02c3800e411060b25059d801ac13b600d2801dc00740c26001902ab80d6c001e002b02ac8171400620097024f8011c0002055500218032c05aa054302a28151c0a96055b02a681b8411f206ed05eb8183c0abe0a2b030a818440bfe05610204810dc0d02085f02108107400c208fb001d8158c009e056b032682cec140607cf04ba4013e0062061302b08006c0ed6000f02e28032c0a86054502a38152c0ab6054d0370823e40dda0bd70308815740c1e055f0515818540b4a0839060a8295c0ed2005704958248c03da049900ca80724009e017d0102819b400cb017300a580802009f060302fd801a411d200550026c1adc0aa5003b820e8025c0062061302a68108411f6061505158183c0abe000f016a800040aaa00430023800740056055902e28217c00c2001902ab80dbc06b6049f00658150c0a8a054702a58156c0dc208f9037682f5c0c22055d02fe816940fda0839060a817b414ae0015009d8015c14b2004b02a98067c10ae01c900b8805ec02fa002d03d7810aa0033000f0309800ac0ab205c500188025c093e0047000081554008600cb016a8006c0a86054502a38152c0ab6054d0370823e40dda0bd7064b818440aba060f02af828ac0b4a003b00268012416760c1502a98161c00720147003281934197601a102b18006400a20561021b801cc009e0b048039c16d41931005180018032c034e0ba48027c0074001e02d103098010c0076004d059d8325c0056055902e2800040aaa00cb02a68152c0ab60c15001c801240aa60147000d828ac05aa00470032819341976069d02fb815140a8e06e1047c81bb40c1e055f02a182fac0342056300e98180c0bf600970028821540006061102ae8161c009e0031024f82f5c1796061502d281584086e068104328227407de044b00708104c082a0caf055e832f417d205290661803b416a60733003e401960c26000102aa8010c0a9a054b02ad800ec009a0c15001c8003c0006061102ae8161c1676098b0028800ac0ab205c5016a8150c0a8a05470370823e40dda0bd703078157c00de0973050181bec01a6058f009b801920077000f0309800ac0ab205c500188025c093e001d0023800040aaa0043006580b540036054302a28151c0a96055b02a681b8411f206ed05eb8325c1796061102ae8183c0abe0a2b030a8169400e60839060a817b414ae0013002b802440b1200930095805f4011a0205038882734106e0bb504ff804f40202056304d08217c0842041d02318117c18c206e30648823ec10ae01c9020d8259c17ea049100f18109c040206eb00cf8059400760cdd01c64024e0c26054d02a58156c00e60c1502a2820e4001e002b02ac81714003a0047000081554008600cb016a8006c0a8605470370823e40dda0bd7064b8183c0abe0a2b02ff817f400d602ab0573832ec1082042b00a880b44185d0091833681cb4038202aa8039c003c0c26002b02ac81714003a0047000081554008600cb016a8150c0a8a054702a58156c0a9a06e1047c81bb417ae061102ae8183c0abe056b02b68161c00060039059d801ac00de0973050181bec0b1e0137003280e3406a200d28032c184c001e0031000d800040aaa004300658011c003a00970015816941456060f02af8150c0a8a054702a58156c0a9a06e1047c81bb417ae055902e2808b4025605610204810dc00ca02d505da802a402fa015b05e5818440aba02d1043280fbc082604150048802cc0b560141058c826840dc601e102a8828ac0c26061102ae80784001e001d0167800ac0ab20097000081554008600cb016a801cc1456061303088024c0ab9) (ReplayFast.packedGroup 2 0x1982ad815340dc208f9037682f5c0c22055d030a8183c0b4a098b060a8161c1406072905398019c194e0aa08008c153c0a96055b02a682924149e0c148000c0b540062061302a1815140a8e054b02ad815340dc208f903768003c17ae060f02af828ac0b4a000102aa8010c0196))
def a20 : List (Nat × Nat) := [(0,0xf906883240f0060), (8,0x1e00e005402000e2068030014009e03801800bc040008), (12,0xfd07003441920a804901e40e2068030010407003001480880400190090038014006), (38,0xe005d82dc1600ad05302380c002e), (40,0xae05502680d405202000c8058010005), (48,0x7e83b01600ad052027411802c), (50,0x2e014e07803380e206e03401780a004f02680c001c00d), (57,0xae050027810406e03000f8058018008), (62,0x3f41e80e8072831015a0a4), (73,0x3f41e80e8072831015a085)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2b030a8183c0c060a57042180b8c005e009902a7401060c66054b02a28156c0a9a00030005800241072056102f6805bc1139000d800080b540036003103098150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd70308815740c1e055f0515818540b4a04a502538127c0ab2056902e2800340006000b041c8295c108609070131815440a9e0a39049b82012001b0613000681584001e00310252815640b8a049f02b48129c192e001b034e80074000202d502a1815140a8e054b02ad815340dc208f9037682f5c0c1e055f0515818540c0605fb02d281554057a03ef024380d14005e07a5052982ccc041e020502ab8154c0246022f040f82b8c066a003d831881e52005f054d02a38075414720b39000fc0b8c1781000d80078184c006204a502ac81714094e0001016a8006c0a86054502a38152c0ab6054d0370823e40dda0bd7030881574145606150307817fc0b4a00090002800340aaa083905a18295c10860b530171828e41351001d821c810dc0aaa001780048158200270001000d8184c0a86054502a38152c0ab6054d0370823e40dda000f05eb8325c1796061102ae828ac0c2a0603000b800740ab205c50014831bc005e040d000f81a7400260b3b060a8068407b605f902c38158c063a055701b78008403aa0b39051c400860c2605570000818540c9e000f02e280b540a86054502a38152c0ab6054d0370823e40dda0bd703078157c1456060302fd81694153e0553000a815a4045601c303ca82b8c148500158227819820027061302a58156c0a9a06e1047c8151c0a8a054305e581bb4001e0bd7000e8156400020029063781714005e001f030a8193c05aa00310308815740c1e055f0515817fc0bf605a50300815ac1072001500098158c0aae036f0010819f411da058b0157817bc0ac20551067383394013a05250527807a403da055302b4827e4005b026f0601400a6081e00388010c184c0a9a054502a58156c0ad608390007800740ab205c5000080b540a8605470370823e40dda0bd705e5816940c020c6f00178007c0cfa05ef0673833940a4a0c3e800ec005c000202d5000d800c40c26054302a28151c0a96055b02a681b8411f206ed000782f5c192e061102ae828ac0c1e0601025280074104205550010800b40052002f061480e0c003e0b53033e8162c007a0839060a8295c0bde058105858339c19ca087a8016c00840c260c970007800c400360001000b800740a96055b02a68166c005a0b3b060a806840ac6003d01c180da416ee0556801ec184c006204a5041081554000202d50308815740dc20a2b0301818040fba03c505a980104037200ab010382574048a0c9e8016c003c0b8205bf02cb8184c006204a5041081554000202d502a3815140a860bcb0308815740a96055b02a68183c0abe06e10515818540c060601001681d940fba0c3101e282d4c073e03a1001e82354075a0bd105098154c0b7209c90611400f60c26060f02af8325c0036010102b7800040a86054502a38152c0ab6054d0370823e40dda000f05eb828ac0c2a060302ff8155c0026003d00ea828e4047e0319002c8206a007b0613037082d4c1456061102ae818041912056f000080b540062054302a28151c0a96055b02a6823e40dda000f05eb8180c0bfe0c9f01028081c0f06094d0635400b60702038301b48153c1472081102ab400860c260c970007800c400360001000b8007405aa054502a38152c0ab6054d0370823e40dda054305e58183c0abe0aa30207806a416ae024901208092c0d3a056102b182fac086e03d903b582f04179a0a5703b4800b40042003d01c080da40a9e0a6d02ab400f60c26054502a38152c0ab6054d0370823e40dda0543064b8006c0d3a03d905e6800c4094a02d503018180408f20765064f82f1408aa0bd30106815a40aae09b902a9400b60c2600310252820840aaa02d502a1815140a8e054b02ad815340dc208f903768003c17ae061102ae828ac0c2a05a50300830bc1352055702a880da40fb9001d82528150c0a8a054702a58156c0a9a06e1047c81bb417ae0bcb02e2814b418de002d0207806a416ae069d02b08158c086e03d905e68004c0aae036905ce4005e000202d500188184c0a86054502a38152c0ab6054d0370823e40dda000f05eb82f2c0c22055d03078157c145606150301816940c02085f021280f9c07c204690233811840a9e003b02e28193c00220553000b8163416760c15051a81544003a052d01cd80f3414160c6f001680ecc0ad20b57034b81d8c0ac5001d83098183c0abe001702c682cec0b4a061505158150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd7016a8217c084a003b02e2800040c9e001102a98153c08c20467020e8108407c203e7001882f2c0bfe00390637800bc17ce069702ab829d414a6006902b4804ac040a08fb04fb4005e001e003b02e28184c084a054f00008119c08d203e705158217c05aa054302a28151c0a96055b02a681b8411f206ed05eb80064003a001702b7815540b0600f9001c800ba007700010234810941456085f016a800c40c26054302a28151c0a96055b02a681b8411f206ed000782f5c0c06060102ac820f4193e05550102831aa002f061302128153c000204610233811a407c203e705158217c05aa003102a1815140a8e054b02ad815340dc208f903768003c17ae0bcb0308815740c1e055f030a817fc0b4a060102e28193c1352055100088154c0032056b02b782a94107205570015800e418de09c300178158c002e0581061f8289411da03fd01ff801a40d1a05610641814bc03320192801cc151c0a8a054305e58152c0ab6054d0370823e416ae0ab502b1400ae073608b6800ec184c0a9a054502a58156c0032056b041c8169405aa0a2b042f818540c22055d02a18151c0dc208f903768003c17ae05c500008193c1352055102128153c00360bcb02ff802640f3a02b102b0806a418dd00198007817140c26042502a7828ac10be0001016a800c40a86054502a38152c0031) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x210003c001c057608388010c184c0062007b00008006c0a86054502a38152c0ab6054d0370823e40dda000f05eb8325c1796061102ae828ac0c02002f05e082f3c034205f902fb8161c0ac6067d05ab81d2c0aae002100ea808ba005f000f0309800c400f605c5000080b540036054302a28151c0a96055b02a681b8411f206ed05eb818440aba) (ReplayFast.packedGroup 0 0x6c150c0c1e055f034e82fac001a04790319801040aaa))))
def a21 : List (Nat × Nat) := [(3,0x1c00b505102540c0042011006402a012), (6,0x56808c03f41f20f407403801b00d106483101700a20300120084038011006402a012), (9,0x4601f20d10648180070014), (10,0x7f83e41700b7057829812c036), (11,0x1c00d403000d4032015), (12,0xf9074834419206002080e001c006), (14,0x3f41f20f50700180032015), (15,0x16a0a90528288124086), (20,0x3e41c00c906001e40c0059), (21,0x8003f41820b805b82bc15a0a0), (22,0x1fe0fd077035c1740b7057827012407e), (28,0x1c00d806001e40c0059), (29,0x1f20e906883240c0040), (30,0xfe07803bc19c0c705f02c015e0a604701fc0e202e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76f00d4806ac0ac2069d04868107c0626065d05b4400ee16ae0b768017c184c0aae000102b2800c4001e054502a38152c0ab6054d0370823e40dda061102ae8150c1456060302fe8078c03be093f019482f04179e004501898000c005203d901ed8158c11f608b1041481582005306130308815740a86054502a38152c0ab6054d0370823e40dda0bcf02c382f04000a000102b28006c001e0bd7064b817fc0bf6069d0563806ac0d2e076f055f81bcc08060021809a815820033054302a28151c0a96055b02a681b8411f206ed05e78161c1782055705eb80214016e06fd045a804d40ac6057502b04004e0c26055900188325c0c06000102d28185411ee04a1000581554000a054302a28151c0a96055b02a681b8411f206ed000782f5c0c22055d03078157c145605fd03008172c00260807018a80c440aae001902c8807ac00920021044d80f241756008500468082410f6020103d381542004305cb01cd80e8416a609150041821a200330a2b02e58325c0c06000102d28185411ee06130005815540ab200310308815740c1e055f0370818040aa6024d044d80e6c07420b53048a8078410d9001382ac81b840c06060100098154c1136039b01d08243c16a5001382e5815640942054b02ad815340dc2060303008164403d60013002580124182a0557032680d640eba00830616831b2002705cb02508180c0c0207fb011280234113603c90006c2eac0109000b8309815640002003100078325c0c1e055f0515818540c0605a5030080e54001608f7025081964142a089b040a80dc40aae055305d58153c12b6059100f581f140092066e8005c184c0ab2000102b2800c4192e061102ae815340c1e055f03708151c145606150301817fc0b4a0601065d80754147201d905a882d2406e20bc105a981d9406320bed02e4807841756074900fc400160c26000102b2800c4001e0c970515818540c22060f006b8033c01b208d9006e815640aaa0a1501178075c14d1000180188003c0c26000100028035c019e007b02aa40016000202d500188184c0a86054502a38152c0ab6054d0370823e40dda000f05eb818440aba0a2b030a8180c0c0200050037802040406000b02ac801ec094a0555000680e04193e0ce5064481f74078a0b5301d08162c0d3200788006c28e418d5000b80028080c00de0129000080b540c26054302a28151c0a96055b02a681b8411f206ed000782f5c0c22055d03078157c1456061502d2817140c9e000b02b7830540b0e071f02c88003416ba0157001b82b9400d2054e8006c184c0c1e055f02a1815140a8e054b02ad815340dc208f903768003c17ae05a5016a800140b8a061102ae8002c0ade0c1502c381c7c0b22055302c7800040c2a064f00948006c192e0bcb0515832ec03aa0a3901258068401d60bed017a8158c08d6038101b681554136e012105aa8155c00060beb0076823fc037e09d48005c00040c26061503278003c0b8a0005016a8006c0062054302a28151c0a96055b02a681b8411f206ed05eb8325c0c22055d03078157c1456060302fe8169417820bcd052b81c7c0b16055100098315c001a0cbb00808002a002706130308815740a86054502a38152c0ab6054d0370823e40dda000f05eb8169405aa000502e28183c14ae071f02c58154400020615032780bac05be0555051c80022001b061302a8800040c2a064f000781714000a02d50018818440aba0a2b0301817f419ca0c568005c184c0c22055d02a1815140a8e054b02ad815340dc208f903768003c17ae05a5016a800140b8a060f05e08295c0e3e058905e6800040c2a064f00948006c192e0bcb02348119408d60019034e82d54134206e300058155406c6037902ab8153c14720aa48005c0b54001e05c50018800040c2606150327800140252061102ae8150c0a8a054702a58156c0a9a06e1047c81bb417ae05a503078295c0e3e058b02a8830740abe0a2b0101825a40036060302ff8002403aa0a3900e8807341902093f03ff80c6c084e06370375400260c26061102ae8150c0a8a054702a58156c0a9a06e1047c81bb4001e0bd702d2817140c1e0a57038f8162c0aa2006f0018828ac0c2a060302fe8315c0f5e0c8102a740016000202d5000d8003c192e061302a28151c0a96055b02a681b8411f206ed02a18183c0abe0615000980024000a0469034e82fac001a05550001820e4182a05ed052b800640ab205c50005400660702036902a7828e418aa05568005c184c0a9a054502a58156c001e0013000480014001a05550001820e40016001b042182b9c0c1e0a5702f6830540a8e06e1047c81bb40abe0543064b8000408d2069d05f580b5400620bd70308815741456061502d28193c1902054f051c82a9400220067002b8155c0aa602050177820140066019f02b44003600020469000d800c40c26054302a28151c0a96055b02a681b8411f206ed000782f5c192e007b01ba80d8c06fa05c500148155c104608450047400260026000100188003c0c26054502a38152c0ab6054d0370823e40dda054300d781034080a040902b18158400120c4102aa8171400f5000580098000405aa001b00188184c0a86054502a38152c0ab6054d0370823e40dda000f05eb818440aba060f02af828ac0c2a05a500068217c084a0421001d8153c0b8a064f00088154c000a055500018002c12260839060a815440bda084303d7804ac040a08050019815a402ae019f002a82d82000b000f001d817140c26042502a7828ac10be02d5000d8150c0a8a054702a58156c0a9a06e1047c81bb417ae061102ae8183c000e0005052b80262000b061302128153c00760a2b042f8003c0062001d000080b540036054302a28151c0a96055b02a681b8411f206ed05eb818440aba060f02af818540b4a0bc105e7815bc0b0e000502bc815dc00320561003380fbc02b60205020a8055402d600328003c152c0a8a055b02a68001a001b06130007800c40026001d000d8325c0a8a054702a58156c0a9a06e1047c81bb40019) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30d010e80ca40412002f80f18080200070c970301800040b4a0615047b8184c0ab20601001881284079203b7044d828ac0b8e060f02af807ac0026054f04038155c06fe000b02aa800140aca001b00078151c0a8a054305e58152c0ab6054d0370823e40bfe05fd02fd82b3c005e020101018082418260b3b060a8000c0076056304e780f640d2e) (ReplayFast.packedGroup 0 0x1c15340dc208f90376818440aba054302fe8000c18f6))))
def a22 : List (Nat × Nat) := [(0,0x7c8344192060), (1,0xf007003441920bf05e02e41600ad05482480e206e03401800a004202000f806002f016008802400e), (2,0x6883240c0039), (3,0x1c00b504a8180032015), (4,0x4641a20c904282000d006002080e006a030), (5,0xd106482d40c0040), (6,0x12e06082fc15c06e01800bc04c00e), (9,0x3441920b90340180080029), (12,0xe807003241880b605702100f206e030013409003e01c00c005e026012006402800e), (16,0x1c00d4030013408a005), (20,0x7403441920c605b029813c0980420180048014), (23,0x17007803b40e206e034014009a030), (29,0x5922be846013007902b80dc032014)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x704a101e482eac145605c703078157c03d6059100098153c0a8a054702a58156c0005
def a23 : List (Nat × Nat) := [(1,0x1fe0fd07803801a20c906082f01720b005682800d0060028010005e02c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 1654 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 1654 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 1654 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 48, outRef (192+i.val) < 1654 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 240) : outRef (i) < 1654 ∧ newAt (outRef (i)) = (i) := by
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
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 240 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 240 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 240 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 240 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 240 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 240 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 240 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 240 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 240 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 240 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 240 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 240 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 240 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 240 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 240 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 240 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 240 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 240 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 240 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 240 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 240 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 240 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 240 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 240 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 240 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 54, newAt (1600+i.val) < 240 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 1654) : newAt (i) < 240 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_13 : i < 832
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
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases hp13_19 : i < 1216
    · by_cases hp13_16 : i < 1024
      · by_cases hp13_14 : i < 896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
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
    · by_cases hp19_22 : i < 1408
      · by_cases hp19_20 : i < 1280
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
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9012
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9012 < 240 := by omega
    have rr := routeEq (i-9012) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9012+(i-9012) by omega]
    change Replay.Sat f (wantedMask (i-9012))
    rw [ne]
    exact good _
