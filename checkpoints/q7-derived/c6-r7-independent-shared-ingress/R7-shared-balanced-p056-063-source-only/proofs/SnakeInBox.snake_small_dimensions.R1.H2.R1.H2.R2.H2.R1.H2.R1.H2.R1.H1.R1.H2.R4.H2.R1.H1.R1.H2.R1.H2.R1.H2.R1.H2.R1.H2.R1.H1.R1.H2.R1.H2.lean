import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xdd837c0e7038527449cd2730a3328989c50988a3d097025b0968258289425728909d7048411f04749cf046011727248141f183140c583170ce83251d585d4170c656194823a08b822c194c64f193422a08a4227191c22617545d217345ed03f80f5174c5cf17380ef03b80ed171c0ec else (if page < 2 then 0x1dbc7a31e88b202c7c76b1e80b1e1ec47b02cc8b311db4f463d147af2cc0e9d3a7079c2c74e9b72cca451990e37198dcc43ac858d26d058f16505dd2794e2b7351cc372c44e4139450013bca4028fc53814dc5317309cb011a446a121847112ec4be12f44b92f24bcd2f28bc772bc375 else 0x475d1d40a851e00a6c297475829447442934741ca9050d1a0050013f04f413c04ed18f4639cf17391cd77319cb423588e223708d9380104235fcd672258d7e2240f513598fdc3d2cec4322cc8a2180c9f32788613b04ec02190c893258eba3220fd93250eb91f147721dc47c02d00b3d)) else (if page < 4 then 0x19bc66e7475d157419cb845d85ac17d91ab17f85fd17f11a8469c5fb17e91a646945f94f9dd1c7451d0573d1ce77369cc972dc50d46f850f147051415292ce47711db744dcc872d849512584a412751a213211a113284c74b31d0373f1cf27395cd8731dcb50f203cc0f703d14a391d8 else (if page < 5 then 0x4eb53ab4ec53a9550089f4ed889a4ed54a822714a64ea93b05291cd1544485351488714d0151321cd34a21b1349513d44c4cfd44953e93455121caa1ab88131fb528f1fb080f4a347eb4a2c8051f9d27f201127d202c7e92029283200d27c7491d16741dccb72e51c118a863718ac633 else 0x37b4e1b38613d958a965458616174f6161659e8d9b36c0d99365cda84ef8dac366167836a93c04eed2ed32f4cce332935832ed65333253577449d1073b8a8829ccb712dbcb944a80b6e2e4929f2db0b8f2e45d2f7495d1f745dd0873d9ce97375ccc72e891f248892f24a49274ee14ac))) else (if page < 9 then (if page < 7 then 0x7469d0b72f4ff83fdcff53fcd00c5961011546571a749dd197429cbc5ed4f8b3e80f983e5163558cd7425d18f0c3c20f663dd14b53d94f6d52b94ad3dc14b152bdd3873bdcd3730572d4ff8e563b64eeb5170ed83b84ed75ca8ee85165d3474b1d267461d0973a9ccd72ecdeb37ecdf3 else (if page < 8 then 0x19f8679644067c19eda0c643590c6821a0767b060318098b362c59ea18058af62b98ad44ad1385755123450912544c15d0451912744d15d244f16fc44a5136575113e57616fe45115dd5c097b074ddd2e74a5d0c73e9cd072f903054b103740d903540d104b59f554459f167f74d9d22 else 0x6c399ab3351aca6b25b0b6568abe2b98abf2b04ace2b19adf2ed5ac26b05ac06b88a56296992229559212965ade6480a58647dadb6b2dac627e09f727f1acc63309f6632dac763289fa6b118c96b0d9501c3070d1c3871d1c5882b20a882968b8824208c828209c82668288226795a1c)) else (if page < 10 then 0x68e5af768c9a386bd8fcc68edafa68cdb7568e9b6068ddaf56d7db766814f3d3cd0f2a3cb8f2c3de5ae86855a196861ae56851a1a685ce8439e8e7f3be59f36d40e486d55b526d459bc34a0d2934f4d3436d59c96719ae46721b106cc0c4d3138c6131659ac3358cd56b359a83360cd7 else (if page < 11 then 0x47e592e47c992c6f491f164ad92a6f391f564a5bcb6f29bbf46dd1bb634d1b563498d16eed8d043350d343450cf4555b9940ed050414504f6cd5a646cddb786ccdb386999a686cd1b914079a514085a534071b1f408da554075b246941b686c79b676e3db223e98fc068d5a3c6beda34 else 0x6915c356f914ea6921a416f9da477101be66911c346f8dc335261484523d48552294be687dbd86875431506d427509145e67f99fd6f159fb4fe9c2b4fe5c2970a13884e253994e413cb67493cc673d9d14c4d3144c6d36266d19b14b6dbf64b61bf36fc923948e924148f9bbc6ee5bcf)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x58f1aff6bf9b046fb5b016fa9b006fa5c706c0dbec6c09beb71e1a8156b15b256b95ad57895e354d9535554154e7049555705155669cdc155549c4470455547151c137109a59701152a6975a58701da5a70e5c0370195297149c0570dd4f0690d4eb53c9a496909be853a5a466901be5 else (if page < 14 then 0x5cc17346db17315ccdb6b6dc5c3e71d9b6a5cd5b6f70f1c996d156e75bb16e95c35c245c39c207209c227239c8059b56876cf1b3f7061b3a6d056846ced68a6d09c1b6cf9c1771edb407065c895921645597566159796636cad6605995b2759a1b2e7031b2a70216676cb1c0a721d613 else 0x72558666eb9c6a61a1bb071b1c9671b5c977291848611d84661158436149ba4718dba57191853724d8045ffd7fd5fedb9b6e75c5c6e79b9f72417c77231c9d6e0d7ad5e957a45e817a35e85b875f017be7135c4e728974e6df5b7f6dedb815d2db7c6df9c465d49b827125b80726d71f)) else (if page < 16 then 0x2e24b5c2c209ef207c81e207481c20608151fe07f61fd47f21fc47e21f7c7d81f3c7cb1eec7ad1e6c79a1e507931e487911e3878d1e2c7871e187841e0c7821e0477f1df877c1de47781dd47731da47661d8075f19ac5f8616d859617dba861818636ea58656eb1c686eb5c69619dc6b else (if page < 17 then 0x1a706951a4c6901ce98285f7c5695d645685a8856751ed4134e75326158924c158509e1580f2039ccd461570c652b8055a15b072c156044e113444c111c4451110441110043e10f56fd573d3c64b592a84a61282497912643fd0fd404100a3d74ed13b40e3c2f78bdb2e98ba32e30b8b else 0x3940e4e392ce493454d133448d0f33fccfe33f4cf433c8cea3370cda30e0c2f30b4c2b3094c193050c0d3024c063008bfa2fd0bed2a60a962a54a902a1ca852a0ca8029f8a7729bca6e29aca6a29a0a61265d77126589954ca09922640c69262cae426286d01b386cd1afc6bb1aa86a3))) else (if page < 21 then (if page < 19 then 0x5589561558155d51a1465501d406500d4014de53784ddd3754dbd3694d9d2f94bd92f54bc52ec4b9d2e64b812164851213484920e481920548091fe45b116b45a9166420d08041f907b41d10654189060417105a3c60f153c4cf0d3c2cf033c08f013bf4e633984e603974e5a395ce53 else (if page < 20 then 0x3f793e13890954384894924f040b100c3fc13384c512d83f5153053d14bc4af154853c14b852c085821208404d113044b312c40d603500d110343ff0fe03f703180c303041fa07e01f6098c23608b4211083c12203e80f303540d00ab01530111d737599d6175757cd5d557545a4d68f else 0x628189562458c862a987739153f65c64e444fd57154b552d44b4d640293ca4e29351ea581160227c55fb46b55f75c6d6434b493f44b3d4f94f5527549cd33b4e993a5499d336458cbda2f50e072c50b13321cc862bd8d613580b0231f0988250c7571d5085c22385d912c15003f90875)) else (if page < 23 then (if page < 22 then 0x68b1a6c6709a1268459a367bd9a16931b9367719da675da5c69519d6676d9d967559d464d1b486a15a8365a596566d59ae6699961674d9cb670d96266819ca66fd907641590366b59a466898a36285966658d89462498f46495911643d906641190263d58f363c58cf62d18b262918a2 else 0x70bdb156c61b176ff5b166ff1c887219ae96badbda6ba9bd971ddad46b5dbc86f1dad571bdc8b6aedc7d71e9c6e6fe1bfa70b5c536fe5c517079be26f840007005bde7041c0f6f7dc006c45b586e41b126d1daf46bcdb1c6c6daf06cc9b316bc5b1a6a11a3068bda4d692da29698da61) else (if page < 24 then 0x559cad9521965c5e005b960088dd50252fc399086965195b43ca046e13890873600c3923bd0452b4d23325e90ce13c045b2b3d24026e8cf914292432b28d3533a50d72a307212b40f2b4500a991b55217416cacd5ba16eb049949112007141cfc4a8313cd260ce102a2005b5a70c1b5b else 0xd08f962820960106c7cc22ec8bc5b2d2560ecd5cc5ae16b10cd95c1545593664d46555fcc35e1944de619106e210704195bc16ea3df55b5491986d58e97a80f6da311c719dd362c2f80bdc57655e8fed3e68e7b545c90622994c24331bee26dc2c15b8c7640c6080951b0d185a7137a))))) else (if page < 38 then (if page < 31 then (if page < 28 then (if page < 26 then 0x3f58c7431cd4f653e13334cc95ce6015d7575c5d7075bdd6e75b1d6b75a1d677595d647581d5c5eb8d8569e03613b6c3ae0b182c52bac3193becf890b208c10010ae913e995531809a62308da334acd2c22c90aa3a083213680011268178b2b583ac3ba96d2164d32e232092313e16cc else (if page < 27 then 0xd803b419097cf5cb163e492497b25c897025b896d0040429109c0150050bbd135c4d91170459117418a01142ca0b0c2c90b1c2cb0b001a2067019906581a1067819a06741a306541a4066c066018005d017005a0194062018405901a005f155d71457fd5f157d8984260c88a215873b else 0x9403b90d20fec0d287a12a4d8a72fb0d8c552ccf83778513653d32a6240cc21ef53761204ce6344199d04459981e78a0f4bbc77d56a462c43794ba4bd0fe709e19b81ef970708846f9645c56d1efc18934e94b848f10d0160c6f721fd0ca1ca07274e60ec6234834d2768f35569957b)) else (if page < 29 then 0x47753a042d00554730b7a6d3042c6020b1064c4a762b2123f0a8d38e4c643941ca958c378d8fb567c35d5be0d241998d75041993a35e102d09bc10a091503242f4b0964cd0e142ec7a552d0f3e40a4c1e091d8f051d90c2569108814098c20990d6e62f04ea651187939f8ce05241433 else (if page < 30 then 0x233c74c5dc8f300c786bd6544b9c5de42df0b9cdc238416bc2e0d077427125f31acd0d42356b923e923d4c312e83390c5a52490e51658eae34391b238690c342f0e193e216be2b451f0620969b4bf57a601493312b5c24b0dc40250ef475560fc19201b10c843155a76d2c5d11eacd9a else 0x3834905383d27e3be994a6514e01123d5aa61102312ae01dc6270ac031441000380112037c04934a80a021f8e0534c4e772ad579621e09c046e0ac5059cb3b1f112a447a4d5254f56b40e78c00254c7224960e8e48d96f961e063d01040724e286670d1c99f13b0b1c261c5cc243d952))) else (if page < 34 then (if page < 32 then 0x64e0ea0571c63021a852238808da3e5c75123f81ef5648e21494cc6a06c923407290d90e3c59c0e441e152342fb070d6e22450b9d5e4d5220e9861042adabd094d4224cf4b863570b2f1c6d24f114c3662af034c562924769fc916139ca5c437c24d2b48e222c58e23387ce081794e0e else (if page < 33 then 0x182cadb29788af432cd33438c5170dbc34e4380ff958256465e290b14424f5a2478281564028f530da7724cc76143107ee4061aed42fc492442c84548dc1770cec0840e0038d5b016f33a142de04a1d7410b83d50a894a750758e42a380460d496ed00302be36396ef3e74cd93504524 else 0x610092e0c057b81bb008300e1472303836a5aac5906398ea804d42e851f9aaf5b908366a492b36a201506a51aad6ac1a956ab1aaa415c98041597574589161458117e6aa11ca47211c645ec2d909c83ec02ec382487921d0f04d7d3e79881332c3a52554daf4b2c7484c853974c5446c)) else (if page < 36 then (if page < 35 then 0x21284e9212ca1229e189e0c216ce13ace0c60f826e600d9bb05a0f39214136a606981e34ecd2f3c698be2a78e041b8ce1d060ca0609987150bf02704c2817d62990a94a7947c04ac08d025c2b11565aa036504701c18700242d0a64a8807b31b9b4329c813304c915e31d8cec5f9047f else 0x5b558741bd8b2213f40b36108eed299daa4013857f29b55ea266539645b8c7b1c298e704c4aa748944a6126d2291668d39036122a2eb924e5b1122b00d52796d34ce820d16f734c95b704705c430f47291ba828b37e0030562d2765b142980bac03700a003a49dc488505c97e5bc4c42) else (if page < 37 then 0x28d8ce10254d1d349cd200c695332aa44f96a758df078cb980a80a5d22c0afa47156d407216cf2e6c8b1086ca9f31998bd6a341ab3bfd6c647b19e00939221138c8a5382c71723fcf8431711af073c3fb06f82603f3d21f6230aa04f38a660aac83f60711bc0600ab662a56a828bc27c else 0x6314703348caa86ca4f235a50d736474f1463718fc31a0d59210987564507053c3c1475d104ab61d861f2e65a965f840b523d96cd3828b3727fc146680c07e0ec085220c0738560d67732e95a256053d73add5db486d21a4b716a748916816400088652c2ed2bc80a702307a605293ac)))) else (if page < 44 then (if page < 41 then (if page < 39 then 0x24202bf61418e333788be237c7c86508b15550c8b73b0d22230a4222601d41807f8205677821f153c536258c5471538f7c30a0ca82fdcb2e3d2507309b0d42492000e00ad3e04f78f311b7434545293db66648e435a5a2b623c8b95acd8b5523961c36b878930fcc172b10dff3114d4e else (if page < 40 then 0x4568a2005d5158008189b5bd18e52b9cae861a89bd28549be28658de16dc5bd18ed2bf4b052be6fc575669955c2488c1863ccd462300d4e5522141608214e22608f583fa11980a41278409c17026b56a449c81c13a919544c44ab73d05953162194e2800ce35008bab46ccc7251f44fb else 0x5b08bb13eccb3f50814e63dec95d090448e539011e48b5af80348d1e656da9b20f821e336d22c34843bc693cc1d6311871389cbc527a4a3a4f7c14b333d9aa3eed149291d0474cc0aea43b172f0c2c31129d0a755f792260e9c3e624445af42c10b54c8c71f2560956009895f5ac8033)) else (if page < 42 then 0x420e0308c90a464f42fd2000a6522fdb4a0299a7e56ad05911ac93105216c108d50544190d9632fc33341987b33635078414c49041e8b6752650635dd424c4e8564f0708f09076c1d107915bd6a980c80ae1483522d8ec563c32028580a332c135b50694b66a3154a21f54dd5a95aa3 else (if page < 43 then 0x2b50f100e2d43b23e41143ec46ff01b4f2d63fc3c30548a8155096990f4d74553583d863191bf65012891b6917732908c34ab531861fca8400351993eacf1611d820325fc2021cc03eb2b6800a094430220b10a321bc0ab02a809e05e818102a16952ac002a2c615bf42c8912339c109 else 0x1d032c4d348f30e55aab5b440ac5db182b0a9926d0d6941f0fa45a823187f00c7c0bf1f9960f56e80f85fa50865d9978607b0d745a3968d5de176b6028d4d5e083df0078bef528c8d331d511322a817c05ec8e6061416a2eb108c0d6016f003d57e13f833439f411628d4aac0d8c142))) else (if page < 47 then (if page < 45 then 0x82f208a82c9f727dae06a7b560677835dee77e5e6549b03d95a313b713d8ec8138177f41488e1077c1e707597a25ce03d71c901d80cdd78f18a43411d6c1b156603780d4408b012d5950c4006959b0d91022945143ac0a9148d50d32c43ce5dccad55ea4d9d37d04546a7073345e0578 else (if page < 46 then 0x82f9fb47fba0c782b9fcc7cf5f0c811604682ea07782020bf79cde6077b1ddd807a0a58251f067c05f047c85e5f7769fed7da60a182ae0817c260b58109e1b79460b98125fb779a5e0e7f11e558129e487f25d7d7905e4078fe096830e0c182de0b8828dd877765e4b80960c6828a0c4 else 0x7805e2877c60927a89e977e09f6f7ecdfb07661fb276f5e6f7e7df307891fe47fbe0d078820d67aa5ea87f69ec48345e4777de0d88239d9b77c1fbd8185e05763a03677bdf467a860207dce033831609a76ce00278f20287c3dffb7ef1ed07a3df637e51e5778c5fd97d35ee77ee5f36)) else (if page < 49 then (if page < 48 then 0x8486100841a1c4861e136868615983be119875a111844214e8721ff27bb209f7ac1f0e7f51eee80a602f7fc1f807be9f817809eb18349ef67749fd878860917b5201c7d1dee47b0dde2778de0981cde817d4df55772ddd78215f5a7d39fd3794a04f7b01ed37665dff7d91d817671e77 else 0x8dca3a88eae36e8f7a29d8bca31d89f631a8b6e2288bb62518a8a24f8c9222f8afe22d8a1e28989ee328889e1ff850218384321c287fa0ec861a214854620584960db83761238392184839e1d883a6129845a167883a10383f620486561cd84120eb83d21f3843e16887e21f686b21f2) else (if page < 50 then 0x91be4669266509918249c93b244294fe452958647093e650392ce4a294124409296465928e449947a49e949647993c64c492c656492ae482920652a928249f92a24ae912e45e939e526927649b92f6457946a55092aa43c91ba42f90c245a91b253a923a3d18cea3478d3e4028eba36a else 0x95c2425949e4cd945a43590ae4ce92a64cf93224df90ce532932e43194b650192ee444910e487936253894e65239416434948642c90a24c1914e42e92424cc943a4ea923e502943252c92be52b9566506913a468945251d93e244f93264ca914646b))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0x110d21fb0332fb30e26c3062312452fe2390ac19f31631d1f01452650d50650b30df32407307f32509318418705902b0ce1e41392cd04c27e16e31507602a2642df0a93021fa1fd00e0ae0000131a21b21402be00217012e0b60a80d11e7016 else 0x3361591661481df04b17d0200f201f2401bd32101011405e1521d23622f901e0e31c535f1ff1e504563f0460031f110c1463322000790683312690210bb00a1f20241f322f30c03002e0320173352b90ca0891da32f1d72d910f2f41f60bd323) else (if page < 3 then 0x18c20f1021055f11a902d2243290f30070ec3390250290ff19c36305f3070690dd0523451640a117f26a0cf06022b21f23b29604e05803b07503529e1631e11110a006b20b31303d2f72ef1551c217e3550fd0560cb1b405d1bc30411d1a6082 else (if page < 4 then 0x2d71a72461d90960510722a008e0cd0311bb02608c1a419400606f13512208608a0b80990d80f951b2bc1181ae2f30853300c107e30d09f22822e13c0051b112a1b502c23e03c21213034e3190b41280640fb18233a0d62ec0380ba0f410711f else 0x2e261203f1c936500c0150340743710bc0e92bb28d06636418d2dc28312b2200c72da07027a27f00b1cc0b50c934d0912d10140713122ee2a519130a15a34415431f0282b32d318613123a00f12911210d2b70e609707812f0c630b00911c24b))) else (if page < 7 then (if page < 6 then 0x1a506a09e3720541d81230c43001ed06d1ec1203411381270431c61f819e19d0360be10825b03916123c2431210db1ac09835109c0c51bf19606208d0f001b00404438727416528803a06c0230e01852472532321f733f18322c11508708b153 else 0x32b0b01c31af0400770951b02782eb18e2e82d811910a3052d034a0f51920a51be07a0421de1ad12516717829c02f26322d08007b1e601d06313211e20d20e25e22125f0af2fd0bf35233c93e0c82350011440671100e807d03726209421b113) else (if page < 8 then 0x610aa33e16a33b28116f1cd1b304d3092e02c22ca32026e0fe0d43601fe3110fa09013f1360f82ed14e09a1dc1db05b04f37316213b09b2730880ef2010ab1fc05c0b71c013d01808304805715b0dc12c15f3503341e004a1e31772411e931b else (if page < 9 then 0x4927632a31432d32618f2791f42680a718b1b90b23740500d31d416901a2d431a2e11712ad2ab2af21831c1ea0eb1b801c1763283432b408f3100920272f611a0080a607c05a02228223726123f0d028605508419b2102e62e72ea1242662bf else 0x1aa1ab3270de1d02e30d70ea00d0121970e118936d2941a82e41ef34f06e01908121d2131c43184010da2de2561cb04712d2dd27d0c02520d90cc14215114927103e2720410530b1))))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x4f644240d126d4f598c46116a265380f04e3d4506844f2e4d3080162c51385cf32c85453610160781d86b66e1f55a2c96dd0134004e51e032660fc724340f99d3a4945640a142d4ef35d55188076280d else (if page < 2 then 0x98dd61612675a9171066e8172693709cf9475283ba5c5d54e24d7e2ac5b621310acca669597fca22b470215d4782110849c734888257b904a93ea3077c9d7d81b1e9c58fdce94063195545bda8909bb else 0x641691053515cc39c0e974c0448ccc0aa32901be6480e9c033759fe04c038d6136ae709c2702989436d7d9c15d76de33a15f41cfb6e58209218481e9868f7560f2504ea125d9508eb3820873c809699e)) else (if page < 4 then 0x2c1ef22670325ea399e69c2706b4c22d8779c157762709c0b4886684d1869c1089c2701aa709914c0a66c2a9cb58654928e79a4c60b1ee8bc3e00a0b28c1f3da4921c4a4898c4a904571789c27037a4c else (if page < 5 then 0x7a270744d877270075719c1e73b6709c19943ccf4140593dca4b0d5430cb5c270696025e4ec5897330198209019c2156c8e39c27050c716010b2558711270428609c1b19c168306702f2709c0bd9c270 else 0x2948b1e6709c2709c1a370e1e9c2709c2708a0067e4199c2709c1fc8b6706907d544a725ddd59670726709c270731171fa709c270235155006f91e709c1e49c2709c2709187c9c05f0b9899c2489c009))) else (if page < 9 then (if page < 7 then 0x56daa1d0843d2708ce209c270350867dc0a359b86f0e2699609ba6f2ea603f8815fcf19c00b9c2700c96c5acaf81e709c2709955a9c0f09c1ac466708e5b54bcbf8d27098e700891052c23514c89c270 else (if page < 8 then 0x19dec041d50f4119c16d51c429c23714c551842f97a705d9749c222706700059c1981e71270259c61eda79c1e2784483f17a11a709c22e9c06e9c26b9c2707e124946704f2709c16e1a6576f48c9c1d2 else 0x830d29c16427d0e0d27083a7062e709c1480de70148d967d44286709c0da9c2709c0b89c2706512b2827096670606709c2249c2709c270960d09c2062f99665e7024a709c2709c2709c2709c27075c5d)) else (if page < 10 then 0x4981a936709c1278e1b79c23e9c15276a43916709c1f09c0399c0a4166369c2010b415681838367064d959c27059e709c2709c2529c2705264b9c2709c2709c270402709c270528fd0da7058e7070875 else (if page < 11 then 0x800089c0e44ce7012e70426709c21b44a709c2708967089e7089a709c2709c27046a709c2709c0f89c0989c1a29c2709c2709c09e9c2619c2709c2709c2704ca709c2709c1509c20a9c2704b60f7ea70 else 0x9c035646700ee701b27023e169c043386709c2702391b794c56da039c1b4812059c25f9a93f8a5f4052539392e9c129115b33fe709c22b4467047daf9c270072709c1f29c2709c2709c2709c1f39c270)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x519fd9c18e7ecc72ce709c07f131c79c05e168df11e708ee706fe3d2de1d9b63a09428102701cdf1452700c2237022a336569c0310623c2451c7ae199c03a3705140d187d6702b0386c0839c0129c177 else (if page < 14 then 0x9c2709c2709c2709c2709c2709c2317797c4da709c27098a709c2709c2709c2704ed302b86d9c1ed1a2709c2709c2709c2709c27022a709c18f579c8974ce486709c1ae9c2709c2702a116872705ca70 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c27054e709c2709c2709c270)) else (if page < 16 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else (if page < 17 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c27095670 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270))) else (if page < 21 then (if page < 19 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else (if page < 20 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270396709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270)) else (if page < 23 then (if page < 22 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270) else (if page < 24 then 0x9c2709c2709c2709c2709c2709c2709c2702ee709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x192709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c13e9c2709c2709c2709c2709c2709c2709c2709c2709c270))))) else (if page < 38 then (if page < 31 then (if page < 28 then (if page < 26 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else (if page < 27 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270)) else (if page < 29 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else (if page < 30 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270))) else (if page < 34 then (if page < 32 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else (if page < 33 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270)) else (if page < 36 then (if page < 35 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270) else (if page < 37 then 0x9c18d9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270)))) else (if page < 44 then (if page < 41 then (if page < 39 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else (if page < 40 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270)) else (if page < 42 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else (if page < 43 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270))) else (if page < 47 then (if page < 45 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else (if page < 46 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270)) else (if page < 49 then (if page < 48 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270) else (if page < 50 then 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270 else 0x9c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c2709c270))))))
  (v >>> (10*(i%64))) &&& 1023
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x9402a007003001480980480089402a00d003801480980480089402a00d003801800a404c0089402a00d003801800a4048008a901c80a404ba4062029012f20310148096a40d2029013f2031014809f1014809c04b4e037013801e9c06e02f013ee02f013801e9c052027003e7014809c00fb80a404e007ce02f014809ef014809c00fb80bc052027a905280a404b4a03501280169405a025002ea02d01280169406a029012ea0290128016d014809400ba80b4052025d904c81640337209901c80663005801c008003201600a00223009801c008003201600a00223009802c008003201600a00223009802c00e004001900b00223009802c00e004001900a0022640b202100ccc81640320159900c805c02b3209700c805ec815c0320179702b805c00f5c06e017003d700f805c00f2e05700c805e5c06e01900bd701b806402f2e01900b801eb806402e007dc032017003d700f806402ff00c805c00f3209500c8056c8154032015e406a01900aca815406a0159502a805400b5406a015002ca81540320159501a806402b5406a01900aca806402a005aa01900a8017500c805400ba8074032015e806402a005,0xd6c0d080ca40c400bdc0bad0b7f0b520b230af60ac90a9a0a6b0a3e0a0f09e109b409860959092c08fd08ce089f08720843081607e907bc078d075e06fa0696063205ce056a053b050c04dd04ae04800451042303f503c603970369033a030c02df02b102850256022801fb01cc019d016f0140011100e300b400860059002c0000) else (if page < 2 then (0x2080e4052019b901c80d4033e407203500cdc80e406a029f203901a80a7901a80a40330407203500cc101c80d40537203901b8067c80e406e019b901c80dc053e4072037014f20370148066e408203901bf902080e406f0407203700cc101c80dc0537203901b80d7c80e406e035e406e03500cf203701a80a6080e406e0359b8466dc0ee037013f701b80cc02fdc07e037019fe037019805e6a1298203d01c80d6680b401e00e006a0320120052680b403a00f00700350190092680b403a00f006a0320120052680b403a00f00700350120053a80d404a015b501c80d404bd80dc06a0339784b65e1299784665c0ae01f00c005e02a013003a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003abc0de02f013d780fc05e027de02f015803ff01780ac01f780ac04e00f9684a65a1199602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800cda02d0128037680b405600df405a02b006da02b0128037d01880b40575606b01680aeac07602d015f602f01680ae521199401a00700300148098048008,0xd7e0d500d210cf30cc40c960c690c3b0c0d0bde0bb00b810b530b260af70ac90a9b0a6d0a3e0a1009e309b6098809720943091508e708ba08a40876081207ae074a06e606b80689065c06460630061a05b6055204ee048a045b042c03fe03d103a4038e0378031402b0024c01e801ba018c015f0132010500d600a7007a00640000) else (0x1a40b2049023d902b812408f8e057023801f1c0ae04f023d7027811c00f8e049023801f1c0ae049023d7024811c00f8e04f024811e7812408e007ae04f024811e8a115c5026811400b8a0550268116a813408a005c5024811400b94092045002d5024811400b34092045002e5026812408b5409a049022d0426b41097d0425b41094d0423340060010407c03c01c00c004140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00418204101c80c6040fe04101fdf81fc07e02ffe03f01b80bff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e02ffe04101f80ee080fc076037bd03e80f406b7a03d01a80b7e80f406a02df406a02d00ede810407a02dfa04101e80b6080f405a01dbd02080f406bf408203d01ac101e80d403b0407a035016de80f407602dfa03d01d80d7d01d80d405bf408203d01dc101e80ec05b0407a03b01adc81e4072019b901c80a4033e407202900cf902080e40337204101c80a7c8104072029,0xbd90bab0b7d0b4e0b1f0af10ac20a930a650a360a0809da09c4099509660938090908db08ad087f08510823080d07f707e107cb07b5075106ed0689062505f605c70598056a053c050e04e004b204840456042803f903ca039c036f0340031202e402b502870259022b01fc01ce01a101730145011700e800b9008b005d002e0000))) else (if page < 4 then (0x1dc0ae04700bdf02b811c02f550a6d54293550a0d542335406a01d00b805802a81480895406a01d00b805802a8110029aa0550228057540ea055022ea81740aa015ea05d02a8057540b205500aea81640aa045ea05902a8117540aa05300af502a814c02baa0550298117a81540a6045ba0550298056d815c0aa053a785369e149a785069e135a784be9e12da784a69e119a701b80bc050027812808c00ea703380dc05e028013c094046a703380bc050027812808c00ea703380dc05e028013c08c00ea703380dc05e027812808c00ecf037813c01fbc0be04f025ef027812c08f7c09e04b023d342934d094d342334c03601700a004d02501100194c06601700a004d02501100194c06601b00b805002681280194c06601b00b805002681100199a06d0268116e813408a00dda05d0268116e813409600d9a04b02280375816c09e04ba4850692137a484d69212fa484b692129a48466900c802c01400920460220022900c803401400920460220022900c803401600a00490230022900c803401600a00490220023240d2059024e48164092047,0xca50c770c490c330c1d0c070bf10b8d0b290afa0acb0a9c0a6e0a3f0a1009e209b309850956092808fa08cc08b608a0088a0874085e08480832081c07b8075406f0068c062805f905cb059d056f05590543052d04c904650401039d036e0340031202e402b602880272025c02460230021a020401ee018a012600c2005e002f0000) else (if page < 5 then (0x6f817c0ae04ffe05f02b813ff817c0b604fbe05b02b813f7c0fe06102fff030817c03fbe06102f813f0817c09e01ffe06102f813f7c0c205f02be102f815c03ffc0c205f02be102f815c09f840be05b027e102f816c0af5d095c081f40c205dae03700f805d02d015009801cdd03e81740abf40ba05500efd02e815409bba07d0308177e81840ba01ddd030817409b840ba04d00efd030817409bba06102e8157e81840ba055c205d02a8137e81740b6055fa06102e816f081740b604dc205d02d8156b2115ac03600f005902b0150090018d903c8164033b20590248067640f2059024f902c8124033e40c205900cec81840b2049c20590248067c81840b2049f205902a8066c8154092019f205902a8127081640aa019c205902a8127c81640ae019b20570248067081640ae019c205902b8126c815c0aa019b205702a8126ae14fab8526ae141ab84a6ae119ab03580ec05e02c015c0a4046ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05802b814808c016ab03580ec05e02c015c08c016,0xc5f0c300c020bd40ba60b770b490b1a0aec0abe0a8f0a610a330a0509d709a909930964090008d108a308750846081807e907bb078d075e0730070206d406a60678064a063405d005a105720543051504e704b8048a045c042e040003d203a403760348031a02ec02be02900262024c02360220020a01f40190012c00c800640000) else (0xb803c010007103601a00a0030f104081c4063e207103480c7c40e2069028f882040e2069f104081c40dbe207103681a6040e206d034f103781a40a3c40de06d034f883bc0e206fef037813c05fde07f03780bff81bc09e02fde06b02780bff81bc0d602ffe06f035813fbc0e206f017f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce04fb603b00f807003681a80c804ced036813405bda07d03680b7b40e206d016f681c40da04de206d02680b7b40fa071036fd03881b405bf40e206d026da428f690a2da42676807401e00e006903301900516807401e00d20660320120051d206902480a7c81a4092029e903881a4053d20710348127881a4092029f207103480a7c81c40d2049d206502480a7c81a40ca029f206903380a6c2157b0853ec214db08526c2141b084d6c212fb084b6c2129b08466c008003081780b80580280082c00e003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b805802800837c0fe05f027ef81fc0be057,0xc440be00bb10b820b530b240af50ac60a970a690a3b0a0c09dd09ae09800952092408f608c70899086a083c080e07e0077c074d071e06ef06c0069206630635060705f105db05c5056104fd04ce04a004710442041403e603b8038a035c032e0318030202ec02d602c002aa0294027e0268025201ee018a012600c2005e002f0000)))) else (if page < 9 then (if page < 7 then (0x17d0a4df42837d08cdf01f808003e81e80e806c01e5f01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7d036817407bfa07d03a81b7e81ec0da03dfa07b0368177f81f40f6073bc853ef2149bc8506f21198083e4102079bc02000f207603a01a00b0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f904081e40d3f207903b81a7e410207903bfc83dc0f2077bb03d80fc07803b81c80cc036bb03d80fc07703901980ac036f703b815c06fee07f03b80dfdc0fe07702bff03b815c06ffc0ee06701bff03b819c0afe40ee06702bff03c81dc06ffc0f207702bf903b81cc0af750b6dd426775095dd424ff20f503c81d6e80f403e01e00ea0720320152e80f403e01d40e406402a00d3d40ea05501afa81f40ea035f503e81d40abf40ea05501afd03a819406be40ea05501afa81f40f2075fa07903a80d7e81e40ea055b88586e2155b8853ee2149b88506e212fb884a6e2119b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030,0xcf10cdb0cc50caf0c4b0be70b830b1f0af10ac20a940a660a380a220a0c09f609e009b0094c08e80884082007f107c2079307640700069c066d063e060f05e105b305850557052904fb04cd04b704a1048b0475044603e2037e034f032002f102c3029502670238020a01dc01c601b0019a0184016e01580142012c00c800640000) else (if page < 8 then (0x1ae0b704b805edc12e08700beb82dc12e087d704c825c02f6e09904b805f5c16e09904beb826412e087b704c825c10fae09f04c825edc13e09904bec8354132095d504a821402b6a09504280575416a095042ea827412a085d505a826412b32095042805754132095042da826412a0859d04c825410b0104081840830104081c40830104081c40c30207103081060208103c8106040f2061020c081e40e20418103c81c40c30104081f40830207d0308106040fa071020c081f40e20618103e81e40830207d03c81c6040fe061020c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0f20718103f81f40830207f03e8186040fe07d038c081fc0fa079bf8586fe155bf853efe141bf84d6fe129bf8466fc08003f81e80ec06e02f00fafc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbfc0fe07701fff81fc0ee06ffe077037817e040fe077037c081fc0f606fbe8586fa14d,0xc210bf20bc30b940b650b360b070ad80aa90a7a0a4b0a1c09ed09be098f09600931090208d308a408750845081507e507b607860757072806f906c9069a066b063c060d05de05af05800551052204f304c4049504660437040803f203dc03c603b0039a0384036e030a02a6024201de017a011600e700b8008a005b002c00160000) else (0x7682f415a0abbd05682ac11b5a0ab05280b7b415a0ab052de82b41560a5bb05782b4157d00b805802a414c0a40445c02c01520a60520220051d00b805802a414c0a40147402c01520a60520220051d00b805482981480880147402e01600a90530220051d00b805802a41480880147482e41520a7b1054829c053d20a90538296e41520a7052d882a414e0a5bf05b82bc14f5e0a7043809edc15e0a7013db82bc14e087a9053821c04fce0a9053821edc1520a7013f382dc1520a7b7054829c10f5e0a9053809ebc1520a7043db82bc1520a7bd05a82b414b720b50548296d414a085012d6829410a025b5056829404bca0b50568296d415a0a5042d4829410a025e5054829410bca0b50548296d41520a5042d682a414a025e505682a414b5a0a90528216d415a0a9052ec02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c82e4132019d90508264033720a104c8067641720a104cdc826412a019a104c8254033b209904b8066e413209700cd0826412e019d9050826412f3209704a80668413209704afb835c16e097,0xdbb0d8c0d5d0d2e0cff0cd00ca10c4b0bf50b9f0b490af30a9d0a470a1809e909ba098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f404c504960467041103bb0365030f02b902630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 10 then (0x3e41720b504cfc82e416a0a9b905a82a4133820b905a8267041720b5054fc82e416e039f905c82dc133f20b905b82a6e416e0a904cfc83041720b7c105c82dc133f20b905b82d6e416e0b504cdc82dc16a0a9c105c82dc16bf20f705c82dfd817c0b805b82c814c096f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f605f02dc1640a604b00dafc16e0a701bfb82fc16e0a7bf05b829c12fee0b7059825efc16e0b304bdf82dc1660a7b905b829c12f7e0b905b825ee416e0b304bfa02f01700b50590250069e80b805a82c814809401a7a02f01700b50520250069ea0bd05a80d6f416a0a504adc82dc16a0b3bb05b82cc067e60bb05b82cfcc16e0b5059dd82dc16a0b3ee05f02c015e0aa053023af81600af055029811c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbbc17e0af017f782fc15e08fef057829c11fde0bf057829fbc15e0ab047f782fc15e0abef05f82c415f780b005682a814808c0167602c015a0aa0520230059d80bc05802b415408c0167602f01600ad0520230059da0bd0568237b415a0a5016de82b414a02ded05e82b414b7a0ad0528237b415a0ab016de82b415602d,0xe7e0e4f0e200df10dc20d930d640d350d060cd70ca80c790c4a0c1b0bec0bbd0b8e0b380ae20a8c0a3609e0098a095b092c08fd08ce089f08700841081207e3078d073706e106b206830654062505f605c70598054204ec0496044003ea03bb038c035d032e02ff02d002a1024b01f5019f0149011a00eb00bc008d005e002f0000) else (if page < 11 then (0x73835c18e047e706b831c10f9e0c7043811f5c19e0c7043f3835c19e0c7c9063821c08fce0c9063821f5c1920c7043f3835c1920c7cf064831c08f9e0c9063821f9c19e0c9063eb833c1920c7dd06a833418baa0c504281175419a0c5022ea833418a085c9062821408bca0c90628217541920c5042f283541920c5cd064831410b820be05e02e01600a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500102020c105e8106020c105f82f7f817e0ba05b02b813c03eff05f82bc07ffe0bf05b80fefc16e0af01fff82fc16e0afbf05b82bc13ffe0bf05d82bffc17e0bb05bdf82ec16e0afff06082fc15f820bf057827f0417e0b704fe082fc16e0afff06082fc177fa0bd05680f7f417a0ad04efe82f416a03dfd05e82d413b7a0b505680f7f417a0b5056fe830417a03dfd06082f413b820bd05680f7f41820bd056e082f415a09dfd06082f416b820bd05a82b7f417a0bb05afe830417a0bbc105e82ec15bf00c005c82d81680a801c5c82a4132039f905c82a4133f20c105c8267e41820b9054e082e4152099,0xcaf0c800c510c220bf30bc40b950b660b370b080ad90aaa0a7b0a4c0a1d09ee09bf099009610932090308d408a5084f07f807a1074a071a06ea069406650636060705d805a9057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (0xe106c8354133f20e106c8357841b20d5064ec835c132059f906c835c133b20d70648267e41b20d7064f083641ae099f907083641afc20d906b8327641ae0d504cfc83641ae0d5d906b8354193c20d906b8357d81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056d7063825c0afbe0d7063825fdc1be0d7063eb834c18e097f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b80d806a8310128054d506282540abea0d50628257741aa0c504afa83741aa0c5d5069831412be60d7069814fcc1b60d7069f983541a6053f306d83541a7e60d706a834f781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bbc19e08f027f7837c19e08fef067831c09fde0cf063823fbc19e0cb047ee034019a0ca0620230099d80d0066832818808c0267603701a00cd0620230099ba0cd0468137b41ba0cd046f6833418a08ddb067832c097d60db067832f3c19a0cb025f5833c19a0cbdb0678334197b00d006483181880880247403401920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90648317a41a20c9062f483641920c7,0xecc0e9d0e6e0e3f0e100de10db20d830d540d250cf60cc70c980c690c3a0be40b8e0b380ae20a8c0a5d0a2e09ff09d0097a092408ce08780849081a07eb07bc078d075e072f070006d106a2064c05f605a0054a051b04ec04bd048e045f040903b3035d032e02ff02d002a102720243021401e5018f013900e3008d005e002f0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x1f20e905481a7e41d20c9054f883a41920a9f907883a4153f20f10748327e41d20e5054fc83a41ca0c9f10748394153e20e90728327e41e20e9072fc83a41ce0a9f9074839c193e20e907382a7c41d20e7064fc83c41d20e78003841bc0dc06c0340141c20de06e03601a00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183841ba0a1030f0837c142061fe070037c1b40ce04f017bf81be0da06b033813c05eff06f833c0bfbe0d7067817ffc1be0d7067ff837c1b605fff06f836c19ffe0e106f817ffc1c20df04fff83841be0cfe106f835c0bffe0e106f835f841be0d7067f0837c1b605fff070837c1b7c20df06d833f841be0db06bfe837419a09dfd06e835419bfa0e106e8177f41c20dd04ef0837419a09dfd070837419bc20dd06a8277f41c20dd06af083741aa0cdfd06e836c19bc20dd06d8177f41c20dd06df083741b60cde106e836c1abf20d90648167e41b20c904cf08364132059f907083640b3f20e106c8267841b20c904cfc83841b20c9d906a82640b3f20d906a8267641aa0c904cfc83641aa0c9,0xcd50ca60c770c480c190bea0bbb0b8c0b5d0b2e0aff0ad00aa10a720a430a1409bd0967091008b908620833080407ae0758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 14 then (0x3d41aa0b503afe83d41aa075fd07a835416bf20f505a81d7e41ea0d503afc83d41aa0b5fd07c83d416bfa0f907a8357f41f20f5072fa83cc1aa0b5f907a83cc0ebf20f507982d7e41ea0f306afe83e41ea0f38003c41dc0ec0740340161e20ee07603a01a00b00384001e20ee07403401600708003c41d80e806802c00e1e20ed07481c6020f10778347c41de0e9038f883bc1d20d18083c41de0e9f107783b41a30107883bc1dbe20ef07683a7f81e00ef075039815c06eff077833c0dffe0ef06782bffc1de0e7057ff83bc1ce0cfef075833c15ffe0ef07582bfc41de0af037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067f883bc1ce0aff1077839c19ffe0f1077839fc41de0eb057f883bc1d60cfff07883bc1d7f80f007683a81c80cc0367e03b41d40e406602b00d9da0cd05681b7f41da0ad036f6839415a06ded07283340dbfa0ed07282b7c41da0ad036f883b419a06df1076833415bfa0f107681b7f41e20ed056fe83c41da0cdf1076839415be20ed0728337c41da0eb036f883b41d60adf107683ac19bfa0f107683afe01e00e90730390190068,0xcfe0ccf0ca00c710c420c130be40bb50b860b570b280af90aca0a9b0a6c0a1509bf0968091108e208b208830854082407f507c507960740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103cb03750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000) else (0x8083f41f20f18083fc1e20818083fc1e20c18083fc1e20e18083fc1f20818083fc1f20c18083fc1f20e18083fc1f20f18083fc1fa0e18083fc1fa0f18083fc1fa0f98003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fbfc1de0bf03fff83dc1de0bfff07b83bc1bffe0fb07782fffc1f60ef06fc041fe0bf03fc041fe0f7077c001fa0fa07a03b01b807c8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07a03b01b80bc03e7e83d41ba0bdfd07a83b417bfa0f50768377f41f60ed05efe83ec1ea0bdfd07d83d41dbf60f305d81effc1fa0fb075ff83f41f60f38003e41ec0f407403601710007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907483641730107c83a40f3f20f507481e7e41ea0e906cfc83dc1d20d98083fc1f20f7ff07b835c0effe0f706b82dffc1ee0e705bfb83cc1ae0b7ff07b83cc16ff20f705b81dfe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b81dffc1f20f705bff83e41ee0d7f907b83cc16ffe0f907b83cff01ea0f20720350168074,0xe740e440e140de40db40d840d540d240cf40cc40c940c640c0d0bb60b5f0b080ab20a830a540a2509f609c709970967091008b90862080b07dc07ad077e074f072006f106c206930664060d05b6055f050804b2045b040403d503a503760347031802e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000))) else (if page < 16 then (0x1e20df05481c40be029f906082a40f2041014f882bc15207101780a7e41920a503c812404bfa0f104c81f40e2019fb07882640f607100cfc83c41320790388067e41da09903c81b4033f20e104c81e40c2019f106f82640e205f00cc041920990408124033f20c904c81e4092019f706482640ee04900cf0832413206102480677c19209902f8124033f20c704c81e408e019f906082640f204100cf083041320610208067241820990248104033f20bf04c81e407e019f905b82640f203700cf082d413206101a8067e416609903c80cc033e20b304c81c4066019f905682640f202d00cf882b41320710168067bc15a09903780b40338a0ad04c811405a019f105582640e202b00cf782ac13206f01580672c15609902580ac033fa0a904c81f4052019f905482640f202900cfa82a41320750148067c415209903880a4033da0a904c81b4052019e105482640c202900cef82a413205f01480675c15209902b80a4033aa0a904c8154052019cd054826409a02900ce582a413204b01480671415209902280a40337a0a904c80f4052019b3054826406602900cd682a413202d0148067e414a09903c8094033920a504c812404a019e1060825c0c204100bfc832412a0790248056020fe07e03e01e00e00404041fc0fc07c03801800808083c41820818083c41c20c18083e41820818083e41c20818083e41c20c18083e41e20818083e41e20c18083e41e20e18083f41e20c18083f41e20e18083f41f20818083f41f20e1,0x113110e8109f1056100d0fc40f7b0f320ee90ea00e570e0d0dc40d7b0d320ce90ca00c570c0e0bc50b7c0b330aea0aa10a580a0f09c6097d093408eb08a20859081007c7077e073506ec06a3065a061105c8057f053604ed04a4045b041203c90380033702ee02970240021001e001b001800150012000f000c00090006000300000) else (if page < 17 then (0xb404c00d00315c0980170062b013002c00c540260050018a304c0063f812607efc04981f3f00f8013f804981e3e00f0013f004981c3c00e0013d6049815b50126054ce049813b3012604ccc026004f20126048c8024004f00126040c0020004ed8126036b404980d2b812602eae017004eb012602ca804980a2a0050013a3009cc024c03130018009fe01f0017f0078005f801c00179804c005e4012001780040005d700b80175802c005d400a001730018005fe83e41e207d03c81c7e41da0e103c81b40c3f20f106781e40e204ff9078832c0f2071025fc83c41920790388127e41c20c903c8184093f20d506481e40aa049f906583240f204b024fc83841820790308107c41960c1038812c083f20c906081e4092041f907082f40f206101efc832417a07902480f7841820b7030810406ff20c905a81e4092035f106482d40e204901afc82fc16607901f80cfe41920ab03c8124057c20c1055818408202bf907882a40f2071014fc83b415207903680a7e41c20a903c8184053e20e105481c40c2029,0xc280bf90bca0b9b0b6c0b4a0b280b060ae40ac20aa00a7e0a5c0a3a0a1809f609d409b20990096e094c092a090808e608c408a20880085e083c0827080507e307c1079f077d075b0739071706f506d306b1068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x6602d0098034c805a0120069800b402000d2d816803601a7f02b80fc02efc05701f005df00ae03c00bbc015c0700176b02b80ac02ed4057015005d9c0ae02700bb3015c04c0176402b809002ec0057010005d6c0ae01b00bad015c0340177f02b00fc02cfc05601f0059f00ac03c00b3c01580700167002b00c002cd405601500599c0ac02700b33015804c0166402b009002cac02180b3001580400165b02b006c02cb405600d00595c0ac01700b3f815007e0147e02a00f8028f805401e0051e00a803800a3801500600146b02a00ac028d405401500519c0a802700a33015004c0146402a0090028a802180a3001500400145b02a006c028b405400d00515c0a801700a2b015002c0147e01f0047f00a303c7c01e0047e0070011e6028c0999804c011e00100047580a30165600b0047500a30145400a0047f809803e0063e013007800c7802600e0018ce04c01380319009802400630013004000c5b026006c018,0xb170ae80ab90a8a0a5b0a2c09fd09ce099f09700941091208e308b408850856082707f807c9079a076b073c070d06de06af0680065e062f060005d105a205730544051504e604b704880459042a03fb03cc03aa037b034c031d02ee02bf029d027b02590237021501f301d101af018d016b0149011a00eb00bc008d005e002f0000)))) else (if page < 21 then (if page < 19 then (0xfe07001f80c1f80e003e0183e01c00780307803800e0060f806b01e00ade00d6038015bf81a807e02a7e03500f8054f806a01e00a9e00d40380153f819c07e0277e03380f804ef806701e009de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133f019807c0267c03300f004cf006601c0099c00cc0300133581980560266a03300a804cce0660138099fc0c803f0123f019007c0247c03200f0048f006401c0091c00c80300123581900560246a03200a8048ce0640138091980c80260123f00f8043f803c010fc00e0043cc026010ff818007e0207e03000f8040f806001e0081e00c00380103801800600206b03000ac040d406001500819c0c002701033018004c020640300090040fe05b01f806df80b603e00dbe016c07801b7802d80e0036e005b018006d9c0b602700db3016c04c01b6402d8090036c005b010006dfc0b403f00d3f016807c01a7c02d00f0034f005a01c0069c00b403000d35016805401a6702d009c034,0xb8c0b5d0b2e0aff0ad00aa10a720a430a1409e509b609870958092908fa08cb089c086d083e080f07e007b107820753072406f506c6069706680639060a05db05ac057d054e052c050a04e804c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 20 then (0x5b01de88146c406342021a2031a2021c404344013880261004d1006e200d8401ba009a200fc401f0803fc01b1e00f9e02f007cf00f803ef00f803e7803c00f7803c00ff007801e3401b3405a00d9a01d006da01d006cd0068016d0068017a00d002c48026480a401324032009a403200992009002d2009002e401200592009003d2009003e40120078e027003c700b801e700b801e7007801ee00f003c501280162805400b2805400b1401a005a803400b0e00785002f002f02377e24308dfa2f3da62c9ff03f00fc07cfe07c01f80f1f80f803e01e3f01e007c0387c03c00f0070,0x70b06f706e206cd06b806a40690067d066906560643062f061c060905f805e405d105be05ad0598057705560536051504f504d604c104a0047f045f043e041e03ff03ea03c903a80388036703470328030702e702c802a70286026602460227020601e501c501a401850170015b014b0133011b010300eb00bc008d005e002f0000) else (0x25411a085c5044821654112085a3042c982161c10bdc0e6033ee073029fb03b81cfa81cc067d40e6053ee075039fb035812f781ac097b40d604bf606d035f7033809f7819c04fa40ce027d2067023f7034819f781a40cfb40ca025ea06d032e90328117681a40cbe6073eb035fb02d812fd816c0a76c0a604bbe05d02df1030814788144093840a2049c2051026f1028813f0814409f4409e049a204f026c5021fb01d80afb01980af88104063c406202982031014f101880b6080c405b880b4053c406202f82031017e202f014e202f016ca023c2041010e10108066080840338404201dc202100fdd00e8057a015006ed816eec0773a01d,0x7c207a0077e075c07470732071d06fc06db06ba0699067806570636061505f405d305b205910570054f052e050d04ec04cb04aa04890474045f043e041d03fc03db03ba0399037803570336031502f402d302bf029e027e025d023c021b01fa01d901b901980177015701370124010300e200c100a0007f005e003f002a00150000))) else (if page < 23 then (if page < 22 then (0x28413e099df05f827f7c13e08fdf04f825efc13e097bd04e8236f413a0959d04a82377414209ddb05ded824eec1273e093db04edd827674127a6093b3049cb824e54127a00b00500238118088d1058e88286c4143a2089a1044e88236c411b4208d8d044e8823ec411f4208f8f044c782373c15e08faf04f823f3c11e087af047821e7c11e087cd05682373413a08dad04e8236b411a0859d046821724152089a904c8226a4112085990448216a4112087c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c7044821e9c11208797044821f1414a085c504a82169412a085c504682169411a085,0x7620740071e06fc06da06b80696067406520630061b060605f105dc05c705b2059d05880573055e0549050004eb04d604c104ac04970482046d04580443042e0419040403ef03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x7a83cc1a7d60cb055fd83ac157de0eb055f783ac197da0eb055f683ac197f60ed075f783b41d7ce0c7053f7839c14fde0e7063f4839c14fd20e7063f783a41cfca0c5052fa839414bea0e5062f6839418bd20e5052f683a41cbe60ebe7051f9839fac1cfce0e5db069832f7c1b60cbdf06d834fec1ba0dbdd06d832f7c1ba0dbf10708347c41a20c9e10688327c41a20cde106883374419a0c9f1068833f841a20cfd106783274419e0cdbb05982aefc1760b3fb05e82eef41760abf106082c7c41620a9c105882a7c41620adc105882b6c415a0a9f105882bf041620afb105782a6c415e0ade1060828784142099c105082678414209dc105082768413a099e1050827f0414209f,0x83f081d07fb07d907b7079507730751072f070d06eb06c906a7068506630641061f05fd05db05b9059705750560054b05360521050c04ea04c804a6048404620440041e03fc03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 24 then (0x1c00860420183c41ca0b805a82a4110028ff06c035c1a40c604b015bc01da0cc05601b6000f907403541920b805a81e35016809c04a82100290007e83e81e80f106a83340f961060020008203e01c00c0041a808604201533010c0840265a0218108034fc06002d007a01dd006682b41520a00470223f41e20e106c0354140060ff07b02e016e0af053025806d6c09603b015807c038019009803c01800b404800ce006702000dc06102f01600a004f023008001d800860420103f817e0b601f80beb010c0840167c038010007f03c81a00c205802b81400700208003f41820b805a82c014004101ff402e016a0ad0548220051d00d7068032418c0990440122ea07203501980c80420117f83041780b805802800814105701b807c030017809801d4104e017007802000e8050019f20c906082c01520a604400a3a01aa0d00648318110048fd07883b41680a505102100491e08702700bbf819c08003f81d80dc05e028013c08c03e0077403601aa0cd0648220091700b505682a414c0880147f83b81820b0057829811c02eb1054810005dfa0f106082f01700a00207882e01520a604401a4051f20e105c026412c08800c7c83c41700a90530220051fe0b805b82c814c09601b780380102079020d40218108028980430210031900860420123b01b80d0062030011804c0207c83241700b00548298110028ff07883b01d00d005801c3f41e20ee07403401600709402a00d003801a80c0052005ff07b036c1b00d706a82580ad2c05601b007803501800b405200cd805b82801320940440063601ae0b70548280132018a603300de06c02f81700a004f0268033f41600ad055029011802cbe058028c11c02e8c02600c204901c00800320160045f81fc08003f81e40dc05e02b80fac00e004001e40c205e0280067cc1a60b3f7079834fd41e60b3,0x151914ea1494143e1402139e135512f1128d125e122f120011c4116e111810b510100f790f4a0f0e0edf0e480dd70d810d1e0cc70c710c0d0ba90b460af00a8d0a5e09c70971091b08b80889083307dd0787073106db069f06700641061205af054c04f604a0043c03d90368031202bc023e01e801ac013b00ca0066004400220000) else (0x2300e1050816007001900b0022f00f803e81e40ec06802c00e25c0ae038813c07c02f0137a01f00ea07203501980c805402100d00457e07f02000fe07d03b01ac0cc06402f013c08402200f007002400aff078830417c09904a81000334006002000fa04101c00b404140060020008203801b80c005e0208003c41d80cf05802bc0e1d00d806483181880489402a00d003801b80bc0520088003841bc0dc06c0183e41e20ec07082a40e1f20f107603841600a90385b02600ec05801f00e006e026010006402c008f107083781b00c10306e83540c205dd006082bc13e08c0446802c015e0a004f82301112e08700c805e000fd07d03b01b80b503e46013006102b80e006e0190046002dc12e04000c805ee00f004001c40d606802800c3e41ae0b8050026411001800bec03541700a004c822010a018fe07d03d81980c804201100780380120057203501980c805a02100e804401e00e0048015fe0f107703a01c20b00387f83e41e20ee0740340160070a0030010004101f00f0071fe0f107083601ae0a00307403601ae0cf0648220091c80b4056029410c084f80748320150069ff07e83e41ec0e806c03540f12906401a00b00500248118011d00c10548298148099d505c02801320960440063e41920b8050026412c094a703380e205e028013c08c02fcc06401b00d005c02c01540a004d0248030011980c803601a00b8058028013409204400600223006102b80dc05201900a4001c20de06803241400990305f01f808003e81e40d806102a80f2f00fd07a82d41000790340160071fa0b805a82c814809401a7e83740c205db0038010007d030816009a020a0030010004101e00e0052020b0038010006102f01700b10006082ec1700b00500103e81bc0dc06d83481953405a01dc0e803f01e00e006e0350124a40a003001000380180088003fc1e20e8068033c1600709a02d00fa05501e00e006a02d0148066d013007402c00f007003501200800320140046a027013009504902100aa019d604302100ad5c08604200bbc010c08403867021810804e,0x17ae174a16e6168f1605152c14c9146513f4139d135412f012a6125d12071170112710f810af1059102a0fd30f6f0f260ec20e5f0dfc0d730cdd0c870c240bcd0b770b210ad80a9c0a3909d5098c093608e0087c07e5074e06f70693062205b1055b052c04c80464040d03b6036d02ef0298023401b6011f00bc008d005e002f0000)))))) else (if page < 38 then (if page < 31 then (if page < 28 then (if page < 26 then (0x64c31182e8075840bce0ac0165fa2e882b0059bb8d8a0da02d6c706d016b4f19d419804cd3867306601337783800c1dac1f807ced4743ddc6c7dd86c5d8c69fd8869dd3c677d38675c94623c90621c445fbc405f9bf05d1b4857ded60f803c5c01e007f03881a00a0041017ff83c41820bc05c02bc1411804c01840ae04101b8064011a80b404e025410805501ad2415006801c00d405a0290045240a00300100038018008a081400600200070030011d00b805b82d41600af05682a405180098040016008203c01c00c004001900a0023fc1ec0b805b829812c03f01b5e01f008003f81e40e805802b80e29e050018008001c00c00450018008003f810407002f010514084022009002800c004f106482e01520a60144b815c07f027810405e0260076c035c1700b70500264128088f107783a41780b005682a811802c9602b00d804d02080d406002d01250018008003f810407802f0105f81fc08003f81e80ec05e017dd82dc1600af056829811c02ebe05d82c015e0ad053023805d40060020008203801a80b4041fe0f106082dc132040fd07a02e016a0ad05482500691804c01840920380100064028008b803c00fe07d03881b00a002f8c03901a80cc064026010805802200e00340140049402a00e204901c00a4049fe0f907403841b00b805b81e3a01700b705782a41100289402a00d003801a80b40520088003e41d00d806a82e00fa07501ac001fe0f1074034015e070fc05a02000fa074036017007803801a8090029d80dc066832818804ca0030010007d02080e006a0300105801c007d03881840b805802800825c0ae03f81c406e02f013003bfc1e20e807082c015e070,0x132b12f912c712951263123e120c11da11b5119011781160114811301118110010e810d010b810a010881070105810330fcf0f790f150ebf0e5b0e040dad0d3d0ca60c430bd20b7b0b170ac00a770a1309b0094008cf086b080707a4074106dd0694063105c0055c04b8046103fe03a8034402d3027c01e5019c012b00ba00560000) else (if page < 27 then (0x11804c01600ae04101b80640112805401a008203701780a40112e08400c005ff010c08403e7a82d40f2075f107481a664112048bb81c80d406603201080454b03901a80cc064021008a8a07203501980c80420114ac0e406a03301900840229381c80d406603201080451805a02600e805801e00e004801a00a00252c0b403a00f007002400aa2816807401e00e004801545046013005801c006802800925046013005801c00680280094905d01e807c03c01d80c80554904f017807c02000f805801d6104f017807c02000f805801d4904e017007802000e80500192904e017007802000e80500196104e017007802000e80500190c05002300c004c02000b0038018008003c20140088030012008002800e006002000b7102800c004000e00600225e050018008001c00c0045840a00300100038018008a6814006002000700300117902800c004000e006002232050018008001c00c0045c410c046013005801c008003d2410c046013005801c008003cd410c046013005801c008003ca410c046013005801c008003d8410c046013005801c008003d3c10c046013005801c008003cdc10c046013005801c008003d3410c046013005801c008003de410c046013005801c008003c6410c046013005801c008003df410c046013005801c008003d0410c046013005801c008003dc41080440120050018008002d241080440120050018008002cd41080440120050018008002cbc1080440120050018008002ca41080440120050018008002d841080440120050018008002d3c1080440120050018008002d341080440120050018008002c641080440120050018008002dfc1080440120050018008002d041080440120050018008002d922b48248025d0c1e4072e8471707503980d4066e8470307303900cc064e2c6ed0720192f316f4144022ba05a7051008ade169c13c01eb4c57d04e0072c915f4130018,0x15d91575151114e214b314841462144013e91392133b12e4128d120311ac115510f1108d10290fc50f610efd0e990e350dab0d210cca0c730c1c0bc50b6e0b170ab30a4f09eb0987092308bf085b07f70793072f06cb06670603059f053b04d70473040f03ab034702e3027f021b01e901c40178012c00fa00c80096006400320000) else (0x5581ac07602f01600ae04f00c801e500ad05282140d003801800a40111804c01600aa03800e80640117c07e02000fe07d03a016c0aa03c8c02600b005701c007c032008f807402e01600a404401e007203500cfc03a01700b005202200f0028d006482c015a0a00470216b011e04e01700b29c0ce03f81780a004f02300bf841be07f02ffc023c0f004e0175c01e007f03c81c40d004f01853819c07f028013c0940460076c02e01400990498223b01b80d0066831015a04cd506482d415a088042dc01e008003e81c40d0050016de01f007d03c81c40d005501c0067e01dc0de068031811c0780274b015807103600f006a02d01480330417c0b805802bc15a0a6050023811a0400177f03c01cc0ce05f02c015e0a604701fc0e202ee106a830416a09d0464b015806c01e00c005a024002ee02f014009d04a02323009802b815406e03500ccb81f00ae03c01c409e03e0136602b00fa0710368132f00f804001fc0f206802b80a4033c20db06c035c1aa0d00500182ac0d603f81600ae052023005bf41c20c105b82c015a040fe07c03dc1e40e606b01fc0aff00ec068032818808c03c0132f80fc04001f40e807102e01340792805401a007003701800a400fbc0be050027c12c08ebc03e010007d03c81a00aa03800cff03c01de0ea07303380fe071b8821808c02f014805800fae0c905c028013208804380635c1920af054826410f1804c016007001900b0052f00f804001fc0f206802b80e0033ae0c6053027c11008700377030416e0b005782a411c02efe070037c1b40d604f01fc0afb00d706783241880880247e830417c0b805802800813405a00fc07803801b80d404e02400a6c02e016e0a004c822010e018c985a705782b41560a204f00e804401e8003041780b70580280081b00d706082dc13208800c6b83241820b704c8220031dc0dd06d834019e0ca047013af00f804001e40d005802a810406b40060020008203c01b80c00411804c01600aa04101a8080032008fd07602d41600ad04600b004bfe0f605d82e016e0b504b00da000ff070836019e0a00304001c20dc0648280132060,0x183717c6175516f11680161c159f153c14e614aa1446141713db1377131312ca1274122b11c7115610f310820feb0f540f0b0ea70e5e0e070da30d5a0ce90c860c220bcc0b690b060a950a3109e80977091408bd085a081107ba074906f30690062d05d70581050304a0042003c90373031d02ba024901e50174011100ae00570000))) else (if page < 29 then (0x1d00d806803300ae04f026011fb81bc0d0067831815e04e8003fc1820b705482800819008403401600a0049022009002800c0040017a01b00d70680330098048023f483300d204c014fd03d81e80f306b83541659407f03e81ec0b404c025810803c01c009002bf01c20dd06d035019809c03edc01e007f03c81c409e030014f0833c1600990470230111d00c806082e014808802400a3c41920b80548290110028f907883601920c40440122900c803401600ae050024801fb81b60d0067831811c04eec06d834019a0c40460132500a803400d40600290130022a41120188003e41c20dc06802640c17007802000fe071036013c061a00b005382801180878003841b00d506682800c1c009804001840ae04f01c00dc0320088003c41dc0ec07401c3fc1dc0d105b82bc10e02ed6066026009803700bfc03c010007f03c81d80e206802c014007002f8c02600ae0350148080032005cf06482c015e0a00460222fc0fe04001fc0fa06e02b80ec05f7e07f02000fe07a037015c07d2e05701b807c03001780a400f2805401a006a030014806400b29043015c08c02f014806400f7e07f01fc0fa076037017807dfa0f906082e015a0a00206382b81500a7051021805e029e106782c014008e0460223e41c20c105b82bc0810006082dc16a0ad0500102a80d403e81700b005502200d40330007c83a01b00b803f81dc0afec0f305f02e016e0b505300dafc0fe04001fc0e206702f015c07dc00a905282140c002c9402a00d003701800a4032007d706482dc15e088043fb03781b00d706302dc10e0568003041700b705782800810007083601ae0cf0500182000dd06d03041700b7058028010a0409702b80fe06e01d80c005e02d0077e837016a0a004e82169c0ce03701780a004f013801efc0fe04001fc0e205e02b80dc05faa0c905882901320859702b80dc06b01800bc05a0260077083401600ad04e8238111aa0c90520264118088042fa02f016e0b50520250069fc0ee06002d81600af053027811c07f01b80bbd81c20db06c035c1aa09602b7a03cc1b80d806b8354188054,0x17f1178e173816e1164a15e715ab155514be145b13f713a1133e12e81292122e11d81182111e10fc10a510410ff80fa10f240eda0e840e3b0da40d400cea0c790c150bb10b4d0ae90a850a2f09cc0976092d08d608650801079e072d06e40680063705d4057d052604a8043703ee038a031902d0025f020901b3015d00c600630000) else (if page < 30 then (0xa003000fe07102080e006e03001050018007d02080dc06002f0100066000fd07c83a01b00b505481e3fc1de0df05c02dc14c09601b4600f205701c00dc04001900a0023601980c105c025811004c00c6c030417009904b02501110007883ac1a00b003c81a40530007c83d81b00d505b82d40f141027812406002f010003001141038813c06002f01000300114006001e40c204101f00e00619804c018c001f20f107283401600ad0385e01f008003f81f40f205802b81540530007883a01820b805802b411a0700204001da0c105f02c015a0a004681033017008803c8164098049ef076030417e0b905802bc15a0a40164001e20ee05802bc15a0a604681c005d0007783401820b805802bc14008c0440102000f107583401600af05681c2c00e006602000fa05802a8140098020e806b83401920c404401233013208902666030414207902c8133fc1e20e806082c015e0ad038010005dfa0f106082c015a0a404600b3d81e60de06d83601ae09602b7c83841820bc05c02c00813407a82d00fa03c01c00d4048014bc01fc0fa07903b01a00b003801af883b81d00d005802bc15a0a605282380e002ed505682a41320880428117c41700a905302200d2031ff07883041700af0500103f41e20c105c02b4140040f105c02a414808803480c6f00f804001f40f207602c0154071fa0f107403841600ad0385b82d415e0ad0548220051ae0b70578298110087023e202b41520940440217f81f00f107703a01c00d006002c0100070cc063825c10804c8003e41e60e806c035c1aa078b404201d008803c01c00d4048014006002000b64c19804cf907882e016e0af054822005161027812406e02900c801f8019008003401840b0057028013c0920200046201c80d4066032015009804502100880092805b82bc14e06801c00c0052008cc02600840330007f83e41dc0e106b82f80fd6c08603b011807c03801b809802c00e004001e3208402a8124048014006002000b0006082f816a0b00500102000ff06082f015e0a00204001c20dc06d833c140060fa07b03d01e60d20596602d00aa04c00c8056f00f803e81e40e206802c00d40330007f83c41d00d005801bc09e02f,0x19081897182617c2175f16ee168b163515d1156d150914a51441141f13bb133d12bf124e11f8117b10fd1072100e0f900f3a0f0b0ec20e450de20d7f0d290cb80c470bb00b5a0b040aae0a580a020991093b08e5088f084607bc0780071c0685066005fd05a6050f0485041403e5038102ea0279022201cb0174012b00e200710000) else (0xf006001040634907002000fa06102c0134041c00c806282000fa06803081600aa049018fc83c015209603801640aa049f605c02dc15e0a604b00fc06dc20cd05802b414008e0446802c015a0ab052828011c088fc076832418a08504001f40e805501e00c7f019808003e81d00d805c028013408803c0067083781b60d806a8340140060ff07e83d81dc0de05f01fbe41ae0b8050026411003700b801ed415a0a90530264110028a4046019009803401600a004901c0080032008003fe837015a0a004e8264118085f905802a414c0a404400a3f41760b005782b414808c0164600b003801a80c4032016002e402100d0058024811006202400a00172010806802c0154092035018809000b90084034012408c04401880900280059804201600880380120080032014006002000bfe0b005782a814c08e01746013005801c00d4040019004001725169414409d01d008803d800b7053821c080031ff07882dc1600af053023805d760b805a82ac14809401a5b82bc1520a404c8220051f20f407883841b00c905c01e32615f41b60a202080f405a02200f6282d01580a50510093a01b00d00648318110045e805b82c01520a404400a24c0a603300d805c0270035e01f008003f81e40ce05801c00a70016c07901c8067f41e20ee06802c00f2069024f8835c19e0af02f811fc419e0be057829805ddc0d0067831811c07f030817ff41e20ee06482a40e12807883a419203801800a404c008fd07602c015a0a404600f4059c00c004c0086c915f41b00b80500258110018b260c80247e83d01760b705a82a4148034f106c03241880a904401238183c00e1880a404a0230110085d605b025c12408f00b7802b41520a503800123204401a80a402800c0040017781b60cf066831811c04ef907082e0132088042015c06e017d606401d80d006102c015c09e04900b00225007902480dc05e0290124b815c06b01f00c005e02600778032016806901a00a6680b403a00f0070024011ea02d015c02e00c8056c00e004001840b00570278083841920b804c8258128088,0x17b01781171d1693163015cd15771514148a13f31390133a12ca127411cf116c111610b3104f0fd20f550ed80e410deb0d7a0d210cd80c750c1f0bc90b660af30aaa0a5409fe09a7093608fa0897084e080507a2075906e80685065605f005cb0568051204ed04a4045b041203ae035802e8025e020701a3015a010300ba00560000)))) else (if page < 34 then (if page < 32 then (0x67832415e0a905002301114006002000fa04101f00dc06bfa0f907083781b00d50305581ac07602f015c0aa04600b5f01f808003e81d00d805502080769c0ce03701780ae04f024803ae0146031fe06002000fe076037017808203e01c00c00414907c02000f207603401600716007002000c205e02480800336007002000fe07d030813c09a0209402a007003701a80b4052008003fe83c41c20d804e8183e41820a3018fc83601a00c906302a4091d80bc05682a814802c94821809e04901b809803200e004001fa01c20d0064831813208802450410c05702780bc052016004001e8c0812803400e006a02d01480980113405a01f40e803801a80b40520149402a007003501680a404c008b605401d807c03701800a4048019004001fd81bc0d706a833c19209602b54014009a03801a80c005a029013008001c008ce04301b80bc050027811804c016004001e000fd07883a019a0b00385801c008003f81840b004f0107f83c41d80d005801e40d20298003f41f20e806a8324170078e106e81f40bb2803400dc06a03001780b40520089b02d807603801b80d405e02600b7c83c41820bc04c8102b4028e5006801c00bc052024003fa036c1b00d506202500a94907002000c205e02c015409b7807c02000f207603a01600537003f81c40d8068030814006002fbc03e00fe0790388160070037014fc836016e0a004c8258110018e806b833c19209902450409e049018008003200e00652019006802a81340920190047c82c0146088014460130055024810406a02000c8022000e106f035c1a00990307c83a01ae0cf06482200910007083701b60d806b83401416007002000fe06102e013c0412e05700ec06e03001780b404c00ee805c02c015e0a9051022006802c0147e83e41820be05c02c015a0408c01600aa03701a80c4032007f107282e01600ad05482200515c0ac05400c6b8158031014fe83c01800a8018f883bc1800a803f00c7c41de0a803f0104063a80b4057026005c015a603c41da0ad02e0134088031,0x174316ed1689163315cf155e14fa14d8144113dd137913081297124e121f11c911801102109f102e10190fb50f440ee00e560df30d5c0cd20c7b0c170bb40b500b210ab00a3f09f609de0987093108cd086907f80787072406db0677061305d70566050f04b9045503f10380030302a0023c01d901aa017b013f00f600ad00640000) else (if page < 33 then (0x2c207f02f00bc04001f00b4c8224051e20ee07402a00e004c01600a2800c002080f80700350168083fc1f20c105b82c0140040ff07882ec1600af053023805d0007f83f41820b705a82c00814e06701840b6050027813408c00ea4814009e04d02080bc05a02000452413005802a810406a02000c8023f41c20c105c02b4081f80c005e82b015609c01e5c01e008003881b80d8068fc07683a81c80e106e836c15806c8003e41d00e106b82e016e078fd078830416a0a90500102c008003081780b80580280106fc0fe04001fc0dc05e02b810406f4904001840bc05c02c01400412805401a0082037014801ffc1e20e106b82640c14806401600a004f024811000f7107002000c205e02e0162000c105e02e016e0af0505801c007f03881840b00570104d816c07902b80f80700370130066000ff06082e015e0a00207c03800b204900ce082f40fa03df807483981c80c80547f83c41820b505802bc140040a603300be05c028013c09a0470220032c00e003c81840b80580280106de15f41b601e00e7883601920c60548220091ae0a604c8238110087023801a5209802c00e004001900b0022100a004401780b404802000a00380100059402a008203701780a40480089402a00f204902080a4048008f107703a019a0ad0387c83c41dc0e806803040e1e60d505e02ec1700b504a00d3380e205e028013c08c03001780800180089402a00f206801a80c0052005ed4703ed408702a812408a04201100480154806b831c10e0680280124088008a403200d0058027812400fa00cf065031811c06102f815ff41b00d50690310128054d706a82e014009904a022010fe00e805c02c014c08803800a260088038012008003201600a00300100058c02600c205501a80a4032008f907883b81d80d005801c3000800060026701b80bc050027811806002000700300114e06701fc0c2050027811805ffa0f107603a01c20b00385e01f008003f81e40e807302c00e3fc1e20c005b821c0800310177f83ac17c0b005782b411c02ea703380fe06e02b813c09200e,0x17a2174b172916c61662160c15a9154514d4146313f213a9135312fc128c122811d2116e10fd109910420ff90f950f3e0ee70e830e120dbb0d7f0d500d070ca40c260bc20b830b2d0aca0a6609dc0978091408cb0875081207880724070c0699062805d1056e051804b5045203c80364030e02df025501f1019b012a00c700640000) else (0x10007f83e81dc0d705f01fac00ff06f835c10006102c014004180080028013408203801a80c005a0200070023e01ee0f2073035816c079d506802e01600a004c823011008700c52019006802c014009200d00400173010e04c0027f83781ae0c905b826410e056fd07883b409802cc005402000d004101c00d405a0290100023fc1fa0f207883a01a00b005101c2680b402080ec07003701a80900298c0af0548258110087ba05b02d016608701b80d7901680ac0528288108035002e0020009e04902080e006e02f0100030011fe0f107783901ae0d5063028813209602b7e83c81e20ed073028bfc1fa0f1074033c160070ddc57d051016808403a0110078039fa0f5075039816a0a2e606b03381900c7024f5039016e0b505982bc14e0a2e406a033018a055002fc83dc1de0ea07202dc145fe0f207883bc1c80a2f907903c41d40e90517f83dc1d40e405b828bfc1f20f70750390145fe0fd07d83981c80a2fe07c03c01820680300140090040ddc5930510108045fc0f807802c00d00600280120081f00e606b033818e08603c676326810b3a192c0859c8c92042d4066031415a0a90528113c81d40e6072028b981ac0ce064031c08dcc0d6067031c10c046e6067032018e0860237203301900c504201129205002780bc05a0200060022500a803400e005e029003d201ae0c704381a00b005002480229007902c015c0aa0500278124052008002ca015e0a704380e006e0300148090011e20e806a83241320880428123a01aa0d006482641100850245200f2058028012408c0440148022fc0fe04001fc0fa06b02f00f805f7807c02000fe07d03c81cc0b0038d50668290128088042f883b81d00d005801f40da02da4032015006802c014008c02800449816e0af03780d805c028013808a000f1074034016007f03780bf6c1ae0d0067831811c04e025d840fe06102b80bc04001f00cf603541a00cd0650230099dc0d7068033c19408e0276d83541a00cf066831011804c9602b00fa03001680a804800c,0x171916c2165115ba156414e71476144713e413a8131e12ae123d11f4119e113b10b110270fde0f880f150ecc0e830e200dd70d810d380cef0ca60c5d0c140ba40b650af50a9f0a7a0a550a3009da099e0955090c08c3087a081607bf074e06c3064505e2057f050e049d042c03e30380030f029e023a01d70173011d00c700640000))) else (if page < 36 then (if page < 35 then (0x37715f414406102f813c08403a01100725c0ae02080ec06002f016809801dbb8afa0a2030817c0ae04201d0088039de0b6055829c10a026a403381900a804281a00b00490146a83101480990460217001000500268104070035016808001c0088003c41d00cf05781c30015c079037018408203e01c00c005e0260077802b00820318003fc1ec0f106f033c17c07e9482b80dc03e01800bc0520078003f41f40f4076036c19a07cff06b830413e099047540214050006ff075039017c0b805b82c814c0a201b6e01f00e406a03301900ba05a02a013008402200e77034019e0c604701840be0570274001fe0fd07703a81c80d7057827813808503f4001fe0fa077035c16e09c04281fbfc1dc0b705782a411c02eee05f02bc15a0a604700bbfc1ec0f306d02e016e0a604f027010a036ff06d02fc16e09c042dc02b41520a60440214051800ac0388100063ae0d5050026412c08500c5702b00e2031f004281c000de00ae04001c40d005002780f805e026b805b02c015c0a9052022010a02f014001f5c1700a004c8250110018a8028013407003501680a404c02000700225c0ff07883bc15c03e01800bc052007fd078835419a0850266a02140a8006f1066830413208e042fe83c41820b504c8103e01e00e9072031c0d0049f606f03601ae09302b7601f00e406d03501980c804c016001682084026812404801400400168208402200d405a01400400168205001800800160089a02d00e803801a8090027fa0f507503981aa0a2b803c0100071034014009e02f9602b00d603c01800b404800cd506082dc13208700c6b832414009904a021c0316007f83b81a00cf063023810006102c014009c0208003fc1820b70580264081e00a803c81a40932904201540920350120030010005fd06683041600ad05200b2000f107703b01d00cd0586b033815004902380a3a41680a80528288108035002f202d01500a5051021006a005c4a0da05d010bbc1d80d105f82f01600af05680b35819c0ae024811c05d0007f83f41f40f107783b01b60d505101f2580ac038813407803501800b405200c,0x180e178e171d169d165415e3159a151014c6142f1400139c133812d4128b125c11df113b10cb10330fc20f6c0f160e8c0e430ded0db10d5b0d2c0cfd0c800bf60ba00b160a980a4f0a2009d7098e093808ef0872080e07aa0760070906c0065c05f805af055904b4045d042103b0035a030302ba025701f401c201520109007e0000) else (0x1fe0f1074038415e070e406a033018a084d805c029c140099044021c0317807c01f40f206802c010406a0299702b80dc04101b80c005e0290074a410805502680d4048008002c001fe0fa073837817c07ed405a027012a08401af683a017c0af05682a414c08701700a3fc1ee0ea072035c14508050027811006002f012008002800c00400170016808003a010407003501680a4040014f807403001680b0054829013008801c00a38181c80d4066032430210047fe0ee06b833c19208e0274302100877007802000e206b02800c005e02dd805c026412608800c67832416e0a904c822010f5406a01d00c205802a813406a005e805b82c0152099044021c051d00d5064823c11008702453019806c030816c0a004f0268032980cc030816c0a004f0268110019d00d506783241100870244d01fa0c105e81d00700350120053fc1dc0c1057829811c02ecc056003400bae0d006483101320870247302d815c0a80538288108029e806a83341920990247f83f41e20e806802b40e1d00d70680324132087024640210090004f00700144093f40f607a03cc1b60d50596002dc1520a702000bb7715f414404f026812c08403a01100780390007f83f41e20eb07401c3b81760b0057829811c02efd07083541920c10307602f01600ad04600d4058025002ec02e0140099044015406a01800afe83b01820b0056829010a02ce106b830416e0990440063841aa0b804c8214031000708300132060024811c080007b803fc1e00ef04001c40d00500186002100800048003fc1c20d706802640c1fc0ce03f0144093fe0fd07883b81a00ad0386b0338092047003d240a004f02080bc04000c004660210098004a804200a0009a808402a001338198051024d301fa0f107681840aa05002200b0019b80db06c03541960c404a0152c983681740a204f0270084022fd07883b81d80e105801c3f41e20bc05682a410a02c,0x15d91590155414f11480140f13ab1354130b128e124511ae1124109a105b10390fe30fc10f500f070eb10e400ddd0d870d160ca50c4f0bde0b880b590b030aa00a570a0109ab097c094d08f708ae082107ca0774072b06bb064b05e80592054904d80467043803e103a5034f031302af02800251022201f30175011200ac00560000)) else (if page < 37 then (0xa704380a404ffc0f0073033815e0ad05302380fe07102080fc05d80084040011008203e01c00d405a0140040017b817c0af054829810e02eee05f02bc1520a604700bbb817c0af054821c05dac07902f01600ae04601c00dc04001900a0023f81c00df069833813c05ee806302dc152099044021c0516105701fc0e2037017809801dfe0f2077839019e0a2d7064829812c08e044021e5208602b813c04c019004001fc41b00d0064831011007903480a7601a00c906202200ae047003f40358152088042815806c02c01466030010007103081540a004d02201040700350168082580fd07883041700ac05001b009a03501680a75819c0c7053821808d0007f83c41d80d005781c33810c06e02f014009e04601780a402c008003c001e20ec06782bc0e1fe0fd078834015e07903480a78018008003c81840b805802801040700350168082300a804281600ae0380100064028007b805b82bc15a0a9044021405164c1b40bb056028813c09c0167883841ae0c905b82a4132085f207883bc1cc0e4057828aa010c04601c00dc06a02d014805801c008003d3819c0b605701fc0c205002300dbf41e20e807082b40e1d00d806b8340192088034811f5c1920c105b82641291803081600aa03801b80d4032007e8070835419208804281238019c08003f81b80c2058028013c08c0200077803800fe07903881840b004f01800a4041fe0fd0788340150041018ec035c16e0a904c8250110018b0038010006102c01540a004d0105001fe0c005f82000e206102080e3f41e20bc056829011802ce806b834019208804281a408b1803a81600700350138094040019004001ea010a019004c600b00380138080032014004001ee01600a9052022006e027003e23066016809803ae806b833419208804281233c1920af0568280110085e805b82b415208804280a2c00e004001840b605802b81540a1d00c005c02dc15208802000b8051ac0b604f025c10a007f004281c00b403a00f0073fc1fa0f6077038419e0b704e02140fdb00d606803381920c40440218090046e0042818000dd00c105482901320880146702b813c08f042ff83f41f60f106482c0144070ff077030415e08e01b80a404f2805b02b815006801c00c0052007,0x19a4197518d1183a17e4178e174516ae165815f51591154814f2148e141e13bb134b129a120211b9116210cb1081101e0f7a0efc0e990e330dd00d7a0ce30c720c290bc60b7d0b0c0ab60a1f0995093f08dc086b07fa07a4074106b60687061605b30574051e04c8047204010391034802f2027501f801c90173013700d400710000) else (0xfd07083681780ba05a828013c085d706482d41400990438063b81820b7057821c05dd00c105b82a413208804380a2000f107703b01d00d0056ff83c41de0e405f02e016e0b5051025806dfe0fd07b03c41dc0e606482f814407e03867030010007f030813c08c04101c00bfc41d00b80548298148087fe07c03981ac0be05c02dc14c09603c80dbc41a00af0500230110087cc056027011a087ec05e02b41480a10167803000f2071034018409e04101b80c005f6f0afa0a104c8078039da0d40660314109fe0e105b827c132087d706482dc1520990438063f81f00e606b02f81700b705302580ec036e8068032418c08802a811400bfe0f807b839816c07903bee833015808d0438033f41e20ed06a03141093605b02d015c07f03b00e006802900b7883601a00c906302200f2069014fe83ec1cc0e405d828a000fd07d03b01d40e605e02d414407c9402a007003001680a404c008002ff038010007f03b01b80c205e02c014007c020fd07883a01a00cf05781c2b0150041018de01f008003c81a00c205701b80a7f815c08003f81d80bc04f01f00dc06002f0137403401920c604401a40aa045002ea83241700b5050026412d2904201d40ba0550120030010005c005401e40d006102080dc06002f0148023771884afa0c0051016808001cddc57d051016808404101e80b404401e00e70832416a09904b0063fc1fa0e10678324132060de068033c18c0af04701fc0e206fb803c0100071034013405bfe0fd07083601a00cf0500182000fd070834019a0c904c818338198061028e002a00f203901aff0300102079030f403901a80d0066032418c0880420123c41b00d406803301920c60440210091fe0fd07083401920990300138099fe0fd078839c1920b005101c3a01b00d006482c014008c044021c091e20ef03f81bf5c1920a604c823810f08050027811005e02d0120080028008002e683241820ad0500238111c008003881840b0057028013c05e0200060023b018a0b005682a81500a204600d4058029a082100880350168090032008002ca410804d0248090028008002d501a807902e015408803500ce4831408a0058003841b00d0050017c0ae04f,0x18fc188c183617ed178a173316a9161f15a2154c14c2146c143013e7135d131112d5128c123611ac114910f310aa10610fe30f730f2a0eac0e3b0da40d4e0d1f0cae0c170ba70b510ae00a5609f00963091a08c4085407fd079a0736070706cb068f06120595052504c20445041603cd034302ed025601cc015b00f7009300640000))))) else (if page < 44 then (if page < 41 then (if page < 39 then (0x5801c008003e81840bc04d0107802000e206e03601400600200070030011fc0e106f83681ac0ce04f01ff6016e0b50500264128088043ff03b81800b605802bc14c09e047010406e02efe06002000fe07602b813c0820380178082800fe06002d015c08003e81040700300105e01f008003e81ec0f207603400f4033e20d0056828013a08e0446b83241800b70440210062029fe06f81840bfe00c004001f40e2068028010407002d0104001820be05802800fa03d01af883941b00c90440214091e20ec06082e415e0ad052023c1180700165402180d004f02300e006e030014805800ff80c105e82e81680ac04e01f76c1b00d706a833418809402a5402180d004601c00a404c02400b003800f50086034011807003701800a402c00e003eb832416e0b50500264129800b603f81e408203801b80c005202000b001ff019c08503e003f38150085014003fd80fc07703901bc0d406402b010806c022ce066021409800fe006702140c000ffc06002000fa074036017008203e01e00e3c41d80e806802c015e0ad052023c1180700165f01f808003e81d00e205c02080b7f01d80dd06002d01600ad05202300820350165b02d00f203901b00a6d015007901c80de841320600207802a0100071034014009e03801800bc052007ee05d82dc15e0ad04700bbc41ce0d806b8324110048a204f027010c0840030012b813c09c043821005c004f006703300a3e00ce04302100a3ec0f305f02ec16e0a604b00db5c16a0a9050026411008500c5b02a00ec06801f00e006e02f0148058011fc0c005f82e816c09e020e703300e2051fd06a82b414009d04c8232e0160078038010007103401840b8050027811c060020a003000f206102080dc05ffe0d7057828013e099f106482e016e0b505782a4110085a003000fa07902080e005a0208003f41e20cd06482a40e1c20c905b82d4132096042fb03841b00d7067832412c056fd078834016007f03781a7f41e20c905481fc0de02ff106c03241880a904c80a4033fa0f105a82b41480850166703301580510165c02dc15e0a90520220051fa0f10540214082034018fe83b016a0b00568214059dc0be05782a814c02e,0x18e3187f17f51792172f1698160e1583150514af144c141d1393132f12d9124f11c5116210ff10750feb0f950efe0ec20e860dfc0dc00d840cfa0c630bf20b5b0b120ad60aa70a1009ba0964090e08b80889084d07ea078706fd06a7067806220570051904d0046003fc03a5034f02ec0296024001dd0187014b00f5009f00490000) else (if page < 40 then (0xa503280d405a027012c08526053019806c02e014009e8c0c603301580900470035280d405a02701300960428a02500a801c00c0054009aa0c90520250118085f107703a01c20c103867832414c096044021fc41920a90530290051ca0c905682a414c028c805402601120860427202d01500a504200939815c0a8053821804dc80b40560294108024e605b02b814e08601363029812c08e044021ed013809804a8210029a80b404e026012a014d604f026012e08600b7503681980cb02575036819c0cb0257503381980cb02575036819c0cc065fc0218108078e106b82dc15e09fff07883841b80d70648183a01c20d5068032410a048fc04281f000dec0bb05c02dc1640af04b00dbd81c20d806b834812c05f02b7e03b01aa0c005a02c015a0a404a823010a07d02080b3801b00d706001e40b3ec0f306c035c1aa0c604b015bcc1b80d806b835416a09402a5402180d004602080dc052019007001e640f2059ba057d0510278138022fe07802000fe07603881a00bc04f02080def80fc07682000fa07402e0134079e00cc04201c0092045a403200d00500278124088007f006601440937e07f02000fe07a03b013c07d6c09e04e024810a0360034b015807d026810406002d0124001fe0fd07903c41a00a905101c38019c06002881270010c0800230104070037017808002c008003d0018008003f81f408203701aec035c16e0b50500264128088f106e034019a0c40568230099f20f105482901320880147e030010007f03e81d00d805c02080f0070037d806b82dc1520a004c8250111680ac03a01b009a04101c00d406002d0120053c419a0ad0500238111fc0ae04001fc0ec06102780dc06002f0137f83c415e0a9043810407e02efc07c03701b00d506202d01520a504a02140e8054ff07c83c41dc0d005802a40f2029d50520264118085022f483941780ad05500b3781ba0d806b835418c09604a815a9c0f1077833815005e028011805000e,0x166c161515be1567151014b91470142713de1395134c130312ba1271122811df1196114d110410bb107f104310070fcb0f9c0f600f0a0eb40e850e220dbf0d0e0cc50c620bff0b820b600b140a8a0a1909d0096c093d08d90883081f07ae077206db0677061405b1055b04c4046103ca038102f7029401f00180013700ee007e0000) else (0x4001e20eb074034015a070e405a02b01500a5014db02d015004101cdb02d0082039014fc83cc1b00d706a8310128054f106001e40b3f80c004001fc0fa07402e01040760389903cc16a07201d00d0066022b604f026012e08600c001ff019807d03c81b00b8050026811008203500678835c1aa0c003c8166e01600a9053022005a025002f883601ae0c9054821c091e80ec07403941880b5054e002d00fa07902080e006a0200068016ec16e0b005782b414c0870177402dc16a0b005782a4148088f207883bc1cc0e4067828b2014409e02d012007401e00e50413c07f02f010404001f00b001f5c1980c9044021c0980360177403601ae0d0064828810e048ff07882dc1600af04380ba500a8053821c0d003801800a4011c20d505a82b413bf80f106e83501760ad052027011805c0167083701780b504e82173015809c0468213c81740b405980cba81740ac05580aa9410a035012d3821c05c027e006703300a3a80c50228017b419806d016e602f414a08dc105c81e00730107082040834e08701b809efc08203fad20cc02659305400a3268300081f20f503e81d78019c0c803081780b80580278134092046018008001c008a7052019c0c802f01740b004f026812408c00e0047403541a00c905c02c015208702400a3a01b00d006482e01600a904381200510007e83d01d80bc055827813809203e7403541920c605302581100870244a00d003801b80d405e02d0148022900c803401840aa04d0248022c007f03c81840b80580278082a80d403e81e40c20550220052000c105a82b41520a00207f83e41820be0548280081d80e106d833c19a08c0267c835416a09904b02200312a05501a807402e015808a540aa03500e805802b01149014806401a00b004a0049902c80e403a01b00cc045f20f107703841600a903851018806402a013008a004,0x153f14e8149f1463142713c41395131812b4125e11c7117e111b10c5106f0ff20f8f0f2c0ed60e730e020d9f0d3c0ce60c750c390baf0b660b2a0aee0ab20a830a540a2509f609c7099809690939090a08e808c3089e0879084a078c06e7066a05ed056f04ff048e042a03c60362030b02b5025f020901b2015b010400ad00570000))) else (if page < 42 then (0x1c008404001840bc04902200d406202400c8016000c105c02d814003f018ec02e014009904400dc02e00780030416e0af04c8103c419e0b00578280118088a48300150080034014008203801800b40520200070022c010007083701b00d005002000b80580280067a01700ae05481f408203d01700a3c018007f03881a00a004101c00bc041ec0f4079836c1960b28c02600f205501c0080032008002c001c20de06c035419a0a08003841bc0d506802800c1d00d806803181800480205c415806c01800b40540240065801c007d03881840b00550107403601a00c9044015408a0058003c41d00cd05681c300132097020005c00f920c7060011c081c20dd06001740aa040b803c0100071034013c05f7007801f40f2071034014005b18070830014205802000e00280088003d01d00d806001fc0ee0570205581ac07602f015c09204601b80669c0ef06701780a004f02300bff41d00e106002b40e0040e806c03401920c0044015c09e0470205301e20ed066030015a05502801340880400064001dc0e806803001600700205c01e008003881b80a0049014fc83cc1bc0d806b835418c056f107683000c205d02a8102000ff07c83cc1b00d505481e23204601b80bc032007f1070835c19e0c6057813a000f1077034015a070036c6415006802300e005202600b002000fec0f306f03601ae0be05b829812c05601b6402600d0057028012407002000c802000f9009803401600a004901c009c040019004001e5011806202a013008c04402140d005801c00d406002900c802000fe20e106e03601a00c10307e83ec1cc0e406d828a5e06102800c003200e00600165e06102800c003200e0060023fc1f20d806b833c18c09602b7f83e41bc0d806b831812c056cd06482bc15a0a0044021fe41e20e106f035c132060c804c01600a0049023011007002000c80500118e0b6054029c10c0268c02600ae05501c0080032008002d3019807d02e014009a044016c001e20e806802c00fa06d026fe83d01b00d50668310128054fe07b82d80ee0578003fc1f20f707883a01cc0e406802c015a0a2fe07c03841be07802feee2be82880fa06102e810807402200f7403601ae0d0064828810e06902cc001f20f207883a01cc0d005682880e1f20f707503901ae0a2,0x1a0d1976191f18bc1872181c176a16d2166215e5159c152b14d4147d142713c3135f12fc12b21269122d11e4118d112910b810470fd60f720f1c0e9f0e070da30d3f0cdc0c860c220bd80b820b2b0aad0a2309990902082907d3078a072606c2065f05fc05a6055004b9047003ff039b033702d40298020001b7013700c700490000) else (if page < 43 then (0x74030416a0ad0548220051f00be05c029812c07f03c01dc06d2807883a419203801800a4048008b0038010007f03081700ae055b0038010007d03081540920209a02d00fa05501e00e006a024002f881e4082039e106b82e01320880438062f208402a8124048014006002000be60d705c02dc16a0a604b00dbf41c20dd056023410f9c0c803f81600ae050027812408c0440178023901a80c8062821000bc00c80540144051be0cf030817ff81f80f807883a01c00cf06002c015e08003852019007903881600a00490220023dc16e07903bf883841bc0d803c81800b34806401600aa04d0248118011fa0da05e82d413c085ee073034019e0ca064031c11c086027011bc419e0af0500230111cc0d6064031c10c057024dc02d814009e04c825011008500c5501a807d03a01840b00550290113f01c008003e81d00c2058026810405b6106002000fe04101e00bc041c80d4066032018a085024f883ac19e0cd0620230099880ad0520250110085f107682a00c205d02a80a320090006002628214092045f106482100f204101cc001fe0fa07b03c41c80be05c02dc16a0a204b01f806d2c07883b81d00d005802b00fa04101800b404800cc804301a00b004f024811804c016007001f119798b4e0da05d028813c0420116402180d005802b812408802600b003800fae0d505b82a413209400c5201900c704381a00b00500248023c41ce0b805b82a4110028a801400180096c09e04c025c10c019003e601c40b8050026811006002d0100038011500a202d00e805002200f0072000c105a82b4132040b0038010006102c01540a001d8c02600f206102a80a4032008002ca02300a804c01e40d006102c00c005201900400163009802c00e004a02000c802000b98086026001b8010c06000352413008403c815409203801200640100058003fc1ec0f107583a01bc07e03874031c1700b0054821c0512806002b815006802000e00520048003c41dc0e806800c4053fe0e106f03601a00c10307f83c41820b705482800816007001fc0e206102c013c041fe0c105c02c015e0ad053029414008e02000bb2010806803081240880350188090032005,0x18bf186917f91788172416c0164f162015ca155914f614ad141613cd1391136212cb125a122b11d511711128109e10550fff0f8f0f1e0ea10e3d0de70d910d480cf20cc30c940c4b0b990af40a6a09f7096d091708a60850082107cb074106de0694063005bf051a04a9047a044b03c0034f02f90288023101db01850121008a0000) else (0x9804201e40b004401a8090040019006002000b1804c01e40b004100c80500110007083601a00a003e817409bfc0e004001fc0fa07603701840b804f01f0082500a8034010406e0300148098011ee0f507783a81c80a2ff07c83c41d00d005781c29208402200d405a0190040016000f907883a81d20d805c02dc16a0a203c4001fe0ee07503901bc0c105b82880fd4806401a00c2057028012400fcc0ce064031c10c04f024ea03200fa07403401600aa04d02480d4032008f407983601ae0d506202500a94806a832018a08403401600a00490045501a807402e015c0aa04400a50010004101f00f006e0350180082c00e004001840bc04900cc6013005801b808003201400452019006803081540a00490040016c00e004001840b80500248067c01d20e60638314150068ff070836019e0c10305922be83601700a004400d402a0058003f41f40f9070835415a07cf907082dc15e0860420103fc1f20f1074035c17009903c7f83e41e20d806482e016e078b604301fc0ae04601f00e006e02f013002000f4006001fc0c204101c00be000f907883a01b00d005c02dc1600a203c01c2000f907883a01b00d005c02c015e0a203c01c2000f907983601700b705a81e2000f907883bc1d20d805c02dc16a0af05101e3f01f20f507903901a80b403eff833c16e0af055029805dfa0f907403841b00b805a81e2900c804c81e40e20490230023e01080780210048009c20b705782b015009901880b2c915f40f205902bd0018008002080ec0700300106ee05600b2e00ed06682b41000710340140083e00e003f81e40e206102c013c052020ce04e021409c006ce04f027010a04e0035c02c00f007002000fe07703881a00c205802800c0041f008503c001ab010a02c0037c83c41d80e105481e40530006803041700b004f82301100408c02600b005502080d4032008b404280d000d900290048013e41e20e106f02801320609702b80fe06e01b80bc05200ed406401f40e806802c015409a04900a0023cc1aa0b805b82d414809401a5c02c01520a604400a004a005cf0648258110087014809fa01820b705802a41100870147c032010007f03c81a00b0050024811006e01900474035c1a00c9044013408a005,0x198018e918851821178a171916d0167a1616158b150d14a9145313bc135912db1277120611af114b10da107610200fd70f640f000eaa0e470de40d4d0cf60c5e0bc60b620aca0a670a1109ae094a0901089e085f07fb07d6076506e806ac066305b10582055304fd048c042803f903ca037403100286022301c0016a010700630000)))) else (if page < 47 then (if page < 45 then (0xff06d030417e09c04951024810c084da05d0278138092f007402e014c08803801040634e06701fc0ae050027811805f0007c83d81e80c905b82640f140060010407603801b80d40600208003fc1f20d706482a4132078a403c0190070034016009e007f004302000e2068028013c08c02f013005801c008003e401a00b004f024809802c00e003cb015805d026811407803001680900199c0c8063829c10c04f024d2019006102a81340920460044001f20f107403981b00d706a834015a0a203c01c3c41c20d806081fc0be04f9703bc1820bf03700c005e0260075f01f808003e81e40d805c02080d70015c07f03c813c082038017809804000e8003e41e60e805b82d40f1820bf01fd001800bf040010407003001046013007902b80e0040019004001f20130079034015c0a00490208064010007a082a013006802c00e00600290100064010007fd07c83d81d00d805c01e3f81ee0e606b02d81660768c83200b0055026812408c008f906a82d414009904400623009802c015c06a02000c802000f1804c016006a02000c8058011f20e8070835c1820b703c7f03580fe07d03b01b80bc05802b811807c0168c038414209802a80e00320160044d016807d02a80f007003501200669208602300dc04c019007002000ffe0f9070835c1920a00307802a00e206e03601a00a00300148098048008b604c01e40ae04101f00e006e02600c80233010806c02e014009a04401200500100059802b811006a029010006402800c0040017c41c20dc06b8304140060ce06401b80c205802b813c09204400700232010805802801340920460120050018008002ff03c01de0e505701bae00f003f81f40e205002680beb010806c02200f006002d01200500100058003841b00cd05001f40ba05580030417c0bc05c0103801980c804201840aa050027813409202400c802000b4e06701b80c2057027812401d0007083781a00a003e81800bb4c06601f40c2050026811005b4806401600ae04f0248110011fe0fd07c83d81d00b505481e3e41d00b505682a4110028ff07e83e41ec0e807083540f17007801fc0e2068030814005f7007803b40fa07903881a00a00309602b00de06c01800bc05a0240078033c81e20ef075039019e0a2f9064830413209400c4001fa0f407883701ae0d5066032017809404201f00a80448c02600f205802b80dc032014,0x1b1c1ad31aa41a681a0519a1193d18cc18681804175316e31665160f15ab150614b0143f13ce134412ed12cb126711f6116c10d4107e10280fc40f6e0efd0e990e430dac0d3b0cca0c590c030b6c0ae20a5809ce097808ee0857080e07aa072006bc067205c1055d04f90495043103ce0378031502b1024001c2016c012300640000) else (if page < 46 then (0x6d030417a0ad04f024a000f9070837c1a00c1058026412406002074035c1aa0d006482881240880247403601a00c906303101440928003681820b805b82d41600a004f02701250007f83f41b40c105c02c013c0920207e83b01b40b005782b414209904900b2c904a015008604201a007003701a80c0053fe0fd070835c1740af04c82480c10007083601ae0d506802e813c09c0490183fc1be0cf05d0270125fe0fd07a03701820bc04f027012407cff07e83d81c20d7057827013209203f7e836817a0ad04f024ba01a00ce05c02dc1600a9050027811808804300a001d5a02900c803401600a004f0268124015fc0a204301f800d440980490218030006ea067033019604f026e803041600a204c824811c08cd506682d41520a2042f402e016e0b505802a414409204400a3a01700b505802a41440850147402e015e0a9051024810e028ef05f82ac14402aad00c9063813c08e00aad00c605b82bc132088005001b601ae0c906202b41440920468220091d40ae055828807602fa204c8248113b40ba05082641250007f83d81dc0be055827813809203f7402e01600af05682a41440920147f83f41f609e04e024a000ff07083601a00ba04f024811a060ad014806401a00b005702a814009200a00456808c02600b003801b80d406201900570837c19e0ba04e024a000e106f03601aa0d005d02781240608003841b00d006082e01600a00490180081980bd056023410800cad014f054011007003701800a404801400600280110006d03041700b0050027812a0920205680a082b015006c01e00e006002f01680a404800a8003841b00d706802f41740a0049018377028813c09c049021809e042011004801e00a8003681820bc057828013809202056800500180095a009200a004d6801480280135a003200a004e702fc14e08f0437e83681820bd04f024bf41c20dd05d0278125b40c105f82bc138092da06082fc16e09c049648288124089ad00840050012b40218014006af8092009002bfc1dc0cf06303041740a1049013ba01700b005482981480a2049548288124089da06082e8142092,0x182b17e2175716e7168415f9157b14fe147114011376132d12b0123311ea113910b9107d10340feb0f880f3f0ec20e5f0dfc0dc00d740d0e0c910c480c190bdd0b5f0aef0aa60a28099b091b08d2085407c9078006d9065b05b40536049c042b03f903c703950363032702de0295024c020301d401a20170013e00ce006b003c0000) else (0xff07b030017009602000a404e007d406401d00c205802a813409204600a0022c2086027812404c016004001fa01700b505802a414c0a20490217601800b804b025011004000c7403601920c405c02a414409904a824810e02800c7e83d01e20d006602e016a0a9050027012808e044021c0692807c830017209903c8124080030e106f83000be040f607983601aa0c606002580ac040c804c01a00b005002480e004a02000c802000bfe0df06001840be0409402a00d003701800b4052005c005282140a004d023010007003001480980400160077c836014009904a02200b2039fd07a82f01600ad052028013a0990460214059ac0ce03b01b80bc05802b813c08c03800c8058028008ff070837c1b00c9062022010c0480237c83401920c40548264110048ff06f035c16e0b104fe401600aa050026812408c041016806401c008fd07c83d41d40e60517c835417009904b022010a018b804e826412c0880428062c00e003f81840b00570280106e815f414402200f00735c19e0c105b827eb404a015006801c00bc05200d0055922be846013007902b80e0040008003c001f20f607a03a01c20c905c5b828813209704902133013006c02e01600a004d02480e006a02000c802000b5006802300d40520260108058010007ff07403841800af0380102000fd07883a01a00ad0384a01ec0ee05d82dc15e0a804b01a0070030014801f2018004f0238100009f20ea07203781b00d7063029c14409602b4601f20c005c81600800380100064028008003d301da0cc02e014009a044016ec03541800b8050022010a04000c5801dc0d7068033c18c08e04001840b80580276002b80e2031f606f03601ae0a7043815bfc1fa0fb0708284125ae0c905b8298144092047021ff41e60d806602f413c09c02a0130032015002ea832418a08103c81c40a804c8c033016e09804b821c0f204c01c0023c0198061028fc83c01c20b703800c4053e00b805802901100790348127e41e00e105b82bc0e0040a0030010004101a80b4052020d6050826012e08600b7f833c16e0b0057829805dec0f305d82dc15e0a604b00dab403d817c0b805b82c806c029013802a500a803400dc0600290120022c00e003e81840aa049020f202f81700b705802bc14c0a204b023806c02eb003800fe06102e01600a0020f907083241820a90490180081d80dd06d02c015a0a404f024811802c,0x1b581ae81a5e19fa198a1927188317c51754171816a8161115c8156414b3145013b91308128b122811df114810ff109c10460fe20f960f5a0ee70e670e030dba0d090c8c0c360bdf0b3a0af10a6709cf096b08fb0863083407de07950732069b063805ba058b053504d2047c041803cf037903160296023201db014400e0007d0000))) else (if page < 49 then (if page < 48 then (0x14807c03200f006102a813408c008f804c825c0f0017003fc02a414e078013801fe01720a904c81e0081d00c105b82bc1520880147f83e01e20d106082a40f000ff805601e006202fb0038010006102b813c0331807c034419208703c00dc062019002c601ae0d1064829810e0380100064028008f807481e00e20690244b81fe0f8068832415a08103c001e5c0ff07c030417e0b603c01c409e007f806882e00f006102c8124031fe0fd068830417c0ad0205690640122e01680b005602a414c08804200a0049a00cd06082b414008e0446c02e01400990498063f41820b80570280080031014fe83e41820ad04c81025c0ad05581b809e03e01800bc04d9c0c80388146c00e004001fc0fa06102b8157c41d00d70648310110048f405e02e016a0ad04c8214069d00d8068031015008802400a3d018a0bc05b82d410a034e806c0340150088027811c050007ad00ce06603001580a804001b006a03001400800330007083701b00d7068027fe41c20b505802b41500400147603901a00cd06503201180840260017e41c20c105a82c015a040cc038817009a044016808001c0088003841b80d806802e815c0a004f027012408f042d0018008003c810406a02d0107e83b01d60db06683100994c06601c40b804d02200b6820ce066031410a07f03e81e40c20580260083e01a806102c8066b810a02e0035b021406c0069402b815006802080dc05c007fd07c032413208703ccd016807402080d405a02900a4601a80b405702600b00410175201900ae02c015c09e0440177c836415c04d02280b800b5a009a049022802800d0007f83f41f40f907a83c41d40de05101fab80f206102c80baf80fc07883b415c0ad04001d00c203c0174001820bc05802a4132040ad011804c01e40b005702080d403200a8003841b80d506482800c16006f835c19e08003f8184092019a0030015c08001c00d405c02d0104c01600aa04401c00b405202000c802000b4806401a00ae050024806400f64c15c02ef003800180091804c01540920370100064010005a703380fe071030813c08c00e,0x17e51774172b16e21699164315e015a4154d14cf144413fb138a130c12a91253122e11b1115b111210af10660ff50fc60f620f0c0ea90e460df00d800cd90c820c1f0ba20b4c0adc0a3709d3097d0926088e0852082307f40790074706e3067f061b05c5057904ee04b2042703d0035002f902880217018d0129010400d500640000) else (0x4b817e0a703700f806002f013003bf01a20c905c02a40c0028f906482d415a0a904400a2980cc03e81b00b60500278134019fe0fd06082e016e0b005001037715f42800c005102000b404202080e807003701a80c0045d20710348123fc1f20f40740360170078f907403441920a904c821c050018fd07c83a01aa0c104c81e3e41ee0f407903a01cc0d806b02e016c07802b80df501980c5052815400b7007801fc0e206802781069006802b814009e0490220064011bb82580ac03e813406a0300125922be846013007902c01040280088003fc1fa0f606d835c15e07ec803401600a004f02480c004000c004001ffc1fa0d106082a41320400176402d815809904301680a004f026812408403e01e00dc06a03001680a40440190090028010007b2457d07083601aa0b70548288124018bc04041f007d03c81a00aa02900cea832414808c0428057841aa0b705a8264110087d8068032418c088026811400bf20f107603841a00c905801c3f41f20e806082c01520a504c82541240780200053a01700b705802a4110069013f403401920c404401a40ae047003ff03e41e20e806c03401820bf05d02e014408c04401e00e0040fd07c83c41d80c905481c3d01780b805a82c806801900a8017e41d00c10548290110028f207783981c80cb0515922be83841920b705a8288124018fd07c83a01c20d506482e00f15a023009802c015c0aa03801000640155a023009802c015c07002000c8028010004ad005700c805c014004ad011906802c014a0a0044015c0aa049016809804801900a002a3205502480b40480140040017c41920b805b82d41600a90510248110028d404c01e40e805c02c015409a0380100064010005e8070835c1a00c9051021c0911804c016008203500c802000b4907003300c205c02c014009e04d022008001e00ca4814009a041016806401c008a003f81e20ed06683000fc07901c0083fc1f60e6072028813c09c0495201e20e106b83201500a104282000d0058028012407002800c801f3810c07f037015c0a004f01300640100078083e018208103c7c03041600a404281e00e206d02680b2c00e003881840b00570278107e016c078014809c00ff00d706883040f001800a8017e01a20a604c81e009e049023801bf81f008103c01c40c3f00f106881e008e007b003800c205702a814009e04d0107c03a4152078034fc03a40f0070034d001f00b9054826410007801d80dc06bfe0f805782a414009904081e00e2061,0x1c5f1bee1b981b421ad11a6e19ad197e192818b8186217be1775171e16ad164715d4157014e61483135012d0125f121611c0115d10fa10560ff30f830eb80e620df20d9c0d530ce00c7d0bfd0b700b240a5609f2096808c4086107fd075806f406760613053a04b0047303f60392034902e60276022d01e40173013700fb007d0000)) else (if page < 50 then (0x14806402640f206102481180520089402dc14e08701c00c00520240047c838416e09904a02200316007003301920b805b82d413207802b81540980418c02dc12e08702b80e004001900a0023f01b00cc05882640fa07103481540980380148067f41f20e807303601ac0b805a829013209704a01e00ae034e806c03501a00cc044013008a0068003e41e20e806c03401700af05101e00e12e06602b80fe06e0260104052007ff07082dc13e08e043d922be846016a09504281e40b00410044601c20d9066032416e0b503c8154098038ff07883801ae0cf066032418c08f04001fc0f204e0260106c00fc070033010005802a8140098020a083c419e0cc064828013008604001f80f20510270130070019f106b833c1980c904081e409c04c020d041980c904c01e40d004c0248104032006b003c41dc0e806b83301920b0047021c0f2070028013809804100cd041980a804c01a00b004c01c00640117807c03841b00cf066032412c08003f81e40d005802600e003341070833c1980c904c02000f206802c0130070019004001ffc1fa0f607883781ae0cc06481f80e004e0267e838419804c01c80dc033fe0fd06b835419806002656808c02600aa04901c00dc0400190054601ac0cc04c013009203801bf403441980b805301300516007003301700a004c821c10007f028013c0980490107883841600990470230111e00c004001f40e206e02801040700300168082320e106703301920a1038815c09804601c00bc01b19070835819c0cc064831c14207102600e005c00dfd07c83301920ad0380133e41aa0cc06482e015c0a904c813009204101b8067e41980c905702640fe04c024810406e019fd07c83841aa0d00648264092019a003c41d00d006603000fe070026010407c03801a80826c0b603f81d8070037017806400f1807c83641920370100064028008b803c019807f0340140098041017c041f20f106601800991807c83d01d00d7066032417009803c013009204101b80bc033ec0d806b83301920ae053821c0fe059026012407c02f0130067581980b604c01d809804901f00e006e026ee06f035c19e0ca024811c00ffe0d7066030413207103481300930007f83f41f40f4076035418209e04901f2800c002080dc06a02f0168082e01680b005602a414c08804200a000b4806401e40c20580248118052008f804201e00096106602100ca05c0280134028008002d840e204f01780800180089402a014a08503400e00600290046883240c1bb8afa13605b02880fe07602d010807003701a808803c01c00b7f83e41700b7057829812c036ae05502680d405202000c80580100058c035c16e09701c0080032014004001e3005702a810407003500c801ff41f20e806c030416a078b803c00f20710370140082029ddc57d0a7053019c0cc05101b80a004f026811008403a011008403200c,0x20b120401fcf1f791ed41e561db21cf41c841bf91b881b3f1abf1a34197618f8182c17af1724164b15cd1501144213ab135512ff127f121b11c5111310bd10260f810edc0e860de20d580ce80c360bc50b540ae30a9909cd09020878081507a5071a06b6063905c80599051b04c404530431036303000284020601a2014c00e80000) else (0x53828212e09404601f20f607403981c80e106c035c1a80d006703301920c505b829012c09204601e00e206002c81580aa050027813008c04101c00c0052019007002000e004f907303901b00d0066032416e09603f01800ac04cf907403981c80d806b834c1980c905c02dc15e0a404601e00e206d0265041f20cc03881a00b204f0260104053d00d706803301920a204902200a804c0245041980c904c01c40b204f02600e006c02500c802000b18066032418a09802c813007002700c80200094107c83300f20710278130082029a083fc1dc0cc05b82380da068028013c09803801700a40414107c834419804c02080a6820cc026010406e0298003fc1ee0ee07083701b00d0057829811c0600174600ae05501c00800320160040017fc1f20de06b832413208702b50419804c02481040534106c035c1aa0cc06481e00b204c024810406e01900a802000b0107c838419807e0265801c00cc03f815c098049020d041980c9054826012808502c013008203501480968208602300dc052019007002000f41043011806e02900b0038010007a704001d00e106f83601ae0ce06602800e0060028013008c00efc066013008203d016c001c20d806a834013a0608003841b00d7068027c0c1e20d806b835419807e03c01c40c004cb0038019807f02c013c098041b005202300e006401c40c205702801240820290100064010005f1067833018c0af04701fc0c205f0266202300c8054026011405801c006802800941066015c09804601780a40320070026b833c19808e044021c09802f014809e5c100078834019e0cc05b82a414e0700260104052007a083300ae04c02300bc0520190070012820cc0260104052018b803c01de07f0388140092041014d801c007f030816009e041b803fc1e00d7068033c18c08e04001c40d005002700c26c0b603f815c08203801b809802d6007001fc0c20570248107441980c90408130083f20e806c03581a80d0066032418c0b805b022010808103c0132c00e004c81e40c20570278104041fe0f907403401980af0380133d41980c504a8212e00f006601fc0d004f0260106820cf066032416e0a804c82140f0068026010406a029003ca01f20e906481a00700300148098011980c9063813008f6007883801a00cc063023810005c02c015c0aa04e0265041f00e004001f40f206102c015c0aa04701c4a01d00d8066032415008803c813008e038014801e820f807003301920c505c02dc13209404301a40c20570260118082029a083e019e0cc064831016a09904a01a40c205702601200820299703f41a00cf06602c00f2069026010405200794031016a099046022010a06801c00c0052008,0x1e9b1c701bcc1ae71a6919df192d189518241765170e16c4161f15ae154b1501143513eb138712e212711200113410eb1094103d0fc00f5c0e900e130d890d0b0c8e0bdc0b5e0b140aa30a4c099a092908d2088907be074d06ea06ae064a058b050d04d1041f038702e201fc013000980000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<3256 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (9585+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9585 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9585 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9585 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9585 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9585 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9585 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9585 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9585 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9585 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9585 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9585 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9585 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9585 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9585 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9585 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9585 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9585 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9585 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9585 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9585 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9585 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9585 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9585 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9585 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9585 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9585 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9585 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9585 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9585 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9585 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9585 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9585 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 9585 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 9585 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 9585 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 9585 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 9585 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 9585 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 9585 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 9585 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 9585 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val) < 9585 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val) < 9585 ∧ rawSeed (2688+i.val) = rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val) < 9585 ∧ rawSeed (2752+i.val) = rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 64, refAt (2816+i.val) < 9585 ∧ rawSeed (2816+i.val) = rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg45 : ∀ i : Fin 64, refAt (2880+i.val) < 9585 ∧ rawSeed (2880+i.val) = rootMask (refAt (2880+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg46 : ∀ i : Fin 64, refAt (2944+i.val) < 9585 ∧ rawSeed (2944+i.val) = rootMask (refAt (2944+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg47 : ∀ i : Fin 64, refAt (3008+i.val) < 9585 ∧ rawSeed (3008+i.val) = rootMask (refAt (3008+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg48 : ∀ i : Fin 64, refAt (3072+i.val) < 9585 ∧ rawSeed (3072+i.val) = rootMask (refAt (3072+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg49 : ∀ i : Fin 64, refAt (3136+i.val) < 9585 ∧ rawSeed (3136+i.val) = rootMask (refAt (3136+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg50 : ∀ i : Fin 56, refAt (3200+i.val) < 9585 ∧ rawSeed (3200+i.val) = rootMask (refAt (3200+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 3256) : refAt (i) < 9585 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_25 : i < 1600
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
        · by_cases hp21_23 : i < 1472
          · by_cases hp21_22 : i < 1408
            · have h := seedPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := seedPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
          · by_cases hp23_24 : i < 1536
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
  · by_cases hp25_38 : i < 2432
    · by_cases hp25_31 : i < 1984
      · by_cases hp25_28 : i < 1792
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
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases hp29_30 : i < 1920
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
      · by_cases hp31_34 : i < 2176
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
        · by_cases hp34_36 : i < 2304
          · by_cases hp34_35 : i < 2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
    · by_cases hp38_44 : i < 2816
      · by_cases hp38_41 : i < 2624
        · by_cases hp38_39 : i < 2496
          · have h := seedPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases hp39_40 : i < 2560
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases hp41_42 : i < 2688
          · have h := seedPg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases hp42_43 : i < 2752
            · have h := seedPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := seedPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
      · by_cases hp44_47 : i < 3008
        · by_cases hp44_45 : i < 2880
          · have h := seedPg44 ⟨i-2816,by omega⟩
            rw [show 2816+(i-2816)=i by omega] at h
            exact h
          · by_cases hp45_46 : i < 2944
            · have h := seedPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := seedPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
        · by_cases hp47_49 : i < 3136
          · by_cases hp47_48 : i < 3072
            · have h := seedPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := seedPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
          · by_cases hp49_50 : i < 3200
            · have h := seedPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := seedPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9585, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<3256) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9585, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<3256
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x705038981c3c32a6093d00158255c0cee195d044d821842d1e192b007f83a540532020f0a17820ec2d3a193b06ff818240f12168b0b50839941cfe1483053a84a0c040208d108e38013425120d15047f800dc000e095102ab82fdc216603b50612863641de20b17059184dd411d102d580158255c32ba1953049e864ac029a0803016a8184c0be60a5f04a940b56029a192b0ca98657400560957040180b54127a06770cad8244c113608610b47803fc1d2a02990107850bc1076169d073281624321e0a990b3e8545c0ab209d3001282544007e0d2b01fa8102400ba0953047480d143232078900eb825740e5a0be3819c83fe21007093d033b8226c10c2168f042f820ec2d120ea1030a83994100609510b7d8156412a611910ad78086c21a209548401c08a4044618ad039640b5632a6093d00158255c0cee195d0cad8244c113608610b47864ac01fe0e95014c80534285e083b0b4e83b9c05aa003f052f8254c0be617cf099b85bec28aa0f9d04a8859f42a2e0d8909a68156c134e08ff05f181e2420c60737037981ba412b610b30a4180efc11a201230401865b4184a18d9077882c5c1646165b0474430962b360b2105b78500a1007037d00a78200c146a0c25003f831fe01260cc485f1c19dc12aa193b0a1f825742b920771081f81cdc04920d66852fc64ac1d2a014d0a17820ec2d3a00ff001f8654c127a002b04ab819dc053218370011825442d4206010723823fc0dea072f039b80f3c0f120a378bf88255205ab1953049e800ac12ae06770cad8244c113608610b47864ac1d2a029903098399405aa095301a281e241e02073705438645a068b061304aa864ec323615c904ae40b5632a6093d0cae8226c10c2168f00158255c0cee061302c48399432b609130c95803fc05320ee70a2a83e742cfa151709a682a1c247a0f0102128255432760ad104ae864642b920771047481efc1d02005d071a832fc22dd002b8cae8656c1226089b04308654c127a168f0c9583a5405320a370cb080d14005605f303888018c05aa03f5052f8161c0e5a164d0b7d8515407aa095b04a8859f41da60a8707804297e32b60913001580b5407ea0345003181c4432a6093d0c95803fc1d2a014f0a17820ec2d3a0ee7073a819f42cee095d01a6823a42e920eea81a6c3a5c17c502d581a28654c127a192b007f850bc1076169d016a839d40cfa18d8816ac656c1226002b0c9583a54029a142f041d85a7401fe0345001f80ffc00c607110ca9824f40be61961051b86574113608610b4780c34053201d100a983b9c0b120587039781cb42c9a16fb0a2a839dc1f3a056f05ae80f5412b6095108fe8545c306e0ed309a682a0c15120c9503c48257405aa0e570c76806fc32d613c48031c657432b60913044d8218432a6093d0b47864ac01fe014d0a17820ec2d3a04f30274813c411fe18d90acb839d432cd002b81a28656c1226192b007f83a54029a142f041d85a7412a6002b0279865c43069002b8ca9824f40532034504a9860540c120a370cae8656c1226089b043085a3c325600ff00e8850bc1076169d00318161c0b1a0e75033e859dc321e18d904ae82c340e1201d701a68008c0056168b02b582a6c185e0be3047440d3632ba0953014c80d14302a1953049e818243256142f041d85a74113608610b478161c1cea00ff033e86364161a01d70b3b825740ee6195b048981c241dce014f003d801e40b1a190f074a8083c029a004501008081c133a0a5f0538843cc069a175d01e88309a00c71953049e80a64068a09530c0a8182432ba195b0489864ac01fe020f00a6850bc1076169d06e985a8400460c7f00eb837fc0e26195d04a980a64068a18150ca9824f40c12142f041d85a74325600ff00a68374c2d420023063f8075c2d1a055904a883a54008a000b047f800fc32c2195b04898018c07aa03c30b3a8359e0de6095a80ebc09f4329e12808031c64ac1d2a014d0a17820ec2d3a00ff01a28254c1ba616a10011800fc32b60913014c86054113608610ca9824f42d1e168d054383c0407da0a3707738274c198a00450503843cc02ee0d2b00318156412a20a8303048658406fa020f042f837fc040e0a7100eb8077c03b2034d039685934192a078f04ad82574268a14590a398359a069b1961051b8656c32a6093d0c95803fc061a014f0a17820ec2d3a0ee7049a822641cea0677033e859dc00f20c51017f80d3414a60d7086e9c654c127a029901a2860540c1219610cae8656c1226192b007f8374c292918158c0a82552292b142f041d8264c2d160995044d82184127a168f00a7805342d3a0ee70868839d40cfa067305cd8636423fa127d8c28823fa21a3142f041d8264c2d160995044d82184127a168f02c481cbc15320b5d0cb9847f21ba7142f041d8264c2d1603450cb0828dc32ba195b04898226c10c21953049e85a3c325600ff074a80e84061a029900a685a740e1e07090389825743276027d01dc80b54071e1431009c823a4156604550b3b8162424fa056b04a884344292a0b5d039583d140f02186706e98630e31ea095a8b3bc654c127a030d073a819dc30cd127d8ca9824f40aae195b0489823a408aa0ab30cae8226c10c2168f0c95803fc1d2a014d07738162430720a9904ad865cc2e0e0f45058882c54318608d081a2c6584146e195d0cad8244c113608610ca9824f42d1e192b007f83a54074201d100a683b9c0c2a1969073a816240b0e190f0cb7825442df6055904a98464417da021b054a815ac15360573054c8255432e20c9504ae809f42cee02d50474865cc307203b9039781cac1e8a095b01a281e3c3186038f093e8234232e7055908c88226c10c2168f074a81bd40b8e08ff07808391a32e30e950279813a41c8e08fe8cb7c654c127a195d044d821842d1e06150cb4839d40b12190f02c386584146e195b0489864ac01fe0e9500e88054c029e014d0a17820ec2d3a0ee7010b8088c0032095304aa81c442df6145507ce815bc2cfa151704ca84d3415060a8902ad8622432dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11d02ef81a64252a0df90319818fc06f20ff700de84f4c1ce1070f841d850bc32e202170b4680d160ab20950816ac654c127a002b04ab819dc32ba195b04898226c10c2168f0c958053410be083b0b4483a8405aa071104a980d140c2a15af010d8085c1cca058904aa825441e8a05590753865ca068b195b048980b540e22095303848257404fa) (ReplayFast.packedGroup 1 0x401c26540ab609550c448010c32c607890cb6800741fa60735046880c9c317a1483058e851fc12b60b7f0c2681b7c075e))))
def a0 : List (Nat × Nat) := [(21,0xa083e41980710278130082029), (49,0x14107c835c1980b902c0130082029), (235,0x1f20e106c03401980a002f815c09e04c), (362,0xa083e41980b80278130082029), (418,0x1980c906282140a804c), (422,0x12807f83d81700b705782580d003801b00c0052008), (903,0x8c03e41980c906282e416e05902b8130052019), (1025,0x5f029c12808c03e41ec0f107403981b00d706803381980c906282dc1500a204c02140f007003001640ac055027813008c04202080e006a02901000640280120070028010007), (1307,0xb0038019808002b813c098019), (1521,0x15606b01fc0f205e02b815408c016), (1554,0x7c83c41d60e105481e40e0029), (1599,0x141036814006002d012808001c008), (2366,0xe106a833016e099044021c098034), (3082,0x16007003300e205802b813c098041), (3169,0x7e03601980b104c81c40d205502600e0052019), (3256,0x2300f906602e416e05702600a4032005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6304a783a540742036301078074402a6142f0b4e83b9c126a0899047482764198a0a350a1f802b412ba18eb05d681de4095e19410b59818dc2cf500ad84ec809f405ca013901da80ce4037a00ad07d88082407320a670523828b414d60c488140c50bc1076169d074a853ac12a2089b0430824f42d1e085f0b4483b9c1d42007b003f839d40556099d04ab800f4167a15af0b7d8254a00c7089b0430824f42d1e142f041d85a741dce13f108e6849fc08960e75003d4006632b60913044d8218432a6093d0b47864ac01fe0e9500a780534285e083b0b4e83b9c32ba001904a7800cc00c609930b4580a04007e003d01fe8267431fa13f08140c24f40ad6089b043085a3c285e083b0b4e83b9c0c2603f108ec8162427e20e750a284018e0066001904a78654c325600ff074a8053c029a142f041d85a742d4202810031800fa0503089b0430824f42d1e142f041d85a741dce09a700118254c1f3a0e750c884018e32a6093d030980a041076142f0b50800cc0056001904a786574113608610b47864ac01fe0e95018680a64029e014d0b4e83b9c008a001b07808109412aa0abf003183e740ace0e75033b819f4214e09570b8e823a407a202870c9280c040c9a12ad04ae4018e00561953049e8184c113608610b4780a043256014d007f800cc285e083b0b4e83a54008a001b021282b441e0209550cad8244c32ba001904a78018c12a2000b047f85a840532020f00a783b9c12a618f903df80f3405aa08e901ea801ec1d2e09ab0b888257403b30dc100ec855e207ab0953044d821842d1e0e75015580d4c3212191907fc809a412b902d5841d850bc2d42089b043085a3c029e10a704e8839d43212192c8140c64ac01fe19530cad8244c32ba001904a7800ac0066006304a8850bc1076168d0b508226c10c2093d0b4783a54029a169d0012800fc008a061301fa8102400160953016a80a041fc6175b0c8782a0c1ffe03d4816ac254c127a06130a17820ec2d1a16a1044d821842d1e0e7502c48161c321e0569054182a2405aa03d58c99823a205ab0e75047f8254c0812040503098226c10c2168f07228554c12ae02ab0c798630a0503192b007f8654c32b609130cae80064129e002b00198018c12a2014d0a17820ec2d3a0e950b5080094008a000b047f800fc07da0409020280fd4127a06130b468226c10c2168f01be8083c029e0ee7003d8429c312609ab0032823a41572121b046880f540b12058702b482a0c0ab60ad70aa98125c12ae04cb098080b540c8e028102d881654216607050327c12c40dd214ec8323c2b941136086104ae81c24303e064703b040b560032094f0ca9824f432ba089b043085a3c32560e9500a6850bc1076169d007f800cc007e061302c4815a411a200450005823fc32b6091301fa8254c07da0405001580a64041e061b02d8819a42e1a04b1085982dec0502095d03208193c0ed209550c7c80f3c147e0b868140c23fc12a6037d010780ee41b82028100ef80764040203390c7980b520cd30953038481c4c12ba0da106f583fe2099708ff04a98132c0a7e04bf0610825740df2095b01dc8370403b2134481eac226c10c21953049e85a3c0032094f0c9583a54029a142f041d85a7401fe00330b5080094007e04090b468053c214e08e9090d8234415720ee7003d8269400ca09ab0c498656c1226195d00158018c12a200450005823fc07ea095301f6810140c26037d0107819dc0ce6066904ab80f5432020ad70aea8125c0b660e61030d856e42602095d026580ee41b820c2100ef8076405a9061b87a482df4288a07c309ec4125e0d82049708598433c0a7b04b10b8640f5611d20ab9047f8254c06fa020f077382184139a0ac90553833142e220a3f04ae8255407720dc100ef8076403c216b50b3d8197c0c3602d589a28256a03c3053707a4812aa00c7142f041d85a342d42089b0430824f42d1e0e9501078053c029a169d0773818040ab2058702c68367c1cea067d0c878254c00f2164f003d8429c3126124f00118383c07ba11750032823a42e220ac7055482a9c12ba0c3104688370407da004b00f08297c11fd0033801580064129e195d0cad8244c113608610ca9824f42d1e192b007f83a54061a014f00a6850bc1076169d042f85a241dce0ea1030a8018c12a615af010d8085c0066095504a880b542d42168d08798156427960e65073a819f40ce6007b08538624c00ca08e9029e80f540086040501f68644c22ea08ff05538297e0dea0fb5025f8200e095e167a81eac23a41572095704a98085c12a2021b04aa800cc0c2a00390c2985c4c27b60ac9055482be415ee1711046883fec0cb604a504ae8256c07aa02d90387c0b0c20cd053d855c85a3c07d200430c2982b1c15920aa70b83814dc0a7a16b507b6859ea07d303dd078040b5611360861049e85a3c1d2a142f041d85a741dce09930b45815ac239a0ab507f1839d400f2007b04ce849fc31ee13e08031c24f40c2a0913044d821842d1e142f041d85a741dce0f9d06cf839d40cfa007b00318264c2d161457055a864c200c7089b043085a3c1076142f0b468658c150e055901fa83c0412a2022304aa400ae0032094f0cae8656c1226089b04308654c127a168f0c95803fc029e014d0a17820ec2d3a0ee70279813a409e208ff00158185400c6095307ce8367c1cea007b071e8658a00c7093d030a813a411fe04f102798226c10c2168f074a850bc1076169d0773865c4042e0033038785a3412a2004302c380fa41cea0c910c498550c11a1002b8cad8244c09d208ff0279864ac01fe0e9500a6850bc1076169d00154006632b609130c95803fc1d2a014d0a17820ec2d3a02d50279813a411fe00190015c018c007e18270c198254a0033195b048980b5409d208ff02768138409e204f30ca9824f400560957033b86574113608610b47864ac01fe0e9501be80744029e014d0a17820ec2d3a0935042f8185428ea0e6502c48643c0e1e0953099b85bec28aa0f9d04a8859f42a2e134d0111800641005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xff00318253c1d2a03a101b18083c2d3a0935044c80b54162e00a7079d8514c2e0e032f04ae850c404fa03b5019c83ec427560209037f829ac189603288053c255c129e03a1077382764014e00a90662850fc23fe095d013e80ed4171102d5842f820ec10c2168907508006412b2089b0cad8244c32a6093d0b928254c2b5e0b3d00a7864ac01fe) (ReplayFast.packedGroup 1 0x54c2cf4113608610b478161c0aae08ff042f820ec2d120ea1000c82564285e168b0cad8244c24fe11d30b928254c2b5e141d0c878053c3256))))
def a1 : List (Nat × Nat) := [(12,0x2820f90660130082029), (21,0x5041f20cc05c8130082029), (25,0x5041f20cc02c8130082029), (49,0x4a01aa0cf06602dc12c0870260120070029), (83,0x5041d00ce06602bc0f207002b813008202f0138080018008), (84,0x5041e20e806c03541980c905c02580e0066032015009804802080d005202700f0070018006), (86,0x5f82f01560a704b81f00d606702b80fe07903301900b0057027811808404101800bc05202200f007002400a), (236,0x1600ab03801ac08003f81840b005702a811802c015), (240,0x5d82e016e0b505802bc14c0a404a023806802e), (320,0x12808c033015009803c81300900380148098032005), (500,0x7083541920b804c8258110085), (670,0x15a01ec0f305f02e016e0b501b00a404e00a), (781,0x6d03301960b805a82b01560a404c8250068019), (807,0x3e41ec0f306d832c16e0b5), (903,0xb803c010007d03881b80d002d), (1025,0x36816e0b50598278138092)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe95005385d1c12a6089b0ca9824f42d1e0363014c8054c1dce0935044c839d4055602a501518255c167a16fb04a8808a41bf6003f001e8269c1346001d013f82574076a011104ad8096c12aa193b04a78159c320612c5056082c7411d218ed0468845f405ce02e10b96808fc03d2100706244096e0222095b013f82574014e192b074a80534285e083b0b4e803fc00320959044d839d432a60ea1042f821842d12174704a9824f42d1e02ab04ab82cf42df609510114800fc134609a706c4823fc2f9e09930b468656c1226015302f681e14187e133704a780914279e0b17080483bc421ba10d7038b812c42f92155703a1806f60b7a0e868088c006412b2027f04ae80ed4126a0899042f820ec10c21689044d80534325600ff0a1785a741cea1953075083a54014e174704a9824f42d1e02ab04ab82cf42df609510114837ec007e001d0ba68335c19b20cdd085b833cc19ca002504d48268c134e09930b4685f3c0ab60a83091480a8c054a195b048980e8406fa036300a983354062e0c4b084b80d6c2aba028102f684c4c266e094f0bd8806f419ce0cf5085c8337c19b6098d0684840f4048a13cf00f983414157e0d0307f383d3c13fe01310088833e406ee0991012d847940cbe02df031f80e42048b0cb30474407ce279e0b17068282b5c16120d0280dec07dc03a20ceb04c8847941a1a02df0688806f403e60245067b818cc1d8d01bd82df8177c0c66063f067b8290c037902818c95803fc00320959044d839d432a60ea1042f820ec10c216890a1785a74029a0e95005385d1c12a6093d0b4780aac12ae0b3d0b7d825440452027f04ae80ed406c6031701ad80a6402a60955011c809240ace0c1901c4863b415721936813fc50bc1076169d0c958006412b2089b073a8654c1d42085f043085a2401fe014d074a8029c2e8e0953049e85a3c05560957059e85bec12a2022906c4823fc132e195b048980a640e36027f04a7830fc0ace18df035a8192c31ce11e10c7282afc31a618e10c71409fe32b6091307508217c107608610b448006412b2192b007f850bc2d3a014d074a8029c2e8e0953038d8226c1cea1953049e85a3c05560957059e85bec12a20229001f80094134609a706c4823fc1326168d0be78156c150e0a89014c8054c029e0ee70056801fc0502095b0929846fc0eda08e90468832cc04fe0955051a83314011a00b10057850c405d2076301e6843f204ff076d08d881c6c2f9e055b059e8265c0bda063d02c484cdc0bbe0e3508598435c04fe05bd0be485d642aad02818053839d4003209590155850bc107609930b468654c127a0ea1042f821842d12192b007f85a74029a0e950ba38254c1136168f04ab85f3c15120a8702ad82cf42df60951011483624007e002500568656c1226071b04d18269c24520997014c807dc02a60ee701df80c5c050205ed08ff81de40c7a0589099b823a40bbe0e350659809fc2a220ad10859831040b7e154c813fc18f40ef211ff038d8311c1d0210cd071f850c4296100ad847f864ac0032095901148654c127a0957059e850bc107609930b468656c1226089b043085a3c1d2a029900a983b9c164204e50a2f85de411d200ad04ad80efc04fe028184aa828d41da5027f83bc8311c1d0212f50a18838fa0473143f0769402b609ca0f2d06108132425e900a7800c8256432b60913044d8218432a6093d0b47864ac01fe0e9500a88053c029a142f041d85a7410be1689077383a842d1616a10b8f853ac12a2006304a78029c089600ad04a9856bc2f26003d06fb823fc133a099900008139404720e75015580a940546141d04ab8643c0ae60b3d059084bbc084e08d10140809fc1f890281847f8217c107608610b4483a840032095904a9856bc12a2195b048980e8406c6020f049a8226412ba12ed013e80ed406721431010483ec42756038f053581bfc189602df063c408e632b6091302728112c003209590ca9824f4325600ff01b180544029e142f041d85a741dce089b011c8255c167a157b059084bbc084e08d1013c82574173e027f85d6850ec0962009508758650a04f303b506e2408e610be083b043085a241d42001904ac856bc32b609130c95803fc1d2a036300a7850bc2d3a0ee701e583bac1b4e03590474825742aba034c8056c656c1226044b000c82564113608610ca9824f42d1e030d02f385c9428ae146708e98255c1cea00a981e585352014f014f0c95803fc32a6195b0489850bc1076168b00a685a74003209590b8f83a542d4214eb04a88018c129e089b0430824f42d1e085f0b4483b9c1d420281093f8029c173600790c6c823fc009a15af011c808c432ca08d104a98255431220957058e8513c2e4a05710a3583694157e04e303ca8370c2ded00a78a17820ec2d16127f00a7864ac01fe19530cad8244c029a169d000c825642e3e0e950b50853ac12a2006304a78226c10c2093d0b478217c2d120ee70750839d4055602a501518474c283a17250c878254c2b5e1793001e837dc133200010053823a413b20cc50a1f817ec12ae014f0c95803fc32a6195b0489850bc1076168b04a88018c2d4209990b4e83a541dce094f049e8226c10c2168f093f85074321e00010053823a413b20cc50a1f8226410be093500a980744041e036301d08006412b211d30b928254c2d120ea10ad7802b412ba07790c75828d411fe0b3d02b98161c0aae00a9025b865041a06181f068283424131a0cdb066f842e419ea0ce70675826441a1a032f013c80ca4077e095b037d8188c2362074d0b91842ca04f3027f013c85acc066f0aed067b40cbe2aba0337026a834440a7206ed08db859ea0653020907d881bfc14d60d11038a80b560b760e868053c23fc10be083b043085a241d42001904ac8226c285e168b0cad8244c32a6093d093f85a3c12a211d30b928254c2b5e095704a7864ac1d2a03a101b18083c2d3a0935044c82c5c014e0f3b0a2980cbc12ba027d01da80ce41f620209037f829ac06520c7706b4402a632a6093d04a8802a412ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e504c985a3407ce0d77025e80d64061a0299011f8255c2e3a15a0811fc654c127a02990c958006412b209550118864ec129e0b2f0cad8244c09ca03cd0a17820ec1326168d044d821842d1e00ff00a98053c2d3a0ee7079582c84263608e90c7684234261e038b02a581e6202230ea1042f820ec10c21689000c82564325600ff0a1785a74029a) (ReplayFast.packedGroup 0 0x8fe06c603cd01ab802f411fe))))
def a2 : List (Nat × Nat) := [(83,0x5041980980260104052006), (84,0xb803c00f2071034013c08202f), (86,0x14107f83a01c80cc054829012c094038015409e04c02080d0052007), (136,0x5041980980348130082029), (222,0x3e81ec0f4079836c1ae0b2), (249,0x5bc2be83c41c20d706802dc15e08e046022003c01c), (284,0x2c00e0067033010007d02c0154098020), (287,0x2b405041f00e006602dc1520a403f81e40d006102c013008203801800a404c0250100054014007), (290,0x12e06602b80fe04f026010404c00e), (316,0x17807c01fc0f206802b8104052019), (362,0x3e81ec0f40798354164053), (411,0x1b1c17605a)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b04308044412a21887047f8139c00f608e9002e8429c1fb60f2b059081eec2ef2094f0c978436c30aa095a803dc029c32b609130c958053401fe00ad04a98053c32a6001d04ae8044412a21887047f8139c0032095909dc850bc1076169d074a8008c008a001b04c985a34127a0b3d044d821842d1e0363010783b9c1d2e0b17035b814fc2636007b08538624c13560f4b098082afc15760ab707a486404048a025901ac80d5c1b66023f0aae8077c12b6020700fb84a6204b303cb01e783232048b0b3d04ac821840cca0585011f80f34079e03bf04aa819642d2a095a811fc254c12ba095909dc8226c06b2035706d98557403be095b010384bcc03ef07ed07b54044612a6142f041d8264c2d1a0997049e82cf4113608610b4785a741dce060302ac84274261a126307958429c3126120d0032823a41c1e17108056c50bc107609930b468654c127a0b3d000e82574014e195b04898226c10c2168f0c95803fc029e169d0773817d4015a011104a881564213a130d07958429c3126006504748383c1c120abb07a540446015a001904ac8029c003a095d0ca9824f4167a0245044d821842d1e142f041d8264c2d1a05f509b28656c1226071b099b80fd42772192b007f80d8c02a6014f00a685a7410be1689077383a841b1a0db3047f8256c31d204e709ab843140eda034d0582854e411d211590a18844f2015b001904ac8029c003a095d0ca9824f4167a0245044d821842d1e142f041d8264c2d1a05f509b284cdc32b6091301fa8265c325600ff014c807dc1cea02ab096784994213e0fa9091482a24150e095104a780444047e095b018e8494c0eda11b1047f802b411d210b30273838d42ad9024581e680f3c23360954811fc50bc107609930b4684d34129e0b3d044d821842d1e0e750914817d4247e0959015180a940556091304ae81c6c27720363014c807dc02a60ee7049a8226406b6011104ad8494c237e076d08d8823a411a210b3002e864b41496034b06b880b8c1c19011184a880fd427720e95011c8415c262a0e850a0a4007600320959005384ee432b60913044d8218432a6093d0b47864ac01fe0e9501be80d8c0532020f00fb8054c029e014d0a17820ec2d3a0935042f82264076a0f390088839d4055602a504ab82cf404b6094f0c9d82c340c1612cf02c380a042cfa151709a68427c15060a8902ae82a1c12a2023f09ab848f411fe000b018e84a14008a11e904d38007411a20245058e837c42482095b008e8096418960379034c84d1a047f095909dc8254c047e0cbc8140c25642772089b043085a3c2f4e057104ad8254c1dc6033904a883ec430a2027f818c823fa04b7095909dc824f4285e083b0b4e83ea412a6033907d8808fc2d1617a701f88018c12b60ee304a8408fe12a60339049e82cf42772089b043085a3c1d2a083b0a178264c0046168d00228427c12a2000b00ef823fc1b8202050c87809a40b1218e704aa404460032095901da8029c2772195b04898226c10c21953049e85a3c325600ff074a80d8c0532014f00a6850bc1076169d0773809e406b2035704a9855740bea03f500888253c1f5205670c6b8367c0bb60955032682e1c1832171d07958561c2cfa151702ac8269c12a2022980f48011202231953049e8029c06c6192b000c8256404f2095302fa84ee4076a00ff01ab8656c1226089b043085a3c061a029900a7805341dce083b0a17864ec322a0b3b008885a2c2d420a7502b88519c1736127d094e4044607ea0e950a17820ec2d3a0ee704c985a3424921315003c801ec244e08fe805ec02f4008900a7800c8256432b60913044d8218432a6093d0b47864ac01fe0e9501b180c3402a6014f00a6850bc1076169d042f85a241dce0ea100538264c2e8e168d04a980444047e05ed012d82574076a027f04a784d34322a0229001f800f431b2035704d3819ec16420f1f004080914151200bd0a2f823fa0453142f041d8264c2d1a089b0430824f42d1e05ed09b282cec1226169d0773808a40462095102ac848e40b1a0b650a3a83c7c1e560ecd0a5481e5418c210a700328370c0c4a193f02eb8175411d2167b0b878491c2e71027f87508217c107608610b44805341d2a174704a9824f40bda142f04c985a341136168f0c6a8367c04520344812dc08fc022200a704c98006412b21953049e864ac01fe0e9501b180c34029e014d0a17820ec2d3a0ee7012d8255c0796027f001f800f431b203570c6a8269c1346133100408331405fe00590529802f4139a0a0700498357c280d027f800c8256404b6095701e583a8410be083b043085a24325600ff0a1785a74029a0e95005385d1c12a6023f031e8654c127a05ed059d804441326168d044d85a3c061a014f0773808a4046209510a8481564319e0d9f04ad8253c269a133109b48582c29aa0cc50468823a4139a0dfd06ef82c44278613f4812dc3a8410be083b043085a24003209590c95803fc285e169d00a683a54014e174704a9808fc0c7a1953049e817b404b602310aad4096e047e07790a17820ec014e09930b468654c11360861049e85a3c1d42085f0b448006412b2192b007f85a74029a0e950ba38254c0bda13650cad8244c0e360b3b008880d8c029e0ee7001f86364134e0025033d83c7c010213130b7d82a24150e094f04a88652c015a0ddb047f80f2c1002095b09e6864fc18460f210b4a408fe02220ea1042f820ec10c21689000c82564325600ff0a1785a74029a0e95005385d1c12a609930b468656c1226089b0ca9824f42d1e0363018680a64029e0ee704aa808c4079a003f001e8636406b2035704d3800942aba0081002c802f411fe03e70272835dc097e04b1011f82574069a08e9012d82cf41e5617cf059085bec0ab6177904a88433409920db300f48256c18320f6b03ff83cb204b7095504a98255c2e3a14d50142843f4129e01e907e782542047f192b0a17820ec2d3a0111007f8006412b20955011886364029e0ee7005383a54029a003f04d38020400b2195b0489808fc0079) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x959015584ee42d3a0e9500118011400360997059e8007412ba029904e8864b41fb6190f0c238253c0b120a89035a8639c082e095501e68642c12b60c2105ce812bc158205af0c8685bac04960e14803dc64ac015a09530011850bc107609930b468265c32a6093d059e8007412ba00a7000c8256432b60913007f80d8c02a6014f00a685a741dce) (ReplayFast.packedGroup 0 0x88c139c0032))))
def a3 : List (Nat × Nat) := [(14,0x2820cc03f8130082029), (61,0xa083c41980680260104052007), (83,0x2820cc04c0130082029), (86,0xa083c41ae0cc0260104052007), (94,0x23007502c00e006a025010006402c008), (136,0x15a028211807883a01980c905b82d413209204402140d205702a813009004101c00d005e02900c802800e004), (276,0x23007502e81600aa038010006402c008), (300,0x7f83c41d00d005782040f2041), (319,0x1980b403e81e40ea04c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xecf08ea811a42a1e0913054982a5c1e7e16f908fe862ec12460b0b0c3685b641de6095b04e6850e4003605c7068f8345c1a520bcd07628154c0e5e095d04aa82f6c0fce02d7064d808b4050a036b01ca4092e03ee01e90430822cc0a0e089b033e85b440c260a75076784e64196a0b21054982a6c089616f9048982d8423fa18bb049183eec287216d880bcc07dc03d207e90459819f40a0e061307678226c0fd6072b0396805e412ae1399059081b7c16be06dd05b7857d202f301e904598141c0cfa07e9030981fac0e5a07e700fb820ec285e169b04308226c2da208e90879829d41d9e024b04aa82c34184e07e3012d8248c077203c304ae8256c253612af0b3881c24316e15b7016d8254c122609510c8e823fc02f20f11010e863440022175e812dc1f6c2e05024b84598141c0e5610f3053a83b3c113603c101e88256c12460efb0beb81bbc307e02458871823fa03ef01e903f4822cc0cfa0507030983b3c10c20ad3056a82cf43192189102338255c152e0425000d807dc323e03c104918612c12b501f78459819f41d9e0ad508ea8244c03d2189101168141c3192045305978253c167a0957059d827f415a60e9504308226c2da201f704ae80914146e028704a981f8c32a9024584748253c13b20957016d80a7c052a03150b0d831ec2246095300998628c124501f784748276424da18c680f4c218411660507044d819f42da208e90309829d41d9e0ee700888253c048a0ad3056a82cf43192189108ea8119c2a1e0957054b8114c12260c6d021282d8423fa05c700f481cac0e5e03d3038f82574068e138e80f4c2b4c1d9e18c9054b8109411660ad50a87831b414ea046705b0847f40b820b3d04ab8624416760861044d85b4411d209d9074a84ee403ee03c9051b83f1c03d102458430822cc0a0e089b033e85b4411d2061300888253c13b2083b0a1785a6c1d2a10f3053a83b3c1fc6175b0a1082a6c15321283056882c841632046b021284cc411a20055000d840d201c7086104598141c1136067d0b68823a40c2610f3053a84ee41d9e085f041d85a241dce142f07508226430de023f0b4f8091423aa046702348543c122607f9054b8114c1e7e16f905d883c94083e0ef505b08255413f2079d0491847f41476131f0071804cc281a05c902e28054c02aa0299068a823fc050a028704ee827041386146308748290401620f0b012e8202c04c214088122c50bc10760ea1042f821842d120ecf0309822cc0a0e067d0c37808fc2d3e089b0b68823a421e60a75056882c64163e041d06cc8106c11a20923054c82a5c1226177503ce8038c02660f3f0235849ec16c208ff0b23847f2047f067d07f1850841532020f856883c9203ef02950147820ec285e169b074a82184113608b30b68823a421e60ecf077382b4c13fa0ad5059e863241a9211d502338543c12ae0a9702298471c1332099b0489831b4084a00ed064183bdc216a05c100f4c257417f609528088c2cbc0ad60fe28056c4ee407960fef0ada4029e07e6009382bc84f8200f7056b0a96824f200c70b1108aa82ee42ca9001d804180a44031e1938800cc50bc1076169d00a68053c0532030d01b1864ac01fe1953049e8656c1226001904ac8029c2772001d003d8255c055603cb01ac80d5c012600ad06ed8254402220bed01f88018a02231953049e8029c003209590c95803fc06c6007b04ab80aac285e083b0b4e805340532030d0cad80074079613b901ac80d5c012600ad06ed825440c060e83047f80f8406360b2f04ae8244c113608610b478053c1dce099506ef8156411a2058d06cf864041f6a02c30a698048c321e0953056382b2415760aa705408419c13c60a3f0c96845441c0e06c904aa84aa42ba608e908348129a015b0a6904ac8244c2aba095704ae84ee41d2a0ee7044d824d41132086104ad85e9c2cfa15170056825542e3a0c51017f80c04050a028705288307c269e0a69001180cf4008a0a0900f48098c22bd00ad859782c340c1612af032081dbc2e3a066108cf802860c56120e8049c006412b2007b04ab80f2c06c6192b007f8029c277202ab01ac80d5c14d2195b048985574003a095d0ca9824f41d2a030d014c8053c029a142f041d85a741dce089b049a8226410c2094f09988535418a202ff01808467c11d20a510caf80b4c1d2e053f06b882afc158609db055d82acc156e130101a5833142cfa1517001186054132a004503058281c193202c300498256c00f2076f03db819640c5616c0803dc007412ba001904ac8029c2772195b04898226c10c21953049e85a3c325600ff074a80d8c0532014f041d850bc00f6168b0bd380fc412b603bf0050831f423f20db30aae823fc12a204e700318614425760d8504a782554287e16c3051b80a1c0c9210f104a9402860032095900538654c127a142f041d801ec2d1617a704ad80efc32b6091301f8829d42d420b3d000e82574113608610b47864ac01fe0e95014c8074402a2014f0b4e83b9c1cea02ab08de8254c015a08e9008882b44163a0b2104688471c009a01230840801fc2d5200a10ac3849fc059a0cc504a7828d4287e060b03bc8161c1c9e0c27094183be4251204e7047f404461cea091301f8829d4127a0b3d044d821842d1e0fc50088815ac00c601df89708162a0223093d059e83f141cea11bd04a980aac122603f1044d821842d1e094f051b82c340c1612df03bc8311c0b120587073f83bc4250206af054a82a6c16b610c90a658631421660a350b5d814e4265900ad81f88226c10c2168f022a82c5c190213f104aa8646c129d007b8ca9824f4167a001d04ae8006412b200a709dc8656c1226089b043085a3c325600ff074a80a64029a142f041d85a74132609970b46802b412a6002300228006c00f60e7501558427c12a21887047f8139c022208e9058b8494c04b20c8104ad825540472190b0c8386412022300a70cad8244c3256014d007f802b412a6089b04308654c127a168f0a17820ec1326168d003d839d4213e09510c438044411fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa7504cb83b3c1dce025b056882b0416320b1f022e8471c27ca129304a980974122603f108ec84de42576094f000d863c423d5025d8491820ec285e169b074a823a40a0e0ee70070804cc3176002700a382544029a1956812dc07a40f42024b09d68255c02f201f703f4820ec285e169b074a8218411660507044d819f42da208e90309843cc14ea) (ReplayFast.packedGroup 0 0x25b80bc807dc1076142f0b4d83a5410c208b302838226c0cfa16d104748184c21e6))))
def a4 : List (Nat × Nat) := [(12,0x1410660130082029), (14,0x2520e006401c40c205702801240820290100064010005), (49,0x14007f83b815e0ad053023810004101c00c005c020), (61,0x2900cf066031c10e06802c0140098008), (73,0x35c19e0a604b0238110087), (80,0x1fe0fd07b03b81c20dd06782dc10a07e), (83,0x35c19e0a604c8238110087), (86,0x7c032013207903b01c40d00490230104070008), (113,0x1f20cc064826410e08003c8130050018), (136,0x3e41b00cf06482a410e048), (188,0xf906603241320870408130050019), (239,0x1da0e806a03401980c90630220108048), (244,0xf906603241320870260120050019), (251,0xf906883301920990438130050019), (263,0x2c915f41b00b80588258110018), (287,0x5922be83e41b00d006482e01520880438120050018), (290,0xe406602d01580a50510210098005), (293,0xf907883301920990438130050019), (301,0xf907203301920a504c821c0a004c02480a0048019), (302,0x1f20cc064830015c0a904c82000ae04c02480dc032005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60104a884b4c000e058b01a2c60bc2bb50329828a842cc0dd2078b027e82cf40cfa103b079f862140e6e022d0076852040e06034f0b2580b8630820f54816fc22cc11fe04fd059e83a8410be083b043085a2401c60d01053a8226c2d1e095508d682c3c0c120fe704a8830242ee50181844d821842d1e08b30c3d8234409fa095705fe82c840052044704748114415360ea1042f820ec2d1200e3068083a540cfa0ee70491803840266014700a68060412aa0609063381e242806103b0a1d82dbc319606a5086b852042e89018187508217c107608610b448038c1a020e950491803841dce08b300148111c11d2013300a380a64029a10f3044d85a3c30f611c7027e8255c17fa0b21059e82a5c15360a930a1785a6c0cfa0a7506668254c0be614550b7c83bb4147611fd04a781bd4294218ab04ae8636c2f1e06ab0b9a400a611660181017080b7c005208ff04ab813f4196902e1812d83a8410be083b043085a2401c60d01074a822cc1136168f056a80b841ec100298194806041d42085f041d821842d1200e306808096c124600e10a1785a6c1d2a08b3033e843cc1136168f077380b7c11fe04fd0c3d85b44238e08e900998051c029a0eeb06668253c12a613f102f98515400520b8a8194c06041d42085f041d821842d1200e306808096c124600e10a1785a6c1d2a08b3033e843cc14ea089b0b4783b9c12aa1891030480b7c11fe04fd0c3d85b4408d60baf08e3823a40862095700998051c029a0eeb04a784fc40ad60111001485be431960043001f847f41dba195080c0c3a8410be083b043085a2401c60d01012d8248c01c20e950459819f4323e02ff047f80604065208e901a580f44068a03578304825520697092304ab8646412ba01350c5a40d1604b6092304aa850d421e608b3044d821842d1e0329047482c4c1ec20055055983a8410be083b0b448038c1a0202ff047f80014323e00e1033e8265c079603b901e18257412b6034504a8863c430d216f902b5815c41076142f07508217c10c21689068085a6c1d2a089b0b478392c0086101504e6862fc15ad0345861c8188c1ff6033d83ad86562065302ff047f806041d42085f041d821842d1200e30680843cc000a025b04918647c01c20e950459819f41136168f077383bf4313e095b046881e0c317a0b1909f680f44079603b907b08255412ba0055030480c6c12a60e4b0194830e42b9e032f839d8431a0653083b0a1783a8410be08610b44834042d360e950021843cc14ea0997044d85a3c23fa18f10b7c840540ad60a950c878273431820ad6818dc29d41136086102b88633c062f11fd0b7c40bfe04b609230459819f4113608610b47813f4175e095701e880f2c0786095504ad80b8e0c1215b680c0c0744029a025b04918647c1d42085f041d821842d1200e3068080384285e169b074a822cc0cfa10f3044d85a3c000a18270021862c400520e4b0a2a84fc424d2022d00c08462c157e09db04aa858dc286a095d032d80ee4328902df87508217c107608610b448038c1a0210f300028096c124600e10a1785a6c1d2a08b3033e8226c2d1e0ee7016f804cc028e014d00e880c34008618270c58800a41c96145509f8849a40306022d0113806042316094f055f825542c6e095104ae837b4315e063f03c48539a05bf0ea1042f820ec10c2168900718340421e60005012d8248c01c2142f0b4d83a541136168f0773823a4156602df00a3805340086002909348392a05bf08b3044d821842d1e08e9058983d841d42085f041d85a2401c60d0108798001404b609230070850bc2d360e95033e83b9c28620135093c825740d8e1919035b84c9405be014d01868010c304e18b108cf852141c9502df8474822cc24f206c5035f8248c1dce089b00a28328c023e011d04688256c085611ef016f40b861246083b0a1783a8410be08610b448038c1a02169b0459819f421e60ee7044d82b0c15aa0b3d059782cec3122095704a780b34122600e101528394411d209530b688111c09fa08ff000285fb4029a0eff00a3805141946095d0a188047c023a08d108018455412b6042b08f781b1405bf076b0169c43142eaa074e8166c22cc089604f10c6440a96165e094f059e8255c31220b3b0491820ec285e0ea1042f821842d120d010b4d843cc1dce013300708051c1ca2014d00a983bac12a609990bf68114c088e0c7a802ac10b400aa08d08151c0a1c051e0d490140c26642bb502738137809cc04ce149f04ae4098e08c60b1509f34096e11660b1f012d409862c0a0d00812ec6214084e0dc704ad4096e113608610b4782f1c1165024b8c3581cba048b00f10643405e61246001909cf4038e0c260ecf042f820ec10c21689044d83a8411660507033e805e430de01e90b7c8083c048a00e30234827e423f5020f8233811ac03ef0ad108fd407a61532020f0a874038e03d20ea1042f820ec10c2168907678184c1166050700bc819f430de023f044d85b4411d20a75093785be412260b6108fe8091408d20a9705d88107c1dea095502e38248c026601f704ae861c4079a00e28122c29d416c211fd087983b3c11360ad1058c8591c048901f7876783b9c17620ef50a0682554124608ff01dd8648401aa0bf080f4c22cc0cfa01790c37821840a0e089b0b68823a40c260a75076783b9c12a603f302b8836b42ae212dd020f83bd42df20abf0568825541226092309498119c0266045305b0847f4281a05c1047f82fec0bba05e1006a82574068e148109b580eec1fe212bf016b80b9c129e108504ab82dcc202101798430822cc0a0e089b033e85b4411d20613087983b3c1076142f074a85a6c03d2017900fb8119c08d6183f058c82a6c152e044b04918471c122600e10c5c8097421c2095d04a985284129d01f780f48092c275a095700fb81fa41076142f0b4d83a5410c208b302838226c0cfa16d104748184c21e60ee7012d810ac16be0b6108e381cac0e5e16f9038f815ac321e057104ae8253c2052027d04a94096e03d207a1012584eb404b5) (ReplayFast.packedGroup 2 0xea1042f821842d1200e3068085a6c1d2a08b3033e843cc14ea089b0b47818540c020f55096c8254205bf08b304ab82c84167a002902258114415360a93041d850bc1d42085f043085a2401c60d010b4d83a540cfa10f3053a8226c2d1e08ff027e861ec17fa046704688471c00aa018103c5840b40dba0b6f0a1d842cc0d4a06e9016f80ca40c2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10f30002822cc12ae0b21059e800a41536067d044d85a3c09fa187b05fe8060408ce08d108e381e2c205a0055036e82dbc287606a50194840ec102218848194c20ec285e) (ReplayFast.packedGroup 0 0x6530ca30491406061d42085f041d821842d1200e3068080b7c01b2))))
def a5 : List (Nat × Nat) := [(20,0x7c83301920a6043813006e028), (42,0x1980a9052813004a005), (113,0x3e41980c904c821c098028), (188,0xcc06002000fe07d02600dc06a029), (192,0x1f20cc06482d410e080038013006e028), (244,0x1648afa0e806c031c1700a9044021c050018), (251,0x6c02e01620a704c822010e018), (263,0x1d00d805c02a4148099044021c050018), (290,0x14006002000fa04101a80c0052020), (293,0x7c83d01e40e807303601ac0b805b01e00ae037), (301,0x3e41980c90608298098028), (302,0x7c83a01b00cc06082d41520a503c01c40da04c), (304,0x1648afa0f90648304128018), (305,0x3981820b10538218052026), (313,0x1f20d806b833018c096030817c09e04c), (320,0x11804c016006e02000c8034010005), (337,0x1c009804001840bc05802800dc06002000c8038010005), (338,0x6883301920c0054826010e08002600dc05e020), (358,0x7c83a01a20cc05b821c098028), (361,0x4001fe0fd07c83b01d40e607202f014407c), (367,0x1f20cc064821c10007002600dc068028), (368,0xf405e02e016a0b204c02100b004401c00d004802000c8030010005), (369,0x7e83e41d00e106482e016a078), (383,0x7c83301920b50530204098028), (395,0x3a01c80d806a03401980c90630288124084), (397,0x7f83f41d00e406c035c1a00cc064821c0c004c), (404,0x140066030010004c01c00d405a020), (407,0x3fc1fa0fb07c83dc1c80a2), (414,0x10007f83dc1c20df06e03601a00af05302380c002e), (418,0x4c01600aa04901b80b404802000c8050010005), (427,0x1f20d906603240c004c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x451022982a6c1d42085f041d85a2401c60d01053a816242df20557007681cac17ee072d07e181b9c0dee08ff08718256c000a01810383825740756148304ab406061d42085f041d821842d120d01047f803641246142f0b4d83a5412a60e4b010e80d2418c60c0b0b2b8146c2c3d00ed82ab81e4c1d42085f041d821842d120d01044d803b406a208210b908255c205a06dd05b7842cc0dce073703818520412ba013d0c534026600a608b300148111c11d2044b02288114c1536083b0a1783a8410be08610b448038c1a02169b033e8226c2d1e00e100998647c0b1216f902ab8026412ae0b2103c681b740dbe0b6f085980604079a035101da858cc12aa18a704ae818f4297d01818373852ec1d4a073504a985234314d0099844d822cc0cfa0029054d8218400a6191f0b7c8155c2d1e05890223823a402660ea1042f820ec2d1200e30680803840896045301e880f2c077203c304aa8257412b6031b0b0781c2c314d00538459800a4088e08e9054d83a8410be083b043085a2401c60d01074a819f421e60997044d85a3c00a60181047f813f40132092301528038404d6014d0151816242df218cb016f81bd4315602a90c6e4026621e6089b043085a3c11660181047f861ec238e005300148111c08a60a9b041d850bc1d42085f0b448038c1a02169b074a819f414ea183f002a8060c01320601015182544000e12d9068c402660616005304598060411fe04fd058f83a8410be083b043085a2401c60d01074a850bc2d36002902298111c21e6089b0b47861ec238e018300e6819f4307e0431002a81144152e0a9b0549829d40b120f3f0b7c847f4057e022d004c809761a3215da804cc19f4113608610b4783a8410be083b0b44834041d2a142f0b4d8471c03060589015f810c400aa04fd047483b9c000e0009004c80a3c1a8609d9015b8253a013306f5033e8226c10c2168f07508217c10761689068083a54285e169b00c18162409fa08e9004c8320c12ba07750c3881cdc01da07070c65402660cfa089b043085a3c0b1202bf0218813f41076142f07508217c2d120d010b4d83a5413b2094f015b80a4c062a00990154803b4104a160d0c65831542942095c804cc234409fa067d07738097417ee009903c580296014a0302815fc13f40cfa0861015f40c2e00a608b300c0823fc09fa0b1f07508217c107608610b448038c1a020e950a1785a6c005204530223843cc1136168f0c3d8471c030601cd033e860fc0862005504748114415360a93053a83b9c0166029506a582764129e02a302c483cfc2df217830691847f4001202b7015fc25542e06078f040c82fda056f06f5015b8208c0f1e0bf6815bc3fb42bae1563062f816d40b5e05cd05bb82d2c216613d905c18207c0e5d02a3841d850bc2d360e950300862c404e7000704a8407361166067d051e828fc06ae142080c1c23a41dce0ad304fe82cbc129e09d906a580c32030300530459800a4088e08e902258114c152e0a9b0549820ec285e0ea1042f821842d1200e3068085a6c1d2a067d08798265c1dce0005006c8060403060ad304fe82cf4165e0b3b0c4880a94129e09d9016d8394412a602730151808b40462030d00e680c2c037e030101818296427f60a4d015f80ada061b08e904ec831ec1906165700998504412b901838071800a415260a9b04598114c0896044704748014c1d42085f041d821842d120d01087980014030200d90228850bc2d360e95033e829d41136168f02c483cfc2df202df02ab8060c104a0b21040780d2c061a014d0059809ac0a06183f03c5801540e5a0d190a45827741906095c8186c226c10c2168f0459819f41d42085f041d85a2401c60d01074a850bc2d3610f300028036400520a93054d8114c0896044704748014c030216f9079f816240306080f01a58209405be05570c65800f4045a095501ac864f40f12026b009e862a402a61481063d81a1c129e06ab097b4060e113608610b47843cc01c608b3033e800a4088e08e907508217c1076168906808036415360a9302298112c00a6000500c0816242df202df051e83cfc285e169b074a83b9c069e18cb001e8060c0466022d01ac8248c04d614ef009980c3412ba11450c928253a06b3095507508217c107608610b44834040cfa05030b8181e3c161e18ab02e185e42069f0a3d07508217c107608610b448340401b210f30002822cc088e08e9022982a6c285e169b074a829d4029a00b3014780c1c04d605030c1f82c7c00aa0d1904e682774238e0e55064185844161e0b0705808257412aa022d0aeb8317c069e095b0378814642dd1034f83ba820ec285e0ea1042f821842d120d010b4d83a541dce0c8f06058146c023a03710b0f80c0c0a5a02db016e85a1c129d026b8773809aa05bf0ea1042f820ec10c21689068083a5411660ee70a1782544319a186900a6860fc04d70c710491406061d42085f041d821842d120d01006c850bc2d360e9507738226c126a0899030a817cc0c1206010c588254c1c96095504a88034c051e03070728828fc1f7a104f04a78485c050e151f04ae82cbc243e1563080e809ac19b605af05bb83594131a02dd035a834240606103d09ec8298c27f10053801482a6c1526083b0a1783a8410be08610b448038c1a02169b074a822cc0cfa10f3053a8226c2d1e0957059e80b7c000a00d900c0818540be606090300862c412a6095504a880a3c1ca212d90c868092412b618bd04688471c00a60f5480c0c06041d42085f041d821842d1200e3068080b7c01b210f30002822cc12ae0b21059e800a4088e08e902258114408a60a9b0a1785a6c1d2a067d044d85a3c20760f3f0b7c80d2c317a095b01ac8140c307e078b07c7842d40dba147f0a418121c0dce072b039b820642902070301a78587c17b618a681acc3a8410be083b043085a241a0200d900028255c285e169b074a83b9c11360923077e80474029a0cc10c6585e0c0466022d04a8825540f12166281a5c22cc21e60a75044d8234400a6112b07a0860fc0651) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3cb01dc81cd412ba070b03838629a01db083b0a1783a8410be08610b44834042d360e95056982cf4165e18910c8f8255c129e0223049180c34016615da804cc014c1166067d004c8248c0a060793007682cf43122095701e480f041f86095a8076c43cc1166067d044d821842d1e00990491860fc00aa005303c982c7c0a0600290223823a40896) (ReplayFast.packedGroup 1 0xc0c2d74307e0923009983bf412b6078300c08610c12ad018187508217c107608610b448340401c2))))
def a6 : List (Nat × Nat) := [(41,0x7c8330192087040013006e028), (76,0xf906c03541980c9043813006e028), (82,0x2e00f004001c40d805001800bc05600f), (118,0xf906883301920ae054826010205502600dc04c014), (192,0xa003e41d80e807283601980c906282d81520a404c022010204c02480dc06002f0140098040019), (302,0x4c02100b004401b809004001900a0030010005), (313,0x1a80cc026006402a005), (337,0x11807c83641980c902600dc032005), (390,0x9703e41980c105702a4140071027813006e026)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8390b44835cc1e460ba502fb8393c06a20a2307928106c189e03f505428244401b6035901b8c201c27310359841c82e94132a17e10b50822c40556136081a5c0d240e1a0b6502fb81dfc0e6e057702b7815f416d20b4f01a58217410b608390467824fc174a0f2306b985a240d2212f7055480d4416720f25020d824f407de05d702e982a142db6122b03a081d24182a16e481a5c0d2406b2069101a58231a06b3070d05b2817dc0efe07370b2684ee40aee0b6d02b7815f40afe0b6905a782d4c1c9e02a901a880d642fb612f70b62859f415960b39020e8106c07de05d702e982a142456074103a485b94182a082709ea40d660bee084d05ec8234c2d8a159d04d88274c203e041d062780fd41a7e08c9003080c6c11490351856882b4c0dc5034b838682d940bee077f039b81bc42c9a032d09dc815dc0ade057d02bf82d3c16a6068f034881cfc0e8a10ef0984821342b5608d505ec8234c2d8a01570ace84154136201b3014d80d2c2efa024708c48005413ce041f0a0b8175c2f3608de81a4c1c3416ca05f703bf81cdc0de2164d019684ee40ade057f05b481fcc1c9e069103a280d242b5608d504638233c21de000b04dd85df406970cf1059f8396206930b6502fb81c342c9a0b6903bf81fcc1c9e07f1034881a3c0e6e06f1019684ee40aee0b6d02b7815f40afe0b5301a4826e4020e034b01a880d8c0566035908c58061c12be090100ca80dae001617a481b1c287c11fa0941049e8012c0016139281acc1efc1372010503f984ee40bee0a3301598061c031e0c9101ac81dfc06ae0e4f0aca81a3c13a61823047f40d660fbe0a0f0082806642632018f03df826e4144213c909a984eec214e14f5048e823d4076a03f50c468262206af077f01aac1bcc0e6d035183df826e40fbe0105050784ee42cfa0ba5060082b6415ba0a3301598061c0332018f098c840c419220d7903d18308410a5034b83df8041c13720a1f03e7815dc16da056f02be82da416ca07e1038682d3c169a13b902fb80d2c12420925051980acc030e029b00c7832442ee208fb05ee81efc020e13b902fb82654153e100f0a868388c121e03db09ce80fd4311a018104fc84cf4069f0933095083f1a069707f303c5840b40a0a0fbb072782ce40e6e07f103a381a92069307f1034881a3c0efe031b05d48458c26a2122501a4822b40a0a0fbb03a381cda069308b3045a828c4139608490425850b41a2608b109dc8283c0fbe0a210bab86174116e0355037885f140e6e0323827f822a20637107d028382eba0617089504c580c2c15c6124a8185c224c112a0d07067d8336c119a110904c7833f42a6502ff850d847da03d7012502938047c118d01e780f3807ac050902df8952828ec239902dd868085a6c020a14ea8166c040405560078815fc206c27b102b783fe83d82054b0861041d8217c2d12089b075082b5c2db20ecd0c3040a8e161e0e328149c382c15ae0b030b3d409b6058a06a104ad408c6046602310861409ae1dce0923000c8051a04b70b170338810c428bd02238b4e801e4214e17490b508350c2a3101f184ae821841076085f0b4483a842b5e0d01074a822cc1dce142f04aa828fc079201f1051b80a1c129e026d08b5407c6020e169d014780a442ca6151b0b504075e0cee0b3d02f9820940b1101cd84fc8283c083501818586818340849014d83f782ec201db093d051d857620167099d004cc268403e100558a8e8340200a702490191807c2007f0a330c32400a621e6089b043085a3c10be083b0b4483b9c285e0ea104598038c0cfa0d01074a85a6c005209130225813c4059a025b023485b4408d60baf049182b04163208e9002a8255c2e4a08d108e38254c00a6009904a8802cc275a021d001f80534051e0d4304ec8253c0ad616f907a080bfc0dea00ed04ae81c2430e20737008284c640ed6095a8076c248c1d2a0cb9065586534020a01230076402ce00a610f30459800a41226044b044d821842d1e067d0278811ac00aa0469058c80b340b120587054c83d0405fe00b2801fc038c1166067d00148244c089602cd04308226c09e216d10474843cc2d1e046b002a82ebc12ae0469058c82344238e0ac10b928254c00a6009904a88096c1246083b0a1783a8410be1689068085a6c1d2a1827047f80bfc0dea00b3062c82a64007e05890082861c40e5e095d0266804e403020041009286102030308d1049183b9c02920151014c80254329a02c30076c60e412b500b380298226c10c200290489822cc0896067d0b47813c408d20ac10b928254c21e60b1908e382ebc12ae16d1047482b44059a083b0a1783a8410be16890071834042d360e95077384fc427c2094f09928643c13b202db0c4a828dc03ae100c804cc20ec285e0ea1042f821842d120d010b4d83a5421e60a75044d85a3c000e02170a6f83464008203fd09f88253c264a12908029c226c10c200290489822cc0896067d0b47813c408d20ac10b928254c21e60b1908e382ebc12ae046b002a85b4411d2025b049180b341076142f07508217c2d1200e3068085a6c1d2a0a75030a818240c02095504a885c7407a2000709468253c27e2056b062c84b641a3200408014c20ec285e0ea1042f821842d1200e3068085a6c1166067d0879829d41136168f0773800a415260a9b022981144088e044b04748014c0132061502f9818240c0202a304a98392c12aa095100a6802cc01a601f50003803b425b2018104918140c307e0b1f03c9801541a3209cd04ee8471c2b321611047f8060c12b60f930c5e8595c30fe03b7063d80b7412ba094f073085bd2030702490716406061076142f07508217c10c21689068085a6c1d2a089b0070804cc324603d101e280f3407ae0c6304ae8255c12b60349059082e7c21de06830baa8584c0e6608ff02818627a013300530459800a4088e08e902258114c1536083b0a1783a8410be08610b448038c1a02169b074a819f421e60a75044d85a3c1dce009904a88001c01da05890b7c85e0c23fa186900a682d6c0301) (ReplayFast.packedGroup 3 0x2b306db84d64031e038b84f18061a06f3077f04fc82b3415a20ad3058682c2c06a211db05ce83cd40d1e167d0be980de4124a095f04a78240412c6157301c540de6144613b901bc8565411fe09b104e58617206f313b901bc803dc063612a281bcc2654144603790a8b844e4201e151501c5c055c079a125e81bcc26c4203e185d00cc8272c1246095501e68328a06ef077f09dc820e4127e0ba50bf0823f4128209950b508274c06ee068f049e828c406f209f9056882b4c161a0b0b05ce825141242024701e4855cc24a10379842e8216c1072168906b983c8c174a05f707928106c189e03f505428244401b6037901c4c2c842d090379841c82e94132a17e10b50822c42b26124481bbc217410b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b9045981a3c16720e5f02d08393c07ab082709eb40f3e143e02b309b040ee6116e177d01cc40e860d1e111081ccc526c117500db84808568c122a00db04d8822d4143e) (ReplayFast.packedGroup 0 0xee62772))))
def a7 : List (Nat × Nat) := [(20,0x1f20cc064821c098028), (31,0xa401a00ae04f0248110032008), (41,0x15407a83500fa06102c0154088014), (42,0xb2457d08c02600f206102a80a4010005), (76,0x15406a01d00b805802a8094028005), (89,0xaa03500e805c02c015404a005), (109,0x67032016c0b4054027813808604281e40b004e024811805a016), (118,0x14806603200d006102a8130010005), (166,0x7c838417009904b02200f2061), (192,0x3e41c20b804c8258128088), (193,0x15406a01f40c205802a811006a019), (230,0x36017009904a0220082021), (235,0x7c83c41ae0c906302200f2071), (243,0x160070035410006102a8140040015), (245,0xfd05e82b008203d), (248,0x2000f607883801980be05402600fc07903881a00ae04c), (273,0x15a02500a804c01a00b005001c00c005e029010006401c00a), (280,0x1fc0f807803040f206802c8140080019), (301,0x3c41ca0b705a82bc152088), (309,0x66030010004c01f00e0052020), (310,0x1da0cc05681c40da04c), (329,0x1c20da06802e81600ad0490238118088), (337,0x38419e0c10580238118088), (338,0x11806803301820b004702301100790260104028008), (347,0xf906082c01520a605202200f2041), (351,0x7883a81b40cc06583040e2041), (358,0x12805401e40e204101800a4048008), (366,0x1648afa56808c02600f20550208080014005), (367,0x7403541980c9044021c0c2051), (383,0x9702b80dc04101b80bc05200e), (389,0x59306d02b013c02c), (397,0x1f20f10548298132028), (401,0x1f20b90540264068028), (420,0x1fa0f9078839c1ae0c705c02d0132019), (421,0x1fa0f9078839c1ae0c705c02d013202c), (423,0x2c00fe07003000f206102c013c080020), (424,0x2000f107703b01d00a1), (426,0x8003f41f20f607403601700b5), (427,0x7e83e41ec0f107403601700b5), (428,0x6402a010c079038813c09004601c00dc060016), (433,0xd406603201680ac03a01b009004101c00b4052019), (437,0x13405a01d00aa04101a80b4052019), (440,0x7c83c41520a404c82200f2071), (443,0x7e83e41e20ee074035c1a80ce06402e01680a6051026410c079024011805a018), (444,0x7e83e41e20ee07403601a80ce06402e01680a6051028413208603c812405a018), (452,0x7883a01700a90530290144092), (453,0xa403200d0058024811801e008), (460,0x7c83c41bc0d705402640c0028), (464,0x4001fa0f107703a019a0b0), (476,0x4001fa0f907883b81d40e806f035c1a80ce064031015009904601e40e804902300a0028008), (487,0x5402180f204f024811807003701680a402c007), (490,0x7c83c41d40da067032c0f2071)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x473002c82c1416160abf04fc815dc0afa057f05b482d3416a20b53051d808b4044211db0b3e810a415120a85020f848c407f205d30132850a4274e023d03808253c120215a5048a84d7401e213a10b6180cee235e08ea8132c4f2426a61947048e408f60afa0b530b3e8265406fa029900a88287c161a0ad30568827e40afe0b6905b282d3416a205f70091850a4274e0701001984d740b9e16c3012a8280c0512037309a2809c404ca10930bc284844123209d304e3801841aa1023b85b282b3415a20b6d0234811cc15fe0b0b0586827e40aee056f02be82d3416a20b53042e820e4127e0ba50bf0823f41242094504a58265408520a89054285a842d3a00f10512828d407ae032501228233c13a60cc508b9847a40e02029904e3824f403ce135d0b618280c02660039020f84fdc0bb2023d011d404ce128a0a35014280a1c048602710a2d4020616ca0acd056882db408d20473002c82c1415fe0b0b058682b4c157e09f9006d815dc0ade057d02bf82da4169e0b4d05a9817dc277207bf08ed859f4132a042905428564c083e123101fc804cc01d2008109c48201c0dbe06e101af820140d4a033b04908233c2a7e094d051084d52067700e9057f82c2c161a0ad1055f827e406f2019900cb8063c30420f0d019d8381425a2178d046240de6056613b90c7f80aae274601868099c2474122208f9048782324122e03bf0510809140332189a806dc15dc16da056f02be815fc16d20b65038682d4c0bee164d006d80aac1546013303df8476c2cfa09950ac980fbc13f20abf056882c3416160aff0582811cc0852005905428107c246203f9004082444123208f90487823242b6a03cb00cc85c52010309950ac984ee401d20417015980f3c0332018f078680de400c2008104f0834fa082f159304a3824fc11fa09210467854fc13a603cb0ca385c5207df05f7055181efc23b6167d04ca84ee408360c4f05c982a142d0a0c3504fd82c641626035301f78251c127e09210473854fc2fa602db06d78620a07df09950ac980acc079e018f01f785eb42b3a0fbf0aca40fbe00c20d3f01f6c274c13a208ea81a9c238c122209150bd58017413a202b30a9a404ce05560aa3006d82d940bee070d0b26815dc16da056f02be815fc16d20b4d0234811ac15a20b1f058c830f4150a1141021284e5407f205d7009982444123208f9048782324137603ed0ada404ce132a0b13058c82c7c0266153f0bd685674228e15950807826ec2b6a0a0f00cc8627a02670b13058f80fbc06a6013301f8c239c055208f08099c26b41e6e09d10033834d41d2218b303ec804cc1ed6093281f7c26b4163e03ef04e88019c1a7e0d4101e78251c127e09210be980f2c224503ef858982c64163e08e705db823c411c208c501e780fb6141e03cb01a4c06642f6d02ab806d82d940bee070d0b2684ee40aee0b6d02b7815f40afe0b6901a484cfc055608bd083e822a4116a08b105d480aa426a2116308bb80664031a018f018780fb41ed2153500338229c07de0de70c338288c1f1217d7045240fbe0afa0ba908b18212c20fa0b6502fb81c342c9a13b905b482d3c169a08c303b584c740e6e115b037882b8c07b208b708a0848ec2dde08ba81f6c22f4157e0ad1058682c2c11760f89045684b941dd217a901acc50c4094902ab85b2817dc0e1a164d01a484cfc01b613b902bb82db40ade057d02bf82da416a6035904fc82afc15a20b0d058582bfc160a0f8901558445c137a11b900c380664031e0c6b06db80de417d603e1881384cd206f3151504ca8568c228e17ad08078569c079204a5091685b7a0557133f041c8251c127e0ba50bf0823f4128a09210155826542d42169d0ad380f34256e10ed082c8253411ce08cf01bbc053c00c5035985b2817dc0e1a164d01a484cfc01b6057702b7815f40afe0377041c8251c127e0ba50bf0835cc144e09950b5083da406b1037785b2817dc0e1a164d01a484cfc01b613b902bb815bc0afa057f05a98445c137a03770b3e84cbc23be11e3060182fac15d20ae1057582b9c030e0a2708c28063c2de1037784de8036c16ca05f7038685934222e0349099f815dc16da056f02bf82654153e037901e78063c3126037681e7c4ee42b6a17850b378259206ef0b6505b68036c153e037904de817dc0e1a164d088b80d24267e057702b782d34031e0c6b06db85c2c2b2a17ad00258567415520b1101bb8569426460f63031880f6407731547078d40de6144e0a1f0b3c83e241c6e08d881bbc26f406920b6502fb81c342c9a133f006d8445c031e0c6b0187829dc0afa0b5306db85c2c228e15950bd68012c1cda159d0b6f82aa41ebe076b0c2f84c7406ee073681a4c036c16ca05f70386859342772057705b6815bc0afa0b53007b804042cfa099501a482444123208ab047c824542f56111705138564c203e018f018783244312612010736823241622091f055483d7c0ed6185f039b85b0c263a03778b3d85b942ec1034982be82d4c0e1a0b6d0080859f42d8a05f705b28593401ee00db09dc815dc0ade057f05b482d4407ea04d7026c82ca4288e07d3040682ec4083e0d930ba881074150a0f8904fc82b4415fe0349045e8458c116a08b1045d822b40552101f01a5c06641dd1034987c4826542b26034905d58051c0332029901a58251c127e09450a82825340ed616bd08ac40d2e2e3211b900c340d26125a100f049282484125617d3015480f24267612350196c2394311a09328080c2b6c15ba04d9042a403de01ee0acd0b62841f4020e17da807bc03dc115208ab007d8364c254500f78083803dc020208fb06c9823e201b70b6502fb81c342c9a13b902bb82db40ade057d02bf82da4169e0b5303bf81cdc065a06f101a480d2c06ee03790bed85b142cfa041d020d8313c07de03f502eb82a1407b203df0543829fc071200db051980f84136203cf01dc84cfc268103e184ca856542752116300258287c2b2602b3061b85c2a079f0a3309dc826c4077202b301e78061c199208f881dcc1dfc0771) (ReplayFast.packedGroup 3 0x1afc265415120a85011680884064a0129080785ddc2462092704e980fe40ba6090f02e78035c00c202550696834ec1fae037301568424c1259023d85b282b3415a20b6d02348287c0bee00db004081c340e5a072f011d811cc16160b0d04fc815f4047a171505f58242c120a0a850091808b41b161231047c408f616ca0acd056882db408d205f7006d802040e1a072d0397808ec137a0473002c82c340aee057d02bf82d3416a20155011e825f412c6151505ff824140246142904e982a1401e200bf0380800e42ea6152f01fc8651c122d023d80a882d94159a0ad105b6811a4143e05f7006d802040e1a072d0397808ec137a))
def a8 : List (Nat × Nat) := [(64,0x1f20e706b831c1700b40548284132079), (109,0x7e83e41ce0d706382e0168099), (123,0x1b00d705c02d01500a204c81e4072036), (128,0xf605c0298126036), (153,0x160070032014409e04001f40b004f02400e804001c), (285,0x2020fc07a839c1b00d706382e01680a905082640f0048), (286,0xf9073835c18e0b805a02a4142099040016408202d), (306,0x5041f80ce05b021810a07c02300a402c008), (341,0x2900e006703200d006002c012408c008), (406,0x1f20c005c02dc14c09603f010006c02e), (413,0x7703381760b0053023809c02e), (420,0xa4830010007902080d405a020), (421,0xa483000f206102080f8070030), (425,0x67032016c0ae04302140f205802300d8052016), (428,0x7702c015e0a6047010407e02e), (431,0xfc07a83b81d00d806b834018e0c005c02c01520a504c822010c08504001f40c2059027812408c04001a80b4052008), (443,0x12907f83b815e0ad053023810004101c00c005c020), (444,0x2900e006703201320790248118052008), (476,0x1c80d40660320148094046022010a049), (487,0x5201e00ce06402640f20680248118010004), (496,0x128054028813c09c04302100f206801a80c0052006), (502,0x6702b801e007), (504,0x1e00c805701e40d202e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37056682b1c13f2057702b7815f40afe0b4d05a8825f412c6151505ff82514120a134b0122850a4146609af00788053c03320cc50380800cc055a189309c384eba006703dd01be80744120a097d008e84d2c12c609790ae581b8412fe0de500cf800cc205e02a78a3e84252033f019f09d9409560796072d0040806e6079a03bf04be40206125603c90a614016616160b0d04fc8036c0aee056f02be8016401020925049082f7412620a3304ca8403c0372153d082a80a6c2aee0c1d04938157c124501b9858580204112e0b05057f82d4c10b20837042b85a24276e0cd7066c815bc124209bd02bb82494146600db0498815f417ba0059001b82c3415a60ad1056382afc13f20b6d02bf82da416ca070d05a782d3416a205f700dc80a7c053618ff00c381cbc055a1429049681c042b9606e108ba824cc28fa100b023c8090e095208e480dcc2654201e09bd0492828cc10b20837042b85a2411f61577014280a1c183a0fc704938090c04a602550491824cc07ba1175095a82e8c0b4605cf09ae851f42886099109eb8174c0d46069500dc85dfc1e3a02ad0148c289c2c690081802c82bfc16160b0d04fc8036c0aee056f02be82d4c0bee0a25004082174127e0ba5047e8252c146a0245014c80a14183a02490129824f41282013301ee8157c140600c389ae85b0a01030059058582c34159a09f9006d815dc0ade057d02bf82d940e1a0b4d05a882d4c0bee0a3b00408030c12020beb048585654054e0a870544854f4212a105507be823fa01870a3b04de8289401e200c30122806640532018b0abb830742a7a0bed02b082fba01870a3b06bc821cc127608a304388210419de096909e4854f42d121025082a826440332029b006140206137a0a25002c800dc161609f9006d815dc16da056f02be815fc16ca070d05a682d440bee0081015380a44029e018f0122863fc12e20265039740a9e137a0b0d04fc8242c12061577014d80a9a052309bd051282c2c13f20b4d05a880a44048a01990153c63fc2b76072e8148c03c4137a0a25058582c34159a0ac704fc835e427920971013281cbc056603790c4984164214e0199078d8247411ea0147020183dda04cb0b4d05a8808f6064e07008040c0164147609bd0512800dc16160b0d056982b44158e0abf04fc8036c0aee0b6d02be82da416ca0b4d05a9802041af20873049d8228c10e208410677825a4121613c908ba85a24204a00f10a21851f41322023d003f8325c00ba0983075f823d2047b014f01488030e028a15ad014382fa422fd008184de80164006e0b0b058682b34158e09f902bb82db40ade057d02bf82da416ca070d05a682d4c0bee00c301ee845d428fa043d00ce802042852072f01bc8063c2061019d807f851ec02d303f5020f4030e14760a250b3e82fac15b20adf00618091201030a3b04de8289416160b0d056982b1c13f203dd08ba851f4087a00810480805a4033a0187011dc063c3125019d84fc82c2c144a01470a1882b4c15a20abf015980ab41e1215cb037084dcc08f204ac80b4c26f4144a014f014c8624c2062192707848572c12190081821e82654147609bd051280474048a014f00aa80664053211290c49801fc192e0f07005f8449c03161577014283074054e0a2f01298095432a6140102cf840bc02d20cb702458259427ee09a506b083e9a00b30037058582c34158e09f9006d815dc0ade057d02bf82da416ca070d05a682d440bee097d04b18545417fe0945048284cf426960a3304d7803c4023a0a2500a28066403a20cc500c380de4031602ad0397854f412f214290ae581c0412fe117506f2851f4033a102f04aa400de16160b0d056882b3413f200db02bb82db40ade057d02bf82d940e1a0b4d05a8817dc08e60469004081cb40e5e023b04de80f2c047a0417050f810c4132a0a8905428016412fa09630a8a82414267a134b0a14828cc01e2171508f4843ec198a070100cc8271c030e018b003880a9c03de14010695805a4006e13f6802cc2db4159a0ad105b2811cc0bee057d02348105c08620a85054482654047a00db058682c2c0e1a0081039680f2c0e5e023b04de827e40aee056f02bf82d3c169a0b51002c8107c246203f902e980c9404ca14790a148118c0e0102658485809942e290463851d831cc01870299006140c96147609bd05a682d44124a08fb04988403c121e09d30192801840e020d390061c55dc050a025502e74016614760acd0568811cc150a0a8904ca811a4143e09bd002c82c2c161a09f9020481ef40e0207b10231820dc10ae0925047d824c4201e09d3007a804a4092e0021003083a742eca0d3f069e859ac1aa2028501438062c018602a704e38090c04e21401005c8358a092f090f026b813640f4e046b85948511a08c70a3b04de82c2c15a20acd04fc803fc08c6090b09e484d4c2e2a11e90ca480664006e091d00c3861241a550463807f81ec414760b0b058682b4c158e09f90aa5831cc32a6029909ae80a1404aa045d82d1811460f5a13d68218c0164169a0b530b3e84f940f4a11da820bc08f401b60b0d058582d940bee070d004081cb40796072f011d82b3415a20b6d0234811cc15fe0ac704fc815dc0ade057d02bf82d4c07de0a3b020b859f417d60bdd06bc82bac23b600f1008e828940f660145089880a640f6a10fd03294105e147609bd002c8265408520a89046e8231c2b3a083304698232c285200f1008e8274c144a014500aa8066405320cc5005f8061c03161577060e8281c054e1934811ec036c161a0b0b05b2817dc0e1a0081039680f2c159a0ad105b6811a40e5e023b04de811cc13f2057702be815fc16a6023d01f7808b423b6167d021482a1411ba08c70ace8234c083e123104e980fe4119200610465803c4023a0d2b060d40fbe1c4a0bfe81e5c1e3406be03d701e3825f206bf092b01e9824b2047b0b65056682b4416da046902fb8036c0102070d039681cbc047609bd023982c2c161a0ad302bb815f40afe0b69011e8249417ba092b047d80d7c1261) (ReplayFast.packedGroup 3 0x7930b0d058582da401b60ad105698095400b213c10397800dc159a0ac704fc815dc0ade057d02bf82d3416a20b53038080f24079a090081e4c5f4c144a0417007880f241af2094b09e484d4c045a02ad0ba980fe407ea1359048e4105e136a159281e6c28940bee08fd05f585654045a02ad01ee8274c2ea6019d01fc80fd426b208f881e4c28940bee00f1008e80914029e015500cc80df42252005105d285f84132a03dd0b5080c94127a10950a21802fc00fe0039003085d4c07ea09108192c09341b710051811680ab4192e11db00c480144270e167c8019c28940bee0b65038682c3416160b69006d82b4415a60255002c84f040e5e))
def a9 : List (Nat × Nat) := [(25,0x3e41ce0d706382e01680a104c8180082029), (27,0xf9073835c18e0b805a02a4142099), (40,0x29012806c03541900b8054028813208c04402180e206102c814009204601c00d4052008), (44,0x3e41ce0d706382e01680a104c82000b0029), (64,0x2000ee07403801a00c005802040f2040), (97,0x3601ae0d506683101740a104c8250124054), (180,0x6c035c1700b704c8250110018), (206,0x3601ae0b805a02a01320940440104072029), (207,0x2f80fc07682000fa074026812c07800d), (220,0xfc07002040f2041), (285,0x149054029410a06801c00c0052008), (286,0x7e03d41e40e406a02d00aa035), (289,0x7703001600aa053023808002e), (298,0x7e03e41ec0ee07403801b00d006002e0160081), (306,0x3f01ea0e706a02d00aa035), (328,0x3c015007103701b00d00500148098048008), (339,0x1c80d506682d01580a804a022010a029), (402,0x17c07e02000fa074038818409a03c), (431,0x2020f00700300102040), (484,0x7c83d81d00e706c035c18e0b805a02841320740388184082029), (485,0x2020fc07c8380180081), (503,0x1c00a905282180c002c), (523,0x320052009), (552,0x75036819c0cb0548264052019), (558,0xea06e03681a00ce06683101520990460130052019), (565,0xf205f82d0166032)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67d02258113c09a204cf04a38300c2d1600150755806042a7a08890311817f40c4a09750323c008c043a15308311c251c2a7a08f1050b83c74132215ab04fd8286c125a17bd048381e3c161e09f704f7825b42a8e0f7907ba81864030a120700fc8060c1d11001586018251c11e20a1b0496827ec0f1e0b0f02a7814c4142e0f1d04c8856ac1d8a0517043585a44182e17bd0483836fc13060ff30b41827bc0c46096d0190800541ef213dd0ac68183412ae063f87ba82cdc0c3217b88318c5ad40cc106238434821ac113a093707f983c74132210c10689820f42d160c0304a3823c41436092d050b856ac13f60ec5028b81e3c13ee09e104f780f740bfa088903128188c12e90625853a829dc13ee09e104fd827bc0c62088908a3823c4143606250496418c614ea0a7704fb8278413f609ef0514828742e56087d0bd681896161e054f0b488380c0c47002300b8834fc2f1106158453828741179060b851385c6a0c0b173f0a598590a0c030b0f07298386c2c5a0c6908c582404120e063f0617417ee2c82090882f9c2844193905ed834f81a7417f105e984d680084297200428085c179c0b0e0601007e82424020e010b0233822a201fb00fd007d837d20bcf08fd0079803f401ea0e6904904176610f6088d0094821fa0baf0fd90494817a4290205cf02db81756153205de82e7c17a4297d05c9856982b440efe05c7833b81b8a0b8b044503fd83cc20b870ad3056882afc0e4a072703368198c202214a70416820a40ea205c185a18363a076703b305eb40c4e0d1616068184c26d40626030902dfc02cc00f1030f84da85354061e10a2827dc2c6409f605bb8213811ca0a0f0507033e85afa0b6b050705d0416c61e26092480ddc06ec1e2505af83c081dac1256104f0499416861fc6092082cdc108c186600130493416560d5606e102c2c2dcc0b65057f8376857920afb00070ab7415e60fca15d682bbc289c143e14c90465415ce135e03070184852aa06bb092b0508848ba063b05cb049340b2e058e02cb05d140896063a0225060980d720adf092704878372c11f50569859e857ca0acf08f50a788229a071b06c7035a80fc206b7035b01c68157e0ece11f302adc557425ad0557838e843e20a97055f0b6b8479c150a138a829cc09f42769052d823d84aac058e14e28281c28fc1b0617d2827fc10cc0cea04668272c4bac09c709cd02cd84b5205df192704a240bb61666077106074054e259208b08058c0bb42c11008d80a9802c40156008d01778331209ab02d7009c82f2c197104cd83788523a099709950a508589c0d960b77059685efa09930a2508178233c009a09c30819854dc096f0b1704734118e02ee048a820fc2afc1e3204248201c25140c0a05f704a080fe62fa2094281e4c03fc141e08fd0002847a2078f03af01e380f0c077e03c504a68251c1292094505908141c0cf20b0d0623856440c1a075b039640b0e16420ab5047381aec04e30447025440956181a08fc8129c28a4119e11bb01618067602460dce80a7c2b6c2e8500db87bf828a400730789036f400de1176077308cd400ce01b6057702b7815f40afe0b6905b281c340bee09f9056682b4415a60b0d0585800dc04aa00330460822a4285a08310424822d41162084b05d4822ec2aca08ad008e8344c132a169f001c8230c029e019d0116803cc03a2014500cc80a642122018b0781855dc1fda15d7060e854f4149e08b70a008290404e2025305cc8358c06fb0a030b61407461efe0a290622406761162083104248212c285a0d130b4f85594117608a9046085d4c083e08b70542855dc04420265014d842440e6e072f03b885c62029f00370019800e41186056f0458820c41092084b0a168344c2d3e057d05d48458c161608ad04548036c1182011d0586822ec0bee070d05b282da415a20ad3012a82b34157e09f905b6815fc07f203f50201822ac28f613a10453846bc094a16c30a1883ff40332029901be855dc116e014f0ada81cbc086203250459805560abe135c80a7c57cc202d003982b7800dc006608b10418821241096142d068985a7c0afa0ba908b1815dc26a20b0b0456822a401b608c1008e82c34117608b502fb81c3416ca0b69056882b4c04aa0aff056682afc13f20b6d02bf82d3416a2005900a780fe407ea00390455851ec27420135045383ff4094a01d103aa85e040dbe101680a7c4d44117608b1045a822a411821753020f822dc07be1577014c80a7c06421781080b822c4116e02210418821241096142d068985a7c115a08a9038081cbc2efa17b7083d40166116a08bb0137822b42bba00f3014c84bc41886005181ac8229a00730ba908b1822b407f203f50455851ec27420e050453400ce0bee070d05b282da401b60ad1056982c3416160255001b82b34158e09f902bb815bc0afa057f05a682d4416a6005909e081cbc082e04310380800cc124a092105ee824ac11f60931051a808b4132a03dd0bbb8403c07f203f504e98243c01ae00610bbd834fc1a76005107e9824b4119615cb037081a5412660feb0491400ce01b60b4d05a8817dc16ca070d058682c2c16d20ad105698095400b213c10397810c40e020037058282bfc159a0abf04fc815dc16da056f02be815fc16a6003301e4800e4120208fd05f58241c045a03dd0ae585d4c033a090d01fa84bc411f213770470400e6082e05f709e0803c400720c01049f8569412ca03dd01168572c083e096b01fc80fd4122a13a10702823aa00730a2502fb84f0401e20463012280a6402aa011d020b8053c0072022d07ea8251c119e15cb037081a54129a049787f5824f2029f0a3500e8817dc23b6167d0ba980fe407ea014f0bd58246413a615cb06958247c00ba1243023cc46bc264e04a480a7c0df4029e048b08a38572c0dc204790b6f4122e13a61946823cc03c425e20e050bcb823141fd217ac8231c35e41296096904c1808b42b96175304c480fd425e2091d09bb823d208631429037b8242c079b026504b840f26006605f705b281c340791) (ReplayFast.packedGroup 4 0x334c5eb413e609ef0312819962c86065f8011823ba002f0015050e8182c0c2a1149027883fcc10a216830b95828a413f60ec50bde823840a2e078f05878153c2d22064d090c819f411ce067f08a78133c09a2044f0bd6820d4109e16890bc3827dc13e609ef032983c94001a0f05000b80604295e062504774194e0bfa060d07c14193610a20835042785a2409e20ff30b4185e1c1a260b0f04fd859f42d1a15850225856240cfe067d02388239c090e04850325819341eb20f5b0476817f42ba1064d8427821442f0e0d13041a85a341fe6167d0b448183c2ba2017c8325c058402b606230474405f60c1e08e70427821442f0e0d13041a85a3413ee09ef04f483d5c1a4e017d0477840840e220633070f400560c160615027883fcc13f609ef04f483c7410d608f1000a826442d060a1b050b856ac125a0dbf0214810b4084e0f17058781e3c1d8a09830b3e8241c0a9e051b028b8121c090a15850b48819fc0cfa094703248192c12da0011019083d641d46022703078222423e217628325c251c113a0937027883fcc1e3a09910860821ac107a08690b44817f40c2e18570002854041eb60c69010e818cc12e9064980b08056c27620623859b8397a002b08f1050d824b413f6078f05878153c0a620a17078e826442b560ec5028b821ac2d220dbf04c1821a4113a093707f9843041a2606150b41820f413c20f3d0238819fc0cea))
def a10 : List (Nat × Nat) := [(10,0x3e41e00e105b82b80e0031), (11,0x3e41e00e105b82b8062015), (25,0x7c839c1ae0c705c02d0142099), (27,0x7f83e41ae0d005402640c0028), (28,0x7c83c41dc0e80708340160070), (40,0xee05802a014c08e02080fc05c028), (44,0x77038019c0c005802a014c08e04001fc09204601e00d4050019), (70,0x14105701c40d203e01800bc05a026012808001c008), (88,0x4b015807103781a406002f016809001e00c), (109,0xf907703a01c20d006002c0082031), (126,0x7c03a01600a404400e406a019), (133,0x3a01aa0d006202d01600a40440120072019), (167,0xb7051026412e084), (169,0x2500c805401200700300168098010005), (170,0x6d83601ae0d5066825010a054), (190,0x3e41c20db06402dc15c08704201a00b204401880b8048014), (206,0x12c05601f40d804101800b4048005), (221,0x6f036c19e0cd06302380de00f), (232,0xff07c83b81d00d006002c0082031), (274,0x2f013405a02000f206802a812407e03c01c00dc06a024), (297,0x12c06402b010807d0388120082024), (298,0x4d01900b403e815409003c01c00b4052019), (312,0x7702c015e0aa054823810e02e), (353,0x78833c1900aa054821c09002e), (357,0xdc068031018008c03881b408002d), (374,0x3fc1f20f1074033c160070), (375,0xb0038019007f02c013c090041), (388,0xb8835015007403401700b005501c00c0052005), (391,0x1e008003c81c40d005802b81540a004f02480bc052005), (393,0x7903c41de0ed075033c19a0a2), (398,0x7a03701b00c406002500a8040), (429,0x17808003fc1f40f806f02f810007903a016007e038), (430,0x2c00e006002000b00550280134080019), (446,0xda050826412403b), (454,0x3fc1de0cf06401e40d202e), (473,0x3e01c007f03c81a00c205802b8140070020), (483,0x32015209904081f4090041), (484,0x3201800b404001d009004101680a4032005), (486,0x3f01ea0e706a02d00f8035), (508,0x2c00e006b032010007f03e81840aa048), (513,0x2c00f9070036419009904001fc0fa048), (527,0x1b00d605c02d8132094049023c110016), (536,0x1f80f907a839c168075), (561,0x141043015c09e0370148058010007), (572,0x3f81dc0c005b02c015e0a604f023808202e), (581,0x141043013c08c0370148058010007), (587,0x5801c00cc06402000fe07d030813c090020), (603,0xf106402c409002e), (612,0x12c09403c41dc0e806803341900a803e81c009004101b80a4010005), (613,0x1f20f007783b01cc0d806b833c19a0c806302b812c08c0370158098005), (614,0x7e83e41b00d50668310128054), (618,0x6002b810007f0388104070030017809804000e), (625,0xed06e82b011a087), (626,0xf107683741a00af0560280110087), (637,0x3a016a0ad0548298132088), (639,0x7c83941700b0054822010a028), (641,0x8003fc1c20d806402800e2051), (643,0x1f20c905802bc15a0a90510264124028), (662,0x7802ac14a08003881a009a03001680a804800c), (668,0x3f81e008003f81d80e206802b813c082037), (677,0x1f80f807403701b00d506683001600a9051026011008503a0150070028), (683,0x7f83e01ee0f207302d80f2077), (685,0x1fe0f807b83980f2077), (687,0x10007f83e81f00de05f01f80f2077), (691,0x7e03a01700ae02080f405c028), (692,0x3fc1f20f1074032415e070), (695,0x11806a030016c0b404c015c080019), (697,0x5c41880a804c0230110085034016007003501800a4032007), (699,0x3f41d00e10600100062029), (700,0x160064826410006102e0140092019), (702,0x179042015409202400c8030010005), (703,0x7983601ae0d506202d4128054), (706,0x7703b41d60d0067831811c04e), (714,0x1e20eb074034019e0c605802380e004e), (717,0x1800b8050026412c088020006002a005), (720,0x7c83601a00c606002a4090040), (727,0x2c010107e83e418007102c015c080020), (728,0x6f036c19a0c6060023809c040), (730,0x7c83241600a90530264110028), (733,0x7402e016a0b005682a414c088), (735,0x2a812806a02a00e806802e01600aa03801800a4010005), (736,0x3b81ba0db068033c11c04e), (737,0x3f41f20f107703b01d20db0678288142079), (738,0x78833c17c0b705782a40e2029), (739,0x8003e41e20ee07603401920b0), (740,0x3f41f20f107703b01920a1), (743,0x3e41e60de06b835418c056), (746,0x7b03781b00d7069031c10e056), (747,0x1f20f307503901bc0d5060021c0ac040), (748,0x1f80b4056026007a018), (755,0x7403201680a40440120072019), (756,0x9802300e006e02f0100064028007), (758,0x7803b41ca06d), (761,0x8c02600c204901c0064028008), (765,0x7403841ae0c105b82d00f0034), (768,0x29c10007083701b00d706a8304168060024811806802f), (770,0xa804c01a00b004601c00d405202600c8058010007), (773,0x1f20f007082dc062029), (778,0xf005702a0062028), (785,0x3b01c20db066831011804c), (786,0x4001ec0f007083601ae0d506402e016e0ae04e026012c0850340124062026), (792,0x2000e106e03601a00cf05d0280138092), (799,0x4001c20db06c03341740b005702b414009e04e0248110085), (803,0x190086034015c092044013006401c007), (804,0x1e00ec070836c118084038012408a005), (805,0xec070836c15c08c024811405c005), (806,0x1f20e106d830417a0b705702b415208401a80c405c028), (809,0x3e41c20d905a02b805c015), (815,0x1ac0ae017006402e007), (818,0x4601ac0ae04c016006a02e0100064010007), (820,0x4602000f607803841b00d506402e016e0ae04e026012c085034016009203501880b804c019)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f046581b141ea9066d87a682164002a0789059f827ec28ea0227011680874124e1941049481c4407f60e030c9f859ec0cd204f104568287c143208cb0a30823920cd30fd904fd81cb40e62066d033c8198c0dce08ad08598289c143e0a19046583b5411c902b5842c83f6411060b0d0b628053c1f5500e1849080ad4002a119d050f8232c0d8a09f704f9827bc030a018d0070813cc09d204f5044183d4411f500e1800a82cfc143208e50513827ec0f120a1f046583b541fb210cb038282484056a119d036282f741e9a00bb034f819a40d3a0f5b00278038411f6014f0258856fc0fae04d88362c2cfc02c2015b00ae83b9c124e06c1831081a541bc1069f800a82cfc143208e50513827ec0f120a1f046583b541fb210cb049080ad4233a0859056285b14110600e1034e83d6c02c2015b00ae83b9c124e062109cd41a76000a00070004823ec124e06f50305c12c42b16044382218130201c309f704f9827bc0d3900bb800a81e24167e09f704f9827bc0bfa060d02f78183c0c12060b005d8038417ba092108ce8249c11060929054e80574000e069f045640386002a078902fe818340bde060f03048182c01760ff3059f827dc13f609f304f78289414360a29051081a840d4613eb09618463c116e087904588229c15160a8d076a80574000e1453046181b041aea0721086583d6c0962176b0070813620d830a25050d8229c0c1208b102f7822e41452060f03c482cfc13c209fb04f78036c22e206bd045a81afe200206ab80e9858520d4706790b41821441986084c8350c28a41436078904f0827ec13de068b033c8500c2d060e5b042e8214410ca08530433847fc22e206bd0acb821d410c601c7080041a2e14520a1b0512827dc13e609ef0345822a4231e08b7043c822c41aea00110079805742ed60f5a8305c27dc13e609ef027481ca409e2060b05128286c1452068a8305c27cc13de09e9047d82484233a09270441824a4115a0011002783a3c1c8d00bb83048183c0bde060d02fe800540f120b3f04fb827cc13de060b005d82f741242119d04938220c12520f4d00ae8001c0cfe069f85138287c143208cb0472840141266064d015a83d6c0d3b00730bb54193613ee09e104fd827a40dbe06dd0a6e845c40d7a0ee704928531403aa1000821dc19e4084f042701c4402ee1fe606090307817bc0c1a05fd000a81e24167e09f704fd827cc13de0a25050d828a40c9a0d75033c81c8c10960ba908c7822dc10f208b109618229c02ba0007076a82acc1eb610cb0705810ec2ed604b10604802ec097d064d85148286c144a0ff304fb827ec13e609ef036f81b7416de063f08c7822dc10f208b109618229c02ba00070772845c40d6610b3088785964020a1498831fc3a7c10a216d48305c27dc13e609ef0305835d405f6063f05128286c0d16064d075d41a2e1152118f045b821e4116208a700ae8004401e611710887852620c7f09f304f7827a417ba08fb049084674124e0883049483d3402ba0011075d858bc1159060b8305818fc17ba08fb08ce83d34009e067f85d7822b20c7f09f704f9827bc144a063f074f822a4231e08790458803cc2ed5063f850d827dc13de17a3047785e1c10a2083504278239c11da018d068985ae20c17060b05128286c0c7e066585d7819361d3e044b0602418fe231e08b7045483d641161060b847d824840d3e119c800ac182c002a063f0278819340d3a1307064983abc002e042d033f819f40d160f7f08ce823ec1242066502fe8183c0d3f0f590493419960d16063f0305813c40d3a00150649819f40cfe064d0983810b4002e0eaf033281a7a0d17060b000a81a740c7e064d000b813c4260e044504fd81a2a0d3f0ff307bf84674124e08fb0490819a4044e0f58834ec18fc09e20ff3000a82a842d060a9d0435828a42b9906658326800540c7e044502788182c13f61307000b819940d170b0f03c7838c40a5e1051050d828a408ee0c030341c2acc09550665831f800540c1604f1098381934085a001702138324c0cfa067f04fd83e8c088a09ef04f483dfc233a0bdd047d824841566066900028199416120e0b07ba82cc41dce092500ad8349c1eae003f0756824a20ccb063f02788182c13f60fa3000a81934002e0f7f033485c5c143a044505ee82acc194e0c93033e82484260e0427047d82164233a042d033f8168c0cc90669844182c34029e041c82d1c27ec000a021d07ac83d6c02c2015b0773818841eea0b37055782c340b46029309ef8461a0ccb0859049481c4407f613cf0701859ea0c9b001508b6838c4229a1716831fc00540c1608bd0514818961c6208ac800bc13c4249900158305827ec0c2a04f107f98005414520a1d0b95845242f0e0851041a8213c2f7a0b0f03c783b142d06168904708153c0a2e169103268453c243204d10267819f411ce0017030783c94044e021d04768380c11dd0017800b80054143a060b030a8452409e20ff3042885a0c2e560a2904fd83b142f7a08e1028b81e3c161e054f0b48819342432067d0473819fc229e04cf02688113c0a620c17041a8213c2d1217870332854f41d5606730792818941d7a08ed00ab818fc11d10625847385eb411c209f709ee819a40c4a018d0bc4823ba0ce705fd030684f720ccb0015050e8182c0c2a1149027883fcc10a216830b95828a413f60ec50bde823840a2e078f05878153c2d22064d090c819f411ce067f0bd6820d4109e16890bc3827dc13e609ef00c2806340ce6060d02f7819941a010673830581854002a1149027883fcc143a08510b4185cac145209fb076285ef411c2051703c782c3c0a9e16910326848640cfa09ef0473819fc13ee018500fc80634002e114f0267836fc11ea0835042785a242f0e0f250339823b406420e2d0ac68588411d10673800a8287410a20835042785a241452060b030a813c413f6172b03c782c3c0a9e0ff30b41845241d8a17bd04708145c2d22064d08a78133c2f0e0f25090c819f40cfe04d10227819a407ba01808334c19a411cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe1033b83f6410b2168f005d80ad417ba0f4d08ce81e24167e09f704f0827ec13e609ef033f8289c143e0a1909b68542c0aee184d0ae18232c11ca1005049481aec0d7a06b3049882dbc043e01070772824cc067209250a4180ea4219e14c7013e81a740e6e175f05df849cc170203fd02a08136a01c30bdd07a6821641fb20015049081a7c01c208ad0b41819fa01c30921034f802ec17ba02b50336846741fb2001503c482cfc13ee09fb04f7827a4144e0a1f050c80384119608e50ae081b7c0dba12410a6e851fc1dca06c501598041c0d660699049883b9c21660185061581a74031a14d10afd41a7e01760bdd015a819b4233a001504f9827bc13d204f30274813d409e208fb045680014143e) (ReplayFast.packedGroup 0 0x7fb0d19072340ce6002a))))
def a11 : List (Nat × Nat) := [(10,0xf9078038416e031), (11,0x7c82dc15e0ad054822010a028), (93,0x3e41c20d906002dc108031), (112,0x7c83841900c005b8210080031), (346,0x7c83841b00c005b8210080018), (412,0x7c83841800b805b8210080031), (510,0x98042015c088035014809004001900a0030010005), (531,0xf107402e016a0ad0548298144092), (541,0xf907882e016a0ad0548298144092), (545,0x7a02e016a0b20568294128034), (721,0x7083601aa0c805d02d015a09c0490238110084034015c0920350188090032005), (773,0xf407983541700b705a82b4128034), (786,0x3e41c20b705782a0080028), (799,0x7c83c41d00b805b82d41600a9051022005c028), (806,0x4001e20e8068030015e0ad03f81c00ae0550248110080031), (818,0xf907882e016e0a9044021005c028), (820,0x8003e41ec0f106c03541a00c005c01e0080031), (825,0x3e41c20d905a027012a014), (833,0x2f81600af055029810e02e), (837,0x8003c41ac0d406402d01500980420160082031), (847,0xf907083001720b70420124080031), (848,0x1f20f107083581a80c805a02881300890420160082031), (849,0x7c83c41700b705a82c01520a204480b8058028), (853,0xa783200b00570278124088008), (863,0x33819007f03701600ae04f024811001c008), (864,0x7883841aa0d0066831015a04c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa505d28396c20fa03a501da82fac1fca167d027682c3c0f120b3f04fb827cc13de09e9050d82874142e1507076283194280615c305ec821d416de0691034a81a64090e0233007d83b940a3608730773811bc219e031901d4857ec089a073707b785d04290606e700ab84632074b09fb005d80044002a0679007080ed417d601f507f2859f40bfa060d02f78183c0c120ba505d382fbc0d420e31000582144143a0a1701d28319417b2015701fec1a5410c103b584fd802ec00220015033c80384161e078901da8286c142e141305ec40ed603ea09fb005d80044002a0679007083f9409da0c050351828841c6103a582f78301c0bfa0bef04fb827ec13d20a1d050b8319417b20691034a81a6410e60ee701908095c034e01ff80fd8578203eb09fb005d80044002a06790070813b41e7a0665050d82874142e0ec506328121c17b100e1854e85612002300bb07f2813b4161e001503c482cfc13f6084b05d48463c01c20011050d8050c145212c3045384bec1dca0ab3022a83b540a5e10510867812ac0a26047d023f822a425d616d9036e82a2c151e087906ba819fc000a05ef01fe4004601c208b10425813b4161e001503c482cfc13f60e3102a7841dc1d8a08a707c68595c0a62051b0289814642dfe08a90460807d42d62001101168088410f2111f045b40046118208c301d6807d411620789059f827dc13c200110330818cc0c6a0639045c822d4221e02e505df80ad41aea0e2a8008c230411620b3f04fb827ec13de09e9030b818640c3a08b7077380574002203210ac683dbc03fb0d750a48407d6118608b103c482cfc13ee09fb04f9827bc0bfa060d02f78183c116e0879045c80574076a0635027080e9403ea01f90b218061403160d7500ff807f4211a0e388270c38b40306161881dac22e4116209f704f7822d4221e1568815ac22d4116209f704f0827bc1172110f0b0d8041603a610908070c212c1fca04ed0587800540f120b3f04fd85a3c0cee06090070838c42d6208a707c6828742b860ee1041184a5a01c304ed0587800540f120b3f04fd8286c145212c30453861341566045502978414401b7047f0255402ee002a0789059f827ec017600e105128286c145202b507f980ed42586084b05d48463c114e0105077282acc1daa168f033b8382c01b615c303598433c2a7614830ba2813840dce06e905868053c186208b70665822a2020b03b5007082894020a08b081dac0ad41fe600e10510828a414360a25005d800540f120b3f04fd819e418ca14030ae182dbc2ae60665056682a742d0606a3060282fac17b2044508ff83b94248214dd034c821d4219e0873077380ed4020215fb018c80474272d03998586841f41bc611d50b3e40416056a0ff30070828a414360a25005d800540f120b3f04f0827ec13de12c304188212c10920ba908c7850b4114e0ee504cb8344c15660455076a8329c020a0b0d0b628053c318a16cb09b78107427220ed905b483b9c0d7606bd0867842cc02b608b5086a84f3c2cf6063302de80e640bbe022d0b1540416002a0b3f007084b0c145209fb03c482894143608a7076a80ad41fe600bb043c8182c020a00f30c77857bc1151060b8070828941436001504fd82ea4114e1453046182cfc25860a2903c483b541dca118f015a83fcc144200bb04fb8278413e609ef04f4813841aea0663086581c140c160ee7034a82abc24aa1011035e818840e6215bf037385d541152110b09a18559c0b3d062188c782cfc28ea06210ab3822dc02ba069e8310c463c10f2176b045a818840b3e05610af183d542bfe01d30a89800241152100109de822e20c1710cb0331835d410f2118f00ad81b240e4a14750bb5806141eaa15ff0a89800241152060b045b41b260e0a07310adf81bac0dce17550454822dc118200050362c089c2b19069f845a821e4231e14750bb5806141eaa01d30a89800242002069d845b81a2e28ee08b88270c289410f20015059f84b0c145209fb03c48286c114e0ed5077283fcc13e609ef006d8490429ba18ef03598433c11820ee70a3a8520c0e6e06eb0373822dc07f702570c1540ad601c20a29050d828940176001503c482cfc13ee09fb04f4813cc09d204f5027881384115212c305d48463c112208a70a298230c056a08b101fd82b3415160a8f033f8036c0dba12410a6e81acc0d3208c107738520c075e011d00ad857ec28da0f6f037581cd20cff0a25045882cfc25860a2904fd81e24143608a7076a821e4231e00050448827dc13e609ef06ba8432c07fa05a3033f817740b6e08b7011385dac1eb1067f8458821e413ee09f304f78087402d6003d0336c0634212105a38a5b822d207fb0a2504588286c114e087908c784b0c145209f704fd827cc13de09e9045c80874007a176b00c683464030e015b088783b9c0d2a0c6e81fdc0384144a04f1015a822c4143612c305d48229c08aa09fb05598329c002a0b3f051481e241daa04f3043c8463c09d208a9000282244109604e1027a802ec13ee09f304f78382c07fa0d75086580fec1172021d034585dac0b4503fb822a82acc13ee09f304f780fec279e13e10b3d818cc0b7a05df010e800f4031a10a481fec27ec144a0a1b045382acc002a0b3f09618382c116204550653821e41122084b051481e2413ee09f304f78036c29ba1171035983b9c2906015b019c80fec279e0ead0b3d852640c6605bd010e8177a067308b1043c827dc13e609ef045c8443c043a1498815ac13c401c20a25050d8005413f60ba904538514c11860a29059f81e2425860ee50279821e4231e04e90454800141122084b0270813d4017609f704f0827cc13de168f033b8388401b614dd08b8822e40d7a06b3045a8520c04fa02b5080080874038f01c7001e40ad6116a0891042585a3c10f20ba90be58162423fa05750373806fc0e6a01c7010f857f201c300bb000a82cfc13e609ef04f483f6417ba085908ce80ad401c2168f033b80ce409e604e9027881a7c11f608ad0c1483994000a004f049484a0c07f9) (ReplayFast.packedGroup 2 0xad70548853741dce06dd034c8153c0a620ec5028b84ccc2f7a08e1002785f6411ea084f041a821442d12051b083b823dc2f0e0fe50ae1857ec2ba20f25008380c6407520c8a8008c02ec09da0b0f000a81e2413f60011033c8038403ea0abd007d83014088a0e3102978414408de0a210255811dc17b100fb84fd802ec00220015033c8038403ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4f059f827bc13d20ad705e0803ec0bde060f03048194c2f3e08ef069385e8201f70011050c802ec144a0e31060282c3c13f60a1f0462813b4002a0789051383b84167e) (ReplayFast.packedGroup 0 0x1f70517099985ef411c2))))
def a12 : List (Nat × Nat) := [(8,0x1f20e105b8210062028), (93,0x1f20e106002dc108031), (109,0xed05f02f41600af056829811c02e), (112,0x3a01820b705802a410e028), (125,0xf907883a01c20c105e82dc1600ae056828013c08c044021c10804d02000c405c029), (130,0x14f06402a00d00580280118050008), (227,0xa782600b00380100064028008), (254,0x8003c41a00b003e81b40d204d), (255,0xa683500e805c02b8154088014), (346,0x1ac0ce06402a00dc0680308160062028), (412,0x1ac0ce06402a013004401c00c4050014), (460,0x3a01c20d805c02dc1600a90510264108028), (509,0xd404c01f40f207402c015409a0380100064010005), (510,0xf107682b412604c), (624,0x15408003841bc0d406802800fa05802a811006a019), (721,0x7883841ae0c605782a009c028), (822,0x11906402a00d00580280118050008), (837,0x1f20f306c03541880a804a01580a8028), (846,0xf907983601880a804a01580a8028), (866,0x35019007d03a01a00aa04d0248064028008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6770458822d402da0705096182aa414420d7503c482cfc13ee09e104fd827cc13de065b032c82f941bd6138100e98407c275e14750a9e807941dde073109a1813cc09ea0a85043c852bc0d150037800a8004414f20b3f00a1819e4115a0a2904fd81e2425860ed5086581b9c22c60677045881314116a016d053a8198c2bd207050554835d414ee09f704f0827cc13de09e90a5a840440d220695046083b9c006e04c7026e8188408ea0537025984ce426020abf022b857ec0c7204f308d180f740e6201810a3a800942a690639846080474116208790079852bc117205b7031e817741d0e08c3001281cf4075e0d2d01ba418863282060b032c82d0418b6167a826ec458c11620a77053c85b1414f60a7d043c851dc09b9061d8a57822e20c171941045882c0c161a16ed0286c21e409bb08b90079852ba098f14e7063482afc159a0617099c80a4a098b0015033c8050c115a12c30514819dc1aea0011053b81e24167e09f704fd827bc13d206bb063782ae4296a0691034a84ce41dce0037045b8130e3282047f8b5a811be29ce0b030b59400de1182011d045880c8402ae025707b7830ac075e021501138230c11720037043c4056601f6017d00a1800540cf2067706ba8004414ee099503c482cfc13ee09fb04f9827bc144a0a1f08078248411960aa900ac8220c01ea14af049484f3c08de06bb055c8386c0c760acd0584831a4267202930b7682d0c124e18a501138065208df017d00a182894002a06770441827cc1242001104ca8403c1aea09f704f7852bc125213cf053c82cfc144e09fb03c48287c11960ed5086581c1415520663033c829d414ee09250af485cdc032a147501138249c0dce05cf0bb6819a4328205b703198130c098a04c70b3d83a1c08ea0b27065784c02032b09f704f9827bc295a046f00c340566002a0011053c82cfc144e09fb03c48289402860a1f046583b5421960aa9053b82c34153e04f30ac88396415ae14f7057d82d0402b2172f020d8249c150a03d90a6b85c042cf606910a264056609e60705000a819dc144a092103c482cfc02b214750113819a4124d0159807a80054161a159103c482cfc1cb20b41051285dbc13f60011050f8232c15520a9f056b82bec132a100f033b82484234204f30382819e41aea09f704f9827bc030e018d00c7801f4134e0061003280114001603df049380604328203f508a98194201f7017d00a1800540cf2067706ba80044132a09fb00ac82894143e100f046582aa4032a0ab9007d82a7c1cd500fb85128248413ee09f304f7803ec11050195800a819dc02860a25049080044132a100f033c835d413ee09f304f782494032a0883007a808b4295a101f0237c063c00f9019585128050c124a00150008829e4167e0a2704fd81e24143e08cb076a8432c0e0a0677049082654201e067906ba827cc13de04f300ca803d40fde022d03348407c124e018d00c78002c2446007c80cac13cc00220a9f05868050c124a0015033b82484132a100f06ba81e24167e09f704f0827ec13de09e90b9781074124e03f50110824a4203e128100e983fd40d7a14b5080881a54297a0c2d07734056602fa0143000a8198c0cf2067706ba8004414ea0a7903c482cfc13ee09e104fd827cc13de09e904588458c115e088f0456828a425860ed508658292c0e0a03a5045a857a402da046f023b82a7c09e60195062681074116e03f701fa808842cd608b9015a845dc25020f0f035e8297403a601c10068852d420220a65084781a542a820d69077380564185501958458829e40fde022d007981f540e6211770baa81b9c032a08c1045b811f6023a163a823bc458c116208b500b6829d410f2022d0079845dc295a14af00c6834fc11720d89001284efc116d046f88b1822c4116a016d053a82c340caa08790116803cc22ee14ad0a57834fc117203b580128176a074b0a79059f828a413f60789033c84b0c1daa10cb05548458c0cee08b106ba827dc13e609ef04f481aec18de0ab90a5a81a440d2a08c1077380934074a0ad707358195c10f2022d0079830ac295e153d00ab822dc0dce0e01045c40e9622c608b1053b829e42d8a0a7b053e821e4045a00f30615852bc02ae069c80a1c00540cf2067706ba8004414ee0a7903c482cfc13ee09f304f782c3c09da0e31082882894028612c3028b814341162116301da82af42d8a08790a57822e4279e16a70b3d80e940c6608b5033081aec1686108481dac0044002a0679071884b0c155204ed03c482c3c20a2050d028b8289414ee0b3f04fd8317429ee167b045a80e9418c20b41032c40e96002a0011053c82cfc1c620a2904fd81e240cf212c3076a8432c0e0a0a2508b1819dc1162052f0276835d413c2081d040981cc40dce0b81045b8136c09ba022103cf8115c2cd5017d800a819e40cee0d750008829dc14f20789059f827ec13de08a707c685eb4144a0aa9047282c3c09da17bd08358153c1d8a16b10470823d40a6216ff00be82a7c2db200bb0903823a403eb06950a07405f611ce08a704fb827cc13de087d007dc03d4045a14ad003e8020c031e0f64805dc238411ce0ad70903818d40cc206170476808840642158d0005846a41f050011800a81e24167e09fb005d82c3c09da0fe5000882894144e0a1f050c838c40a9e0ec5046285e1c10a208350427830140a620517077285ef42dfe1689099982384009e00fb06ba819dc11ce01f50b5880e942ba203b500ad805f41eb503b5859f823a40d2a0aaf0bdf818641692066081d2c239c10a20ac50b62821f42a02015b032581a5411d101f58473817f40c1e0f590476403ee017600110512838c414320c050587813b413f6001503c48153c0a620a1f046283b140a2e13330bde82384009e17d9047a82144144e0fe5059f827dc13e609ef04f481b7429ba06990773803ec2d8a168f043e8239c000a00f500ad858c41eaa060f0afd403ee002a001105138286401760a2507188287c118a07890a6e83b9c09da09fb077083014161e054f0298803ec1d89) (ReplayFast.packedGroup 2 0x45b822d8136a03cb08b1043c8089c20da1176801bc00540cf204c5045a8004414f20b3f00a1822b4145209fb03c484b0c1daa10cb038282aa414421163033b835d414ea0a7704fb827cc13de06e7001b83e140d7a06cd00f282afc161a060b0653821e408ea04b3022b8124430360b270739822e203cb00150366819e4115a0f8503738004422c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x65b05a082adc01e618fb054280f642e020691034a839bc118100f384f7827cc03ca11630458803cc044e000b08bb806341f2218870022822e407ee05dd05c28131e09b2) (ReplayFast.packedGroup 0 0x1366318a))))
def a13 : List (Nat × Nat) := [(8,0xf907082dc108031), (27,0x7c83a41c20d806a82dc15e06001a80c405c028), (93,0x100070836c1b00d006402e01680b0057028013c08c04402140fa068030813405c008), (121,0x1ec0f306c03381900c605c02dc15e0a804281a00aa04101a80c4050019), (125,0x1f20e9070836016e06101a80c405c024), (161,0x7c83a41c20d806082dc15e031), (172,0x1f20e9070836016e03501880b8052024), (190,0xf907483841b00b705700c405c024), (202,0xc805402600d005802481180700310148090032007), (242,0x67032015009804281a00aa04101a80a0040008), (250,0x7883841b60cf06682b411804c), (466,0xf907883a41c20d806782bc10a06102080d4062028), (474,0xf606f03601ae0c602b006402e007), (557,0x7b02e016e0b2057829c12c036), (567,0x10007083781b00d506802e8124060), (571,0x1ec0f306c03381900c6054026010a0680308140082035014008001c008), (574,0x13405a01f40aa04101c00d4048019), (575,0x2000e106c03541a00cf05d0270124060), (609,0x10007083601aa0d006782e8124060), (610,0x7c83a41c20d806782dc15e06001a80c405c028), (611,0x3d81700b705902bc12c036), (620,0x10007c83d81e60f107083741b00d406803381900c605c02dc1600af05682a0140099049023011008503401800aa04101a80c4058028), (646,0xd606402a013006802801240820350140080010007), (782,0xd606402a013006802801240700280100064010007)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1710a5785e2400de0d3e8039c19e40cee0d75053c827dc13f609f304f782894145212c304588458c115208b7043c822e41daa0437001185e242196018d025880104001f000f025f40096002a0679033b835d400220a77053c81e24167e09f704fd827bc020e00fb0012800dc028600730512828a4258608b108b1820c41092142d045483b54087a168902748432c096206e90adf812fc28ea18e901ed8063410f21651080f8424407cf08b900ba8168a00e70015033c8041c004a003700a1803ec0cee0d7500088265414f20789059f827dc13f609f304f7822b4201e0921047d8289c143e00730274810fc11960ed50865812c40dd215bf025f851d407ce03db0441800f4295e018d049480fde203e018701f2c2494008701750a5b400de13f608a707c682384144a17bd047240096020e0015033c819dc1aea0011053b81e24167e09fb04f7800dc144a0025058682a7c09e6004307c6823942fb20aa90bde83eec2b3216b1060b823d4318a05170b7f8481c2d6a00bb00bec198400db061904744010e00860025027980044153e0b0d0083803ec006e006d050f8289c144a00150331819e40cee0d75053a8265414f20789059f8278413f601430ad88403c12420927076a82aa4219618c50a7b81c14156e09250af485cdc02fa041d01fb80fd42a6a0215810a824a202fb092104ca8403c153e0a770113859ac29b60023001081094125203d902ee816f4170a13c70b3d4010e004a04f3000882a7c161a0107007d800dc00da0a1f0a21800540cf2067706ba827ec07ba0c4d00c080fdc07ea004300be856c4063f0aa90a7b405f614ea09e107c685eb411ce08ef055480874270e15308021c009400220a9f027980f74030203f501fb82c34189a0107007d800dc00da0a25000a819dc1aea0a75053b826540f120b3f04f0827ec00860e310b5885eb411ce08eb0882808b42a690043880782484124a092908ca808742a6900258083803ec006e006d00398287c144e0a25000a8198c0cf2067706ba8004414ea0995053c81e24167e09f704f0827ec13e609ef00be80c7c004a0143080782484119608830492852bc1daa15e90b9b824a4219607110bb68314c0c0a14b3069f8089c008613af0006854f428ed00258083803ec00da00730512800540cf2067706ba8004414ee0789059f827dc13c209fb04f9827bc1f1a17ad04738239410fa08eb0a5782c3c09da08ef06ca85ac40a9e0711028b808b42d22166b00128380a063f017d0083803ec006e00730512800540cf2067706ba8004414ee0789059f827dc13f609f304f780c7c1f1a17ad04738239410fa14af0587823bc1b2a063b0ba585bfc07bf0617033040c7e02fa0107007d800dc00da0073050f8289c144a0015033c819dc1aea0011053b8265414f20789059f827dc13f609f304f78050c0d760c6f055c8403c124208cb044184ce40d0e14af0865824a40e0a13cf031d816dc2d6605cf02ef808b402ea0c530302405f6006e0a1f051382894002a067706ba81e2413f609ef00be80c7c02860c6f04908232c11060927034881a5400160227049883b9c074b03210ac640c7e02fa0107007d800dc00e60a25000a819e40cee0d750008829dc0f1209f704fd827cc13de0f8d0bd68239c11ca087d047682aa41b7e14af0587813b400160227047a823bc1b2a1077070d8305c007a03210ba58145c0a3608f70b3d80dec2b1a03ad0bcb80846281e08e880bec041c01f60037003982894002a067706ba8004414ee099503c482cfc13f609f304f7805f4161e04ed071885ac42f5a08e7043e823b411d6022d00688404a02fb100f04908220c124e092500058089c02b3003d0068c0634203d00378083800540cf2067706ba8004414f20789059f827ec13e609ef04538050c115a0a29096183b5421960705006880564006e08b702628079202b30a79059f828a413f60789033c84b0c1daa10cb08b1819dc1162066306ba829d413ee09e104f9827bc074a04770079c05d4215900d1800a8004414f20b3f033c8041c114e01430456828a413f60789096183b54219607050554819dc1162066306ba829d4161a0a9f0279853dc116a15e90068803cc116e06e7001b81fbc0e6100d18008800540cf21163033b822c4020e08a700a1822b425860aa90586827ec153e14f7045a805b409e60a79059f828a40f120ed508658292c115e00fb050a835d413ee09e104f78468c31f6041d045b80f7c07ee03f5045c808541cc612810b358074c0422045707fa8070427020ff9052e82994202200d109fe81a440d2a0d69046083b9c063e158c8083c00540cf2067706ba8004414ee0789059f827dc13f609f3050c8286c142e08b108b1822b4114a0b0f027685f0420d60d95083b85ac40a9e08a904608145c118603ad0b488041c10f20a9f08d184694116e08b901108092404d2105b0af54041e14320a1b045682c3c1162022d0083819840c6a0633045a80b94056901078458827bc0c2e0619045b83b9c064215e6807dc00540cf2067706ba8004414ee0a7903c482cfc13ee09fb04f7805f4028600fb008382894145212c309828056411621163041882124285a08a9076a810dc1182168902748432c078a04b10374856fc097e147501ed80f9431d208790b28822dc031a028f045c8092422ee109107998417a020f0679033b835d4132a0a7904fb827ec13e609ef04568403c124208fb05138287c09d208cb076a810dc219604b10374856fc097e147501f380f6c11060107001e81366295a03bf8041801f202b30143000a819e40cee0d750008829dc14f20789059f827dc13f609ef0512828a42586130504588458c106208490a16822a41daa08c10b44810dc09d210cb025881ba42b7e04bf0ab9851d4077e03db0c74821e42ca2018d045c845dc303a0e1a807dc05f4028600150331819e40cee0d750008829d414ee0a7903c482cfc13f609f304f7803ec02b208b10456828a4144212c3076a82aa4219607050262822d42bd20037045b80794161a0a9f0279813641cb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8ef007a852ba008308b108b1822dc10f208b900058008c2f12018d0020403ee144a0a1b0453401ce004a072903918183c0bde060d02fe800540cf2067706ba800440f120b3f04fb827cc13de00fb0512801cc1162050d08b1403ee004a05ef0306800540cf2067706ba8004414ea099504fb8278413e609ef07188220c115a100f0490824a40046) (ReplayFast.packedGroup 1 0x4b0677033c800940bfa060d02f78183c00e60f8d007d8041c006e0a190be0822a2020f09f704f9827bc00820a190bd68239c10fa))))
def a14 : List (Nat × Nat) := [(7,0xf405c02d41640a402a80d0032015), (18,0xf907883a41c20b705802140d0031), (27,0x3e41c20ae05400d006202e), (32,0xd606a032015009804281a00b005001a80a0040008), (33,0xf1070835c19e0af027012408e007), (54,0x1c20dd06d82b809802e), (104,0x46419006802c013c092007), (121,0x39819c0c80638218092007), (125,0x5702a0082031), (131,0x3581a80c805702a0130085034016006a031), (172,0x6402600d0058027812407002000c8050010007), (190,0x2000e106f036c1b00d0057028009802e), (264,0x7603841b60cf057023009802e), (266,0x1ac0c002c8154092040), (399,0x78833c1600af0568280110085), (466,0x35019007d03401600aa04d02480d4028008), (479,0x8c82a00d00380148098048008), (495,0x8003841bc0db06c03541a00a0), (498,0x1e20e106b830015e04e024811c080007), (499,0x1e20e105782a00ac04e024811c050007), (507,0x2900f1070835c1900c005781a00b00500248100010007), (620,0x4641900a804c01a00b005002480e00520240100064010007)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82f042185a241a02142d0b41804d4027208810154c5e1c04af04f10649408d60eb610c703448393a044f09f905878051a03f702a907f78557a03ab0b33035d84bda035f06b701a88333a02f700610017859aa02eb04ed028282202020f155502d9400960dca10dc800ac05c402f614e48008c13a416de10cf01ab81a92000700150008829e414ee00250001813c42d06010705128286c14420e9f090c82312020f0011053c829dc00061683027880094002a0789059f827ec13de006f0587838c41b2a107702a7814c4020e0429055485ef41b7e1219028b85bfc1d6a0a27050c83b9429ba0235047a83b9c02ea00bb0b58405d611ce0a79053b85a0c0bfa06530aa3819cc1d550107800880094000604f1003782c3c13f6001503c48153c0a620e31053c829dc2d060a75059f8278413e609ef07c5845242da6183f05d781b7c150a043505408113c099e04d30b7182b5c030205a702d6805d40bde060f03048041c142e087b04638567424c208cf0011805c41a5e16428083c2a0415ae0a89053b837bc2f0e084f0bd6801cc1a26010680bac004414f20a77000185a0c13f600250278801bc161e0015059f838c41f16183f054082b5c0f121149036f829d413c2054f029885b8c0b5606dd05b782ebc09a2152b027f8570c2d6207370330820ac2eaa1065070c4041e10fa08e1041a817f40bde060f0329823b411de00230c188590a00e7058b0473401be14f20a770b41801bc11960a1f050b8485200df0a79053b85a0c13f60429090c811cc143211b48001c009400220a75053b8265414f2001503c482cfc13ee09e104fd827bc13d2000305128289c143e0a190a8581b7416de0073008382394201e092102bb8232c1f0e1171035e81acc2d1e060909e5816241cca0931077285374124a1483049385364215e055d086783b9c298a01af00ea806fc04fa176f0137831a40cb6149b0577839bc110605bd02ef80ffc1a66006f0b1e4041e00e60003050c8289c144a00250008800540f1209fb0587813b41c62107702a783e3411ce0531011a401ce13f60015001282cfc0f120003051381b7414320a250008829dc14f209f704f7827a400e601070587813b41c620d95083b8153c2fb216b10ae183e34006e1787041a8213c2f5a0517028981234102e08f7029885a4411ea03ad041185e640566082b0a6e80c641a261797077380dfc0702024d005d8398c030e16e100d482af411de01750845823aa020f0073000a82cfc004a078900018542c13f60a27036e82dbc14320a1f05128004414f209e10472815dc11960f8708b881af40d660931077282494290610cf00838249c0dce0737039a813a409ea14750159823ec03f609290a678400406ce0ec080fdc00540f120b3f00128542c13f60a27036e82dbc00220a7905128287c11960ee508678286411ca06b30a418041c124e06e7039a815dc126207370274823ec063204f3044180ea405661475027a82654201e11710492805b429ba0ee7034c82aa42e7a0a7704fb827cc13de13cf02db807ec2a7a050d0a3b81744150a03e300068185c2e66167b01bd8063408ea037300c382054092901fb8a3a82894124e0a1f0465827dc13e609ef084d806340366173307c0800341f8205cc8083c0044132a0a25080780094002a078905138286411ca11710492805b4143e08cb0a6e83b9c167e0a790a8581acc29060577049881af413f606dd04fb8278413de010700ab8095c12520f8100fd806cc03aa01bf0bb7809bc2936088301138426c2cb20ea50716823ea00e70015059f800940f1200030a8582864143e0a270512817f40bde007304728249c04570929046583e1c020f064d0a6e8055c1dcd007383048183c0bde060d02fe8000c14320a250008800540f1209fb04f9827bc161e04ed0718836542fb20f8d001b823b410fa0513047a8146c020e0321007a8002c00ea0c0a8001c00940022001503c482cfc13f60073000183e3401f608a7045682874161e04ed083b8153c1b7e06dd0a6e814c411820ee7011a822c4045605fd03068183c116e087900ab8095c1c5a01fb07c0408ae13f6001500088009400060f8d007d822b4114e0a1d027682c3c20ee078902a7814c4046a08b10a6e83b9c167e06dd034c836fc11820d95028b829dc2d2208c302438146c15520073053c827dc13d216b10afd8570c075a031901158131406e60f6f045b80e0c270e06170a79821e2046b13f303c482c3c182e054f0554829dc14f20b3f0b47818241be216b10c228481c104605a702c44000e00e600250008829dc14f2001503c482cfc13f60625051484b0c23fe06dd09208230c118203af008e8000c2d1e0609011a84f2c2f9608b7019083dc2046b0025000a82cfc00220a79053b8000c2d1e116303c48189414521171045a818242f8e00730961849041182011d08ff8230c075e09fb077281b7c0d66147f0859853741dce06dd034c8433c14ea09f304f781314116e0559037385be40a1a0737039a842bc2cba04f3027a813b428ea147701bd821e40f3a003c8001c189400e60025000a84b0c1452124104608047423fe08c301d7827ec167e078907728004414f206df0359851fc216614dd077381b740d3210cf035e845c4116a088f08b1827dc13c209f304f7827a41162016d011a81314116e06e7039b81cd409e604f50276851d406320879026e854f40a1a165d09a4851cc06f60381009d800f430f200030a91414361f8215fb0126831a40ba20b0302dc816dc26f504dd8458823041ede018b07e08093403a60c6906f584e02098b0ee704fb827a408ef0321022bc055c087f025707b7408d6116208b504f0827bc0bfa05ef0307822dc1172155900a1c074c2001007380128004414f2001503c482cfc13f609ef0454813a400e60625051484b0c22e206df07728537428fe0437045a81acc219e0ee70859812c40dd21659039b812fc0bfa08b70ba2829dc106208490b44850b422c608b100b6808d42c9218e88039c27ec1f1a00fb0be0400960022001504fd835d40049) (ReplayFast.packedGroup 3 0xe907d6404b6060e028f01db80a1c04ee0f2f0956804a60d760300808ac24c411f60859042b820dc2d12142b044b83f6417d20129008a804b41a0608cb06cb8125209eb04fd0b69413c60ade08828276c555c25fd021f80118087c1b5104ad829b82cac095904e9851f837740493024908294139e0c260e64826ec27e4157e111a8269c15640c0612628268c053c09ce12ba8243c5c4411c90475856a82b2c1b0d02fd87d98556205f70219017e80bec1d35047384e9834fc1a6e177b01ffc5094051503e3865d8331c079714250a1340ebe135e02db092b40e0608aa125a81bfc129409ae0b69054c842ba06f700e7072840dce0f22079303c180f2a06cf077503bb81dcc1e4e0f02818cc21dc108a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa9b0a4b415be149614708286c1de40d1e03a103138315c0eae05058b9381972077b03bd0759413f6125a09c504e180c1e124614dd0465409de2d1e1455090e859f201d3) (ReplayFast.packedGroup 0 0x5b98590860b20b6709f104f1834c20b4f))))
def a15 : List (Nat × Nat) := [(1,0x7c838416e031), (8,0xf907883bc1da0e807203601980b705a82b014406c), (10,0x7403601a00c002b811c080007), (18,0x3f41f20f507883b41cc0a2), (55,0x7403001700b70548214080031), (57,0x74034018c0c4057022009002e), (116,0xbc03e00fe079038816006e029), (131,0x1dc0e6068033c1940c8047021809c046), (138,0x7e03001680b0057829013c09c046010007a01e), (148,0x2e00ef06782bc10007103701a00a0030), (150,0x4641c00d0067831815e08e03f81c40d006102c0140060020), (161,0xa483380fe06e02b813c09200e), (186,0xf906082e406c018), (189,0x19006802c015c09e04901b80a401c007), (215,0x10007f83c41d80e806082f01700af), (234,0x4001e20ec074033c15e0ad), (253,0x7c032010007903b01c40b00500248110070008), (271,0x8c02600f205701c0064028007), (275,0xa0038414208002080f8070030), (277,0x4001e20ef07403581a00c005782a00e0055024810006202c), (282,0x4001fe0f907b83c41d00e406f82880e006d), (292,0xb8838010007d03081780b0055), (299,0x3e41d00b705782a4110028), (315,0xe806c035c1a00cd0648288124048), (340,0x2c983e41d00b7054822005c028), (381,0x788380190071030815c0a004f02480c4040008), (382,0x38019008003081780b0055026812408c008), (387,0x8003c41d00c0038013008002c), (396,0x7c83a013007f02080fc050018), (435,0x16008083fc1f209803081600ae04f), (441,0x4041f2081), (445,0x1c009804001840ae04f01b80a4032008), (447,0x1ec0d6067031c17c0b805b82c015e0a6047011806c02e), (448,0x35819c0c705b82bc14e046), (471,0x33810c07102f014009e04601780a402c007), (478,0x17807c01f40f207603881600aa038), (485,0xa705201c00ce06401840bc0580278134092046018008001c008), (497,0x70033819006102f01600a004f026812408c0300100038018008), (511,0x1600a705201c00ce06401840bc058028013c09a049023008001c008), (543,0x7e033010007d03a01b00aa050026811007800c), (555,0x7e033010007d03a01b00aa050026812407800c), (569,0xe0067032010c06102f01600a004f026812408c0260100058010007), (570,0x3f41d80d105a82b4058025), (571,0x7e033010007d03601540a004d02480f006a00c), (579,0x7f833c1800b7058029808002e), (598,0x7702ec16e0b305802bc14c08e), (610,0x1f80cc04001f40d805502480f006a031), (616,0x6a832416e0b50510280132084), (617,0xd50680324132088042815c08e007), (622,0xb003fc1dc0d0067831814208003081600a004e), (627,0x3e41e20c90620264110048), (628,0x3c01c008003e81c40d006102f01600aa02d), (630,0x7e83841b40ba05a828013c085), (632,0x8c03501800b605a02600ae040), (634,0x7c83a016a0b0054828810a028), (638,0x4001d00c0038010001a005), (642,0x2000ff07e83ec1c20de06e0340124060), (646,0x7f83f41e20e8070834019a0b505802480f8060), (695,0x4c81e60b501d00d0066022), (723,0xc705b02a014e026), (729,0x5e410c051023009802c007), (732,0x1e20c905c02dc16a0a90510248110028)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86d0b448334c204a0991059f825ec13fa0b3904ac82cf412920b3304b38028c127208a105058227c139609df00758436414060087008b8284411160a130497827cc0322018f00728393c117e0d750bb34045e0906010f85ba8511201cb0087056a82b3c0a0217950a348045c0902009a8034c2cfc12f60a1104458284c125e09f304ef82ce412b209cb00c88064c031e077b06508246c010a08f3003483e5a010b0b3f04bd8284c125e0a1104458328412360ad3075c8140401c900698042824bc15aa0acf00348016c117e05010bca851a408e2011702448026a01d70b3904ac82ccc12ce0b3f04bd8074c0366086d0437824e4113e08a1066984094132210c10689820fc20e211cf0c0585e7201cb08bf049782b5415860ad3035b83ae420861203007583f4c1211004d80518272c16720ac30569821b410de0939044f8228419a6102504c8843041a26083f0b4f8063c036616890854823cc0d6e00e5045f8287c198e09d304eb85a2c2d420e4d00ad80134123611cf086c8043c125e11c9075c850dc2141010f850f8063c033200df0087804bc214211c900a54039610da086f049c8227c11420cd308128264421820d13041f85a7c139610a9047981adc01460b39056a82b3c15860ad300c8806cc031a01990b448455c1236012706638274c13ae17f50b4585a84125e138d02238056c1ea611cf086c8043c010e014b006f8035401ca09090a3482eec013501278436821bc1272089f04508334c204a099108608344c107e0a21049783ae409ee14370280824241116022d0b5b4028e13960b3f056182b4c10da086f049c8227c11420cd308128264421820d13041f85a7c049e0a0d0854823cc024e0987005181adc02b6168d0b50829d413a6016d066382884143e092f045f8541c23920eb902808246c0892163904454049e141a0a010567821b410de0939044f8228419a6102504c8843041a26083f0b4f8063c0536170507cc80864045a022f0bf280eec12ee088b04978364c09f205010a1b8246c121208bf07e98049c00c20d570c0885a820147024f00d982ce42926098503b685ecc2e620a0d04e5821b410de0939044f8228419a6102504c8843041a26083f0b4f8063c11e606b70727835d4014608bf050f8331c13a6168b0b50839342ece091a8051c093c167201b30bd985cc42926098503b6823cc0d6e0e4f05068272c15860ad30436821bc1272089f04508334c204a099108608344c107e169f00518331c1442092f082581194239100a38561823cc0d6e1157048d82834049e09cb059c82cfc0332086d0437824e4113e08a1066984094132210c10689820fc13c209d30c1285fd42d16022d0bf2824bc271a00e500908052a012b09670436821bc1272089f04508334c204a099108608344c107e169f05908284c0366168909d282d54014608f3035b84964232e069303478236c144209cb06638474413b6009504e98275c2e62168b0127849d4088e10d9029d83d4c0a2300870a224028e114213a505aa8259c10da086f049c8227c19a6102504c8843041a26083f0b4f82c84142601d30b448464c139a09cb04e28272411b6168d0b5081a44232e042900b684964092614cb0b63845fa012f173b06468236c20de08f2803bc145400ed009584c0821b410de0939044f8228419a6102504c8843041a26083f04ec8274c11e616a1035b8056c1e5a0948803bc261c144a019100cc821b410de0939044f8228419a6102504c8843041a26083f02888149c0a4a0095004b801dc009a014b0b50850c4014609d304798259c0d6e06e98b7581d920dcf06b7035a823cc12ce06e580b58532a0dc70a25050980f14048906db8a53830520d9709430960824420d930911048f8146e147a04bb816b8530202570b23059f84cf42dfa1590805fc12ec017e012b028d856aa0d8f10470761419060c820e9304b041a960d5a15bd0869812fe0e4604be8351c2e34094a04ab05b182de4208a10b30867838a20d4308090a2241a7e0bca0f9a81b2c0d9421ea0d44834ec60ec108e0d1307dc418ae1092084b041885a24285a09b304db83404256208b082d4c507c0c56074a81cdc16a416d20db081cbc2c0c1b69020b81cd8082c072e0205852280812097b0513021c812f20d370089045241a560f0e0bd4813dc0a7c074e027b00e18291c072d068b822a8278413b612fb0252815060a8201468344c28a4117a0b39091941a1e166612c4833fc235c2e1208dc833ec25b423fe0972833cc243419020906833bc4664129906758442828cc110d066b84d6809f406860d7f0105837fa0cd307dd08d1419962a4e146e8331c05c402ef0177049f419861376158282e8c172c0ba20b470b554196e15060a7d056b4034e209a00d30b004190e004e03430994418de161e0643031b8195e2dfe0e8a832ac2a9c1ba1065183478460a0c9b0a77053c85a3c2d0610448314c18a42895063b853a829dc132a0a7904df85b142d1e16dd07d2854fa0c730a77053c819c40cce06db031ac16f40ea1062d83168307c241500798313803d400f1063385868591a0c4f09b304dd826b41372153f033e854a20c43078103c48260a0c33005d0032c0194260105f785088086c2c8904f3827980f640bee0cb08294c19d40cd610b28247c2c6415560529021581a6c091d06178123828e4051506138363839f2011f0b090315837320117008b00478350a01130a490044851120c1f00b90089803120c1b00610010840dc00fd015d80ae85e2a075306e5039c81d3206c3176909b540276142e03a901cd8027406c20ca909b8802520c17085907ec824842d1e0bbc8304c28f42135060580418063c2c02099f001f417f613a20a3d00b6859b2076303b10724408ce046613b90441417be159a0ac707048177e270e018482eec21641fb216d104564176e15a60ac703678176c307a1086812fc0a1c04be028a82edc2da40d6206af02ed849c40bb905cd856982afc04ce115c8159c0acc1fad04418590811a4088213ee82dec4b34294e167a82dcc5a3c0b71) (ReplayFast.packedGroup 4 0x10f04a502978246c0536004d04c3809bc032211af02548028c2d12011306638275c21b20087008b803920323097b03c381e5c26fe09848072c2ce412b209cb059e8252416660967059f825ec0322018f014d8049c0a0200e50bf28649a024f08bf0bb3835d4055a0e4e8089c2cf412920b3f04bd82b3c13fa0a21050f822fc0a0217e502388097c08f60985089a8627201730b3904ac8272c10da086f049c8227c19a6102504c8843041a26083f059e825242d3e0b3f04bd827f41666096700518063c03a601b30b448277c14260a1105058021401d6092f04458261c21b2165702978021c1236012f005c85a84301e015b0bc08049a01730b3f04bd82ccc12ce026f0445824bc107e0b3d04a485a7c1672095904fe82b4c03a601b304c98265c02da168d069f806fc2ffa002f04bb8452c12de024700ab8088405fa149301c282614226a0909005c8044c1ab9012f847982cfc12f60b3304b3809bc1422088b0509824bc15aa0acf0561827f415a601d30436821bc1272089f04508334c204a099108608344c107e012f04c98018400d60e130b46822fc0d7a0501093b8368c2442053305428553a025f08f3059f825ec1666096701378284411160a1304978277c16720959059e8252415aa0ac304fe8074c0366086d0437824e4113e08a1066984094132210c10689820fc2d1616a1022c8056c301e178100df81af409520127809381e1c2c2e09848093c21bc107e))
def a16 : List (Nat × Nat) := [(38,0x14907f83e01e20d103c01840a004f026812405a020), (50,0x7702f815e0aa01700a404e007), (52,0x5241fe0f807883440f003b0168084010005), (59,0x5242000fd07d03e01e20bd05a82b015207e03c01b008202d014808001e00c), (60,0x2500f907482a00d003501800a4048019), (66,0x2500ff07c03c41a20af03c00b4042008), (67,0xddc14907c03c41dc0e006883041600af053028813209204702100f006102d014009e04d024810805c02d01100800300120060028010005), (68,0xba05602ac0d602d), (69,0x8c814007a02d015808001c008), (71,0x1fa0e105e027412808c), (74,0xa484001fe0fd07c03c41a00ce05481e00e00610280134092041), (75,0xa484001fe0fd07c03c41d00d003c01c00a004f0268104040008), (78,0x8c83f81f00ac03f81f40f207603601a00bc02f016809003200c), (81,0xa483e01e20d103c01840a004f026812405a01d), (92,0x5241f00f1077034417e0ba05782ac14c0a203c00b805a021), (95,0xddc13407a830417a07401c00d4048014), (105,0x2d813007902c015c07c03801b8098032014), (117,0x2920f807883440f005b028012401c00c), (135,0xed05d02b015602a), (139,0xed05d02ac05a02a), (147,0x12808003e01e20ee07602a00f004901b80c005a005), (149,0x10007c83c41c20c104c82480c0040), (151,0x5241f00f106881fc0f003701700b404e021), (174,0x2600b005502480e005a0290100064010005), (187,0x19c0c802b812008e007), (200,0x2c010107c03c41c00c103c017809a020), (258,0x15606b01ec0ec05e02d81600ae016), (261,0x8c83f81ac08003f81d80dc05e02d81600ae016), (281,0xc003c8164092040), (303,0xb003800fa06102f01600a0020), (317,0x5841fc0ce04001fc0ec06e02d814009e046), (345,0x12803c812407003501680a404c008), (432,0xdf06001840be040), (434,0x5e419006802c01400920300100038010005), (459,0x1c20de05f027c12c08e), (461,0x7f03c01de0ea06381fc0e204f), (468,0x8003fc1fa0f9079837017807c), (472,0x3e01e007f03c81d80e206802c014007002f), (544,0x7883a01920b50548298110028), (583,0x1fa0e505682a413a02c), (605,0x17007802000fe071028012405e029), (606,0x7a03941820b805a82b4128034), (607,0xf907483641700b50590290128034), (633,0x7c835c16e0a004e8264110085), (648,0x1d40ba05602ac07602d), (653,0xb803c010007f038812405e029), (660,0x1f20f207503a41520a2), (672,0x2800c005f82dc15e08002080e0060020), (724,0x2000fd07a03b01c20bc055827812407c), (732,0xf106482e016e0b50548288124028), (734,0x7e83ec1cc0e40510278138092), (742,0x3b819e0c605081840be057), (744,0x4001e80df06e03601aa0c406082e01600a004f02480a8040), (749,0x2020f607903c41de0e407003601ae0d5066828814209e04b01780ac04c), (750,0x3a01800b8057821c080028), (751,0xa403541900a404c823010a06802c0140092008), (759,0x5201aa0a4050826410a06802c0140092008), (763,0x8c02600c205701a8064010007), (766,0x780218100071034013c09202f0130058010007), (770,0x9482600f206802c015c09e04901b8064010005), (772,0x14803c81c40b00490230110052008), (773,0x3a01b00d50668300090040), (774,0x5402600b003801b80c00520240100064010007), (775,0x13405a00ec07003701a80b4048014), (777,0x3fc1bc0d0067831815e04e), (779,0xb003800c205e02c015409a020), (780,0x3b817c0af05500a404e007), (784,0x10107c83840f8070), (787,0x7c83a4032009), (788,0x1c20cd05e02d413a085), (789,0x38416a0a804b00a0012005), (790,0xfd06e82140ba006), (793,0x3e41c20d505a8264110018), (794,0x8003f41e80ec07303901b80a204f027012407c), (795,0x10007f83841be0c105782b4124040), (796,0x8003f41e80f1074837015209e04e02140f8071), (797,0x520112085034015409a006), (800,0x2000ff07c83b81c20df05f01f80ac04e), (801,0x5b02a00fe06802b80f807003701780a4032008), (806,0x1f00e90730390112085), (808,0x3f41e20ee0708334160070), (810,0x1c20d506082d413a085), (811,0x2000ff06d030415e0ad0500278124040), (813,0x1a00c5058028011c085), (816,0x7c032010007f03c81a00b0050024811006e019), (817,0xce064015c08e007), (818,0x16c09e04c025c10c007), (820,0x7083541820b804c82140c2041), (821,0x1ac09803f81600ae04f02080dc032007), (826,0xce06402600a2018), (827,0xfe06703200fc051), (828,0x7403841680b005781f80e0034), (830,0x3a01c20d405781f80e0054), (831,0xb003f01c00ac02a812408202c), (835,0x1fa0f1074033c15e070), (836,0x3fc1fa0cd0540104062028), (837,0xa003b816e0b0057821c10004101c00b804000f), (842,0xfd07883041700b5058028008203f), (845,0x1740ac05582a00d6028), (846,0x2c915f41c20c905b82d4124018), (847,0x8003841b80db06b83541a00a0), (848,0x7503841820ba05602ac0c2041), (849,0x1d20e406402f81700b705a82c015e0a8053023806c02e), (850,0x8003e41e20ef07483901700b705a82bc14e0a405102500f0034), (867,0x2680f506082f416807d01c00d4048014), (868,0x2e00fe078032016c08003880d805e029), (869,0x5e01f00d606402d81000790340184090029), (877,0xfd07303901bc0dc06d83481940a2), (881,0x50018007d030810406a029), (882,0x14e07783380bc057028013c09202f), (883,0x29c0ff07c03c41de07802f015c0a0049), (884,0x2000ff07d03b819e0be05d027012407e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b500d5806a402c602c70b5085fa411b5001384b78091c15aa086d0437824e4113e08a1066984094132210c10689820fc111617af0b8280a14051614e104c380f44036a098500d5806a401ae0163016380b240016168d046d84c0c1211000785978259c167a0981059d825bc048e0ad505698350c1a960cbb06a4821b410de0939044f8228419a6102504c8843041a26083f0bc08261c0026088b0bd780a1429c203d301e882614125e00d700038002c2d4209090746841cc2fcd00d784978222c15aa0ad30aed800f4123614370c3b4004e165e0967065d841c4167a09810bc08352412de0b3b0c04825dc166a0247056a82b2c15a60d470436821bc1272089f04508334c204a099108608344c107e00d7006e85a2c2b3e16a1088e84bf402c60013048482fd42a4a01a706a782bcc11b602c908d54035e167a09810597832ec12ce178104c3825bc048e0ad505618331c18220d4906a385ebc050a028b0a7080f4c07a2026704c2824bc12ee1165088c81194123600d7009b8265c00420d5100308019c30b608be809bc2cf413020b35056782b0c15a6086d0437824e4113e08a1066984094132210c10689820fc2d1616a101f984a4c02c604250a198069c0a0204f90178822fc1cba0908806bc2b54167a09810597832ec12ce178104c3824bc223210710569821bc00360411006b85aac179a159f05728145417e900f981e980f441cf6092e806ec331c08ca098704c0820fc10da086f049c8227c11420cd308128264421820d1304c985a34159e0ad30662835242d12042101ed80f7407b2090904b78091c01ae0b93038d8364c07ea08bf04978107401f203d10ad68051c028a0245008d8261421b2117f009b80a242dce08f2806bc20fc10da086f049c8227c11420cd308128264421820d1304c985a3407ba096f012380f6c12120a8504c08265c15aa0acf0569830441a960d4906a38246c01ba08bf00308397401ae113f06a880ab411b614fb04a48142c16760b350bf48605c05120b9109be40376107e086d0437824e4113e08a1066984094132210c106898264c2d1a03db04848265c159e0ad3066285a2408f60d510a7d803740a02092f01e8859cc30e9047b841f821b410de0939044f8228419a6102504c8843041a2609930b4680f6c12120a85056a82b3c15a6168900338488411e600dd02808600408f50421841f821b410de0939044f8228419a6102504c8843041a2609930b468265c159e0ad3066285a242282042105ca85ff412360d5100338018411e608bf0995860040a1205010484811ee300618750497411960bd605f50bff825ba00d7159f053a82b4c1142086f0b62821b41272089f066984094132210c10689820fc2d3e0cc7065d83314167e0b33059e82ce43016097b04b38256420e2166504b780f740432097708a0817ac229617fd06a8801ac172a045f8c09822fa00d70b3f04bd8567c15aa0ac305698228410de16c50669840941322083f043685a24113e0939099582e4c0a12050104848246c125e006b0033859cc11e6187501e280eec130a0987035b812940a8a107900a58236c08b3052b08c0408660432026701f14112610da086f049c8227c11420cd308128264421820d13041f85a7c1116022d0b21410de11b60ad505698334c204a099104378117c085e043504848618c195a0985049780e1e2d260d9c81c2c088405f902c5854d8599a04a30ad705788108202df086d0437824e4113e08a1066984094132210c10689820fc02de16cd04a44093e20ea08f28120c46bc2cf601b3858480666155a0ad680cbc50cc088e15f7045f4064e117e018f859083cf202270b95090981082021306450a4440396219215ed03b18028e0a8601488043c236c09260b8f016282612010b0429021b822fc00d300f10484400260326018f00e9821b410de0939044f8228419a6102504c8843041a26083f0b44827f4167e0b33059e82ce412f6096704a4825640146169f04e58002413be09f3050982844141600eb04978222c21b200b900438402c130e0ca10042801a412360f97003385a82010f08f3056a82b0c010e04a4805cc2cf412920b3304b38602c301d00878437820fc10da168906698409413220b3f04bd827f416720959059e82524166609670051824e4114209cb00048277c01d6089f05058436414060ad50561802e409510009859c825641396086d0437824e4113e08a1066984094132210c10689820fc167a09490b4f82cfc12f609fd05998259c01460ad5056180a6c0332168908548013411e609870252809bc0012092f0510850c407760cc701448052413ae0241095940026167e097b05998259c13fa0b3904ac82cf41292004d04c3809bc15aa0ac30436821bc1272089f04508334c204a099108608344c107e169f04e5842a411e604a5056980a6c031a052f00c88246c010e088b011685c14324e15db012f8185c04a2098504b7803942b3e16a100ad8001400120909028a841840df60bb5045f8580c02120c5504bb40396167e097b05998259c13fa0b3904ac82cf41292004d04c3809bc0536088b01168097c130a192704e5821b410de0939044f8228419a6102504c8843041a26083f0b4f82b4c031a09d300108331c2c860a1f048484184117d008784fe821b410de0939044f8228419a6102504c8843041a26083f059e825242d3e0b3304b382ce412b209cb0854823cc15aa0ac30252814bc123605330b2b82cfc12f6004d04c3809bc01460acf056980a6c03a601970b448021c2d1a16a104e9805b4198e00eb00df8287c117e0501023882a14085e154f048483fb4004200d901c38356c311d0087859f825ec1666096704fe82ce412b20b3d04a480134130e026f0436821bc1272089f04508334c204a099108608344c107e169f014d8265402b6008701168649c04be0985089a857c412110087859f825ec036609fd059c825641666096704e582cf41292015b08e78265410da086f049c8227c11420cd308128264421820d13041f85a7c215208f3056a82b0c010d) (ReplayFast.packedGroup 2 0x967059e82604159e0ac30436821bc1272089f04508334c204a099108608344c107e03d101e0824bc130a0d91048d85fa42fc6168b081c814d42cae143306e4403761a9a0d47016385eec0352016500db831b430e60304806bc2cbc12ce0b3d04c082cd4167602470436821bc1272089f04508334c204a099108608344c107e1705014280a2c130e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17af01108037411b6016501db804dc130d01658436821bc1272089f04508334c204a099108608344c107e16cd04c08091c264202890bf5806d418da016500d5404de165e) (ReplayFast.packedGroup 0 0x3c25dc000e16cd0009817d401ae))))
def a17 : List (Nat × Nat) := [(3,0x2b405c02c014c09704601f00f007003501a20cc06481e00e206102e01580aa05002781340600200070030014008), (4,0xa483e01e20ee06882980f002d), (52,0x1f00b403c0104072029), (53,0xf8078834413208503c0140092030010006001c00c), (66,0x3e015a0a504281e0082039), (67,0xf805802a814808c03c01c40da02c), (81,0x2800ff06002fc16e08002080f0060020), (92,0x3e01e20d105302640f0047), (114,0x5002000ff07703a81c80de05b828810007e02080f0060020), (124,0xff07c02dc1520a004081e00e2061), (132,0xf8070837c0f005f), (137,0x1b00d605002781320940440214030007), (183,0xf806381e009e047), (199,0x3c41d00b70548290110028), (201,0x7c03c41d00b705202200f0028), (203,0x4a01f00af053821c0f006802080dc060008), (204,0x34019a0b0050027411c088), (217,0x3841a00cd058027411c088), (268,0x38019c0c8030815c0a004f026812408c0300100038018008), (288,0xee07083681a00cd05802bc14c09e049023811002e), (295,0xff07c03c41760b005302380f002e), (296,0x1b00d0058028013a09904b0238110018), (354,0x19c0c8063829c09e049), (450,0x1c00c804001840bc055026812408c008), (451,0x1fa0da06082e01600af0500270124040), (539,0x4b01f00da06882bc1580a9053829413808503c01b009a030), (548,0x11807c02600f006102480d4040016), (556,0x3f41e20ad054821407a02c), (559,0x1f00b605401e004e007)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xffc80c4c286c11e60a2904c081aec12ce016f035b8261c0d7a06b30512822fc13ee09e10c0381b4c0daa067b04a4842c402b6018900e9806fc04de028307cf825ea042709390436856cc10de08a10b628288411b60a25045f8286c11e6167d022383d9c121200050514826040d760967001a8439c02de0ab3035b8261c0d7a06ad0359827dc13c209fb04f98334c113e083f07c785afc2b120cb505d9842cc0daa0949085883d5c02b6016108118256412de0aaf05f3817ac0b6e18c502078406c12f6104904c280f14246d003584f0827ec10de08a10205800d414360a2905128288411e60981045f8236c0d6e06bd035d85afc130e09670366819ec129200e70b3e8053c07e6091b04bb809f40686016b08008084c299900e7846d822fc10de08a10b628567c1552042908a783d1c092617fb08bc400d6006a04090205827dc13f6083f0436821bc1272089f04508334c204a099108608344c2d3616c504978086c14320a1f0513823cc11b60981075c81af40d760eb704c38259c130a04a902a7815341c3a15210b2b82bdc093a04a10b7f8246c272209590073829d42b3e0aa9003083b5c318a00b904bd809bc1f9500e7807382424130e003502028103413e609e9041f821b410de0939044f8228419a6102504c8843041a26169b0b3e856cc07e600050027825dc04fa03430c45838e412de039f068b81b1c02ce0fb48254c10240816021b050f8236c125e0a2704c083adc130a0a19047981aec12ce0eb904c381af413f609f30437822842d8a181903ca81b4c0d9e06d904bd809bc08f6167d00a782a4407e60a9709758246c2722097706ea80d0c12b216570246c09342bf1047b84bd8286411e60a2704c081aec12ce06bd03598287c11b609f704f0827ec13e60a750acf82aa415ae049b024982a2408f6016d082482f7a0437092f0437822842d8a08bf010d81234029e021d046d8288c142e0981047981b4c2fed021d845f821bc114216c5090c810a40da60f4704c08287411e5021b845f824bc006a04090205827dc13f609f30437822842d8a086d049c8153c2f2a16570254859f42b66014f054880fcc152e091b04bb811c408d20b590c0382d8c043a05190242826142db206d504c081a04251e17ef0c3e82cec12b2028f010d809341909021d84bb827ec117e09390436856cc2b12092f046d85f7c14460a17028a8260411e60985035e81aec196a0eb904b382524130e016b013e808740686163e8254c24bc13f6054f057b822fc0912052f0267823cc229e17f28244c567c125e09fb02a7822fc0912053504798285c228604a782148236a091b092f020281024081609fb0437822842d8a04a70acf81254091a05528253c24bc303208bf048d800d4080a040902058103413ee09fb04f9820fc10da086f049c8227c11420cd308128264421820d130b4d85b142cfa15b3054880fcc15320a970ac4825dc08e2046905ac8601c16c606d304c081a04143a0a2304798236c293a150307b382564130e04a7048480d0c05b21657006c812a402b6184f085f82cec04d2021b0963412a6000a09f704f48345c1a32038f07ae809a4043a10c28253c24bc303208bf04fd821bc114216c502a983674092a167d054882a5c08e2046905ac8601c16c606d304c081e6c0d020a1d051182cec11e604ab07b98236a092b08bf04fd821bc114216c5024a8453c08d208db03698288c130104958acf829d4117e09fb0437822842d8a17fb08bc82dac27c6049f024a8288c130206d3036c844dc08ce04a58a1c82b5a092b08bf0437822842d8a08db0554810a41d5604930b5f85b6416b606cf0c038160c0d01048d845f8246c13f6054902468236c1552042908a781254244211788246c22fc13f60a23050b8260411e606d3024e811a2091308bf0497827ec0a9e0c170a7e8151c093a114f0238811a411b60a81051183b5c0daa09808241c1d4c0eba054e8200c265c0bc205e302008199209030a0f07d0411ee12920ed1085e8162a08cb130b046d4109614360efc81b4c35f4117d033f851d800bc02e20d3f0af540a761cc2058f00d4c1b341911013f84c3804fc15360a8d0436821bc1272089f04508334c204a099108608344c107e09970b5082ad414ea097b05088086c04d2042501d685a6c2d120b1b056b85f74139a0aab04ac85a44049a137f051c828141cc203a7014e8422405ce0e43072080e3c213210d901b480cfc00020d530c4b80db41ade01a902cb84ffa084b097b01d6827f416660b2d01438260412b203150b12410861b7a0986820ec1bb4083704b1026040fd6000a00f5071e8020c0be503db858382b44157e168101ecc5a4c194903d3828082c2c17990221811083dea078709f3014380a3c2d6d03c181e1856a2076f0b19058e822fc072702ad04c0403fe064211d6801ec283c01fe003c808ec04742bbd007186bd82a5c32460071023440c1614fe154e8178c0d0c059f013501c940b261fea09668163c27d413da028d873180a2e2f3a01848144c2aec1586086f05118287411b608f30142c31742dfd006780338571a048f086d0437824e4113e08a1066984094132210c10689820fc286e0501027c822fc1212169d050c8016c00fe0fd300278236c1552168c80dbc2aec0aa204a7057a806d6164a167a80d6c5aac083501ab85ad8166402c210aa80d3c123426bd016585ab81b3421fe076305b8847b202af086f045082524026f168f05e2403760bca063d0a744035e10da086f049c8227c11420cd308128264421820d13041f826fc2d36169f044583f741291001384c085c14050a098703be81ad4296a0e4f01678236a000f0cc706a48351c12de0247000382524283217ff00ab8088400260981059f82ccc1672028b08208259a0027001304b382cb4166201a7017880a1200270013059b80a14051602f100da806b2002701ab00d3806d405e2028c8003c25bc048e0d4306a68352c1a920d470436821bc1272089f04508334c204a099108608344c107e0b3d059d82cbc166a098104b386024000d) (ReplayFast.packedGroup 3 0x48900e9c287c11b5018984fd821bc114216c5050d828a4144a0a21047982604117e08db00c482aa4085201d3036a81b3401ce0493020a8126c15ad01d38437822842d8a08bf046d810a41e8e0aa90acf8119c08da04150bfd845e4093e0ad703688124a03130a1b0479828a4130206bb04b381adc130e06bd05108236c144a08bf001a827dc13c209fb04f4820fc10da086f049c8227c11420cd308128264421820d130b4d85b142cfa15b305598111c21ce0f6700b782424000a0213028081064082a139104ac813bc123601890236810b403a601bf068e8056c02ce0f1f04a44074e026a09390436856cc10de08a10b3e8260404fa026f0141825dc12f60571059f83e7c1d6209490a1a82614225a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14f9048d80084042600ef02808106409f208bf04848287c00c208db055485b64093613630945810f416b2135b0822805b402de058c8109c24bc13f6054f076b814cc1552) (ReplayFast.packedGroup 0 0xef836a81b340dae))))
def a18 : List (Nat × Nat) := [(3,0x7c03501a2078030814009a0300100038018008), (9,0x5801f00e8070034019e07803801b40c205c02c014009a020), (26,0x3e01de09904b81e0062019), (30,0x8c02600b00410148064028008), (51,0x2d810c07f02b811807c03801b80bc010007), (56,0x13607402e016c0b0054825c11008704201fc0d205702080e006e018), (107,0x3e01d00e106803180f0009), (110,0x4001fe0e106b835419a0a0), (115,0x3e01de0ec05c02c015e09904281e0058028), (119,0x8003e01e20ef07483981820b00578288140099049022010c08503c01a009e040018806401c007), (127,0x15406a01f40c205802a813406a005), (142,0x14004001f408203e01b80d4060020), (155,0x7403541a00c90630288124048), (159,0xfe07c038019e0c105f82dc15a0a7050021c0fa07802b813805e019), (171,0x3e01d00d506803180f0048), (178,0x2000ff07883b41d20de06b82f814407e), (196,0x3e01de09903c0104062019), (211,0xfc076830417a0ba05a027011a07d), (212,0x7883bc1d20dc066832818804c), (213,0x3b41900c50468210092005), (214,0x10006d03601820b8058028013c0990490220080018), (218,0x1b40bd0558278138092), (219,0x10007703681820be05802bc14009e049023408002e), (233,0xf805601e0062029), (270,0x2020f807782dc15a09904281e0062028), (272,0x1c00c806282000fa0680308154092031), (291,0x12807c030417209904681e006e02f), (322,0xda068030417a0af0568248118088), (324,0xf806d030417a08f04401e00e2031), (325,0x15a02900c803401600a004d0248028010006), (326,0x15a02900c803401600ae0500268124014008), (334,0x7883a41b80db068033c19a0c6062023809c04c), (355,0xad014806401a00b0057026812404200a), (356,0x14e07c03380f006e02f015c09200e), (359,0x17e07f02000fe07a03b0178082037), (376,0x17e07f02000fe07a02f015c082037), (386,0xb805b028013c099046822010a018), (415,0x32010c068030815c0920370130038010007), (436,0x12807c02a00f006802080dc05e008), (457,0x1f00f003c01a4092029), (475,0x1f00b105681e00d2049), (480,0x170076833415a07d03881a00a0041), (481,0xad00e004c02000c205e02c014007003701a80c403200a), (489,0x3fc1820bc05802a4132040), (492,0x3681820bb05802bc15a0a604e024811c02e), (493,0x6d030415e0ad053028412402e), (506,0x2a0130068030812406a0300148064010005), (512,0xde06c035c1a40c604f02600ac007), (525,0x7a03cc1780b805b82d4128034), (526,0x7983541780b805b82d4128034), (528,0x7f03e01ee0f207303580f0057), (530,0xa003000fa04101b80bc040019), (562,0x7e83e01e20b505202140f002c), (573,0x3e01de0ec07403801a00a0044021410007802f00c4052019), (576,0x8c02600aa04902080d4032008), (577,0x7f83dc1de0c105c02c0140040), (582,0x7f038010007f03e81d80dc061027813407c020), (586,0x2020f8077830417a0b805b028013209404281e0062028), (594,0x68033017a0b0052828011c088), (595,0x1f00a905282140f002c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf00c48021c1272086d0ad9824bc161609f704f0827ec13e609e9041f8227c19a6102504c8843041a26169b0023860640f2a077b04bd84124130e1295006c8286411e606bb05598259c27220fc7013782f7c12b2029b00b78056c030a13e1003a8127429fe019182a9805fe0a260908806cc412412f609390436856cc10de08a10b3e820fc113e0cd308128264421820d130b4d822fc2afe0467023482424085a0a93000284e4412b2015b068f83072019f09fb051382874117e150f0873823ca008f086f045085b1413f6093904368006c2b66004904a4801140312092f0a908242400ae00050585815340a2e1047060b8153c006a167d0043827a4107e089f066984094132210c1068985a6c1dc214dd04ac8056c1a4a004704c3832840eba053503ac859fc123608f3006c84394143206c70aba822fc1f1e096f08db84332008f08a10437827ec0312092f000d859f4006a0087003e8259c107e086d049c8227c19a6102504c8843041a26169b0ad98252412b2015b04f483474008a004904fb82784252a10010023825dc0be205eb04bd8587412dd007d859982ad42db1005780278015c1be5004784978084c252a09fb05858153c0ebe1657060b824e410da15b30437822842cfa09f704f0827a42d8a0d17068e838e4008e08f3050c822fc25f20469048d8151c068e0343057e85ca412ed0047849782c2c0a9e086f045085b140d760ed7024e802e4037d00458024800d40312086f04508006c2cfa0087049c821b42b66092f0585827dc13c209fb04f9827a4107e089f066984094132210c1068985a6c2d8a004702808106409d604f9045f8246c12120a19050f8289c000a004f04798236c1d9606bd035d82acc130e096709c88084c12b2015b094383c541a2e0d25068e8347c037e016f09f085104093a007d00bf80114031a136700628032c019e0e3880c6c1e54032100ef876f81b720093003500c4821bc1142001b0b3e8021c1272086d0ad9824bc161609f704f0827ec13d2083f044f8334c204a099108608344c2d3616c506ba81b540092004702808106409d604f9045f8246c12120a19050f80014009e08f3046d81adc0d7a06bb05598261c12ce139101098256401de01bf00b784f842882007d069084a1c309e09488077c236c10de08a10b3e82acc27220959035d8259c0d6e0987010981b5425d606bd045f824e410da15b304848013c0d9a06d306ba80e8c039201cf068e801f402b6016704a485b240cde097709f480d0c1db60e3909b38366a0093003500c4821bc1142001b0b3e8021c0daa06d306ba824e410da15b3049782c2c13ee09e104fd85b140a9e1657007782864143e08f3046d81adc0d7a06bb0559853e4093a152104c38259c2722091b09f08242402de095900278012424d2058104bb8084c068601bf01d1838e201df0189049782c2c13f600350437822840036167d004381b4c0a9a0b63049c821b42b6616c5045f819ec129200ef046d8285c11e606b7035e81aec088e10e704c38259c313a0471086a805bc0972039f0779403be006a01890437822840036167d0043822fc0cf609490338824bc161609fb0369815340d9a06d506ba824e410da15b30b628548412120005007782aec15620a930b7f8562400920959072f85efc2ace016102b282d241eb61501032e84122009309390436856cc000a094904fd8056c2a0200488077c24e410da001b0ad980624125e00350437822842cfa008703698548412120005045f819ec1292067104fd82c2c0a9e1657060b815340daa0d7504fb827cc107e089f066984094132210c1068985a6c2d8a13910b6c82564090a015b02388112c15360447048d803640092022d012680614031a01f9014d83d74004e09770073817ac203210df04c38151c2e0a0afd09c185f0a01cf00ff04b7401261292092f0585820fc10da086f049c8227c11420cd308128264421820d130b4d825ec2d6205ff002480e9412dd0087849782c2c13ee09e104fd821bc114216c504c08289c143a0a23045f823cc11b60501087382acc088e16bf05b2811c4300e0b590a8181a042266098709f884a3c0aea10bf016c80eac12ce09590bc080b0406221066800dc0624125e0b0b04fd821bc114216c50acf8006c13020a27050e8288c117e08f3046d81404155204290b5f8039c229e0f4705b18601c16de0b570bfd845e4093e0681004382e3c251e06a6800dc567c14ea0189049782c2c006a09fb041f821b410de0939044f8228419a6102504c8843041a26169b0b62803bc11e60a17050c8236c117e0aa9021481404228612090764811c41cce0eb5010e838bc194206d50366826141292054f04848261c2db204930b4c82de42d8e05a502d5809d4150e03dd000d836ec12de03210362409d6129205010585827dc13e6083f0436821bc1272089f04508334c204a099108608344c2d3616c5077983aac0092153d00c2807e4053603ad04bd809d404bd03ad8024817fc09c2096e813ac27dc13e60cd308128264410da083f043785a24113e09390450825ec2e0a021b813a8521a01df0189049782c2c13f6086f045085b1401de021b045f81404241217f7023482a14093a0553024a8153a043700ef035d8259c0d6e0987035e8567c0312092f0585827dc10de08a10b628086c075a0061048d8387430320795036781b6412f6026f023d40eb60312092f05858287c11b609f7035e81aec0d6e098700778086c1d6e098504b38567c14ea083f0436821bc1272089f04508334c204a099108608344c2d3616c50c0d825dc0506039f010983f2c0042091b070e860640f2a06cf036c811ea073f096704fb8278413e605f902f8825ec075a12368141c21bc114216c500b68602c02de0bd104a44086e12ce159f053a820fc10da086f049c8227c11420cd308128264421820d130b4d85b14083204eb048d8008400c2021307e5805b402de09490c0581622042716610137825ea01df06bb04b381acc2b3e0a7500c4824bc161609e104fd821bc114216c506ba81b4c01dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1bf00b785b2c27c2091b024e8154c0a26090900028015c1a3e0c290ac0825da01b30b3d0437822842cfa092f045f8543c1f1e0cb505498395427220ee10c0c81e5401b21423094f401d610de08a1003a4011e0092086f04508006c2cfa094900228011c11b60075850f8285c117e16d104794011e10de08a10b62800d40036167d002482524008a) (ReplayFast.packedGroup 1 0x73e0d7a06bb055984bac293a098704b383b8412b2181903ca825ec049a026f07cc80a3c053e))))
def a19 : List (Nat × Nat) := [(13,0x3e01de09904281e0062019), (34,0xf807782e413207d03c0124062019), (35,0x7c03bc19009903e81e0062019), (36,0x7c03bc1d209903e81e0062019), (43,0xf807402e016008803c00d404a005), (58,0x3e01d00b804381e006202d), (62,0xf106783041600a204c8248118087), (67,0x1f00f0077826412c08703e81e0080031), (103,0xf807402e012c08804381e00e2031), (108,0x1f00f107403241700b0056828011008403e81e00e0040014008003200c), (115,0x2a80f806a01f40f006102c013406a005), (119,0x8003c41d00d006082f81600ad05002340e0040), (191,0x1f00c105e82b40f0034), (198,0x16008083e01e20c103c017809a020), (200,0x1f00c105f02e01600ad05001e0080034), (231,0x56807f03e01e20ef07403401920c105c02c015e0ad050026412c08804382100fa0780380140080029010006401c00c005002000c005), (265,0x7c03c41b00c103f81e00be04f), (269,0x1bb8afa0a203f81f40c205f02e8108074022), (321,0xf807883a01ae09903c013c08e007)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0b0b628595c027a054f04798502c08220419097581f1c0b9616af02ce80b4200b7092f089a8242410da086f049c8227c11420cd308128264421820d13041f8265c2d420005001a8236c13860a750b4d8012c009e0027069080834019200b5004f803d40f0e0b2305858006c2d8a0ca1035b81aa40d6a06af048d823cc23860967002d8011413b200ab0b2f8153c0aa20c750205810640a3e11cb006282e5c019600cd01b781a4c00fe01a500e184f8402de01cb0892818bc03da056102e54072e10da086f049c8227c11420cd308128264421820d13041f8265c2d42096f0a1e8408c03c601db04a4847140406097680e1c14740f0e0abb055885a5c2d7a110300dfc50f41cbd007f846d824bc226a09090436821bc1272089f04508334c204a099108608344c107e09970b508270c013e051f05cb81a4c14ea004b03c382c8c12b216af08fa84a1c220216d904b782524240a0ab1089286282009f06b9094a8261a004f083f0436821bc1272089f04508334c204a099108608344c2d36001b0497844d4121200f5001a8236c0096007f093f8265c2d420b9b06ba81e1c16460b0b00df8246c00b6002704798595c0d6e06ad035d82acc0956055104c38013c164a0fc903e385112037f092f089a8242411b6004b053a821b410de0939044f8228419a6102504c8843041a26083f04cb85a84138600050b4d803d400fe127f002282e6c1aea0787059182c2c2d1216c50a7c8053c19420d9504798261c0a3e01bf04ac85abc00fa16d904b38276c152a0a3100b38346c1a460d1d081a8385c3101016780b38056c0b16094880dfc236c0096007f093f821b410de0939044f8228419a6102504c8843041a26083f04cb85a8417360d7504e1829d42d8a0fc9064b80be405e60dd704a4846f42382162300e584fc412ee096f095e8259c04fa016f06f64009e125e11350484800d411b6004b053a821b410de0939044f8228419a6102504c8843041a26083f04cb85a84138600050b4d8006c01ea007f093f8011417360d7503c382c8c2d8a005b047981adc0d76098704b38013c1f920c97017b82524237a11c104bb825bc004e0343013e8085c071e175f068b805bc2579004f849782c2c10de08a10b62820fc10da0939044f8334c204a099108608344c2d360909007a8236c0096007f002d823cc14ea09970b508270c000a127f002284bac12ce0ab305cd835d41646168904ac85abc2892054d05008102c083213e10109805bc009e016700ad8161c1291004f85188270c009616ad0692806fc0386060f04eb846ca008b083f0436821bc1272089f04508334c204a099108608344c2d3609fd059c82cfc039d00358497844d4121200f503c382c8c1616001b041f821b410de0939044f8228419a6102504c8843041a26169b0b62814641d6e0d9502a88106412360035002581f340f96004f04cb829d42d4209c30002801141736007f06ba850cc2e760eb107e4827f4039f0b3d005c825ec12b209490116858a2008b092f089a8242410da086f049c8227c11420cd308128264421820d13041f85b1400360b0b059181e1c0a320551075b810641b2a091b001a81f2c009e09970b508001413860a7503e68012c081604110b4d802d41a4201cf03e482d8c0daa01f904798470c00b6165f04ed82764272213e104b3825640ad6004480fcc21b410de0939044f8228419a6102504c8843041a26083f04cb85a8414ea092f028c81e1c0d5a0ab309c884dbc12b216a308fa825bc224a0fb48027c595c01ea0b23041f821b410de0939044f8228419a6102504c8843041a26169b0b4584f4400420061055483f4c016a0049035b81aec0942098704b382b5c042609fd0c0583f2a00930e3f0479400d6125e0b2303c382c2c0a3205510b2b8365412360691089a8242401ea001b041f821b410de0939044f8228419a6102504c8843041a26169b001a85a2c27a2006105548469c0922043d024c85b3c00fe08f303e2845a2006b092f059181e1c1616051902a88595c1b2a091b075b8102c0d2211350484803d40036083f0436821bc1272089f04508334c204a099108608344c2d3616c504cb829d42d4200050027800d411e6005b003f802d4009201cf05b18470c03f2066f09f884fa412ce0fe1017485f5203f30949082284a1c16b2111304ac4073e0f0e0b230b9d83f2403130b3d002282562009300b5048d823cc00b6086d0437824e4113e08a1066984094132210c10689820fc132e16a1053a80bac18f600ab04b38276c0d62139108e18256427e20045894382522006b0b2303c382c2c0a320551075b81a44226a0edb024c8442c09220b5905af82b2c1556173b0b5181fdc0e9e0b4503a54006e10de086d049c8228413f6003500c4824bc1616001b0b3e856cc008a098500248073c14320a1f0513823cc11b60981028c81a440f0e0eb7089a815441db61795088682422039f003500c4821bc1142001b0b3e80114130a004905b1824bc161609e104fd85b14117e05010c0383674039e0981050e8288c11e608db029a8111c21ce0499028c841ac130e138502a6825ec0d02181906d584fc40aea097704b385e04053e17f080e7c22fc1272086d0ad9821bc1142167d0497827ec20c20eb7046d8627401b30a170043c111c11e50049849782c2c10de08a10b6280124117e05010067801d413020eb7046d40126125e09fb050c8287c144e08f3046d826040a32069103c381544220e173a8023c2b2c09210045849c821b4003615b30437822842cfa01890497800d413ee09e104f4820fc113e0cd308128264421820d130b4d85b14010e0049002382cf401b20501020c813ac09f20045045f8246c121211bd02c381624143200050027825dc2506057502b5823cc1a320d1d04b381adc0d7a0c2900df8261c2cc2097a806cc00d40312086f04508006c2cfa0087002382cf400920997049c821b42b66092f0585827dc13c209fb04f9827a4107e089f066984094132210c1068985a6c2d8a00cf003a8236c01b20a19047983b2c039d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9090436821bc1272089f04508334c204a099108608344c107e09970b508270c0a3e0b9703498012c2242009b04c3829d40f0e0b23058585b14068200ab006585abc25d616d904798033613b6158e8065c1a4c034a0bf305f081fd405ea03948055c236c10da086f049c8227c11420cd308128264421820d13041f8265c2d4209c3053a824bc1646) (ReplayFast.packedGroup 0 0x2fc367405a2005f0b2f85a44034209df04ea83554207900ab846d824bc226a))))
def a20 : List (Nat × Nat) := [(13,0x1f00ef04c81e0062019), (19,0x12807e83e01e20ef054026410e0780370100052019), (26,0x3f41f00f107782b415009903c0100052019), (34,0x7c03c41a20a604c82100f002400c8050018005), (35,0x3b01a20bc05802b415402c), (36,0x12e07c02b80f006e01f00c0052007), (39,0xf807883bc0f006f), (45,0x7f83f41f00f107782a013208703c0100052019), (47,0xb7857d0b604b82520fd07783b01820b805b82c014009c04901f00e006e03681a80ce064022810007803001780a402800c), (63,0x9483fc1fa0f807883a81cc0d006602f415809904381f00f004001800a4028008), (67,0x1f00a9053821c0f002e), (85,0x2fc16c09704b02540fe07e83e01e80f106a83401880bd056026410e07c03c01b80ce06402a011408003a01b80c0052019), (102,0x9702b811e07f03700dc05e029), (108,0x3e01520a704381e006202d), (179,0xf8074034018c08803c013408a005), (196,0x4a41f00f106883301080780120050010005), (223,0xec06d83501a00cd046013008a005)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf309ee40116161a0d80801dc0c9c0dfa096e801ac14842595002784e28276414620d4e8000c054413860a0f05008000402420bc90b3483452003706710a32400360232014b00a08328a0017001b041f821b410de0939044f8228419a6102504c8843041a26169b0b62824bc16160b2303c3844d4121200f5000581eec0a02179503e0836741d6e07a9028e8595c11b6004b00068009c0d6606ad035d853e42d26049d02508259c140a003504cb829d42d4209c30002801141dae001f097481b342af60671030f82524294e075103de844941d46102304b7400d6123608db049782c8c2f2a07a90280803d4107e086d0437824e4113e08a1066984094132210c1068985a6c2d1613d10030844dc1fae095906ba828c407120a810b6c82cf430b209488013c0034125e1135048482c2c00160501075b8236c00960b2306ce8595c0f7600f503c38013c0036083f0436821bc1272089f04508334c204a099108608344c2d3608f3001385a2c009209d107db802dc1aea0fc904ac8272c24ba07b9036e8402413fa14a304bd4009e001a092f089a824241616000b028083adc11b6004b0591836740f0e179500278006c10da086f049c8227c11420cd308128264421820d13041f8265c14ea16a104e180014006a16af0013801f413fa0b3f00228259c12f6045304ec852942cbd00358497844d41212086d0437824e4113e08a1066984094132210c10689820fc132e16a1000282c2c00160501075b8236c13860a7500068012c0f0e0b230bca814740f520d9d03e081eec01ea169b034784c5c0f5e0fc904a482d8c1aea06710a0d8246c0a62169102de8187c0ea207bd075181eac204617b50892825ba004f09090436821bc1272089f04508334c204a099108608344c107e09970b508001411b609c3053a8012c0a0207bb007a81e1c16460b0b0b4d825642d5e007d072a85b6412ce09db05188007c1aea157b04a48056c1a4e10350010c00ec0309001f836e82f0c0711000d8497844d412120b0b0005814041d6e08db002582c8c1b3a165703c385e540a3a07a903e0803d4009e001b041f821b410de0939044f8228419a6102504c8843041a26169b004f802d40192000d002485a2c2b3e16a104e180014172e11cb002f81ee40f7a001f035481abc0eb2167f08b3801fa001b092f089a824241616000b028083adc11b6004b03c382c8c2f2a051d06ce820fc10da086f049c8227c11420cd308128264421820d130b4d81adc0d7614f902998259c1236000d04cb829d4003e16a100028017a001b083f0436821bc1272089f04508334c204a099108608344c2d36168b009e85a9400c212670010825241a760977033d80a0a0017092f089a8242401ea0787059182c2c009e001b041f821b410de0939044f8228419a6102504c8843041a26169b0b62800d411b600270b4584f4400c20fd3005a804f412920b3d004d8002c001a096f02ac8180c0106058d080d836741de605d30b2b82bdc242614f90024404f6016a086d0437824e4113e08a1066984094132210c10689820fc2d160061049782c8c1616004f000d85a6c034a08f30024827442cbe054f02758246c0042013d069d8261c02da06b504b34069610da086f049c8227c11420cd308128264421820d13041f85a2c125e169b035d853e412ce091b04e983f7a00c3092f002ec018400ba00c5848d853e411e5009b801384f44006a08db0497844d4121200f503c382c8c1616086f045085b14013609cd04e585b6412b2068f02aa836ec010605a5076b85664240d009b8064802d4004e13d10436821bc1272089f04508334c204a099108608344c107e168b0497844d412120035046d8012c01ea0b2305858013c0036009b02758020c1236065b02ae815540c1e006104ed803140b5a06bb035a837a400920189809e8261a018b095900e4806c401ea083f0436821bc1272089f04508334c204a099108608344c2d36168904b3828c431020fcc804dc0324016a009f0436821bc1272089f04508334c204a099108608344c107e00270b45824bc226a0909001a8236c009600f503c382c8c1616004f000d85a6c1b3a0bb50b2b8147c23960049006282e5c013611210536829440d6e04a30a7c812641456140b04c38246c1fa2034106b54020e10da086f049c8227c11420cd308128264421820d13041f85a2c003616c5020c813ac0b1a0587048d835d40042005b04b381aec1b3e056d0479838ec12ed005b8436821bc1272089f04508334c204a099108608344c107e168b00b784d82004f092f089a82424006a08db002581e1c16460b0b0027820fc10da086f049c8227c11420cd308128264421820d130b4d85b14132e0a750b508270c000a002700418348400b600cb002f8007c0a9a0d9502088102c0832091b00c482524238a058d04bb82a5418520ad704bd806862ad6065880c4c29d410da086f049c8227c11420cd308128264421820d13041f8265c2d42005f06908032c250e111504ac825bc0d1e062f02cf832240b960abb05bb8449416d2016385b584f8200bf0b3900c44007e113e08a104978143c12720cd308128264419d60ce70671842ec003608db0436821bc21820d13041f8265c2d4209c3089a824240096009f028f8026c01ea000500648031414560cff066d826341a1211cb028e829d42d360d2100658020c0f0e0b23058585a2400be096f08118058c2572094908e28256412ee00ab0508830a432ae0d55048d8007c207a04eb00b0c5a441b3900ab8953825ea00bf089f0450824bc0a1e093906698409413220ceb06738338c2176001b046d821b410de10c10689820fc132e16a104e1844d41212004b004f8147c013600f5000280324018a0a2b067f8336c131a0d0908e582e5c06de0a510536844840a3a0a750b4d83484019600b501ce8013c0dfa01ed019580cc4066a0bcf00558017a0197128300b08252200bf0939044f82f3c066a03330349802d4125e0787059182c2c009e001b0436820fc10de1689048d8501429f204eb03e88017c11e5) (ReplayFast.packedGroup 2 0x113b04c2403d60a120103045f40326189a10f70b3e402de13020a3d0450821bc2d0614c10180811c4145217f8805ac60043019009f81178184412f5009b8436821bc1272089f04508334c204a099108608344c107e09490b4f80614030e102300b5825bc0bd609768041c2afc080e13e08002c08dc000a0e78803fc0ac43009005f829f845820097))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x18504cd85a82027b029b04a4827ac13ca09dd0436821bc1272089f04508334c204a099108608344c107e16890b4584f4402e20d3900c5800b4034614870090c25640207) (ReplayFast.packedGroup 0 0x13d809e80f5c130a069700a5c291c06e9014184f5827942bd6))))
def a21 : List (Nat × Nat) := [(0,0xa082b010804d02080c005a02400e8064010005), (2,0xd906402100d0050024811006a02400c8030010005), (5,0xfd07c03c41de09903c0100052019), (6,0x14006001fc08203801a80c005a020), (13,0x3d01e20ec072831016a0a9), (15,0x4001fa0f107403401700b405802a414c0a204902100e0024), (16,0x2900c804c81a00a00490220084032008), (19,0x21009e04d02200c005e0240100050010005), (26,0x2000fd07d03b01d40e605a82b414407c), (29,0x1fa0f807a81e00ea035), (34,0x2000e106e0324132060), (37,0x1a80bd05a026012a014), (45,0x7c031c15008603c01a009e03801b80c0052016), (46,0x10007c030413207802000a404e007), (47,0x1fe0ea07202e016e0b20578298144036), (48,0x8003e013207802000a404e007), (63,0xf807481e00d2029), (65,0x36418c0a60508264110087), (77,0x5201f00d9064026410e07803401600a004f), (79,0x1f00d904c81e00b2049), (85,0x10007e83e01a00cd06482640f0060), (90,0xf805782a414009904081e00e2061), (91,0x17007c03c01600a9053029013208003c01b80d0049), (98,0x8003e018209903c010006c02e), (100,0x6c03541a00b805802881400990490230110018), (101,0xf806281e008a005), (122,0x1f00b904c81e0082039), (129,0x7c03c41aa0cd04281f00f004c), (144,0x3e01e20d504281f00f004c), (158,0x2f816108083f01f00f1076835419a0c804301e00c205b02c015c09604101e00e804c00d), (160,0xad014806401a00c205802b812401a00a), (165,0x17c07e02000fa06c02e016c09603c), (176,0x1fa0da06082e016e0b00500270124040), (177,0x3bc1ce0c604b0238110087), (196,0x1fc0f803c00fc06e02f), (208,0x2000fd07083601a00ac050023410e060)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4d096d400b6125e0a2104bd825241476174f014d80a6404d203bb0436821bc1272089f04508334c204a099108608344c107e169f0b62804ec028e002d06a48273c13ae168b04b38048c01be091b007880ab400fe01258343826020247086d0437824e4113e08a1066984094132210c10689820fc1292169f045f8439c2da218070a96400b613ba09c306ac800b42d4100d58303817fc0c0605eb04bb8101c082600c70484825ec12920a3b0585824bc130e174f0134827e410da086f049c8227c11420cd308128264421820d13041f85a7c07d60ceb06738338c21761689050d8066c01aa01230092826140df604c1009c83d0c13aa107f06a4800b4138616a0809cc2c2c125e097b04bb82524147609870ba780a642b8a029b01d3809a407760aff056982b44157e086d0437824e4113e08a1066984094132210c10689820fc2d3e16c306d0812bc1236105d07088037c05ce02e504c0822fc173a0dd909888199c2a5a1550806ac17ac12ee05ff04bd8180c12920987051d82c2c125e06070ba780a7c027a09f900cd8101c082600c7048480c54053603bb056982b44158e0abf0436821bc1272089f04508334c204a099108608344c107e169f01f585b1411b60523006a8070402720d750af58061c030a168b0b50805cc0196015b09f0825642106154505b385b0c02bf102b0859404e61292097b051d824bc130e03bb0ba780c54121208db006a8148c053e013d014c8571402720a1b014d80e9c04d2086d0437824e4113e08a1066984094132210c10689820fc2d3e016b006f8246c083a01c3075480ab41f5e02d70713857ac030a069901c880e3c2d42015b00af829bc06da0a6108974070e0d62145c80e0c10e40d1a12e680b5c2f4c117d00d584c08035419a208bf015782f4a028b097b04978261c077608a106ba8047c055a0f95045f404f61476096700b58402a023f06870ab0403c612f60949051d821b410de0939044f8228419a6102504c8843041a26083f0b4f85b141d3615eb00c38259c0386168a806ac12ec130100c784bd8252414760b0b04978261c2e9e029904fc80354033600c70ae2403561142086f0b62825ec12920a3b04fc82afc15a20b0b04c38046411b6092f0ba780c54053203bb0669840941322086d041f85a24113e0939047980354117e0a25007881b8c028e014504c2804d4021a091b050285b0c2de613390348864a4130100d584798228410de16c504bd82524147609f9055f82b4416160987008c8236c125e174f01d380a6404d203bb057f82b1c027a091b082e80354026a0ffd06218051c130a011f051283dfc245616bf094a811841c09013d84798228410de16c504bd82524147609f9055f82b4416160119046d824bc2e9e029b014c80eec158e086d049c8227c19a6102504c8843041a26083f0b4f85a24088a0ca70b6182814027a01c1051283dfc1d76114f074d857ac030e167d04b38070e0af616ca80e0c043402920d8b008dc50c42e0d010d806380434023601b180a3805c6027610d8809ec236c125e086f0450810ac08e216850512803c40dc60b5700a283ca4130901198497825ec2e9e029901dd8228414421715008c805241b1608bf00cd850c4123608f30983811142e0e0b590649400be1406092f05108046412b209930c4c825ec12920a3b0436821bc1272089f04508334c204a099108608344c107e169f04b3800bc089a00c1009e8261c0776174f00cd80a6411e60d8b029b85c1a027b0aed0497828841326189908a881c640d8604d7026f812b411e609d106628627a005f09670576824bc1442011904c9862641292017104cb825ec1476086d0437824e4113e08a1066984094132210c10689820fc2d3e013d02278111411e609d100cd8261c22a20091038a812cc09b6002f06958627a033703bb0aa485d3a027b096704978264c3132094900b88265c12f60a3b0450804f4130e03bb0ba780a6402920cab06c5850c4031717070479404f615da1151004881c54020704b3026f40306125e095904bd8252414760cd308128264410da083f043785a24113e093904508271c22f6010301438097c07a200c08081c24bc12b209490436821bc1272089f04508334c204a099108608344c107e0299014d80504300e0469015681b8c0183010304c040246165a10b30935800c60b2201068011c180c129209e50303827ac053605eb04bb805c4031609930c4c8228410de16c5045f83af411b609cb04ac8271c139a1387021782424086a0433041f821b41272089f066984094132210c10689817fc12f601410c0381424149e056304cb80c5405420297014a80a7c07d609e904ee833ac19ce0ce3085d85a2419da026700d2834e40046002f0018800b412360423064982b44161612e30479811a4125e0d0902268031c131a0cdb066f842e419c20ce50569845f419fe0ce9009e843641a16019b004880aec057a140100f7807b403ba00c10104812d414e6140480cdc27ac13ba0a55052b80714015f0a43010440246139609eb04f482774139a02b9016d80f44038a00af02c98066c01221087068781a14060501a584e5822fc300e0a4f04c9862640ac6097704f5827a4113e093904d38296c2ff60207010082ecc08d201dd05388260416260b1f0a00823cc125e0d6d01e884772027b05ff04bd817ac12ee026703018252413ca060704f580a6c02e2018b04c9862641142086f0b62822fc1d7a08db04e5820fc10da0939044f8334c204a099108608344c02820a4f02b180a84053e09dd0b0d8070414aa0a65009e8269c034702070100805b603ba0151853883a62027b05ff04bd817ac12ee026703018252402e2029f04ee827ac0382161b04f28181c0536018b04c9862641142086f0b62822fc1d7a08db04e582564138e09cd09c3810bc1212083f0436824e4113e0cd308128264421820d1300a08601c0a120997014a80e0c07d609e90b44834e40046002f0018800b412360423064982b44161608f3049780b6c299600c708be826040dbe0b9d0370804f421b1) (ReplayFast.packedGroup 2 0x9870a18804d402720455048d400b6140a08f304bb825ec12920a3b04978261c2e9e029b014c80eec10da086f049c8227c11420cd308128264421820d13041f85a7c19d60ce70671842ec2d120a21001683d0c02920d8b0a18804c4123610d900788271c1a920139022a811142d4a08bf061d8259c055a0124809cc246c11e60987045085c1c2afa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29b014c80eec1142086f0b62821b41272089f066984094132210c10689820fc132e013100a38037c123600f10b65830ec055a098100a283aa4026b06b3086a404c611e6) (ReplayFast.packedGroup 0 0x1bf0949051d8261c2e9e))))
def a22 : List (Nat × Nat) := [(17,0x5841f00d906a82640f004f01c80a001a007), (22,0x7f03f41f00e006d83581900c005c02c013c09c04c825811c07802c00b805a020), (23,0x7c03901c00d506403001760b805b82c015209c04b023811007802c015c09c04c01a80b4040007), (24,0x3b81d60e6068033c19a0c8047021809c046), (72,0x7f83c81cc0e406783341900a2047021809c046), (87,0x15606b01d80bc05b02c015c096046), (96,0x7c03801aa0c806002e01600a9053022010a07802c015c09803a01a80b404000d), (99,0x7f03e01c00c805c028413209603c01600ae035), (106,0x7f03e01b20d505082640f002f), (111,0x1fc0f807003581a00c806002e01600af054026412c08e04381e00c205802b810406803001700b0052020), (120,0x14807c03801900b7057826410007803401600ae020), (129,0x7b03cc17c0bb05c02dc14c096), (134,0x1bb8afa140060028810007f02d010808203d01a80c0044020), (140,0x7c03801800b8058025811c08803f81e00b005702800d405a020), (141,0xe405c02dc1600af053028812c08e02080fc06c02e), (143,0x3f81f00f1074038019e0c005802bc100070), (145,0xa403e01900b8057825811008703c01600a0028), (146,0x3f41f00e806782bc0f0070), (152,0x7f03e01ac0b8058025811c08703c010407e02e), (154,0x7883bc1ac0ce064031c15e049), (156,0x7f03e01ac0be05c02c014c09604701e006c02e), (158,0x14e07c03380fe078030815c09202f), (168,0x6201dc0d406603201500a604c0228108044004), (175,0x3a81cc0e406a82f01760b805a8288128034), (181,0x7c03a01700b505682200f0028), (182,0x6a83100ee06a03301900a604c0228108044004), (184,0x1bb8afa0a203f816808404101f80e804401c), (197,0xf807202f81700b7058029814409604701e006c02e), (205,0x38018007f03081600ae05002080f005e020), (209,0x15606b035418806a03301900bc05802b813008c045021008802c004), (210,0x5c02ac0f806b035417008803c01a40c205e02c011808a02d014009c01a007), (216,0x37715f42800c005102000fe05a0210104074038018008804001c), (224,0x3c41ca0bc05a82b414202c), (225,0x1e40f1077839019e0a2)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x16c27e407d606fb00168236c193e00df029085f3427a100df8497822fc144a08f304bb8037c12f5
def a23 : List (Nat × Nat) := [(22,0x7f03f41f00e006d83641ac0d506803201800b805a82c014209e04e026412c08e03c016006802e), (111,0x7f03e01c00d606803201800b805802a0132096047021c0f005801a00b8058020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 3258 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 3258 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 3258 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 3258 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 3258 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 3258 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 3258 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val) < 3258 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val) < 3258 ∧ newAt (outRef (512+i.val)) = (512+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 48, outRef (576+i.val) < 3258 ∧ newAt (outRef (576+i.val)) = (576+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 624) : outRef (i) < 3258 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_5 : i < 320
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
      · by_cases hp3_4 : i < 256
        · have h := routePg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := routePg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
  · by_cases hp5_7 : i < 448
    · by_cases hp5_6 : i < 384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
    · by_cases hp7_8 : i < 512
      · have h := routePg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
      · by_cases hp8_9 : i < 576
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 624 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 624 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 624 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 624 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 624 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 624 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 624 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 624 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 624 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 624 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 624 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 624 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 624 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 624 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 624 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 624 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 624 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 624 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 624 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 624 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 624 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 624 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 624 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 624 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 624 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 624 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 624 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 624 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 624 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 624 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 624 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 624 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 624 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 624 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 624 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 624 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 624 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 624 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 624 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 624 → wantedMask (newAt (2496+i.val)) = get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 624 → wantedMask (newAt (2560+i.val)) = get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val) < 624 → wantedMask (newAt (2624+i.val)) = get4 s24 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val) < 624 → wantedMask (newAt (2688+i.val)) = get4 s24 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val) < 624 → wantedMask (newAt (2752+i.val)) = get4 s24 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 64, newAt (2816+i.val) < 624 → wantedMask (newAt (2816+i.val)) = get4 s24 (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg45 : ∀ i : Fin 64, newAt (2880+i.val) < 624 → wantedMask (newAt (2880+i.val)) = get4 s24 (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg46 : ∀ i : Fin 64, newAt (2944+i.val) < 624 → wantedMask (newAt (2944+i.val)) = get4 s24 (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg47 : ∀ i : Fin 64, newAt (3008+i.val) < 624 → wantedMask (newAt (3008+i.val)) = get4 s24 (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg48 : ∀ i : Fin 64, newAt (3072+i.val) < 624 → wantedMask (newAt (3072+i.val)) = get4 s24 (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg49 : ∀ i : Fin 64, newAt (3136+i.val) < 624 → wantedMask (newAt (3136+i.val)) = get4 s24 (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg50 : ∀ i : Fin 58, newAt (3200+i.val) < 624 → wantedMask (newAt (3200+i.val)) = get4 s24 (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 3258) : newAt (i) < 624 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_25 : i < 1600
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
        · by_cases hp21_23 : i < 1472
          · by_cases hp21_22 : i < 1408
            · have h := newPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
          · by_cases hp23_24 : i < 1536
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
  · by_cases hp25_38 : i < 2432
    · by_cases hp25_31 : i < 1984
      · by_cases hp25_28 : i < 1792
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
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases hp29_30 : i < 1920
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
      · by_cases hp31_34 : i < 2176
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
        · by_cases hp34_36 : i < 2304
          · by_cases hp34_35 : i < 2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
    · by_cases hp38_44 : i < 2816
      · by_cases hp38_41 : i < 2624
        · by_cases hp38_39 : i < 2496
          · have h := newPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases hp39_40 : i < 2560
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases hp41_42 : i < 2688
          · have h := newPg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases hp42_43 : i < 2752
            · have h := newPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := newPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
      · by_cases hp44_47 : i < 3008
        · by_cases hp44_45 : i < 2880
          · have h := newPg44 ⟨i-2816,by omega⟩
            rw [show 2816+(i-2816)=i by omega] at h
            exact h
          · by_cases hp45_46 : i < 2944
            · have h := newPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := newPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
        · by_cases hp47_49 : i < 3136
          · by_cases hp47_48 : i < 3072
            · have h := newPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := newPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
          · by_cases hp49_50 : i < 3200
            · have h := newPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := newPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9585
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9585 < 624 := by omega
    have rr := routeEq (i-9585) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9585+(i-9585) by omega]
    change Replay.Sat f (wantedMask (i-9585))
    rw [ne]
    exact good _
