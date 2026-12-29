import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x14c5cc211a446a121847112ec4ba2f2c9d82f4cbd92f28bc82f1dcaf0dd43760de439c0e144002d089d327449d028cca272720a3b28dca290988a3d097025b28b4258095ca24275c121047c9dc047411b273c118272c11727243140ce8325194022e193422a08a422703e40f503b80ed else 0x3258c953220fd93250eb92d187711f00b3d1dbcb202c7c76b3ad07a02c787b02cc476d3d147af2cc079c2c74e9b73c1cd67315cb33d1c612283062218606141990a4238dca417355cc43ac858d167c58e16505ea27985e838c4e2d38ac9fe139450013bc53b14cc53214e453814dca38) else (if page < 3 then 0x13284c74b292c64b15d0373f1ce57361cc772d43c70f203dc0f45184476829b47582944754293474119a052414004fc13d464c13c04ed18f4639cfb73c5ce4735dcc672d08d423888dc2364d673d30d6535f88903d448923598d763d2d0083288c8b3228860327cc9e2184ec13b00c89 else 0x24a4927253094e4ed54a822714a64ea94a4743c853514934021cc86c4d2533f53e9345203c7eb51188051f9c80449f5d247459cdc470462a18dc63347a066e7419cdb16b05fd46a91a94fc1d1473d1cda732450d46f850f14705411519d1373204951258497129134b13304c846852c8)) else (if page < 6 then (if page < 5 then 0x386ce184f6562a5861679586d61a593961659e8db04f14d994ef8dac4f10d9859e0daa5814da74ef4cbd333935d32f0cb94d48cca4d60cbb332535733113514d54cc74d516385878b714a94b6f4a80b6e2e4929f2db129a2db529c74bdd25747dd177421cff73d9ce97375ccc72e8922 else 0x74edd3774c9d29746dcec7385cd054b103640d167c74f1d365408ff5595d4f353fd64274d5d2d7485d197429cf8737dcce72f0f8b5318fa03e60f9458c96303c30f663d88f7452d4f653d8d4b03dccf643dc0e553ba4ed73ba14593b9dd3474c1d187425cde7334de937acdfb37ccded) else (if page < 7 then 0x648d92229559216480a58647dadb27e09f763358cc27d98cb27edac76329ac46325ac31c3070e1c7471620ac82a68b882520a1a0d6829a0e643867c19e190d643190b67e99ec180860518119ea18058af62b912b57551234495130574112757497b244f15d6451d129575113e57615dd else (if page < 8 then 0x3fe8ffe4085b1f408d01a4075b244081b686c7901f6d9d0226c89b6668d5a3468c9a386bd8fc268cda3a68ddb5f3ca4f2c6855ae539e4e8439fd9f46b4dad06d4db5134a0d3d34d1ae43184cd666a4cd56b359a86b24be96c3cbe72af8abf2b38ac62ee8bb76b7cbb06b09ac0295d924 else 0x709dc1666f53884e253994e413ca674599f4c4d3144c8931b4d8d9b14d919b04d859b366c92db6fd92d96fd52d86fcdbf248e523a490523e64b592c47c592b64a9bca46dd8d546ed8d36f018d146e58d069f50cd43590d343450cf40ed050699da646cddb336ce1a666de5b346e45b9a)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x6cf9c17706565d5999b2870256656c9d6686cb9c0c7021c73702dc0a721d61358f5afe6c11b006c09a8169bdc147111c545499a595491a577011c0770e5c037019c3870094c953394cc69094e96901a4553a9a4853b9a41691da445215a2250c5427507141e50919fe6f11bc36f093f8 else 0x6185bad71a5bae71b1bb1725d84d612184761198546e5d8045ffd7fd5ff17fa5fedb9d6e797cb6e55c585e857ba5ce574e5d41b695cc97346db1b6e70edb7170f9b6a6dc1c3d6d156e75bb96ec5ba570a5c3dc1f5c4970e7081c825c4166a5a096855a1db3c6ce5b3f7061b3b6d09c1b) else (if page < 12 then 0x2d24b2a2ca4a4c2924820201c7fe1ff07fb1fe87f91f707d21f447c91e207841e047771dd47741dcc5ff178c5e272a184f72997af5c916fa7245c8d5855c6754e550a5345c3f50e1c0e6ffdbf06f75bc946050ed40f10016e11b726d79b2f31ddb092bb1ada287c9c31d14640679185b else 0x1b006bf1aec6a31a558285d645685a88567159547b4e74f20319455b156044d113044010f57035bf53c84d793384cdd2a946c513744d51244475114441910444090fa402cf5e3b94ee33b24e433684d923618bdc2ea0b8d2e20b872e14b842df8b7b2ddcb752dd0b622d64b562d2cb4a)) else (if page < 15 then (if page < 14 then 0x557546951a1465501d40350053fd4de13774dd536f4d9d2f54bc5216484d212483920548091fe45ad16a45a507e41ecf183c4cf0d3c2cf0a3c1cf033c08f013980e5d3454d12343ccf23370c2d30acc253064c063008bfa2a54a9029ad77126596ae26549943ce8c69262c6d21b386ca else 0x12d05d9176085b5400fe422808753f7887221993e13890954252493c0ff04b614f452f12bc55214f052e14b0216084821013444c112cc4b103580d403443f703180c303041fa07d826308d822d0850211083c12203e80f303540d30ab004475cdd6175757555d516965a4d68f5589560) else (if page < 16 then 0x628596662518f46495911643d90464098cf62d18a2647190863218aa61dd3f74fd8e445c5d2d42f84a4f58111ad57e564358213f44b3d4fb4b413f253e53d549d52734ced3a64e952672f50bd82f5ce072c50b13321cc862bd8d613580b0231f09431d5c754217088e223489814b4868 else (if page < 17 then 0x7005bde7041c0f6f7dc006c51b926c4db586e41b126e39b476bd1af36c71b1b6bc1b326cc5af16c69a8468c1a2f692da296985a2c69b19be69819a36e4da7269a9a5c6759a4a67659d464d1b486a15a8365959b566b99a6674d9cb670d9a067299c1641d905640d9ad66919a262958a3 else 0x5f3994616004e230e4ad325e936d433892849009251428472435d0e62a3072164bd1401b54f19485c5196c156e85bac12612007145f30de1376562c2c9db5c70c1b156c61b176ff5c8a6ba5aec6f6daeb6f69aea6f65c776b59ad56f19c7171f5c7571b9bf87155bfa70b5be26f84000))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x5ae88eb5b4932e3540d8918388db1858a0869d56cb0ecd515650c3e458959e25fcd7742c94de637b06e210704196024a912abc9a33df563a68c492d1c70d8b0e642f715d8fed4360f9a39edab5545c90658994c24331bee5fd96e351b169c4de95675848ad92314d71315d8025024973 else 0x6282ca0b082c9068019c06641970660196068419e0654060016c065019c059017c5575c4d5ff57f95f626109831cecfd631cd4f575d5d7275c5d6f75b5d6c75a9d677595d6475817ae24742c60ae82c50c64fe55b948c12ba49ab2698da322c90aa1c3cd093a00e8226808d754c83ac) else (if page < 21 then 0x3ed56f235e102d39b89ae54114822c2db0726a826431e8d6e435476539a070261e4caf620c3263aa95c9552ccf835c04e647905131d7193c3308a944dd8d1b33998db1ea477b11d062c1b841231be4d9e50c8d3a52e123c43413a71ca0acb1ee17652348f354dc8a2158f842b109cbbc else 0x5224d52284c72248d96f961e063d4e293d0225169e5800a010d1d392007060d243c8cf37090773c6cd0d0f3cce431697f946c90c302d10bc0d6d8825a6c0520764387020837101450c842e8a4642bcc0c1680d9a07a90b4251d6af0834ac703ed38e4c6439463ed614567c35d5be091a)) else (if page < 24 then (if page < 23 then 0x571c5221cf4f9943647a8078838f1670391070d6e22450483241d7934f3c61057b43b63fd0b863570d5e25a8475493d93e1f28df7139c6d85b296bb5780e223834d3c5594a8906e4ab8077137366d9834613189c2b004e15a2c926587404947b4e992ad495021e06f35fd001863bc167 else 0x20bd881332cccc4c181034c853154e1138311b046d0ac883b182cadb1f0cfe36c187ba3d69b441d00f5b23d593b328447324cd0c411415846bb90186bb43ca442d94d0b380801c801770e0038d5b010a53a142de75d042e529c55162fd41d430121140fd7b14210df60f402be1490ea0) else (if page < 25 then 0x4decdf51c04d9411e8af811c0706242d0a64a883ed4674c6e34f9a895a417d1008d7d458297e40b3d7f05f946a91b5892e0c0532744309011bb16921c1048957d18e66abc2e15b908366a4986e4acdaad5a45a956aa898052ed162458117c6aa11c845ec2d90b60272188146e0e083c1 else (if page < 26 then 0x48a4d3948a8bae49396c42a2922b00d469d5bd5279212014c0c3c0965bdcd320fa8df831f812d6000af95b155880bac5102ab4043010084a13a484b2a8c8e950284125b398bb08fd8ba0db8d3b34bca9e0730e1d060d3174c587150bf18205b6930a4c218a642a58b81b140970f19aa0 else 0x5fa19001644d6a25957d21a7d38b28d9932349cd2051d4d5436f0aa92990de56a758df52f4d5d089539c20b46895b516cf36e848a2f3d83b5aa44e33e11a3626d8260588c84f487da932a8083f0600ab60a9cda968118741bd42f263f51b03bb49a848c1396044099d2a9c49b4f08416)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x1b741245b4cb6566654d54b90e6b2214e725acc85f4f58c5b5870ac408e193f3118c4535387035c010c7105d6211bbcd232aa1b290e74ba966dd8dc63f15313464d441c1414761d8bad2ce087623d96cd3828dbe23d0a5054b883351680fd3c89a2a2888d5a3dc567759d974332e8d1f else 0x1cb89bb26f49be2878a1963785b84f9575635154e2071d60e26097b446d159e466127826b56a463a848b143810e053c46159cd6c96538a001210c824c1d1b362101cb2df54673a68ab9033c0ca4d700c4127194222dcec3601cef0506187a2c5c57e3b51888666860c1ba487b234016c) else (if page < 30 then 0x429193d556d37402986cc1c798725b0412503907b336356360df4b670800a0a63a4e9f32c135b3c4487d6cf4d0b5eb0bb10478115259c3fa34c0d2134718716360e282f0cbc527a4a3a5d1cfbe66a8fbb58dca47411c30b0c451fb29d03a74a1463527f43e616bd6c72ac4033059915b else (if page < 31 then 0x2dc033c00bd4d83d204fe0458cf60130a352b50d11203913b0dec309275904050ec8f93ec46ff33342ea168cf0455099130f5014d03746ed1bf0e6622ad9404a2425f1b68ca407f131862149a41c411995f880f211d87300fad39e00148ca428d91221bc0ab2ac0a1c44390b252dd8ed else 0x41494c707a4f680c3453a121d01660f40770c40cb823444660dc008a43ac3ce3675c2502841070dcc4770b8871203d02e30dc8c9d2cd57ef02f02da60ac2a63a980de4a283e950641272318d9f1fc031f02fc7e603e17e922f4a11561da5f007802e002c8d331d51132a9418505a8c40))) else (if page < 34 then (if page < 33 then 0x81e5d7a82b9f0581e1fbe82ea0b481de0bf81d608d82960947c05f047925dda82720a182adf0982d5e1b79a5e5a8099e487f2601f75f5e417902096830e0b782e1d877765e4b831a0c0828a0c482f1fcb82f608a82c9dcd7fd5ece7b35e237b25eca8031ee977ee04049153a813d81e5 else 0x83360637a09ff07e61eef8349e807b0dde37869f8781cdf457a05eda805dfd37af9ed27605d9c79dde887831df277c60927661dbd7f69fa1809e0508185fc58011f467af5e9a790e0287e99f8a768ddbc76d1ed08169e0778c60417d35fd57b9dff77fa9e8c7bf9fa782f9fc37fb9e58) else (if page < 35 then 0x95424aa90f242f91b247b8d4a34090563d88e923938eb234a8cc224a8a7630789622a28be623188be28289fa3138ca22768bb2225860e0f9880a1e585961d886d220e83aa20484a220686561618736197872e1b287e21ac8512106879e0f2883215986f612f7655f587bb209f769e029 else (if page < 36 then 0x982a5c397466f29b867bb97e266a9c666c69d1659599e260b999273697ae60c9d3e6a79c7e78d9e2a766987660099da77697be7c49a7e76196967409a565dd9d8e60d9e9a76f980e7dc9af271e9ee2679964a6339eca666960264d916e4cc943a437940a49691ae46f92324c5959e4b4 else 0x27e1997e6d09b3a6919bbe7d59a526ee9e2e6779c2e65c998e5be999e6cd984e5b096be57395d66059c6a63b9e0a76795e26ae992267e970659c9e226e09b026f99ed659199d65f7968e64c9cca75298d66399c5261898226ea9b4a63799ce783))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x21a425528d50e83d4fa0862aa2043b80b0561883e0bf1402782585217830c8611b0281949f86f13e264de03300c5c44e15000a0311b0160d283a41122074254008d216b368780cb14e238230414b2684630d71dc2a018004 else (if page < 2 then 0xd64601c91221e344799161e3a584783e1cc3743807113634c160f60f43584297212e3e06f0580fe1402b81a0203f02d88b0c01448e04507e334250362ee12421028070481f487e1da315155e489a370088da1e41a0b8024 else 0x1c423065215062210278350901682e10653438c35088156244648cf02a020098404b474c2b44b04eeac238a51e8240468ad16008c1112801a038760cc15c3fc4d076104408370a904a4981b8200e41ef689001242745d923)) else (if page < 4 then 0x2b45bcab92e2420485c0ba03e5646a0ce0fa2dc758631c031c0005f0cc0a42f0641ee0a8643195441645b10b2260786c0ef1b6304920981fb2fc1e14b06828c1e92520a310f2a069ae308530b21581748f06747281d580df else (if page < 5 then 0x26f9541dc873f8ac91301ca0d1c80c80209801c0d80903b1180b86112845c0510e23b360190e111229007d8e8cc154271740f23a4171a50a61cc7c8b14522e48a11522047c7d0540860b4130961002bc5f04d05e112470b4 else 0x2f4438e420e24c969ff29220c680c02742840188a0ebb690c0b3)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2b9d1a2d59e84cfa4f4495170d310495760181c66146d19b99d45051c2516404d266a6887bb7a5f38989826b5396861562754be88a5f90a592e1a1a4a660aa9907c3600a2cd022ed else 0x31931e631431ae37531aa42863b8b21ce07112236a7533fac42e42623ac4ce8780ca585b763a58cb52ead9c46430a963d0c8b8b0b4625cc76093316954a4b750824b1028594410a8) else (if page < 3 then 0x18416a42b40be224f9793841f00a0322289b8324d38c757d4d180205b2541226954e8c2f118b9041d37a4444d833c20252ba720d5c9e3a8293abe2e51246b0a88e0d2baa523c6d07 else 0x4954dae5ea9c362a66739b0749f3c90cee0d6e00c969578d4e3553a99cea750592fe48ef60194e4466d912a6dd021a878f537040f549563d0ac94062f55ae57701494ce15329b548)) else (if page < 6 then (if page < 5 then 0x12d4ea753a9d1ea7539fd4ea753a9d4ea753a9bf29b53a9d4ea698a9a29a0d940051f64e873164e591454ea67e951e221116f9f2a70f3dca07e297054c7d53a7ad19f53a9a3aa684 else 0xa9d4ea753a9d4ea75329d4ea71ca99a03c417f54ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9bfded537ed4c6f53a9d4ea61ca9d4ea7536a54e9753a9d4ea753a9d4ea753) else (if page < 7 then 0xa9d4ea621a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4e3153a9d4c0d53a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else (if page < 8 then 0xa654ea73ba9d4ea753a9d4ea639a9d4ea753a9d4ea753a9d4ea753a9d4d9b53a9d4ea753a9d4ea753a9d4ea753a9d4ea7535354ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4d8753a9866a753a9d4ea753a9d4ea753a99262753a9ce6a753a9d4ea753a9d4ea753a9d4ea741a9d4d7953a9d4ea753a985aa753a9d4ea75361332a753a9d4ea753)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9a9c0f53a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9ceaa6c1a9d4ea753a9d4ea753a9d4c7b53a9b8ea753a9d4ea753a9acea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 12 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4dc953a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753)) else (if page < 15 then (if page < 14 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea7535154ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 16 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4c9b53a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else (if page < 17 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9cdaa753a9d4ea753a9d4ea753a9c7ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4c8f535254ea753a9cbaa753a9d4ea753))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x6b54ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9c06a753a9d4ea7539e54ea753a9856a753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a983aa72665d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 21 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9cdea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753)) else (if page < 24 then (if page < 23 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9c82a753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea648a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 25 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else (if page < 26 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4e7d53a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a99daa753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d0aa753a9d4ea753a9d4d0b53a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 30 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else (if page < 31 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753))) else (if page < 34 then (if page < 33 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753) else (if page < 35 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else (if page < 36 then 0xa9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753 else 0x153a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xbc056027007cb42532c05600f006002d01500900192c05601b006002d01500900192c05601b007803001680a80192c05601b00780300168090019b405a025006fa02d0128037680f405a02bda02d0158096bc15602f015d581ac07602bab01d80b4057ac05e02d015f602f01680ae521199401a007003001480980480089402a007003001480980480089402a00d003001480980480089402a00d003801800a404c0089402a00d003801800a4048008a903480a40135206901c80a6a40d2029012d480e4052025d20390148096a40d2029013e901880a404f520290138097f01b80bc04f520a7014809f901b80a404f4e037013801e9c06e02f013ee02f013801e9c052027003e701b80a404fb80a404e007bc052027003ee02f014809ea414a029012d280d404a005a5016809400b4a03501680975016809400b4a02901280169406a029012ea02901280169405a029012da0290128017501680a404b1802c00e004001900b00500111804c016007002000c80580111804c016007002000c80500113203900c805eb80dc02e007ae03700c805e5c032017003d700c805c00fb806402e0079501a805400b5406a015002d500c805400ba806402a005,0xde00db30d9d0d390cd50c710c0d0bdf0bb20b840b560b270af80ac90a9b0a6e0a5809f40990092c08c808640835080607d707a8077a074b071d06ee06c1069206650636060705da05ab057d0550052304f604c704980469043a040d03de03af03820353032602f90295023101cd019e01700142011300e500b80089005b002d0000) else (0xbd01e80ec05bf407a03b016fa03b01a80b7e810407a03b8203d01d80b6080f4076035b903c80e4053e407202900cf902080e4033e4082039014c101c80a40337203901a80a7c80e406a029e406a02900cf902080e406b0407203500cc101c80d4053e407203700cf901c80dc053c80dc052019f204101c80de080e406e0198203901b80a7901b80d4033c80dc06a0298203901b80d66e1359b84b66e1299b8467c81dc0720379b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c0169b02d80ec03e01b80c804c016ee037019805fb80dc066027ee03f01b80cff01b80cc04f35096cd42530407a03901acd016803c01c00d406402400a4d016807401e00e006a03200a4d016807401c00d406402400a4d016807401e00e006a02400a7501e80d402bd407a035012fa03901a8057a80f406a033e603701a80cfb01b80d40672e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801dbc07e02f007ef017809c01ff80bc04e00faf01780ac01fbc05e02b007fe02f015803f780bc056027,0xda80d790d4b0d1e0cf00cc20c940c650c370c090bdb0bad0b7e0b500b230af50ac70a990a6b0a3d0a1009e209b409860959092c08fe08e808d208bc08a60878081407b0074c06e806840656062805fa05cd05b705a10573050f04ab044703e303b50387035a032c02fe02d1026d020901a50141011300e500b80089005b002e0000)) else (if page < 3 then (0xba04d02580366812c08a00dcd0658134097ac0b604d025e5813c09a04ba4850692137a484be9212da484a692119a401a00b00500248118088008a403200b00500248118088008a403200d0058028012408c008a403200d00580280124088008c9024811c08b920c7024811eb813c08e007c702b812408f5c092047003e702b812408f3c092047003d7027812408f920c50248117140aa045002d5026811400b8a04902280172812408a005c502a812408b54092045002cd024811400b9409a049022d5026812408b4109bd0426b41097d0425b41094d0423340040010407c03c01c00c004140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c0041fc07e037017ff01f80ec06ff80ec06e02ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80be080fc07602f8203f01d80df0417a04101ede81f407a02dbd01e80d405bf407a035016fa0350168076f408203d016fd02080f405b0407a02d00ede810407a035fa04101e80d6080f406a02d,0xc1c0bee0bc00b910b630b340b1e0b080af20adc0ac60ab00a4c09e80984092008f108c2089408650837080907db07ad077e074f072106f206c4069506670639060b05dd05c705b1059b0585056f055904f50491042d03c9039b036d0340031202e402b60288025a022c01fe01cf01a001710143011600e700b9008b005c002e0000) else (0x5801c008003081780b00500105801c008003081700b00500104081840ba02181030817c043fc0c205f027ef81840be057c205f02b807ff81840be057c205f02b813f0817c0b6057ae8516b80dc03e01740b40540260073740fa05d02afd02e815409bf40c205d00ee102e813403bf40c205d026e102e815409bf40c205d02de102e816c09be40c205900ce102c8124033b207902c8157c81640aa019b20550248067081640aa019c205902a8126ae14fab8526ae12dab03580ec05e02c015c0a4046ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016d703b815c08f7c0ae04700bd5428355096d501a807402e01600aa04400a7502e815402baa05d02a8117a81740aa045d3039815c0a74f0a4d3c26b4f096d3c2534e03701780a004f025011801d4e06701b80bc050027812808d4e06701780a004f025011801d4e06701b80bc050027811801d7c09e047007e7813c09600fa685269a129a601b00b8050026812808800ca603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ccd036817409bb40ba04d006dd026811401bb40ba04d022e6817409a04b,0xdcb0d670d030cd40ca50c770c480c1a0bec0bbe0b900b7a0b160ae70ab90a8b0a5d0a2f0a0109d309a509770949091a08ec08be08900862084c0836082007bc075806f4069006610633061d060705a305750546051804e904d304bd04a70491042d03c90365030102d302a4028e0278021401b0014c00e800b9008b005d002f0000))) else (if page < 6 then (if page < 5 then (0x7882040e2031f103881a4063e20710348147c4102071034f881c40da069f104081c40dfe207103781a6040e206f034f881c40de06de206f03681a7c41de071037f781fc0de02fef03f81bc09ffc0de04f017ff03781ac09fde07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037819f881bc0d602fe206f035813fb40da04d016f681f40da02ded03e81b409bf40da04d016ed032813405bf40da065026f681c40da02ded03881b409bc40da04d016fd03881b405bf40e206d026f1036819405bc40da065026fd03681ac09bc40da06b016f103681ac09bf20e903c81a6040f2071034f481a4092029e903c81a4093e40d2049014f481c40d2049e206902480a7c81c40d2029f2071034812748194092029e206903281274819c092029e20690338126c2157b0853ec214db08526c2141b084dec2135b084bec212db084a6c2119b003800c205e02e01600a0020,0xac70a980a690a3a0a0b09dc09ad097e094f092008f208c3089408650837080907da07ab077d074e072006f206c4069606670638060905db05ad057f0550052104f304c504970469043b040d03df03b103820353032402f502c70298026a023c020e01e001b2018401560140012a011400fe00e800d200bc00a60090007a00640000) else (0x17f0b8dfc2c37f0abdfc29f7f0a4dfc25f7f096dfc2537e07f02000fe07a03b01b80bd7e07f02000fe07a03b017807d7e07f02000fe076037017807d0207f03b81befa179be8586f80fc04001f40f40740360172f80fc04001f40f406c02e00f2040fa075036de81f407e03e01ec0e406a02d7d81fc0f605bfe07d03d81aef2161bc8556f214dbc8526f2141bc84d6f212dbc84a6f2119bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b00388103c81dc0d3e40ee075034dd81ec07e03c01dc0e406601b7b81dc0ae037ee06702b80dfdc0fe07701bfb81fc0ee057fe07702b80dfb81cc0ae037fe077039815fdc0f207701bf903b815c06ffc0f207701bdd01e807803a81c80c805401a7a81e40ea035f207502a80d7e81e40ea035fa07903a8157e81d40e6035b88586e2157b88526e2141b884b6e2129b802000e206e03601a00a0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030,0xcfd0ce70cd10cbb0ca50c8f0c790c630c4d0be90b850b210af20adc0ac60a6209fe09cf096b093c090e08f808e208cc08b608a0088a0874085e084807e40780071c06b80654062505f7059305640536050704d804aa047c044e041f03f103c3035f0330030202d402a602780262024c02360220020a01f40190012c00c800640000)) else (if page < 7 then (0xe7057829c10f6e0af053821ea414e087013f382a414e087b7054829c10f5e0a9053809ebc1520a7043db82bc1520a7b5052821404b5a0a504280979415a0a5042da82b414a085a9052821404bca0a90528216d41520a5012f282d41520a5b5054829410bca0ad0548296b41520a5042da82b41520a5b8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d905c8264033b20a104c8067641720a104cec826412a019d904c825c033b20b904c825f6414209904bec835c132097d704f825c10fae09904b805e6412e08700beb826412e087b704c825c10f3e09904b821fd41aa0b504aec8354132095b504a821402baa09904a8056d413209500aea82d41320959904a821402baa09904a8216d4132095042c04102061020c04102071030c081c40c20418103c8184083020790388106040f2071030c081f40c20418103e81c40c30104081f40f30207d03c8106040fa079030c0410207f020c081fc0c20418103f81c40c30207f03c8106040fe079030c081fc0fa061,0xc600c310c020bd30ba40b750b460b170ae80ab90a8a0a5b0a2c09fd09ce099f09700941091208e308b4085e080807b2075c072d06fe06cf06a006710642061305e405b505860557052804f904ca049b046c043d040e03df03b003810352032302f302c3029402650236020701d801a90179014a011b00eb00bc008d005e002f0000) else (if page < 8 then (0x1800bd05d02d015809c01e7e030017a0ba05a02b0079fa0bd05a80f7f417a0b5056fe830417a03dc105e827407b820bd05680f7f41820bd056e082f416a03dfd06082f416b820bd05a82b6f41760b501efe82f41760b5c105e82ec07b820bd05d82b70417a0bb05afc82e4152099c105c82a4133720b50548267041720b504ce082e416a0a9b905b8264073720b70548267041720b704cdc82dc16a099c105c82dc16b7c0b805b82c814c09601b7b02f816e0b2053025806d7e0b7053825efc16e0b3053de02e016a0b20520250069e80bc05c02d416409401a7a02f01700b50520250069ea0b50528257d417a0b5052fa82d41660a5f305d82d4167760b705a82cef81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef05f82bc14fd80bc05802b415408c0167682b414a02ded056829411b7a0ad05280b7b417a0ad052de82b414a08dbd05682ac14b760af05580afac1760af055dd82b415602bb805802a414c0a404400a3a01600a90530290110028e805c02c01520a604400a3a01700b00548290110028e905c82a4053d20a905380a7a41720a9053d4829c14a029e9054829c14b620a90538296dc14e087013f382dc14e087,0xe090db30d5d0d2e0cff0cd00ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09e009b109820953092408f5089f0849081a07eb0795073f06e906ba068b065c062d05fe05a8055204fc04cd04770448041903ea03bb038c035d032e02ff02d0027a022401ce01780149011a00eb00bc008d005e002f0000) else (0x1b60d706a834ffc1de0df067f703781a00cf065031811dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809d9e0cb047813fbc19e0cb047f603701a00cd0650310119b80d0066832818808c02676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099da0cd0468137b419a0c5046ee833418a04ddd066831411b9a0cb0468137b419a0cb046ee833419608ddb067832c097d60db067832f6c19a0cb025f5836c19a0cbcf066832c097d60cf066832f6c19e0cd065ec03401920c60620220091d00d006483181880880247403601a00c90630220091d00d8068032418808802473833c18e087d7067831c10f920c7043811f9c1920c7043eb832418e087d7067832418faa0c50428117941aa0c5042ea833418a045d5066831410bca0d50668317541920c5042e6832418a045cd064831410b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02800810006082f81780b00500102000c105f02e01600a00204001820bc05c02c0140040fe05f82e816c0ae04f00fbfc17e0af01fff82fc15e09fbf05b82bc13ffe0bf05d82befc1760b7057ff830417e0afc105f82bc13ffe0c105f82df0417e0b7057ff830417e0bb8083f41820bd,0xef90eca0e9b0e450def0d990d430ced0cbe0c8f0c390be30b8d0b370ae10ab20a830a540a2509f609c709980969093a090b08dc08ad087e084f07f907a3074d06f706c80699066a063b060c05dd05ae057f0550052104f204c304940465040e03b80361030a02b3025c020601d701a80179014a011b00ec00bd008e005f00300000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x3c41de0e7057f883bc1ce0cff107783ac19fda0cd05681b7f41da0cd036fe83b419a0adfd076839419be20ed06681b7c41da0cd056fe83c41da06dfd07883b415bfa0f10768337c41da0e5066fe83c41da0e5fd07683ac19be20ed0758337f41e20ed075fc03c01d20e607203200d1f20e906481a7c41d20c9054fc83c41d20a9f10748394153e20e907382a6000e106f03701b00d00507f837c19e09fff06f836c19ffe0e106f835ffc1c20df06dfe837419a05dfd06e833413bba0d50668177741aa0cd04efe83741aa0cdfd070837419bfa0e106e8357841ba0d5066fe83741b60cdfd06e836c1abba0db06a8337801b20d606a0320130058f807003641ac0d404c0163e01c00d906a0320130058e106c8324133b20d504c8167641aa0c904cf083641aa099d906b82640b3f20d906b8267641ae0c902cec835c192099e106c835c133b20d706a8267d81b00d7069031812c056f706b834c12fe80dc06c03541a40c402a7a03701b00d506902500a9e80d806a834818809402a7a03701aa0d206202500a9e80dc06c035418809402a7a835418a095f506c835418bba0d906a8317641aa0d3062ed83541a6053,0xd6e0d3f0d100ce10cb20c830c540c250bf60bc70b980b690b3a0b0b0adc0aad0a7e0a4f09f909ca099b096c093d090e08b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605a0054a04f404c5049604670438040903da03ab037c034d031e02c80299024301ed0197014100eb00bc008d005e002f0000) else (0x2020fd0608206020fd0788306020fd0788386020ff0788306020ff07c8386020ff07e8306020ff07e83c6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fbfc1f60df03fc001fa0fa07a03b01b80bc8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83d41da0bdfd07d83b417bfe0fd07d81effc1fa0fb05dff83f41f60db8003e41e80e806c02e00f1f20e905c81e7e01ee0f2073035816c076ff07b835c0effe0f707381dfd41ca0d505afe83d416a075fd07a83540ebfa0f506a82d7f41ea0e505afe83d41ca0d5fd07c83d416bfa0f907a8357d41e60d505afe83d41e60b5fd07a83cc1ab0007883b81d80e806802c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00387883a41a20718083c41d2071f107683a41a30107883bc0e3e20ef07481c7c41de0e9068c041e20ef074f883bc1da071fe07783a81cc0ce05701bbbc19e0af037ff83bc15e06fff077833c0dffe0ef06782bfbc1ce0cf057ff83bc1ce0afff077839c19fe20ef06782bffc1e20ef057ff83c41de0cf,0xebe0e8e0e5e0e2e0dfe0dce0d9e0d6e0d170cc00c690c120be30b8c0b350ade0a870a3009da09830954092508f608c708980841081207bc078d075e072f070006d106a206730644061505e605b705880559050204ac045503fe03a703780348031902e902ba028b025b022c01d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x1920bd054812407a029f905a82a40f2035014f882d415207101a80a7c419a0a7038813404fe20c105381c4082027ff07882640fe07100cf0835413206102a8067c419e099038813c033ea0cd04c81d409a019f106682640e204d00cf0833413206102680675419a09902a8134033e20c104c81c4082019cf060826409e04100ce6830413204d0208067c417a09903880f403301054826410202900cfa82a413207501480678415209903080a4033920a904c8124052019c5054826408a02900ce082a41320410148066f415209901e80a4033fa0f104a81f40e2015f905482540f202900af882a412a0710148056010807fc0fdfd07e7e40f1f503a7c40e1ef0777b41d9e90347841c1df02f7740b9d902c75c1add502a73c19dcd06672c195c906471c18dc5022704081bf01f6f4079b905c6dc16db505a6bc15dad0166ac155a901469c14da70136940499900c65c02d9504a4041fc0fc07c03c01c0080,0xaf10aa80a5f0a1609cd0984093b08f208a90860081707ce0785073c06f306aa0661061705ce0585053c04f304aa0461041803cf0386036f03590343032d0317030102eb02d502bf02a90293027d02670251023b0225020f01f901e301cd01b701a1018b0175015f01490133011d010700f100db00c500af00990083006d00570000) else (0x6a02600a8018ce04c0138031900980240062d813003600c57026005c018fe04981fbe0126078f803c004fc0126070f0038004f800c0013d6049815b3812604eb604980dab012602cac016004e60030013f803c002fc00e000bac016002e6003000bff07e83c40fe07d038fe83e41e207d03c81c7fc1e20cf03f81c409ffa0f106681f40e204d80833c19a0810278137c419e0cd038813c09bfa0f106481f40e2049fd07883140fa071022ff83c418207f0388107f41e20c103e81c4083e20e106081c40c2041f106c83040e2059020f8834c1820710298107c419e0c1038813c083e20cd06081c409a041cf066830409e04d020f883241820710248107c41960bd038812c07be20c105b81c4082037fd07882d40fa07101afc83c416a07903880d7c41820b5038810406bfa0f105981f40e2033f106982bc0e2053017f8833415e07102680bfc41820af038810405fe20c105581c408202bfd07882a40fa071014fe838415207d03080a7c41ba0a90388174053e20d905481c40b2029f906a82a40f2055014f0835415206102a80a7c419a0a90388134053c20cd054818409a029f906482a40f2049014fa832415207502480a7c41920a90388124053e20c705481c408e029f106082a40e2041014f0830415206102080a7c417a0a903880f40539a0bd054813407a029,0xf4f0f200ef10ec20e930e640e420e200dfe0ddc0dba0d980d760d540d320d100cee0ccc0caa0c880c660c440bfb0bb20b690b200ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0xf007001c00c1f80d603e015be01ac07802b7803580e0056fe06a01f80a9f00d403c0153c01a807002a7003500c0054fc06701f009df00ce03c013bc019c0700277003380c004ed4067015009df00cc03c0133c01980700267f03200fc048f806401e0091e00c80380123801900600246a03200a8048ce0640138091980c80260123e00f0043f0038010f800c0043f806001e0081e00c00380103f816c07e01b7c02d80f0036f005b01c006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b7c02d00f0034f005a01c0069fc0ae03f00bbe015c0780177802b80e002ec8057012005d6c0ae01b00bbe01580780167802b00e002ce00560180059a80ac02a00b2b008602cc005601000596c0ac01b00b3e01500780147802a00e0028b605400d8051f00a303c7c01e0047e00a30387801c0047c0060011db028c06d580a30165600b0047fc09803f0063e013007800c7002600c0018,0xb240af50ac60a970a680a390a0a09db09ac097d094e091f08f008c1089208630834080507d607a707780749071a06f806d606b406850656062705f805c9059a056b053c050d04de04af04800451042203f303c4039503660337030802d902aa02880259022a01fb01cc019d017b01590137011500f300d100af008d005e002f0000) else (0x2e807401b7403a015f403a015ba02100eed816eec0773e01f9d00edb01ddb00ef601dd1028d880c68404344043880861004c200dc401f0803fc01b1e00f9e02f007cf00f803ef00f803e7803c00f7803c00ff007801e3401b3405a00d9a01d006da01d006cd0068016d0068017a00d002d2019004c90048016900480172009002c9004801f2009003c7013801e3805c00f3805c00f1c01e0079c01e007b803c00f1404a0058a015002ca015002c50068016500680161c00fc00bc08ddf7e8bcf698b27fc0f803f01e3f01f007c03c7f03c00fc070fc07801f00e1f00f003c01c3f81c007e0307c03800f0060,0x75e073d071c06fc06db06c606b1069c06870673065f064c06370622060d05f905e605d305c005ad059a0589057405530532051204f104d104b2049d047c045b043b041a03fa03db03bb039a037a035b033a031b02fa02d902b90298027802590238021701f701d601b601a10191017901610149011a00eb00bc008d005e002f0000)) else (if page < 16 then (0x13a08d042e482a411352089042d4822410f8e0a7043e3825c10f4e097043d3823c10f2e08f043e2829410b8a095042d2823410b4608793043d182164c10b0e085f6073029f7039814fa81cc067ec0ea073de06b025ed03580afb819c04fdc0d2067d2065022f50348197ac0d7ce067f605b029db029812fd81740b7740b604bba05b029df02e816f881840a3c40a2049c2051024e102881378814409f840a204fa204f024f6033015fe03b015fa03b015f102080c7880c405304062029e2031016c101880b7101680a7880c405f0406202fc405e029c405e02dc2041010e10108066080840338404201dc202100fc1010807ef80fc03ff807c01f7407a01d,0x7f107cf07ad078b076907470725070306e106bf069d067b06590644062f061a060505f005cf05ae058d056c054b052a050904e804c704a60491047c045b043a041903f803d703b60395037403530332031102f002cf02af028f026f024e022d020c01eb01ca01aa0189016801480128010700e600c500a400830062004100210000) else (if page < 17 then (0xe106883374419a0c9f1068833f841a20cfd106783274419e0cdfb05d82afec17e0bbbf05d82aefc1760b3fb05e82eef41760abbf05e82efc41820b1f105882a7041620a9f105882b7041620adb105682a7c41620afc105882bec415e0a9b105782b7841820a1e1050826704142099c105082768413a099c1050827e8413e099df05f827e7c12e08fbf050827ef413a08ddb05ded827eec13fb609d9d049cf8276cc1272a093d0058028011c08c0446882c744143620a1a1044e88236c411b4208dd1047d8823e8411f1e08dcf057823f3c13e08fcf047821ebc11e0879f047821f3415a08dcd04e8236b413a08dcd0468216b411a085,0x7b0078e076c074a0728070606e406c206a0067e065c063a061805f605d405b20590056e054c052a050804e604c404a20480045e043c041a03f803d603b403920370034e032c0317030202ed02d802c302ae02990284023b0226021101fc01e701d201bd01a80193017e016901540132011000ee00cc00aa00880066004400220000) else (0x1fa0f807a03c01d80e006e030017808003e68033415a0a90500238111c00d404001d00c205c02c01540a004401000538019c08003701840bc058028013c08c02000756021810802ce805c02d415a0a904400a2ea07203501980c80420117f03b81c00d6068033c18c0bf047017809dfe0c105e02e01600a00205e41c008003081700b00500107403541a00c906302200914107002000c205c02c0140041fc0ce04001fc0ec06e02f014009e04601f003a820ac03600f006002d0120033f41e20c105e02e0140040fd07083041780b80580103c41700a905302200d2028f907082e01320960440063fc1fa0fb073039010fe00e004081e4083300860420062d810c08401b640218108048a703380dc06102b814009e0460077d02f81780bb05902abfc1e20ec0740340160070fd07883b81d00d005801c2500a803400e006a0300148016580ac03600f006a03001680a4019b00b7050026412808800c4001fe0fd07703b01bc0dc05d81f80f97007802000fe071034013c0617007802000fa0710340134061700b0054828c0e2069bc03e010007d03c81a00b0035014fb83cc167ee0f3069f5832c157f60eb055f783ac157de0eb065fd83bc1d7ce0c7053fb839c14fee0e7063f7839c14fde0e7063f4839c14fd20e7063f783a41cfda0e5052f4839414bd20e5062fa83a41cbe60e7f3072f383976c1a60cbfb06f836f7c1b60cbdf06d834fc41a20c9e10688327c41a20cd,0x109110070fb10f1a0e830e540dfe0da70d1d0cc70c630c0d0ba90b120aae0a580a0209ac0956090d08d108a20873084407d3078a073406de067a060905b3053504d1046d042403b30391036f034d032b030902e702c502a30281025f023d021b01f901d701b501930171014f012d0118010300ee00cc00aa00880066004400220000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x1fe0fd07883a01600af05681c3f81c008003f81e40dc06102e016009e03e01b8082000ff07883a01a00af03876037019a0ca0620133fc19e0c105802bc14c02ea483380e205e028013c08c02fe006b02000ec06102f01600ae050023008002d4006001f408203e01c00c0041ac0b603b01780b005702300f8070037013005a5c0ae038813c07c02f0134001820be05c02d41600ad0504001e20ec06782c015e0709402a00d003801b80bc052008dd06a81840bb9e0cd058028013a08e04452019006802c015409a04900468032418c0c404401e40e2069dc06682f014009d04a4001fa0fa076037016a07c8003f41f20f607402d4152078bc03e010007903401600aa035014dc01e008003881ac0d00500185c01e007f03881b00d00500186c03541700a004c822010a018fe07d03d81980c804201100780380120057203501980c805a02100e804401e00e0048015f80ed073833015807dc105881c0051d00e706082d41600a904380a2580ac03600f005a02a01250018008002080f8078038f80748320150069e806082a414c0a404cd801fe0df06782000c20580280083541700a004c8258110018a703380e205e028013c08c02ff805402000f207403401600700300148098011980c803601a00b8058028013409204400600223006102b80dc05201900a5f01f808003e81e40d806102a80f3fc1e20c105f02e0140040bc03f41ea0b504001e40d005801c7e82e016a0b20520250069e20c905c02a4147fa0dd0308176c00e004001f40c20580268082e014607903881a6c00e004001840bc05c02c4001820bb05c02c0140040fa06f03701b60d20654001fa0fa078836c19a0bc03e4001fe0f1074034019e0b00386b0218108056f004302100e19c086042013b8010c0840307c03c01d20e4064031c0d1e20e505c02d415208801450010007502080f807003501980c0041fc0bf05d02d815c09e03f80dc05ffa0cd05e02c015a0a404600b2000fd07d03d01e20d506681f35010c08402a54c0e406a0330190084022,0x172d16ca162615cf1586153014cc143513d1133a12e3127f122811c41195113f10db1078102f0fd80f740f030e9f0e3b0dd80d4f0cb90c700c410bde0b870b300af40aab0a3a09e4098008e9085207fb078a073406c3066d06310602059e0562050b04b4046b040703a303740345031602e70291023b01bd014d00ea008600570000) else (0x2180a004601800980400160070030010007b8814006002000700300112d02800c004000e0060022c2050018008001c00c00455c10c046013005801c008003d2410c046013005801c008003cd410c046013005801c008003cb410c046013005801c008003cbc10c046013005801c008003ca410c046013005801c008003d8410c046013005801c008003d3c10c046013005801c008003c6410c046013005801c008003d241080440120050018008002cb41080440120050018008002d841080440120050018008002de41080440120050018008002c641080440120050018008002d041080440120050018008002d922b48248025da8e820f203974238b83a81cc06a03374038a83a81cc06a03371637683900c9798b7a0a20115d02d38288045648afa09800c64c31182e80757e8ba20ac0166ec36183680b5da8e87c50ddbbb8d8fb18d3fb08d37a78cefa68ce7920c43888bf7880bf37e0ba3dac1f0078b003800fe079030815c0a0020a4814006002000700300115806c02800f006002d012008001c00c0045040a00300100038018008c004c02000b004101e00e006002000c80500110007e03041700b405802b014009c02000f2000ff07883b019e0b003850018008003f810407002f0107883241700a905300a2580ac03e81340780300168092580ac036013408203501800b40497e07f02000fe07a03b017805f40060020008203801a80b4041fe0f106082dc132040b805b827c13209404400633c17c0b0057829811c06f0177a02f01700b505682a4128034fd07a02e016a0ad05482500692805401c40920380148093c018008003881b00d005002080f00700300107f03801be0da05b826412e05e9402a00d003801a80b4052008,0x13ce134412ed1296123f11db1177111310af104b0fe70f830f1f0ebb0e570df30d8f0d2b0cc70c630c310bff0bb30b670b350b030ad10a9f0a6d0a3b0a0909f109d909c109a9099109790961094909310919090108dc087808210797074006a9061e05c70563051a04b6044503e1037d033402de027b021801b5015e00c700640000)) else (if page < 21 then (0x1700b0054829811007103480e7fc1e20e806783040e17e07f02000fe07d037015c07602fbf03f810007f03d01b80ae03ef405e02e016a0b204280d2580bd05281f409a0300168092f80fc06082f415a08003e81e80d805cf606d83601ae0cf06302580adcc0b605702a014e0a201780a7e81dc0ec07583281552c05601c409a03c01800b40494e06701b80bc050027809c00f7007801c40d606802800c005e02dbf03f810007f03881780ae037017c001fa0c105f02dc16a0a00204a015006801a80b4052019fd07a03041700b5052026410a034d805b82a41400990438063541920a404c8230110085a603300e205c028013408802dd506482b415209404402165209802c00e004001900a00236603701ac001fa0e106d83601ae060e106f81fc0bff008f03c013805d7e07f03bc10007f03b017806e02f9702b80fe03001780a804c00ef0064831c0e004f023d3819c07f028013c0940460074d016807903a015407803501200674019e0b00578280118088b803c010007d03881a00a002df807402e01600a604401e0051f00ee06f034018c08e03c013bb81820b705802bc11c0870176082f81700b005782b414c0a0047023408002ed005802bc14008c044021ef00f804001e40d005501a8066f00f804001f40f206802a80a40332c05601f40e203c01800b404800cab03580fe05802b814808c016d806a82dc14009904402140312805401a006002d014809800bae0c905c02801320880438062e00f004001fc0e206802800bff41e80db06c035c1aa0c402a77030416e0b005782a411c02efe070037c1b40d604f01fc0afb00d706783241880880247e830417c0b80580280081fc0f607003601ae0ce063027812c07f02b013f601ae0c105b8264110018c105a82b41520a604400a2f00f804001fc0f206802c00dc0330007e83e41d00d505c02640f140060020008203c01b80c0041fe0f605d82e016e0b504b00dbfc1a00cf065031811c06f027538210050027f107481a6ee05a01d00780380120055140b403a00f007002400aa082e80f403e01e00ec06402a,0x17c1175e171516a4164015ea1586150814a5144213f91395133112c0124f11eb1194112410ce107810140fbe0f5a0f370ee00eb10e750e040da00d570cf30c820c2c0bc80b650b020a9f0a0809b2094e08dd086c080807a5074106de067a061705b4055104fb04a5040e03b8036202f1028d022901c601630134011200bb00640000) else (0x7b03781ae0d506302580ade20cf05f02bc14c02eef05f82d814e0a2043009ac915f41b00b80500258110018f106c03241880a904401238183c00e1880a404a0230110085d605b025c12408f00b6f036c19e0cd063023809d6007001fc0fa06102e01600ae050ab03580ec05802b813c08c03700ff80264112070e8471707981a80cd9c0ae03701780a004f02300f806002f0136b03200ec06803081600ae04f0248058011fe0f106d833c18c08e0277002881080600210088024004b004d81c00b604001840b0057028011c07c03801b8098040016b0038010006102c015c09e020a003000fe07102080e006e030010500180079030810407c0380184001e20e806082e01600ad04681c0081ec0c105c02dc15e09604380da000f107702c015e0ad05302340e002e8c83200d00580280124088008ff07883a01820b005782b40e00400177e83c41820b0056829011802c8003f41f40ec06a82f00f9aa0ad0548264110085022ff83c41820b805782800814806401a00b00500248094010005fd07883041700ad05001023009803c81840aa03500c80231015a0a904a022010bfc0f807883b81d00e006803001600800385a02100e804401e00e006a02400a00300100058c02600f205801b8080032008003d2415006801c00c0052024004520190058028012408c00d00400178019008003401840b0057028013c0920200045402100d004401c00c005202400a003001000580030417c0b50580280081820be05b82d415a0a002053821006e0278003fc1820bc058028013e040f107683300da04c0164d017a0b403a00ec07003701a8052000ff07883a01a00b0037813c05f2805400e006002f01480900100078003fc1820b70548280081e00c803e81c40dc06802c012408c0218003c41d00d005e82c015a0a503858410c05702300dc05200e003f403041700a905202200514806401a00b0050024805400bdc0db068033c18c08e02776036c1a00cd06202300992805401a006a0300148098011a00b00538280118087f807803ac1d20c80344001c20d806a8334140060e004c02000c205702780e006e0190044001e20ee07603a00e16007002000fa07903081540a0020,0x18ff18a91860180a17a4174e172916e01697164115d0155f153014f1146713dd13871324125811f41183111f10a1103e0fc00f5c0edf0e7c0e250dcf0d790d080cb20c4e0c050b7b0ae40a730a0f099e09070870081907c30794073006e7067606050594053d04c0044f03eb0395033102db0285022101d8018f013800bb00710000))) else (if page < 24 then (if page < 23 then (0x7e83e41c20de06c03540c14e06701b80bc057027812401db00d505a82a414009900c4641fa0f505a82000f206802c00e28c0817807c01fc0f206802a80d40339c08603701780ae0500278098032008003ca00d003801a80b40520260044d016807d03a00e006a02d0148052500a801c00d405a02901300233810c06e02f014009e04601300580100078003f41e20e806682c00e16007002000fe06102c013c0412c05601f40d803501680a40197907002000fa06102c01340410007e83e41d00d506482e00f16007001fc0fa06102b81540a13605b00ec07003701a80bc04c016e846ed07503981c806a0330192500a803c81a006e02f0148022c20fc04001f40f406c02e00f2f00f804001e40ec07402c00a6e007f03881b00d006102800c005f7007801fc0e206c030814006002f9381ec0d4066032014c0840229602b00fa06c02080c005a02400674035c19e0c904c81233c1920c10578280118088fe07002000fe07903b01b80c204f01f0066e00ff077833c10007103401400612e05700ec06e03001780b404c00ebf05c029c14009904a02201080188003c41d00cf05802bc0e1fe0fd078833c1600ad0384041f00f00408186b81580a8018f80300082031ee05e82ec1600af055023805df80f807803841b80d806803001400800307802c014c0a403801a405149043015c08c0370130038010007b505682a414c09904400a29011806402600d0058028012407002000c802000fe00ef05781f80e004eff06f02bc14009f04b023a000ff07d03d81bc0af03f4001fe0fa07703a41ce0de03f7e837015a0a004e8264118085f905802a414c0a404400a38019c08003701840b0057028013c08c02000778035816c07903b81c2920e004001840b80580280083c01d20a903c81c00d33008402c0110070024010006402800c0040017c018e087038011e800c0040010407603801b80d6dc15e0a90520264110028b7857d04f02700c2021c9857d06d828808203d016808803dc20d704c825011008700c4001fa0f4076037017607c9702b80e406e033019008403e01800bc05a0260110048014004d706782dc152088043c9814c06601b00b804e006,0x18c3186d180917b31742172d16c9163f15db156a1506147c142513c1135d12f91295123111c0115a10f61092102e0fbd0f4c0ee80e770e2e0dd80d4e0cdd0c6c0bfc0ba50b4f0b120ae30ab40a5109c70971090008aa080507bc0766070f06ab064805f2055b051204ae046503ce0392032e02d8028c021901c3016c00a000570000) else (0x2c982b014409c016008803c01cd50668290128088042f883b81d00d005801f40da02d8003c41d00d005801f40da02ddb06a834019e0cd0428132c207d03080b404001d00c8017b01aa0d0066832811804cdb06a834019e0cd06202300990107883b41a00cf066831811c08d0277703b41a00cf066831811c08d0274b015807d01800b40540240064b015807d01d80c005e02d0120032c20500180080016008ddc57d05101fc0fa07b021008803c01cb081fc0bc02f010007c02d320890147c038016c06001c8067f607d01dfd02f81780bb05b82d41557807c02000fe07903a016006e019bf03f810007f03701780ae04101bc001fe0f107603a019e0b0e106a82d415209900c5e01f007f03c81d00b004101bff02000fe07603701840bc05c02c014007c020cf06682c015e0a00460222000c105c02c014007d01e80b6c20ac03600f006002d0120032c00e003f81c40c205802b8082000ff06082e015e0a002043021001700070835419a0990307c03c01d20c80546082f40fa03df807483981c80c8054584190058028012408c0440045801c007903081700b0050020f8834019a0ad050023811149030814008202900700300114902a811006a029006002000b648afa0e106a82e013209604400635c14c099047022010e0470034a015004101b80bc0520240044a015007902481040520240047883b81d00cd05681c2000c105e02d41600990207983541780bb05c02d4128034ce03881780a004f02300c005e0200060023b51c0fb5021c0aa049022810804401200568033c1940c604701840be057fe07883bc1d607e007fe835415a0a004e8217f41b00d50690310128054ff07e83041780b00578280081e00e806c03181880700247802a414e087038010407fe00e004081f40f3f80f807803801820b505682a41400800205c01fa0ed06682000e206802800c2520c803401600a00490220023380dc05e028013c08c0300100038018008a703380fe06e02b813c09200ea0030010007d02080f806e035,0x170a16a4165b15f81594153e14da1484142113a3133312cf125e12141194113d111b10d210af10590fe80f770f200ed70e730ddc0d860d220cbe0c5a0c030be10b970b5b0b2c0ae30a7f0a1b09c5096108fd088a082707c3075f071606bf065c05d205ba054704e4049b045203fc0399034302ed02b1022701b6015200c800640000)) else (if page < 25 then (0xf2077039019e0cd06302a412c088043813a920fd07683341000710340140061aa0b7054828013208700c5c01e008003881a00a004f017f802b010007103601a00a003c01680900192c05601c409a03c01a80b40532c05601ac0780300168090019aa0c105b826410e018b003fc1dc0d0067831811c08003081600a004e0104001fe0c105b82c0132040f005401e40d2049a4035419a0c503401600a00490047603701aa0d00668230098045fd06683041600ad05200b3fc1e20be05802bc15408e0177f83f41f60f107482a41450007f83f41e20ec06a83341600a004e026411c08703e01c2000ff07e83b01aa0bc050027813208c04381f26010e0180024001fe0fd07883b41cc0dc06a82f014408703e7c03dc1d20d606402d81500760344001fe0fd07d03c41de0ec06d835414407c94833010206c030814009a04401800380180088003f41f40dc06a830416a07c8003fc1fa0f107783b01c80dc06a82880f90006a83041700b005382801320880438210080018d505f82e014e0a004c822010e08400c5801fe0df06b82000c2058028008300100050026810407003501800b404000e0047e83b01a00cd06202740996007e837419a07903081600a0041b003f41ba0d504001840b00500268083541a00b8058028013208c044021c031fe0fd07d03c41c80d506682c014407c0386b83541700a004c821c0312c05601b007803b01800bc05a00cfd07603a01ca0d506202900c98c0af0548258110087fd07903c41da0e60517002000c205802b814009e0300178080018008ff07e83c41d00cf05801c37715f414405a02100e804401e00e7e83d41d40e605a828b901a80c80628218109cc0d6067032018e049ff07903c41de0e40514001fa0f107603901b80d005e02c014407c0387f83dc1d40e405b828bfc1fa0fb0730390145bb8b260a2021008b981ac0ce0638218108057cec64d021672324810b901a80c80628210089e40ea0730390145cc0d6067031c10c046e4066032018a0840225240a004f01780b404000c0044640a004f01780a404000c0044a015006801c00bc0520079b02d814e07f03b00e006e02f00b7b03781ae0d5063029c12c08702b4a015e0a704380e006e03001480900114803c81600a00490230110052008,0x19d0194618d5187f181b1791172d16c9168015db1584154814d71474141e13bb136512a6120e11df114710d7104c0fb40f500ec50e200da30d320c9b0c450bd40b560ad90a4f09f90988092508dc089307fc07a6073306ea06a10658060f0577052e04e504a60450042b040603bd0381033802ef028b022701d0015f00ef00710000) else (if page < 26 then (0x74035419e0c9044021c091fe0ee06082bc14c08e0176b83401920c404c821c091cc0b605702a014e0a204200a7a01aa0cd0648264091fe0fd07883a01a00ad0387882dc152099044021c0d2028e806b83401920990438123201080480027e83e00fc07902c012406a0188003fc1e20ec074033c0e1e00e002881277715f414405f02d010807e03a0110072980cc03601700a004d02480178010007d03081600a004d02080b401c008cc04201f40b8050026811006a02d00a002000b0007f83f41e20eb07401c3b81760b0057829811c02ea4035415a0a904c82140d005802801240117007f83c01de08003881a00a00309602e01600ac054829811006c02680f006a030016cb015807102680f006a0300168016000fd07d03b01b20d506281f2580ac036013408203501680a7fc1fa0f1077034015a0708003f41c20d506802640c149028013c08202f01000300116106701780a004f025011801de20e705c02a41100870147f02100fc004f004201c0009bb8afa0a2030817c09e04201d00880392e057010407603001780b404c00eddc57d05101840be05702100e804401ce805a82c015209904280a2800f0076030015208504001c008203801a8083d01b80d5064826410a054e406a03301900b404201780b405602200f007002400a8003c41d00cf05781c3fc1fa0fb076835414009e04c8217581700b6050026412808f042806000ffa0d50608274132085e004001840b0057028013c09a03001780b4040008ff07702dc15e0a904700bbb817c0af056829811c02eb805682a414c08804280a2f208602300dc05e016004001eb8158071018f802140e0006fd06d833c19a0c40460133f41b60d0067833418808c0266b82e014009904a02200315005002680e006a02d014809804000e0044001fe0fd07b03b81bc0c104e02140fd0007f83f41e20cf06682c00e1fa0f106a833410a04cfd07603541a00cd0428133c419a0c104c823810bfa0f106082d4132040fd06a82f014009d04c8217e01c00d406402e014009904a02200b0018a082100880350168050010005a401a00b0050024810c011fa0f507503981aa0a2,0x1867181117bb1765170216b91663160015aa157b151814c11492141213ae1324128d123611e0115510e4103f0fce0f6a0f060eb00e590df50d910d3b0d0c0cdd0c5d0bec0b6c0b160a7e0a280978092e08be084107f8075406fe06a8065205ee05bf0590053a04d7048103f70379031502cc0276022d01e4018e010400a000490000) else (0x1fa0fa07883541820ad03e6b832414c099047021efc13407f02d010007f03b017807603801b80d4048014fe06702000fe07602f014009e04601b80bf7715f414406102f81740ae04d02100e8045fa0f307603701aa0bc04f027010e07cd005c02d01600a7050026411008704200d4031fe0db067833418c08e02753821c052027d005782b414008e0460223b817c0af054829811c02eee05f02bc1520870177b03781ae0c904c821c0adfe0cf05b82c015e0a90177c030010007f03c81a00c205802080e006e030e806302dc152099044021c051d00b8054822010c08401b00b80517007f83c01bc0d0067831811c08003881a00be0500187f83c81de0e4067828b5c1920a604b0238110087d605f82d812e08502bd841e007f03881b00c205001800bee014009904a02200ae01800b801ffc1d60de06d834019e08e0276ee2be82880b404201780b405602200f0073a01820bf05b82a413208804280a00310007f83c41d80d005781c2000f1076033c15e070a0030010007f02080ec0700350185c02580f005602000e206c02800fc07803001780b40197007802000e206c02800fc06002f015c001fe0fa077037816e07e8003f41e40f107303901a00cf05802880e1c00ce04001fc0dc06102c014009e046010003a800ff06002fc1000710308104071fe0fd06082dc15a099c005a02000e804101d80e006e0350125c02c01520a404400dc04e007c906082e01520a404401e40e2069dd857d051010807402200e74035c19a0c90440214091fe0fd07b83b41c80cd05b828ba016e0ad054822010a028f004281c00b403a00f00738010a0600037403041520a404c82200514e06701b80c2057028013c00ffe0f007781c00de02fff06782f814009f04b7203501980c50427483601520a7050026411008700c7e830417a0ac05401b00d003801680a404800c0046d02f415609e046821fc01980c504201c008ba80b404e02541080359602b00fa04d01a80c005a024e806e834019a0c90630234110048ff077035c19e0c9047013a5006801c00c005202601200165c12c05702b008203c01d80c005e02d0130093a016e0b0054826411008701453019806102d814009e04d0220032f81600af05302380e206f027ea03301900b404201b80d406602200f007002400a,0x1a1d19c7197e18cc184217b5173816a1164b161c15c61570152714d1147b13e413811311125f121611c011771106109610330fa60f290ed20e880e170d650ce70c900c050b6e0afd0ab40a3709d40964090b08b5085207fc07a60777072106bd0674062b05ef057f04db049204490400039c032c02d6027201da0177010600a30000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0x35c16a0a9050026411008500c7802a0100071034013407003001680a400bfe0fd07883b01a00af0386c03401920a9053822010e048014fe835415a0a004e8264119c00d606a01e40c0059e006483140c00540267a02f016a0a904c8214069e008503801840ba04d01e80e803dfa0b805a82901260348003f41e20cd06482a40e140060020008203701800b403bd00d7064826410a061028fe83c416a0ad0520230059fa0f106802c00fe06f034dc02dc15e0a90520220051700b7050026412808802b805c00fe20cf06482bc14008c0447e83c416a0b00568214059fa0ec05a82c015a0850167702f815e0aa05300bb5c1920b5050026410e018fe07002040f2071ff07e83041700b50580280081ec0e406a03301900b4042019808803c01c009002b601a00c905c02c015208804381e40e2069c705c0280132094044021c031dc0c105b82bc10e02ee806082dc152099044021c0510007883b81d80e806802b6920a803400e00600290130023c41b00c906302a4110071014ff837816e0a004f825811de20d00578280118088043e602b013808d043ff037c1b40ce04c825c10e05eff07083681a00af056829813c08e044021c05dfe0ee05d82bc15a08e0176b832416e0a904c821c031d00d006483181100550228017f41e20ed06a0314109e20ef06782d815c0a80538288108029bc03e010007f03c81a00b0037014eee2be85801c00a204001840b0057028010807a03a011008003dfc0e004001fc0ec06e03081780b005001f0083f41e20e8068033c15e070ac0540104063f00c003f81e40d006102c010406e030fe07002000fe07903701840ae05001f0083c41920b8054821c0d2027fe07003581a00cf06302fc11c07f03881bc0bdbb8afa0a203d816808403301100780390007e83e819a0bc05a81e40ea055b805a8280132096044015402a005ff07503901760b805b82d414409601b7e833416a09d04cf402e01520a4044021c050027fe07802000fe07603881a00bc05001b80c005fec0de06b832413208703c81dc06fbc0d0067831815e08e03f81c40dfb60d0067831815e08e03f81c40dffc0d605b01e40ef7007802000e206802680b7fc19e0be05782a410e02e,0x191a18b7182d17d71767171116c8167f162915b91570151914b5145f140913b3135d12ed1297124111eb11a2114c111010ad100a0f800f1d0ed40e710e1a0db60d530cfd0ca70c6b0c080b710b1b0ac50a620a19099c092b085d07c60770074106c4063a05e4054d04cd045c03ec036f033302d0023901c9015900e900ad00560000) else (0x70832413209604a0062d01580a80528210049c80b40540294108024e405a02b014a0840127302d815c0a8053809b9816c0ae053821804d8c0a604b0238110087d404e026012a08400a7903681ac0d30297c0218108078ff07882ec15e0ad04700ba640f2059bc821809e0490130058010007f807803a41cc0c805281a2e815f414409e04e008bf81f80f004081e75415a0a404c821408bfe0e106c035419a0a00307803301080700248117c0198051024cb015807d026810406002d0124001fe0fd07903c41a00a905101c33c19a0ad0548280110087a603300d805b028013408802d00652419c05e028013c0940460076002d00fa0790228104070035018008000b980c8062829410804d002f682d015807d03a00e006a02d01480500190007883b01a00b005781c00dfe20ec074033c1600af03878833415a0a00470223f815c08003f81d80c204f01b80c005e0269603b415807d01a80b405200c9602a414a0850388134078030016f603701aa0d00668214099aa0a404c823010a045d506682b41520940440216f2086027811806e02900b002000f7007802000fa0710340134053ee0d806b834818c09603c81dc0adf00c004001fc0fa079034010407003701af402d415a0a904c8220051e00ac04001f40e2068028010405a0290060016d010807d03c811008203501480500180058003c41dc0d005801f40da04dc005a01f40f204101c00d4012005a603300fa05b028013c09a04400678834015a0a004e8238111e00c004001f40e2068028010407002d0104001820be05802800fa03d01afe030417a0ba05a02b013807de905a02b01500a504280d76c1b00d706a833418809402a6202d4152099046022010be00ae01880a70016807d03c81040700350180090040014fc07c03901b80d806a832416809904281e40a8035cd06482d41520990440217f41aa0c104e8264119800b603f81e408203801b80c004c02000b6b832416e0b504c8214031bb8afa0a203081740b404d02100e804401ea003000fe07902080e006e0300106d02b813c09c049021405c006,0x17c3177a173116e8169f1656160d15c4157b153f151014ba1498143413de13921356130d12b7126e123f11db116a111410a3103f0fb50f5f0ed50e710e1b0dd20d480ce40c730c1d0bd40b7e0b0d0aa90a3909af095908c2083807d4076406f3069d061305af054c04f60493043d040e038402e0028a024101b7016100d400630000)) else (if page < 30 then (0x10006082dc15e09902078833c1600af05002301110007083701920990380183fc1e00d706482bc0e004e8c02600f205501c0080032008002f803601aa0c105a82200e0018d706a82d415209904b0220031ba0c505602341090007883a019a0ad0384a015006801b80d4060029002ea02100e805c02c015408802d014805000b5606b01d80bc057024811806e019a703bc19c05e028013c08c02fe905481e40d32805401c409202901300900117007802000e206e02801240535007102b8124070029013005801c0079702fc14e071027810405e026e106682c015a09f044021e800c003f81f408203e01b80d6980cc03e81700a004d02200b6000f1074034016007d0368137e013209704381e006dbb8afa0a203e81840ba04201d008803d0007883b01d60e806802bffc1fa0f807883b01a007803800ba000ff07c83d01d00d806b81e3901680ac0540294053700b0054829811002d0128017a01600a9053022005a02801280172415f414409c01d008a881260860420064013e20eb05782b414c08e0177f83c416e0b0057821c05ddc0e705d82c015e08e04380bb3015809c04682133815c09e047821bc81740b605980cae815c0ac05580aba81740ac05580aa9410a035012d3821c05c027fe07b81e40efe20a303c80e73017a0a5046e082e40f0039e906481e40d34e08701b809efc08203fe006703200c205e02e016009e04d024811806002000700229c14806703200bc05d02c013c09a0490230038011de0ec074033c19a0c9062023011004c0247403541a00c905c02c015208702400a25006801c00dc06a02f01680a40116007002000fe06102e015c0935606b01d80c2057027812402d2805401a006e03501680a404d4806401a00c205502681240115406a01f40f206102a8110029fe0fd07883b81d00ad0387383241700b0054821c0514406201900a804c02280124c0a603300b80500270035481a407202d01500a6042,0x162115d71581152a14d414631400139d1361131712b3122911b81154112510c1105d0fe00f7c0f260ec20e5e0dfa0db10d310cda0c6a0c060bbd0b5a0aea0a9e0a5509ff09a90946090a08ce08920856081a07eb07bc078d075e072f070006d106a2068005c2051d0493041603a5034102dd0279021501b1015b010500ae00570000) else (if page < 31 then (0x10007883b01a00b003481240534104c016007002000c80580116c08701b0013500f206102cd402600f203901bcb815c07f03700dc05e0290075c02c01520a604400a004a005fe07883801ac0d0067831815e0a6047017809c02ef804202000fe07903a0160088037012006402800c00400173c192096044021c052027e806082d415a0a904400a3e01dc0c105b821c0f002ef8066832411008703c01840b20198083c418208603c0106500f107482a0060029013009001161028013408202d0100038011da0a80528214052025f805701fc0f004101fd801c008003f81840b805702ad801c008003e81840aa0490107881e4082039e106b82e01320880438062000f1077034016007d03680b7200d005802b813c0920410178080018008aa03500fa07902c015409a04400a70032016c05101b6f833c0c205fff06782dc13e099043d201e20e906401600a00490220022900c8063821c0d0058028012400b9008403401600aa05002480b4048014002dc027c132094044021c031aa0c605b82a41320880438063941700b5059025011808804280d2800c0040010407603001780b4041e20cf0578280118088e606b032018e08602b8126d81520a701b009c00f700b605002781320940440214031f80e004001f40e806102c013408202dc803401600ae05002480c005e020006001fc41d60cf066831011804cc405a82b4128088042d0415806c01e00b4054024bf05c027c13209404400631410a049022c001fa0ec07303901b60cd05a82880f9c008003081600ae04f01800bc040015002cb01e20ee07403401600ac03e810406002d01200335c1aa0b70548264128018a4032018e08703401600a0049004593067027813804ec8024002800c004a0030010007d03c810406a0300104001820b50568264081fe0cf060828013e099043d801c008003081600aa05000ec6013007903081540520190040017a018e0b805802a410e028ff073030417e0a7043009ac00ff06f833c10006102c0140083fe0f106082dc1520a00207f03801be0da06b026412e08703f815fc419a0af0568280110087,0x180917a51741171216e316a7164315e0153c147e142813d2137c130c12c2125111ed11a4115b10f710931064100e0faa0f200eaf0e730e440dfb0d8a0d190c8f0c390bd60b660af50aac0a560a0d099d09200896084007f707a0074a071b069d0613056e051804a70468042c03bb0371031b02b7024601f0019a012900d300560000) else (0x6082fc07f0007c83d01d00e006a032017009803c0163c019008003881a00b0050026812405a020004001efc0fe04001fc0f406e02f00df8010007d030815c0a004d02080b405200e0045c01e008003881b00a003f01800bc01f4105601b007803001680a80190007e83e81b80d505a81f007b0007f839c1bc0c705f01fac208402200d4048019006002000b9c0c803701840b0057027812408800e0045c01e008003881b80a004d016ff837c19e0c004001840b005002080f006e0300105c028012c078030015808003881b00a004101e00c005e02d01000338019008003081600ae04f0248110040008ac04201b008803c01800b40480140040016000c105f02f0170040a403200b00570278124088008b803c00fe07103401840a002f8003fc1fc0fd07e03e81f00f707b03d01e00ef07703b01d60ea07383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583280d28c02600b005501b8080032008002e002d00fa07902080e006a030012006400b900ae03701a00b004902200f806002f01300840112c08003041700b005602800fa06c01800b404800ce004001fc0c2058028013c06002f0100030011ae0c105482801320940440063f41f007e03c816009203500a80178010007f03081700a004f01800bc04000c004700320100068030815c0a004f02480800110007e83e81e80dc03e010407a02dbc03e00fe0790340160082037014c001fa0fa07c83b01780b503e5041900ac03601a00b005002480f006002d0040016c205002780bc05a0200060022000ff07703a81c80de06082dc14407ea403200d006102b8140092007bc03e010007d03c81a00b003701ae402100e206802c015409202d012005000bd20d6064031c10c057024d201aa0c806282100d00580280124011e80e106c035419a0c404a0152500a8034010406a03001480168008002080f807803701a80c00417007803bc100071034014005f6007002000c205e02480663009802c00dc04001900a0022900c803401840aa050024802000b6007002000c205c0280124033648afa0d805c028011003500a8016000fd07d03e41c20d505681f2800c004001e408203701800bc0412e06082fc16e08604201c409e026fd07c83841aa0d004c8183f81820bf05d02d815c09ef804201e00840120025b021006c004ac04f027005800600250018008002080ec0700300106ee05600b2e00ed06682b41000710340140083d00c105a82a410a028f804281e000d58085016001bf419a0bc05682a410a02c,0x1cfb1cd91c4e1baa1b461aaf1a3119cd1969191218a1181717b3170f163615ac152214d814741410121811a7111d10790fd40f3d0eda0e6a0dd30d490cd80c670c030b5e0afa0a7c0a1809a7091d08c7084907e60782071106ad065605f20581051d04aa044603d50364030e02b8026f024001f70193016e00fd00b4008500560000)))) else (if page < 34 then (if page < 33 then (0x4001fa0f4076037c1b809e04e02480f90c08400500180090006d03041700b705a82c014009e04e024bc41ca0b805b82a41440990490220051fe0fd07883b01aa0bc04f027012407c8003f41e80ec06a83041780af050027012407c0207f837c19e0ba04e024bfc1fa0f407603701820bc04f0270125fe0fd07a03701820bc04f027012407cfd06d02f415a09e0494001fa0fa07a03541980ac04682100f9980bd0560234109a00c1058028813209204702335419a0b5054828810bd00b805a82c01520a204280a3a01700af05482881240870146ee2be836814409e04e02480b402200f007002400aad00c605b82bc132088005001ba01ae0d50668324144092043d10264124089da05d0284132092e805c02c015e0ad0548288124028ff07e83ec13c09c0495680a403200d005802b81540a004900500233017a0ac04682100195a02500a805281a007003701800a4015d40da067032c0b604fddc0a204f02701240860278108044012007802a000da06082f015e0a004e0248081d40da066032c0b604dad000a0030012b40124014009ad002900500273817e0a7047821bf41b40c105e8278125b40c105f82bc138092da06082fc16e09c04956804200280095a010c00a00357c0490048015d00b805802a414c0a4051024b681820bd05a8278125520a20490227681820ba050824bfc1b40c105f8270125fe0fd06d03041700b00500270124040fb06f82fc138092a20490218109b40ba04f0270125e00e1038012408a04101e80d400b4807803841a208403801600ae049ddc57d0a483801800a204001840b005702801080820380180088041bb8afa1600a003801800a204001840b0057028010808203801800880411802c010406e01900b005001140078030010a08003c81c00c205f02d00e0039e0085038017c0b403f01d0073c01d80dc06483101180700264b015807d03880f005a024010f002000c205c02c015c09e026010805800ff80f006a01c00c205de806b835419e0c90440122c00e004001840b805802b813e5c0ef06082fc0dc030017809801d9c09804001b80c205e02e01600a004f01c0064010007,0x186317e517a9171e16a11624157f153614b9143c13f31375133912d6128d122a11c7112010ba105710280fec0f7c0f330ea60e5d0ddd0d940cfa0c890c400c0e0bdc0baa0b6e0b250adc0a930a610a2f09fd099a0951092208e6089d082007e407b507790709069805bd04d5047103d90376031302af022501dc0186012200b10000) else (0x10007f83041780b70580280133fa0f1074034019a0c10384d016807d03a01040700350190053c41d00d70648310110048f807001f40f206803081600aa04902080e3981b40c105f82d814e09c049021804d0007083701b00d7068027e6810007e83041680a904c81d00700350168090029f00d403081640336c08501b001ab404a0150079034012408e04502080e005200a0047c030010007f03e81e40b004101b80d7f41f00c904c821c0f37007801f40e2068028010405b3405a01d008203501680a40294007e82f415a08002080e0060020fd07603941aa0d006682300990006082f01600a904c8102000e106a83341820990208066c00e005602000b805802800b0041e007000300123009802a812406e02000c802000b4e06701fc0e2061027811801d4906a01d00c205802a8134092014b0833819007f03681600a004f026812400f61043011805e02900b002000f61043013c09202600b002000fd00b805a82c01520a6051024810b9009803401600a004901c00940400190040016500a803400dc06002d0148016c00e003f81840b0057028010711827c0b404201d7883a019a0ad03f81bc09ffe0e106e03601a00a00304001fa0f1074034015a0708003681b00c105c02c014009e04c8258124040fd066832415a08503081740994c07683300b8050026811005bf00c005b0104072019ec05a82c015409804600b00319008400c8027c0198061028c001fa0fa07803541980bc03680f6f00fd07a83541000790340160082035c005a01f40f205502201040700350180090010005f907802e41320700128017601aa0a004c825811003500a8016800c0040010406a02d0148082020f004081e40e14807803200f207002c013c0520079402a00d003701800a4048008f006e81c00c205de405f02e016e0b0057829814409604700d805d820bc05b82bc132040b003800fe06102e01600a0020f003c81c00b2049f0070836018c0c404401c00915606b01fc0c205802b811806e016f107403401820b5054828814009204602200d2028f1068033c18c0bf05d02d813c09c049023809c03eda06082f415a09e0497f83c41b40d006082e01600a00490238110040e806b83541a00c90510248110048ad012805401a007003001780b405200a,0x19dd1979192318b2185c17d2175516fe1659161d15ee154714ca1481141d13b9134812e5128e122a11b9118a111910b510440fb90f550ef10e810dea0d860d220ce30c8d0c370be00b480ae50a810a3809d509a609770906088807e4078e071e06ba067d060c05a8056c04d5048c042803ec03890318027401d0018700f000800000)) else (if page < 35 then (0x2000ff07e83e81e80ec06a830413c09203e50018004101b80d405e02d0105c02d01600ac05482981100840140017e01080780024a01500a504281a007003001480237715f42580ac05101b00b404201a80c005e02d011007803800ca703380fe07102b814009e027003eee2be85302580cc05602880e20500268110084041014808803c005ff06f835c17409c0497e83041700b0050010007fbb82580ac03e81340820300126ee2be82880fa05a02100f406a02200f00737704b015807d02680d4060029f803c81d80e807102c013c08c03801b80a402c008003ff83c81de0e4057828b7715f41800a204001680a004d021010407403801b80d406002200f0038011bb8afa140060028810005a021010407403801b80d4060022f206b034c0b6057ac03601a009a04101a80c005a02901300237704b015807d02680d4060024b805802a414808803881a409390068030813c09203801b8064028008003e401a00b00500278124060020006002000f6007803801920a9050026410a08003f81c00c205802781340314807803441900c4054826410c07903801a009202900c76a38b83a80e406a03370835416e0b504c822010ffc0f806b02600fa07903401600ae03801b8064029fa0e106082d4152040e805c02a414c08801680a004a005e805c02dc1600a904401a404f5008602b811807003701a80b4052026007002000fb80d806a83341920b504c81f40f2075f1068033c18c0c105f82e816c09e04e024811c04ea003000fa06102080e005a020e8070835c1a00c9051021c0914008003fc1f40f807883b81bc0c003f01c40c204101b7f83ec1cc0e40510278138092ae03881840a004f01f00c005e02600c803000b0107c03041020788003e01820b005702b0132078036010007603701800bc04c00e0065341f00d103c7c03041600a404281e00e206d02680b37715f414406102e813408403a011007ac00e003881840b00570278107f41f00c105e81e00592c07c02d01520a504281e00e204d020cb01f00a905282140f0071026810406bf00e905481e00d34007c02e415209904001e007603701ad001f00c005b01e00e206102d00d4060026010005be01520a703c009c00ff00d106082980f0071037813fe01520a503c009400b8c0b7054825811c088043d801c0080030815c09e0198003441820b802000fe980f806601f40f007103081100195808403e813409203c01800b40480140040017501520a7042015005d700b405802b01520a60440210050024d0066830415a0a00470223e019007d03c81a00c205802a8124070008002e703200e2051,0x1daa1d1f1cbb1c3e1c0f1b9e1ad01a5f1984193b18e5187f17f2178c16db1692159d14dc14a0141613b0134d12c31239116d10bb106f10190f750f2c0ebc0e590db50d380c940c300bcd0b1b0ab80a2109e4090b08db085e07de077a073106b3063505f9057b04d6048d042a03e1038b033402ea027901e20199011c00c6002f0000) else (if page < 36 then (0x1f00f1068826410a078028012406002000c0038019f00b605401e004e007e006703200c2057028013c09a04902300c004000e0060022580f806d034415e0ac054829c14a09c04281e00d804d0187f83e01e20bb058029811c07801770834019a0b004e82381112807c02bc14e08703c01a008203701800228010007f83b81d40e406f02dc14408003f01040780300107c02b414a08503c01040734907c03c41dc0d105301e005bf00f10688298132078023ca02000f807883b81d80a803c012406e0300168016920f807883440fe07801b80b805a027010d241f00f106881e00b605002480380194907f83e01e20d103c01840a004f026812405a020a484001fe0fd07c03c41a00ce05481e00e00610280134092041a484001fe0fd07c03c41d00d003c01c00a004f0268104040008a484001fa0fa07c03c417a0b505602a40fc078036010405a029010003c0194e07f83e01e20ef03c01780ae050024d0018007d030810406a029fd07883041700b5058028008203ffd07883a019e0af0384041f20e103e01c3fc1bc0d0067831815e04e9a02d007603801b80d405a02400a5201aa0a4050826410a06802c0140092008b003800fa06102f01600a0020ee067831814206102f815e5007902480e006a02d0148098011fa0fb073039014409e04e024bc41920b805b82d41520a204900a2c00ff077034019e0c605082000c2058028013b8019c0c804301840bc058028013c09a0490230098040016004001fb81cc0d0067832819008e043013808dd00e106c02e016e0b0054828813208401446013006102480e00320140047883ac1d00d0067831816008e038013a580ac03881bc0d203001780b404800f0065b82881320970426d83601ae0d5066825010a054c80148026000fd07883b81d00cd05859306d02b013c02cfd05e82b008203de1067830416008e04602236017009904a0220082021aa03500e805c02c015404a005b2457d074036018e0b8054822010e02800c6b833c14c099047022010f4007f83b815e0ad053023810004101c00c005c020948380190071030815c0a004902080a40400190040017681980cb05c02d41580ab052026412803400cd041920a404a022010a06802c0140092046018008001c008b803c01de07f0388140092041014d801c007f030816009e041a08320132079028012406e02f014802000b6007001fc0c20570248106c915f41aa0c905c029011008500c4a01880b504c823011008503400e006002900452019009903c81840920460148023e01c008003c81a00c2055024811407001900af403041700a90530220051aa0cd05e028013a094b003800c205e02d816009a020,0x1e591db51d6c1cae1bef1b7f1b291a9e19df1989192518cf182a179f1721167c15b014e413f11373131c12ac1263122611d0115f10d41070101a0fa90f460ed60e3e0d660ce90c5f0bfb0b7e0af30ab70a540a3209db099c0960090a08b4085007c3076d06c80616057f04c0044f03f8036d031602a3020b019a010300ad00640000) else (0xfe07e83e01c00db06c83581aa0d006403001700b5058028413c09c04c82580f005801a00bbf81f00e006b03401900c005c02c015009904b023810e07802c00d005c02c0107f03e01ac0b8058025811c08703c010407e02efe07c035817c0b8058029812c08e03c00d805d4807c03201700af04b022010e07802c0140051fc0f806c835414209903c00bfc81e20ef072033c145f00e805c02d415a08803c00a29c0f806701fc0f006102b812405ffc0f807883a01c00cf06002c015e0800385201f00e006402dc15e09904001e00d005802b8083f81f00e006402e014209904b01e00b005701aeee2be85001800a204001fc0b404202080f406a0300110083e01c00c005c02c012c08e04401fc0f005802b814006a02d0107c03901c00d506403001760b805b82c015209c04b023811007802c015c09c04c01a80b4040007e006001fc0c205802b814008203c0178083e01c80be05c02dc1600a6051025811c07801b00bbe01c00d506403001700b0054829811008503c01600ae04c01d00d405a020006d841f00d906a82640f004f01c80a001a007b805581f00d606a82e011007803481840bc058023011405a028013803400f5606b035418806a03301900bc05802b813008c045021008802c004d506201dc0d4066032014c09804502100880095a02900c803401840b00570248034015f00b904c81e0082039d806a83401700b005102801320920460220031f00af054828013208103c01c40c34807c036419009904381e00d0058028013f64190084034014009204401a809003200c0040017e01d207803480a7f41f00f107782640f00400148066000fd07883a01a00b805a02c01520a605102481080700124001f009903c0100052027003fc03140f0045002fc03c41de078037fc02a414e08703c00bbe01d00b804381e006202df807402e012c08804381e00e2031f106783041600a204c8248118087f807402e016008803c00d404a005b004041f00f106081e00bc04d0104a01f00a803c01a008203701780232010c068030815c0920370130038010007fe07c038019e0c105f82dc15a0a7050021c0fa07802b813805e019ff06082f01600a904c8103e01620ad03c01a40933607402e016c0b0054825c11008704201fc0d205702080e006e018b805b028013c099046822010a018bf03f810007f03d01780ae04101bd381f00ce03c01b80bc057024803ab4052019006802c015c09a049010802a500f806082e413208d03c00dc05f0007703681820be05802bc14009e049023408002e8003681b00c105c02c014009e04c824811004000c5801f00e8070034019e07803801b40c205c02c014009a020ff07c02dc1520a004081e00e2061,0x1eb81d921c931bfc1b651acd1a6a1a2119be194d18c3181e178716c615fb14c8143e139a129b1210111d10440fad0f2d0ee40e4d0ddd0d520cae0c720c020b430adf0aa30a670a1e09c8095808e8087808070796070c063405de059504bc044c03db036a02ea027901d4012f00700000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2359 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (10210+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 10210 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 10210 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 10210 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 10210 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 10210 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 10210 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 10210 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 10210 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 10210 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 10210 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 10210 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 10210 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 10210 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 10210 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 10210 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 10210 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 10210 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 10210 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 10210 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 10210 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 10210 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 10210 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 10210 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 10210 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 10210 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 10210 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 10210 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 10210 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 10210 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 10210 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 10210 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 10210 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 10210 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 10210 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 10210 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 10210 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 55, refAt (2304+i.val) < 10210 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2359) : refAt (i) < 10210 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_18 : i < 1152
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
    · by_cases hp9_13 : i < 832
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
      · by_cases hp13_15 : i < 960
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
  · by_cases hp18_27 : i < 1728
    · by_cases hp18_22 : i < 1408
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
          · by_cases hp25_26 : i < 1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases hp27_32 : i < 2048
      · by_cases hp27_29 : i < 1856
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases hp30_31 : i < 1984
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hp32_34 : i < 2176
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases hp34_35 : i < 2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases hp35_36 : i < 2304
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10210, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2359) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10210, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2359
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b504248211420a60499037d8129c0dbe01590736820740eca04a5038081ed4208204a90275813b409d206a9037281d14135209fb00b3838e4005206b7029f80dbc1cae05608014c04040051039d824c81bec094e06df0338819cc0da60693034a826b4173e0713060e827640cba103300ac839b412e2084d036680d2c108a0849041382094103a081703b2812940e0207b5082080cc409521059082b8103c073a031d018a80c840e0a070b0829828340d520cab026f8139409d206e503a2821a4090a074b07978281c185e0af388fd81bb2090b070b038281a540d6211f704bd8228419020bbb02b080e1c090a0af28434c19cc1092084504b8821340d9a04a503808415c102e040f01ce80c54063a07050385828340d520695082c812a4066204a7024c81bec0eca081d04128209c069603210655813a40dca0745027681b7c0ce206d30349826b4173e0713060e827640cba103300ac839b40f6a104108d480f9c10d20867035b800a40e960c630358400a6103a076504d4827ec02ce00750014838e2195706a9033981c2c20a6070503ba839b40ce206d3034981a54135a0b9f03898307413b2065d081981c040dbe07b506fd8149c20ee0cd303588281c07ce0af3079781adc1c32038703a28492a141b106d0472c13ac20ed040f836681e5c166e079d0358839ac0d51039d81ce81a6c0eea0499037d8129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec81974206601590736825c4109a06cd041382094103a0765025281c040f6a10410254832ac081e092506bb808441f720167088f838e41fee08cc8207c32ac0d2a0673082c80cc4103a0e6d01ce81a6c1b6a0671036981a4c135a0b9f03898307413b2065d0819821340d9a034b01a182124104a081703b2812640df604a70252812a40dca0bfd083280d6c06ce06b703548040c081e024f04724103e073a069b025281c04094e06df03da812640df60671033981b4c0d26069504d682e7c0e260c1d04ec8197420661059025481d94102e08250426821240686034b0198820741cda0db50372841940d6e0bfd01ad81aa4081e0fb9088f832ac0d9a010301b3825c4104e0e3b04668130c047e0a0d00fe432ae0d2a0673082c80cc4103a0e6d01ce81a6c1b6a0775033881b4c0d2609ad05cf81c4c183a09d9032e840cc12e2084d036680d2c0686084504248209c104a081703b2812940e0204a7036f81ed4093206fb025481c2c20a60cab079e80d7c06b606b703548103c1f72111f046683fdc191e06e487fbc0d7c0d6e070104d682e7c0e260671032e819cc20620693036981a541a5a0207089042336119a07048207c1dd40e0206df03da826b4173e07130338819740ce61031034981b4c0d2a021106968103a1e7b070b034d836d4072e0391057982284223e0cd302b9813721b6b03650218c10c415e50cab81ce81dd41aee06e50279832aa1aef0765025281c04094e06df03da812640df604a904d682e7c0e260671032e819cc20620693036981a5419ea0d2d80ff835dc03f90cf5834d812640df604a7036f819c40ce606d3034981a54135a0b9f03898307413b2065d0819805641cda084d036682094103a04a5038081ed4208204a9082c8081c04220fb900b38447c1c720ac7065d80d9c0d5206b701288265a1957039d034d839b40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc109a06cd01a580d0c10920825040b81d94093206fb025380cc4094a04a9082c81b9417fa1065027a813dc06ce06b703548040411cb08e50506c083c040e09930507801d40d8e12490928423960d5206cd008081dd40e0206df03da826b4173e07130338819740ce61031034981b4c0d2a0adb00ff84944197a06c703a08226e11ca0a0e8207c1b340202070100ba80844141e0adb092881b1a073b07750736825c4109a06cd01a580d0c104e081d03b2812940e0204a7036f81ed4093206fb0198812a40d2a0673082c826b4173e071303388197420620693036981e84073a0211080c807fc03fa00df0069807cc197a096500f081adc0d8e0ed1037280ed4141a070b071d83cf41a59039d842681b340f420775024c81bec094e06df0338819cc0da60693034a826b4173e0713060e827640cba103300ac839b412e2034b01a18209c104a081d040b81d94094a070103da84104066204a9082c840c41f7201670112848d408660e390382823341136039d03a58364c081e070b0617815cc19ea0b69037681aa4195606e486c9c083c134a01ff00fe81dfc1979040f836681e840e02069508ec81adc1e5606a9008483fdc141e06e50363813841b25039d8382823340d9a07a103ba81c04135a0b9f0389819c40cba0673081881a4c0da606950358847dc12f6040f028180e240ae60db501d883d7c0e1606a901ce80424049e0945009b8081c025e01ff00fe8368e0f0a0ed084b8c21340d9a034b01a18209c104a081d040b81d94094a0701025381b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420820499037d812a420b2070d01848430c041e021501088495c0d6e12630358825c420ae0da30819839b402b20fb900b3810cc1c2a069b04a0808940e0a125b09384368e0d6206cd0932849a40f42012d006981b1c081b03b501be80f2e081a03ca84b8c498c0d6204a902528129c093206fb01a180d2c24ae0701036f81ed4109a06cd03868430c0422020f01848209c104a081703b281a540ce61059093681c2c1b461265093481e8412e2012f0069804240d8e126b0029849621b47126d0385812a4094a04a7024c81bec0686034b092b81adc0e0206df03da821340d9a070d086180844040e021501848209c104a081d0338819cc0da60693034a826b4173e0713060e827640cba104101988416420660e6d00ac83ee402ce0433071c838541e56036f034d825041b46116b011281b940e0a0bf70938c2aec24df06ed09158348a24db1263025481294094e0499037d80d0c06961257035b821141092084d04138209424d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x713060e827640cba1033042681b34104e082503b2812940e0204a7036f81ed420820499037d812a40f2e0485083b8159c062a053f029d814c40d6e0c250081814bc0a56124f050382ac41f720c638376805d40422093d0434c283c226d04858338819cc0da60693034a826b4173e0713060e827640cba103303a5821340d9a079704b8815cc073a) (ReplayFast.packedGroup 1 0x318e044e06b7055883ee402060c628242c25c40ae6039d025a82124108a06730829819c40da60693034a826b4173e))))
def a0 : List (Nat × Nat) := [(20,0x1aa0c8056028413208503601600a0049023010406a0300168038018008), (462,0x7c03681b20d5050826410c078), (485,0x5d82e016e0b2057829812c036), (518,0x5d82e016e0b5057825810e036), (519,0x3fc1f00c005d82380f0031), (536,0x3941aa0a404a0230110085), (578,0x3f41f00f106c83541780a104c82180f002f), (1076,0x14008003fc1f40f807883b81bc0c004001f80e206102080f0060020), (1101,0x6002b010006c02080f006e030016809004000c), (1126,0x7f83e01d80e806802c00f0070), (1138,0x1fe0fd07883541780ad04f027012407c), (1208,0x3f81f00d906a8284132078), (1286,0x1fe0fd07883681aa0ad04f027012407c), (1401,0x7c038019c0c803c01840ae050026812408c0300100038018008), (1585,0x2000ff07d03e01e20ee07483801900c005a02000fc07d03c01c40c205802b81400920410180080010007), (1658,0xb083e01da0d906a828413208603c0134060028), (1686,0x1bb8afa160070028810006102c015c0a004d02100e8044020), (1737,0x6ee2be85041c00a204001840b00570280108074030011008001c008), (1745,0x1bb8afa0a203e81840be05d02100fc074022), (1754,0x3941aa0a904a0230110085), (2043,0x3e01c00a9052821410007803881600ae0500268104074020), (2359,0x29c0f807883bc19c078030815c0a0007)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65d038b8410c104e0825040e8205c0eca06df03da84104206204830739812cc044e0225034d80dcc06ee0391035881b1c0e9e011b025a8059c245a090f01078283c025a00ab035b80d8407d20ba3048ec356c18fd090f837681b340f4a0701018e81b94104e081d03b2826b4173e07130338819740ce61031034981b4c0d2a01fd08e0836a412ca0ed10287804bc08ca070b01478158609ee0284825ac1e94063a01750108836a4141d04b3841381ed402ca021101488336423810483836681e940e02031d037281b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec819742082103103fb8114402ca0175010880a4403fe01fd0141807cc1da20da90385804bc141e0b89074f802340d8e06b1086f8425a08a30227011283c2c0d350433825982fc4099a044906b8810ac0906043f01ffc44d41239039d842681b34108a08490413812940e0204a7036f81ed4093206fb0254819c40ce606d3034981a54135a0b9f03898307413b2065d0819839b402b2039d01ff81c14063a043303728114417ee10490376410ce109a06cd025281c0407fe0705018e839b4103a0765025381b7c0f6a0499037d80cc409520695033984164096a0adb00ff81bb408660bbf0113836d409ba090f044e84722086704330385821340d9a04a5038080ffc0e0a031d059b839b40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc0696082503b28129c0dbe07b50820812640df604a9082c840c40ac2016f014884064090a0225006f83fec050206b7035481d5e04860dd88242c1a540d36048501c841586094a0701025381b7c0f6a0765042681b3407fe0705018e812a4096a01fd059b80e740eee0499037d819c40ce606d3034981a54135a0b9f03898307413b2065d0819805641cda034b0412820742082105907dc8059c044a0e3900c28060c0d360ac701c98446420c60367035481adc0052099703a581c8c026e06b101b88446a096b03ff0382812640df604a7036f819c40ce606d3034981a54135a0b9f03898307413b2065d0819805641cda084d036680d2c104a081d025281c040f6a104102548081c04220fb900b38089c044a0e39034d8121620c611228219c21340d9a04a5038080ffc0e0a031d01ce819c40ce606d3034981a54135a0b9f03898307413b2065d0819825c40696084504248209c104a081703b28129c0dbe07b5024c81bec095210590219824940e961049010881ac40dda0fb9028682a44044e0225079b822ac147903ff81ce825c4109a06cd042282124104e0825040b81d94094a0701025381b7c0f6a0499037d812a4135a0b9f0389819cc0d260671032e81b4c0d2a03ff038580c5408660757082481bb4099a0485028082a4408ea0f37022481154113e06e504668062e047a018a8242c0e7412e209ad05cf81c4c108a0695032e81a4c0da606710424819cc07fe070b0219841240dda04cd03ab821340d9a04a5038080c54104e081703b28129c0dbe07b50254812140d620503023a8112408aa06e501268062e124a01df01098062a0867084d0366812940e02031501ce812640df604a7036f819c40ce606d3034981a54135a0b9f03898307413b2065d0819805641cda076503da84104066204a9082c81144124a0ce30107808440d520167021982b1c1e56069b08ec81ada090b084d0366812940e02031501ce812640df604a7036f819c40ce606d3034981a54135a0b9f03898307413b2065d0819805641cda076503da84104066204a9082c81e5c0e96045104928338c041e0211067a81aa402ce11d9021983cac0d6d04518413820740eca07010372810b409660bf7023581bb408a201ef066482b6a07ff039d041d812640df604a7036f819c40ce606d3034981a54135a0b9f03898307413b2065d0819805641cda0971042681b34108a0849040e81d94094a070103da84104095210530242812d40d62079703a58158409d604ed027481aa4235206e501ff81d14135209fb00b3801d406de0e3882b0c15cc104e0825038081a540ac2031d018a82c7618aa052a82b0c1bec0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819742066015903b281c040f6a05610280848ac163a06ec82b0c209c104a081703b281c040dbe07b50338819cc0da60693034a826b4173e0713060e827640cba1041037d814bc140e0560825ac25c40ae6039d042681b34104e0825040b81d94094a0701025381b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420820499037d812a40a0604b506a5814bc063a022702b0c2ac40ac104b584b88140c090a05730424821140ce6105301ce819c40da60693034a826b4173e0713060e827640cba1033042681b34104e081703b2812940e0204a7036f81ed420820499037d812a409d604ed027481aa4235206e503ce81d14096a031d04bd8281c22a60561837683ecc152104b584b8821340d9a0765025281c04094e06df03da812640df604a9025a8430c15b601ff0376807d41aee11c8825ac1aa40e8a084d036681e740ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc0eca04a503808129c0dbe07b5024c81bec041e02070108833d402560075002683ee2090b097102b980e74096a08490422819cc20a60e6d033881b4c0d26069504d682e7c0e260c1d04ec819742066084d036680d2c104e082503b2812940e020499037d8129c066204a9024281ac40a060c630275813b409d206a9037281e740e8a0e19035b814fc0ac20df101df80c540212069b07af82f2617920924870cc21340d9a06a903ce80e74093206fb025381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc02b20e6d04b880d2c0686084504248209c104a081703b2812940e0207b50820812a420b212530014841240dda0a910266835de1e6e0cab845382c9218c7050302b9819cc20a606cd038081b7c0f6a0671036981a4c0d2a09ad05cf81c4c183a09d9032e8410420ee056706a5814bc062a053f03d28195418c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x671036981a4c135a0b9f03898307413b2065d038b8410c06960343041281d94094e06df03da84104093206fb0198812a420b2103102418364c096601ff00f9832f41b52073b0507826a40d8e0165011380894132f0d07034d412ce04220ab304fc4120e0eea06ed036681e940e02031d0372819c40ce606d3034981a54135a0b9f03898307413b2) (ReplayFast.packedGroup 0 0x120e12e2039d037281bb40866105703ba821340d9a07a5025281c04063a))))
def a1 : List (Nat × Nat) := [(197,0x70033010007d03881840b0050026812804000c), (462,0x3e01b20d5050826410c078), (511,0x7f83981c80de06e036c1a40ca0510278138092), (537,0x7f836c1b20d5068033c19a0a204f027012408e046021c09c04c), (552,0xf806382e016008703c01c40d2049), (577,0x1f00f006c83541a00a2050827813809904902381180780388138098046), (578,0x9603e01d00b8058022010a0780388134082028), (601,0x584190058028012408c0300100038010005), (602,0xddc57d0a483801800a203881840b0057028010808203a01b808804001e), (688,0x2e00fd07803b419a08003881b80a0030), (939,0xfd05a82c015a08503881b409a02c), (1159,0xb003fc1f00f0070035418c0c406002840f007102c015c0a004e02600f807401e), (1166,0x7f83c81c80cf06683181520a204b022010e04e), (1227,0xf807402dc160099044021c0f0028), (1422,0x10007f83f41f40f1076036c1aa0d005802880f8070), (1508,0x1c00ac04001f40d806102c0134078030016809004000c), (1621,0x8003fc1f40e706f031c15e07e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x143039f81b34104e0765038081ed4208206fb0829812d40dda0fe307ee8332c063a0ecc825ac15cc0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104300a181cfc0d9a0827041281d940e0207b5082081bec0a02099f05ea80c740f4a048305038058c02ea019501088443421860c41049e847040aca057106a0844dc087e0531015a8152a032f042b025381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e80e740e2e104300558050c0e7e0971042681b3406960343042282124104e0825040b81d94094a070103da84104093206fb025484164120a070b0276813ac0d5204b5018e82acc185e0a07049a8259403b201e100cb42ace0f3a0573036f819c40ce606d3034981a54135a0b9f03898307413b2065d038b8410c0286073f03da841040dda0fdd0665805b423be11e103588281c0d3610c5075e81b1a032f070b027581aa40f3a04e5027681b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860143039f8410420620c2f05038058c032a016f04d480634032e0ab3073982b841142105f05dd81d3c24510ab383ce813ac09ca04ed02b981fdc087e0c5905dd846a4136b0ec7003a412d6094e06df0338819cc0da60693034a826b4173e0713060e827640cba039d038b8410c01560143021581f7c095204a5038081d94109a06cd048281c2c09ca0c0f026f825c4108a084904138205c0f6a1041024c81bec0662103107f181bb40a0204b50620807fc03fa11c1049e807b403e601e100ee810fc08ea0633882f83204111a048c825ac25c4094e04a503b2812a40dbe0671033981b4c0d26069504d682e7c0e260c1d04ec81974073a07170821802ac02860499037d81c0420820fe3037681404109a06cd0215824140e1604eb0276815cc0e7e034b041382094102e07b5082c8084c04220ce500c68058c02ce096505038056c0a5204b5023b808940c66069b066383162120b07b5018a81f4e124a01df0126811b604260ce48215c129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec81974073a07170821802ac0286084d0366820940eca04a5038081ed4208204a90215813a409e204ef038581aa4062a09250084808441e8e04b48215c129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec81974073a07170821802ac02860971042681b34104e0825040b81d94094a070103da84104093206fb0254810ac062a092507f1808440dda016300b381404140e015b046682b840fa610568215c129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec81974073a07170821802ac02860971042681b34108a0849041382094103a0765025281c040f6a1041024c81bec0952103103858414c0ae604bf04828334c08da053b061e8313c063a11ad07f18281c0dda016302248084420ae07750696402ae12e2084d03668211410920827041282074094a0701033981a540dca042b0382802ac062a070b0829813a421be0c3c8055c10ac0e0a06e501ce825c4109a06cd042282124104e0825040e8205c0eca04a503808129c0dbe07b5024c81bec095209ad05cf81c4c0ce2065d0339840c40d26069500558281c119a04e90278813bc0e1606a90084812d415b601ff00fe81bb403da01f300f1810cc20bd04b58338819cc0da60693034a826b4173e0713060e827640cba0717082181aa40e7a06cd03ce84164041e02070507801d40d8e001d04cb402ae085607050372819c40ce606d3034981a54135a0b9f03898307413b2065d01ce81c5c208607df04b8821340d9a034b01a180d34108a0849041382094103a081703b2812940e0204a7036f81ed420820499037d80cc409521059055881bb40866105703ba8103c096a020f01028081c04220f1b09208058c1ce6072104d881c2c136a08cd045082acc0d8e0aa90055847cc1ced0ab3834a819cc20b20f3f01c18016c0d3509b58278813bc169a06a884d8c15cc192504b5837681404104e081703b281c04135a0b9f0389819c40cba0673081881a4c0da6069500ff807f4127a11c100f983b4408ea043f03858112c20a60573064082412085706e501ce825c4109a06cd01a580d0c108a0849041382094103a081703b2812940e0204a7036f81ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e84104093206fb0254841642062031d03d28120c0dda042b0280810cc20ae077503e98056c08a2016501088430c03fe01fd049e807cc1da204b50385826be0d8e090f8829815cc1a8107d3834a819cc20b204a902528129c093206fb03b280d0c0696039d042681b340e02031d03d28120c0dda0971041381b7c0f6a0a3d08e04120e0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860701036f81ed420820fc707f182b6c044a071b010884994186206b08215c21340d9a07a5025281c04063a06e501ce825c40da60693034a819c40cba067308188211410920e6304d7826c4136a0c1704db826ec06860827040e8205c0eca04a7036f81ed4093206fb025484164135a0b9f03898270c0dda0433082b81dd40906015b00ab839cc147a01ff049e8470403da01f305cd84744114a08af0287827141b5206b1055980ddc06f606c705078046c0272028f0487802541aba0285021581f4c043a0b5a8559c19c40ce606d3034981a54135a0b9f03898307413b2065d038b8410c0dbe1041034d808941dc20d6f014580a4415860ee2851ec205c0d2a0673082c80d0c073a0e73042681b34094a0701018e819c40da6069304d682e7c0e260c1d04ec819740e2e104304b880d2c069a0765025381b7c0f6a10410198812a4040a0211051e81b1c1e7e0383034d83b8c044a0ac2851ec0814041e06cd03d281f7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e84104155200ab034d8034c07d30225002c402ae0d9a0a0f037681a5406e606b1008d804b4015606b701f482e8c123a036102a280efa09070673034a8205c103a08270424821140905) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x197825381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e80e740e2e104300558050c0e7e0971042681b3406960343042282124104e082503b2812940e0207b50820812a40932105902158065c096a070b018a824940426021108868058c140e08cc825ac1b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c2086) (ReplayFast.packedGroup 0 0x85702850226811441415))))
def a2 : List (Nat × Nat) := [(85,0x3e01b20d505082640f004c), (203,0x3e01e20d906a8284132078), (500,0x12805401c409203801800a404c008), (533,0x17007f83e01e00d006783341700b0047021c10007803881b00d2050027012c092030), (566,0xb083300d805c0280134092005), (577,0x3e01c00c805c025811008704001e00e205802b813c060020), (793,0x6ee2be83f41d40e606e03541960c4051027813809404901680a802200f007002400a), (1001,0x76838019808003e81840b00500268124040005), (1154,0x3b41c00cc03e81840b004d0248104040005), (1159,0x1fe0fd07883b81bc0b704f027012407e), (1239,0x7f83f41f00f1077037813c09c04901f80f0036), (1240,0x3fc1fa0f10678334160070), (1242,0x12c05c02c01580a905302200d803c01800b4018005), (1310,0xb083e01b20d506683181760a104c81e00e204e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab01a780d14063e06cd091f80c740f4a101907f18058c02ce06ed01128056c101e069b0739830d41e7e03db050481ac40d8e01b9835b8046c025a013d0107807fc1a5a01b905ae40c7e0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81b7c208203dd01e880f640d3606c7035b80894004207a305c38426a015704a7036f819c40ce606d3034981a54135a0b9f03898307413b2065d038b8410c028607df004e812940e0207b50820812a420b200ab018e80c7c06260307036681c2c0e1a0bc5035881e6409060419020d80fb407e203f7035b81aa4004e0241053583f8402de0a9300008089418961107034d4120e0f3206df00a181cfc0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e8410410c20865042e81a6c0d520225000e8090402c6016d0148826a41dc6008b804580a1a015704a7036f819c40ce606d3034981a54135a0b9f03898307413b2065d038b8410c028604a5038081ed4208204a900558120c10c20865042e81a6c0d52022502a5c058c096b029106c14120e01560767025381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860143039f812940e0207b50820812640df604a9081881b3406f2069b042d821540d5206b10120811541a5a021304fc8394414b2074f07024115601ee006307f983cea06f306cd004e812940e0204a7036f81ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e84104093206fb0254841642062022500b18406401d600d301a5c3b4c127500ab825381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860143039f81f7c013a04a5038081ed420820499037d80cc4095210590818802ac044e0225034d8455c072610610683844540fe60379035881b1c06ae1225000780d0c0d6e036101a58497c023600d5035481154025a01370107829ac01ee0d2c822ac1aa4094a0701025381b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420820499037d812a40bce039d05e38249403fa070d03858114e12ca044d860f80fe60aea0c5081cec081c052a063304fc40d2e0d360701034a819cc20b206cd07b581aa40482034b01098081c052a09f90886846d40e160c8b014240d2e0d9a070105e3824940e1a0dd1038540d0e01a2000100c6c2774003100ab825381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860143039f80274094a070103da84104093206fb02548058c032a0211088682f1c0e16070d005581e940f3e06cd0892823ba01570499037d812940e0204a90338819cc0da60693034a826b4173e0713060e827640cba04a7036f841040f6a071708218050c02c6021105e381c340e7e0195088681c2c02de009d005581b3411de03ed01f880fdc0d6e0cd50354402ae093206fb025281c0409520671033981b4c0d26069504d682e7c0e260c1d04ec81974094e06df082081ed40e2e104300a18058c04220bc7038680a441fc606ed05a2807fc03ea073f00ca844340e1610310696805d4101e009d005580cdc0fe607f5019a81b1c08e601170410821ec1b0602810354837dc20a6018d080c804c421c205750855406360d2a0673082c8034c019a069b059681ada01570499037d812940e0204a90338819cc0da60693034a826b4173e0713060e827640cba04a7036f841040f6a071708218050c02c6021105e381c3405220fe3037682d1403fa01dd00f08259403fe01f300fa807b40e7e0195088681c2c20620d2d00ba802740662105901ab8063401560821043d8360c050206a90121837dc20a60343062e815740aea053f00708405a068703f908708038601c206b68055c19c40ce606d3034981a54135a0b9f03898307413b2065d036f841040e0207b5038b8410c0286016300b7806540dda080f039f840c410560475051d81fdc087e00ab040281aa422e20241007b81a6c032f0f73003a406361e920d1f0788842cc1a7500ab8380819c40ce606d3034981a54135a0b9f03898307413b2065d036f841040f6a071708218050c02c6021105e381c340e7e0195088681c2c0dda080f08188414c20be0453022a822341902018d02468090c19a60573025a40276094a0701025381b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420820499037d80cc40952105903b28205c104a0827042682124108a034301a581b3412e2039d038b8410c0156014300cb81c14166e031d024181134013a0163025a80a44085702430140402760eca081704128209c0d9a0b37038081c14063a0483021581c2c0dda06df0338819cc0da60693034a826b4173e0713060e827640cba071708218050c0e7e07df03da84104044e04510112839cc0d36037301bb80de422ae06b103638392c222a011b02a58083c040e029504fc82784141e012d004e81adc24be06a90319c46d41fd1054b84138205c0eca10310620807fc03fa11c100f6807cc173601e100ee822bc0c6504b5833981c040e0a031d021581c2c20a606ed036f819c40da60693034a826b4173e0713060e827640cba071708218050c0fbe07b50820840c402c6021100b680a44188201ff00fe824f41b060cd900f6807cc03c201dd023a835740d52105f03fb810fc08a6088d0640812340aba0e4b060780fe4112e06b7081783eb40d35044d842681b34094a070100cb81c14063a0b37025381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e80e740e2e104300558050c0696082503b281ed420820499037d812a4089a015b02288059c0422029100fe806240501044d834a819cc20b204a902528129c093206fb03b280d0c0696039d00cb81c14109a06cd038080c74166e04830376802ac12e20817036f81ed4135a0b9f0389819c40cba1031034981b4c1ae2105703ba828f41a59042b837681c140dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104300a181cfc0e0207b508208249403be023d010980844052a01910672810ac02c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x105900dc80d5c2166000f0096804f4041e0adc80dcc1b1c0d9a070104d682e7c0e260671032e819cc20620693036981a54247e03db00dc41d9e1ce60345046f418ce0e0a087b018480c841232070c8055c129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104300a181f7c094a070103da84104093206fb0254841642062) (ReplayFast.packedGroup 1 0x201602b606ed0407818cc0ece07f3050480dcc0d62079700dcc1b1c0d9a011b038081a540ce6))))
def a3 : List (Nat × Nat) := [(69,0x2e00f003881b00d005001800bc04e00f), (78,0x1f00d906a8284132078), (85,0x1f00d906a833013208703c01c409a020), (112,0x1f00b403c0104072019), (198,0x420160088038012008003201600a0030010005), (203,0x2580b805802b01520a604401b007803001680a0018005), (220,0x7c03801800b6054828013209604a02000f005802b814009a04701800bc04c020), (399,0x3e01900c105c82640f007102c0140088005), (417,0x42016008803701a809004001900b0030010005), (421,0x1f00d505c028013208804381e006c018), (444,0x1f00d906a830017009904382000f007102200c0052020), (462,0x5841e00ac04001c40d205002680c005e02d0120080018008), (508,0x7f83f41f40dc06a830416a07c), (533,0x17007803b4100071034014009a030), (550,0x1fe0fd07303901b80d506082d414407c), (553,0x3fc1fa0e607203541820b505101f00c205d), (554,0x300158080036010407603001780b404000c), (577,0x7c03201820b103c01c40b005002680bc040005), (602,0x5241e008003881a009a02d), (677,0x78032010007103401600a004d024811005a008), (793,0xf8074033c16008103c01c00c2041), (947,0x3c41b20c6054829813208e044021c0d2028), (1026,0xf807883a01c00d906002d81600a9050026412808804382100f007003481840b0057028013809a0490238104050020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x673005581c140702086509118129c0dbe0671036981a4c135a0b9f03898307413b2065d038b8410c028607df004e812940e0207b50820812640df604a9082c80e9c20d2002505038058c0422016d04b88430c243a070d0363815e421fd0025834a819cc0156070501c082194244603a706dd820d41062087b04078129c0dbe0671036981a4c135a0b9f03898307413b2065d038b8410c028604a5038081ed420820499037d812a420b20633053e83f8c0e1a0a1f00f88430c05fa021100b18059c004a015b008a828ec19e6122b02a2c2f5c0d8d03a7805581c1410f60695033980e0410ca1223025281c04094e06df03da812640df604a9082c81dec140e0633053e81c3403e210c3017e80094022a0d25067980e9c0d8e0535829680836055a0a4a808ac0f74093206fb025281c04094e06df03da812a42186020d03ef802740d2a0673082c8175400a6093b063d8484c0d8d0025824c81bec094e06df0338819cc0da60693034a826b4173e0713060e827640cba10410254812940e0207b5038b8410c028600ab01c081c14140e0a7d03868430c0422016700ad80814041e01230432818cc0f2e087b0407802740662069b055980094009a0021009881adc022a03d901df814fc0a6a0545038584984120a052c83bdc1e5c0156070501c082194094e06df0338819cc0da60693034a826b4173e0713060e827640cba071708218050c013a04a5038081ed420820499037d812a420b201630108805b412e210c3090e81a6c0e1a06c707d6815e4080e03d104b581ada070300ab03828129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104300a181cfc013a04a5038081ed420820499037d80cc409521059081881b340ef6069b03d080e04140e01630108805b421860fad038681adc09da06ed043d814041092121d036380cdc079e035700758406421020315044bc1aa4199e070a8424c1b340e020211086181c340e0a050100b681a6c0f420671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e1043081881ac41e720859075e81b1c01a610c508f9840640d5203210568413b60d3607a10338819cc0da60693034a826b4173e0713060e827640cba0717082181b7c2082070103da8058c02da0fad035b808442186070d00d481c1403de0fe306658472c23b60321035881c2c10b20ebd03638034c218a11f3082681aa415a20de481c0c1b3401560705025381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860143039f812940e0207b50820812640df604a901c0808442186070d027681bb403de0fe306658472c064206b1038582164112e097a8276c12640df604a503808129c0dbe07b50366812a407020211086181c340ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e841040e2e1043039f81dec0d360bb303aa805bc02da019503d0802ac0e0a0143004e80cc410920501042c8217c0d6206a9000e82acc22d6043f0385815cc150604ed0272842d419a20075060f8259408e70ff1035b40e060d9a077b034d81e8401560705025381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860143039f80274094a070103da84104093206fb0198812a42062016300b383f7402b606ed0407821ec070210c3041281c34242a0859028081aa40d620473000e807d41e0e11cb0100846040642070b00f082a0c09da0ab3003e8314c00f2074f06a742ace0d3607a1034a819cc20b20bab036380cdc1ce60d6f002e848fc01d6035681c0c02ac0e0a0671033981b4c0d26069504d682e7c0e260c1d04ec81974094e06df0820812a40e2e104300a1812640df60fdd0376821ec094a070103da8058c0ef606cd010980814040e0a3d01c0830bc119a0a59848281c2a07030671033981b4c0d26069504d682e7c0e260c1d04ec81974094e06df0820812a40e2e104300a1812640df60fdd037681c140a02080f025281c040f6a016700ad8058c0d3607a1039f84164242a0859035481ac4003a0bab08b581b1c0e16033702b98337c1ce60a8301c0813b409ca10b50640801d4183e096507e2428f6040a020f034d81b340e0a0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e1043004e8129c0dbe1041025281c0420b2070d018482774242a0859035481ac4003a099d05d580d2a13bb04a50380812640df6070d00f881b34061202fd010781c1410f6009d034a819cc20b2125b055d81ac42456099d05eb80d2e247e00eb01a541dee0d9a00ab03828129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104300a181cfc0fbe009d025281c040f6a1041024c81bec066204a9082c840c410c6097100b18059c1fba111f04028056c0dda06330029801440f42080f043d846dc104a020f04fc82784025a012b07c681e0c0ef60c2d03bb8411408ee05010282825fe1eba070c8412c1c040f6a10c3041281c3212e30705043181f7c0e0206df03da81a54042210c3038682464101e087b0424820ac12fe0925038582cf40ae60971072a425fe0e0a04d3026a821ec10c60695018a80c840e160d3f059e825c618c205310835424660e0206df03da808442186070d00d481c140ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860143039f841040dda01ef07f18332c23b611cb010080c840d62070b04b28203406e611e108f181aa41d1204eb075f8318409a60565864081592100b0705043181b340dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104300a181cfc0e0207b508208447c100a01a901088430c0e1a08490376807bc1fc60ccb08ed8472c064206b10385814a4112f097f0446c478c0d510849838281c040c660c2f0422c24940e150825838281ed402b6015303768203c10f606330280831ba100b06950339841640e0a0cf3088f8218c0d9a06df033881b4c0d2609ad05cf81c4c183a09d9032e81c5c2086014303ef81c040f6a104100b383f741009) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x693034a826b4173e0713060e827640cba0717082180274094e06df025281c04093206fb02548416410f60025035880454140e0da5052c83912022b07050358814141b9206c7043281b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860143038081ed4208201630108805b412e210c3034d81c340f4211f304bb400960d2a) (ReplayFast.packedGroup 0 0x4b08650338819cc0da6))))
def a4 : List (Nat × Nat) := [(18,0x1f00f106c835419e0cc060826410e0780380134082020), (262,0x17e07f03bc10007f02f015c06e02f), (421,0x3e01aa0a004c822010e07802080e406c029), (448,0x1f00d906a833018009904381e009a020), (569,0x2000fd07d03e01b80d503e01e007a034), (630,0x3e01c00c8054021c0f007003401600ae04f022010404000c), (666,0x2fc0fe07883b01d00d005802000fe07002f015c06e02f), (674,0x5f81fc0f805b02000fe07803701780ae041), (690,0x2000fd07d03b01d40e606e035414407c), (1026,0x1f00e006c83201800a9050026412808703c01c00d205802b8134050020), (1042,0x2c00f8074038016008703c01c00b0057024811c082020), (1058,0x2c00fc07c0380100078030816009a020), (1094,0x14907f83e01e20d105601e00c20500278134092020), (1099,0xff07c03c41dc0d003e01e00e002c), (1164,0x5241f00e006a83381900a904381e00e005802b8134082020), (1215,0x1fc0f805701e008203f), (1262,0x5841fc0f807403641aa0cf06002c013208703c01c0052020), (1310,0x5841fc0f807403641aa0cf06002a013208703c01c00d2020), (1369,0x2500f806302a014009904a023810e07802080bc048008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80f034a821d40ce61067022d81c1420b211050354809040f3e0701036f81ed40ce206d30349826b4173e0713060e827640cba071708218050c063e104100c9811dc0302015b022882cec096a016680c9c203c0e0a0701036f81ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e841040312016301138089408a2069b0830811e40d62047d038683554178d0189840781c140e0207b5010880a44178e070d0287811f4050e0451023c40606101e0695043a819cc20ce045b082c8258c0e0206df03da819c40da6069304d682e7c0e260c1d04ec819740e2e104300a180c7c20820477023a81fd402b6035700b38178c0422091f05e3841cc0e19011580128129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104300a180274094a070103da84104093206fb02548416411020865008a81ac4101a0dbd022d8118c0302050500c4811dc08ea07f700ad807d412ee0167038680844178e121f02954062611020fe30325819340a5501818432822040e0206df03da819c40ce606d3034981a54135a0b9f03898307413b2065d082081bb403de015307f183f74226201a90108808040302019f013a8391a022b0865025381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860143039f812940e0207b50820812640df604a9008a81bb40a420179866583f72022b0865001282204094e06df0338819cc0da60693034a826b4173e0713060e827640cba071708218050c013a04a5038081ed4066204a9082c8203c2446045b008a80c7c0bda063903128192c18e2093b07a081b1c0fea047702808147c0e1a091f04848106a022b009d0012822040d2a0673082c8203c176a06a903c98219424460463022d8129c0dbe0671036981a4c135a0b9f03898307413b2065d038b8410c0286073f025281c040f6a1041024c81bec09521031008a80b9405fa02130108827e402c6016703a78281c02b60157053e8149c0a5a10fd05cd81c342262122b03858083414f601df012581b1c03220c7102f482fd417ca0c2d04ca80b8405c6017901548043c0f9605ef047980a82022b009d0012822040d2a0673082c8203c176a06a903c9821942446046304b18129c0dbe0671036981a4c135a0b9f03898307413b2065d038b8410c0286073f025281c040f6a1041024c81bec09521031008a81c2c0afa10fd062f8281c0e1a016300f88430c2126016f04d484604191601e100c481d3c22ea06b6808ac21940e0201df04928424c226200ab84cf81c32004b04a7036f819c40ce606d3034981a54135a0b9f03898307413b2065d038b8410c0286073f004e812940e0207b5024c81bec095200ab038280e0410ca0025008a8148410f6084903858077c03260211020e8424c111b050103864064e07020115034a819cc015607050432812a4094a04a7024c81bec0ce206d30349826b4173e0713060e827640cba0717082181cfc0dbe01430012814842446070103da802741092070b00ef8064c0ef6087b040781f7c2082105900b18059c1fba0a0700ad829f40e1a01f101808424c05fa0213067283b5c049a06a90296808340d8e0c71019b839cc24320aab035b848841fd901938382821ec0dbe0143038081ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e841040326020500b68339402c60a070901421260e0a087b034a819cc10ca1223040781f7c0ce206d30349826b4173e0713060e827640cba06df0820841640afa07d301a280f7407a2077b034d805b402c6016705038056c0a520cb306d6839ca0fa7057d0432810641582104e83bdc0f44241206c68290c1c040dbe07b50338819cc0da60693034a826b4173e0713060e827640cba10410376807bc1fba075300d480844181a09a9092e8472c0d520795038681c2c07e21217034d40456004a0381005581c14094e06df0338819cc0da60693034a826b4173e0713060e827640cba071708218050c0fbe009d025281c040f6a1041024c81bec066204a9035882034022a0a0700b18084402da07d30376807bc243e11cb010083bfc0e16096503638322c0d6e077b04108146c0a4208490354847b41d5a0373074781a6a1093070b07058322c0d6e08650338819cc0da60693034a826b4173e0713060e827640cba0717082181f7c013a04a7036f84104158203f101ee83a9420ea069b04c0814ec00420e7b056541dee0e0a070b064581adc10ca009d0338819cc0da60693034a826b4173e0713060e827640cba04a7036f8410420b2106703bd8388407e204eb083a814ec184507d380b681c1410ca0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104303ef841042446087b0282810740e160c8b02be81adc12d204eb03bdc1aa420d20419086e83a941302069a820ec0844032a0865038081ed4124a01df08988389c19c90115835881c1410ca0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e1043038081b7c0f6a0115043d832cc1b4a0e45089881f4c0e1501158358820340e0a0865036f819c40ce606d3034981a54135a0b9f03898307413b2065d038b8410c0286073f03ef81c040f6a1041037d841640dda01ef07f183f742262019501088341423960201038580784022a10670465842ec20d204ff020c81074184e034501d6839ca022b0705064581adc0d620eff0363819c40ce606d3034981a54135a0b9f03898307413b2065d036f841040e2e104300a181bec0dda0fdd00e3805cc02a601ef04068416420620115038680ab4211a0aeb019d830b4012e0127027683ba406ae0ead0752802fa09db0705036f839cc184e08a30541847b4074f04eb0354404560d620705043281ed4159a088c8012c02ac0e0a038104328129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104300a181cfc094a070103da84104093206fb0254800940dda0fe307ee80c24062a0919066581c340e1604ed04a081ac40a060e8904468232a004b00ab0382800940701) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b50820812640df603310254804540e0a031f00c9806040dda0fe3059d80c1c063a070d02908067e178a06b080c9c215c090606b080c0c21d40d2a0673082c8203c220a06a9038081b7c0f6a0671036981a4c135a0b9f03898307413b2065d038b8410c02860705018f81cfc2082018107f183f740c6e064d0183830340836070d020581ac20303) (ReplayFast.packedGroup 0 0x45613b2065d038b8410c0286073f004e812940e02))))
def a5 : List (Nat × Nat) := [(18,0xf806c835419809904381e009a020), (85,0x10007c03c41d80cf05801f80f0070), (138,0x16481f00d906a83341900c104c824810e0780268124040012), (188,0x6401600ae05002781240880410178080018008), (196,0x5241f00f007783801a00cf06502e016008703c01b00b00570270124060020), (207,0x10007f83e01820b805001e008002e), (467,0x1fa0f807883b40f002c), (526,0x5241f00f107703801a00cc06081f40f00580268124040005), (630,0xa484001fa0f807403581a20ce064029812c08e044021c0f0070), (957,0x9403e01820b904c82340f002f), (1001,0x1fa0f106603041700a0046821008000c), (1060,0x3f41f00d906783301900c1050026410e07803801600ae050022010005e00c), (1094,0x1f00f1077833c0fc078)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x701034a819cc20b209ad05cf81c4c0ce2065d081881a4c0da610c3069682b6c0e1a00f703768090c051a09fb07f481d540e96050f0358832a410aa06c7065d8045c1f5606b68121c03dc0482074503d2801dc1c7a07a90692804ba030f004d038281e94004a0e6d0338819cc0da60693034a826b4173e0713060e827640cba1033025281c04094e06df03da84104093206fb0254840c401ea01750108805b402de029100ff8430c124a01fd0696807b40e1a070b014383fec05020cd901218061c13520f2f03aa81c940e4606b10429837640d6e02a1054681a6a054306b1042980d6c1952112b088d40a1e0d2a0673082c8089c044a1215034d832ec090a0d2b035b844740d8d027584298290201eb0499037d8129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec81974206601590736812940e0207b50820812a420b20fb900b380894158e069a8026c12640df604a7036f819c40ce606d3034981a54135a0b9f03898307413b2065d0012840cc02b20e6d004e812940e0207b50820812a420b21031002681ac40e960797008a807fc2186092500fe834b415b601f5038681c2c12ca06ed02b9821ec0a02027500b3805d41352074703a281aa410be0b3d0590813ac10560dd9040881adc20a600f506bf821a204eb079703a5819c40ce606d3034981a54135a0b9f03898307413b2065d036f84104030a018304fd83cbc140e017b0354803dc1871017b827583712022b07970338819cc0da60693034a826b4173e0713060e827640cba0025081981d2c093206fb025381b7c02b20e6d025281c040f6a1041025484164040a021107b0827e402ce06a903a382b1c1c72069b08f780db4153d004d824c81bec094e06df0338819cc0da60693034a826b4173e0713060e827640cba0025081980564094a070103da841040952011501088013402cd0115842c800941cda009d025281c04094e06df03da812640df604a900ff8430c124a0adb00fa81c340e1606ed0281815cc10f611d1079b8229c113e0fef0592814bc08260cb08026c12640df604a7036f819c40ce606d3034981a54135a0b9f03898307413b2065d0012840cc02b20e6d025281c040f6a1041025484164042a02110026821ec0dda01ef03a680452009b04a503808129c0dbe07b5024c81bec0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e800942066021107dc8281c040e020f042c839b42082105900bd81d1c100207e9035483d840e9a06ed0282801340d360181865d83494072206b7091f8264a009b06a903ce8281c044a0529046583d940e16113b002683c7a02f70211010a82164093206fb025381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e8009420660159073680274094a070103da8410409521059079c820ac0dda075500f7804561ec20e9b035483a74158e07a1034d40096013a04a503808129c0dbe07b50338819cc0da60693034a826b4173e0713060e827640cba1041024c81bec09521059038b8410c02860025008a81b3402f6088100c081ac4101a085906de8201c08b6046300c883f8c0dda050500c9811dc0e1a015b0109c2ee421850191818e80c2406420d4b038640606004a017b0440804540d9a04a7036f819c40ce606d3034981a54135a0b9f03898307413b2065d038b8410c0286073f004e812940e0207b50820812640df604a9082c81e5c0302031d018480c540642070d0385813a40322016d04d48332c0eaa06ed02808267c150608630503806e4176a06a880dcc1a6c0f2e0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e1043004e8129c0dbe105908f480d2c210101918338819cc0da60693034a826b4173e0713060e827640cba06df08208058c1fba0a07067581bb203030115036681e5c004a017b04408129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104300a180274094a070103da84104093206fb0198812a420b2103107f181bb4101e0bb503548060404ea021300b18059c032201b900ad800741565021383cb805d404220212813ac1e5c026a02050109c3cec1a5901b9825481294066204a7024c81bec013a011500c8805ec140e06df0338819cc0da60693034a826b4173e0713060e827640cba071708218050c0e02104107f181bb4101e0025044081b340f6a105908188218c00a6082b080c8118c02ce08cd04ee8209203230805034d40606110206950339841640dbe0671036981a4c135a0b9f03898307413b2065d038b8410c02860701082083f8c0dda080f05da81aa40d9a0797039f81ed420620241022a834b40422016300b38089c044a015b034d835840ece07f302fc806e202f70115036680094094e06df0338819cc0da60693034a826b4173e0713060e827640cba071708218050c0e7e009d025281c040f6a1041024c81bec09521059081881c14166e031d07f181bb4101e0275014381ac402f6085b090a81a6c02c60379091f8406202f707010338819cc0da60693034a826b4173e0713060e827640cba06df082081b340e0a031d07f181bb410ea0b3703da840c40d5201810120805ec08aa0d2d0109827e40322074f089440a1e0d2a0673082c812a4094a04a7024c81bec013a0025008a809d40d9a0701038280c74166e06df033881b4c0d2609ad05cf81c4c183a09d9032e81c5c20860143042a8214c0d3606a9011280de4247e0dfc813ac1b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c208601430380841040d9a0705018e83f8c0dda0875040782cdc0e7e07b504b1820ac1012045b035480904030206b100c981c34178e0211014a8059c050a015b0289811da0327080f0286811dc08ea07f7066e841ca030307050354809040e020671033981b4c0d26069504d682e7c0e260c1d04ec819740dbe1041036680c741fc606ed059b81ed420620455069680844052a016705a880a1402b60a0b038640456004a04a7036f819c40ce606d3034981a54135a0b9f0389830740229) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7250391803dc0d620077071e82154161e07ab03d480e440d8e123f006040456094e06df002681c14094a070103da819c40ce606d3034981a54135a0b9f03898307413b2065d0012840cc0952104100c381aa41ff60225034d8089c1cda0499037d84164022e0207008a8090c0d620ff7042a80602050f0993035b4045e0d3606a903a281c140f4a) (ReplayFast.packedGroup 0 0x7780c381aa40e8a024107fd8089c044a069b008a804dc027a020f04d2834b40e96))))
def a6 : List (Nat × Nat) := [(18,0x7c03641aa09904381e009a020), (38,0x1f00f106c835413208003c0134082020), (59,0x37715f41f00f007003641aa0c8051026411008504001e00e206102c015c0a004d02481080820300110080010007), (122,0x14807c03641aa0ad04c82180f0071), (189,0x4001fa0f107703a01a00ad), (200,0xf807883b01a00af04081e00c2041), (201,0x3fc1a00cf06502c015e09c049021c09c02e), (220,0x9404001f00f107703b01b20d5054026410e078034010405e02d), (265,0x7003200fe06102c015c0a00490230110082008), (314,0x34019e0af0568280118088), (323,0x2800f806002d010007802080e005a020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d3034981a54135a0b9f03898307413b2065d081981c040dbe07b5082081bec20b2069b00be8078404021119046f83ee41352079d0366844c40485020183a281b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc02b2070103da8410413fe09f503ce81e4c1f7206cd03588281c2262034a80f0c1a6c10c606fb036f819c40ce606d3034981a54135a0b9f03898307413b2065d0819805641cda070103da840c40eaa074b03a481d3405c606b10376820840ffe07e9028280e441bc20a07026981b1c1f720f3701088071c14760a910846807d40e1a118101008133c03c2105e81bcc002c1aa5034b836681b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc02b2070103da84104158a0eff065981c340d8e06ed00f880044237d0243843181b340836091f037d81b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc02b207b507dc8071c04860793035882b141dfe070d0363809fe0022108c8121c1b341ffe08630736819c40ce606d3034981a54135a0b9f03898307413b2065d081981b7c208206fb082c8454c1e5e09a9037681ac4149a02e3043d82cfc1dfe040903ff8134c1e6e108880bec1b7c0f6a0279013f848ec1e5e06b08026c0124004a0e6d0338819cc0da60693034a826b4173e0713060e827640cba1033004e812940e0204a7036f81ed420820499037d812a420b20705059d80c74060e0313036681c340e16004d035481d140f3e013d05e281ac40e960f2f04fd8089c044a069b054a82184242e03f7071e404f60f3e06df03da819c40ce606d3034981a54135a0b9f03898307413b2065d082080f7407a203d9034d81b1c0d6e0225000d83ee4021b016d084d401360d9a0671033981b4c0d26069504d682e7c0e260c1d04ec819742066009d025381b7c10ba00f501f8805b40832121705c983a940d3606b101128302200930671033981b4c0d26069504d682e7c0e260c1d04ec81974004a1033004e812940e0204a7036f81ed4093206fb0254840c4009a06cd00868217400920705007a805cc04220925069682f1c0e16070d01f8815d41a720b93020c82e94242e06c7035883a940d6e069b00088045e00620b5c8024c01340d9a010d042e800941cda0801024c81bec094e06df0338819cc0da60693034a826b4173e0713060e827640cba103300ac80274094a070103da84104066204a9082c8045c0d36013d010883ee402ce00f50503838e4048605790386807c405c60a9703638012407a202a88024c0854006600490358827e41e72017d00ce81bb205c7075503a6820ac056b087b037640aa60ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc20b209eb054b8377c0d8d0243873680db4042a069b0366821740ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc245e0243020c80e8c0a4e0a83043d849ba04870205034d819c40ce606d3034981a54135a0b9f03898307413b2065d081980f441d4a06c7002e81d6c152d013d8366821740e02067300ff8249403e2070b06bf81c340ae60b9701f882a9c20a501178086801340d9a0499037d8129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec81974004a103300ac839b4013a04a5038081ed4208204a9082c82b1c07ba01670560808441089010d802681b34004a0e6d0338819cc0da60693034a826b4173e0713060e827640cba1033004e812940e0204a7036f81ed4093206fb0198812a40d52074500868045c027a03dd0121807fc15b601f1037681c3414fa0ac5050381ac40543079307974090e0d9a03dd037d81b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc02b207b5082080844042e0fb90503806040d8e0011084681c3414fa0ac500c3c1bb41f7a06b080c0c281c07ba08650338819cc0da60693034a826b4173e0713060e827640cba103300ac8410420b2114306ef8432c13d606ed03aa81d2c0d6205050510404f6095204a50253812640df6009d0338819cc0da60693034a826b4173e0713060e827640cba00250819839b4009a010d008b81b3410ca06a903a281b7c02b2070103da8410406621059034d81e6c027a020701088085c13f20fb903aa81d2c0e9a07230503832340d6206ed053e83ce40a0a11d5043d839140e1a07e903858252c03e2108d071f83cdc237a06c7035b828ec152208f101e88260c07621199049d404f6095204a50253812640df6009d0338819cc0da60693034a826b4173e0713060e827640cba00250819839b4009a010d008b81b3410ca0701036f81ed403fe0925056d807c403ea070b037681c340ae60cad0617831b40a020c95050381b1c056a0c56808bc1aa40e8a06cd038081b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec819742082079f008b81a6c044a0fb907978084402da09a9035882f1c0e4a070d002c83a94158901178354809040f3e06cd043281d140e0206df03da81a540ce6105904d682e7c0e260671032e840c40d2606d301ee8045c124a0d2d05e381c2c0e1a0573063682b140d8e06b1001d81d2c225d0117836f81ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e84104042209f907dc81d2c0e9a1157035881bb4022b07e9079c404360d520745002681b34004a0e6d0338819cc0da60693034a826b4173e0713060e827640cba1033004e812940e0204a7036f81ed4208204a9082c840c40e0a079f012083fec044e0225034d8349407ba086107c381fa406ce0393035b84464022a020704fc80e741c7a115903aa81d240d6200fb0088804340e16082b0644830b40eee11f8808ac01340d9a0025073680274094a0701025381b7c0f6a0499037d812a40ce6069500ff82494178e01f5038581c34195a057508128286c18da0551057d83c2400ef08a902b840136004a0e6d0338819cc0da60693034a826b4173e0713060e827640cba1033025281c04094e06df03da84104093206fb0254841642062004d038281e9400ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65d082081bec063a0309018a80c840c660191038681c2c140e04e5012883ee422b606b7029f80efc07ce05570839815c423ba0d41062b8151c17750243836f805640e0207b50338819cc0da60693034a826b4173e0713060e827640cba10410392800cc135206b107dc82164140e02790100818cc15e502018366844c4245d01e183a2819c40ce6) (ReplayFast.packedGroup 0 0x25183da819c40ce606d3034981a54135a0b9f03898307413b2))))
def a7 : List (Nat × Nat) := [(36,0x7c03641aa09904001e009a020), (38,0x7c03c01b20d504c81e009a020), (59,0x8003fc1f40ee073837814e07e), (134,0xa482a00d003701800a4048008), (138,0x3c419e0af0528280110085), (139,0x13605b00ec07003701a80bc052016), (158,0x3e01900c105c82640f0071030815c05a007), (190,0x3e01e20c8054828013208103c01c40c205802b8080018007), (192,0x2c20f8078830416e0a9050026412808603c01a40ae049), (195,0x2c20f806702b80f00500168080018008), (240,0xf807883801ac0c805c028013208604081e00b004d01680a0040016), (256,0x7c026410207802000a404e007), (289,0x3e01e20e0064026410207802b81340600290138080018007), (296,0xf807883b81ac0d5068033c1900b805802bc1580a404e0250102078030813409204101800b4052026010003c018007), (319,0x15606b01fc0c205802b811806e007), (336,0x3200d005802b814009202f0168080018007), (340,0x2c20f805c028013209404301e00ae046014809801c008), (346,0xf807883440f004e), (369,0xf807882c014008c04401e001e007), (444,0x5c0280132094044015c02e007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb9012080a4412a60d830089c48040e19003f839481c140e2a1179036f81bec0ce606c705788355c00760035001f81ac40d36085506b580e4c1a6a089d011383992009b071508bc812940e02002503c881b340f16078903c781d840eba009d024c81bec094e0331025481a540ce610590432801340282035700c08044c0d8e0f3306ab800d4007e083704188286c0842069b01cb81c2c06be0e1a8089c1aa40d9a01410394821940e2a1179037d81b7c02b2070103da81a540ce610590349819c40cba06d304c88263c0e1a01f1008981a6c223208df01cb83ee406be036700b78071c0d6e0a2d00de834440fb607d10385815f411c603f7081d83bfc19ae0c73003d81ddc0d620249065a4044e0d9a0991038681c04135a0b9f0389819c40cba0673081881a4c0da60695001980804245e06b102be842540e16011300ef8092c15da0be505ab406060e0207910366805040e2a1179038b81e2c0f1206df03da81a540ce61059033881b4c0d2609ad05cf81c4c183a09d9032e840c410020ac103858077c02fa06c704c881c3406020e9305f280b940422120b00c081a6c006606b1079c842540dda10cf0539405f60e2a1179001a800fc194a069a80a0c0f7407a211fc8026c1c5422f20499037d8129c0dbe0159038b812940e02002503c881b340f1e076103ac81d74013a07b50338819cc0da60693034a826b4173e0713060e827640cba10410198812a4009a014104008094407ba03d101ec83a940d3606c700be81ada04a30499025481294066204a7004e800940eba075903b081c040f22078f0026805040df606df00ac81c5c0d9a07b50338819cc0da60693034a826b4173e0713060e827640cba1041082c80de4158209eb04fa81c2c241600f500ef82bb4140e100b0121c1c3414fa06ec80a0c1c5422f206fb036f805640e2e06cd038081ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e8410420b206a900f080de406ae09eb04fb827c413ea016700a081b1c1aae108d00c1c24bc0e190141835481b3410ca0701034a819cc20b20991038683a4c03be018303858322c143608e301fb81adc078e08c7066b81a6a009b04a50380800940f2206cd043281c5422f20499037d8129c0dbe0159038b81e3c0ec20759004e81ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e84104066204a9082c807e42262004d03548078406f20357020d827bc13ee09f507ff8355c080e01c100de8482c02ce0eff038681f6c0f9e02e900a082c140d6101e1838b80f7407a203d9075281a6c0d8e1141035b40136094a070103c881b342262071508bc812640df604a7036f805640e2e076103ac802740f6a0671033981b4c0d26069504d682e7c0e260c1d04ec81974208203310254820041e2606b7002680f7407a20ea5034d81b1c02fb001104f6827d400ba01670757838e2009b070103c881b34226201fb043281c5422f2071703c781d640df6069503398416406f20ac101ab8106c13d6070b06ab8101c00930aed038640096013a04a503808129c0dbe07b50338819cc0da60693034a826b4173e0713060e827640cba1041024c81bec066204a9082c8009420660e6d00ac80124009a017d04008217c05c6025101bc8078413ea024307dc8059c01ea087b0503838e40c6606cd089882a64083101e1834a819cc20b201e1034d84464194901e1836f8056403c202008128c1a540ce61059004e819c40da6069304d682e7c0e260c1d04ec81974004a10330026805f410be0e6d040080b8c00920499037d8129c0dbe01590252812a404a20381036380f4c07a2069b00f081b320703085f025281c0406620695033984164006a003f034d80d6c157a03dd01ca81b3406120315019081c340e1604eb06308334a04a30695033984164013a0671036981a4c135a0b9f03898307413b2065d0012840cc009a017d042f839b4100202e30024812640df604a7036f80564094a070103da8410409520251034d82b1c07a60167059781b1a04a306fb036f819c40ce606d3034981a54135a0b9f03898307413b2065d0819805642082070100f081b3407a20ea5036380044243609f70503842340e1a024301ee83b7c14f90243836f819c40ce606d3034981a54135a0b9f03898307413b2065d0819805640e0207b5082081bb403de11be80f0c217c0e0206df03da819c40ce606d3034981a54135a0b9f03898307413b2065d082080c740612031503d081c340e160b3d0376807bc02ff11fb074e8061402fe0e4f00b3405f6009a00490012839b40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc013a04a503808129c0dbe07b50820812640df604a9035481d1403c2034f00be809440e460011036380f4c079e03d5034d8325c0d6d017d83a281c0402fa069b03cd8090a02fb0725036f81ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e8410407ba017d01e981b340d8e0309019081e740076070d04d4847fc0d620fb901a5c281c12f50251837d81b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc02b20e6d03da8410420b20251034d8218c07ba017d01e981b340612032103ce81c3413fe075503a581d3405c606b10376820840ffe0b3f02818134c07160d6b079b83374082a04130844409460dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819742066015903da841040f3609ff03a581d340d6206ed042c809440d9a031d0319848fc140e038f06e183ee204a30859036f81ed42262013d01ee80f4407b20b3f036381adc140e0e8f00b683ee203c306a903a28013400920499037d8129c0dbe0671033981b4c0d26069504d682e7c0e260c1d04ec81974004a103300ac839b4013a04a5038081ed42082033102548416406f201e103cd8090c13fe074b03a681ac40dda0859077e81ffc0fd202510366844c4158a041b077f81c341ffe04090363807c4055a0f33006c825ba04a3074b035881d340dda0505043d821640d52079b03a2809440dbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb9f03898307413b2065d0820812a420b203d106ef827c413ea120b007a8089c044a06a9034d82184152a0d4d07c3838f408420181808881ada007f0705036681b7c0f6a06fb034a819cc20b2014101ab800fc030200330100808940d620fb9042b8101405220a1b045f81c2a03030705038a845e40dbe07b5034d821842232039306528089c0d52) (ReplayFast.packedGroup 0 0x92622f206fb036f805640e2e06cd03ac819c40ce606d3034981a54135a))))
def a8 : List (Nat × Nat) := [(18,0x3e01b20d504c81e009a020), (31,0x3e01e00d6064028013209403c018409a040018009c030007), (36,0x5801fc0f807001f40f006102e01600ae050), (38,0x7c03c41b20d504c81e009a007), (137,0xf805b82a414008103f01e00e2061), (160,0x3e01820b904c81e004e007), (190,0x7c02e015a08803c00dc04e007), (191,0x70033819006102f01600ae0500278134092046018008001c008), (192,0x1f00bd05a01e007a02d), (193,0xf8078830417c0b805001f80f0040), (240,0x7c030417209903c015c08c02d0130038010007), (289,0x7c03c41d00c103f01e00e004e), (292,0x3e01b20d606a832016e0a004c82500f00710268100060026010806000e004), (421,0x4001fe0f106802bc0e0069)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df057640aae0e0a087b0366843f423aa084903584031e0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81b7c208208610432821740e0a06a9011282e1c218900b98338819cc0da60693034a826b4173e0713060e827640cba0011081980274094a0701001281e3c20b2033101ab80cec0fde007903c881b3418e206c7025381b7c2086014303c581e240ec2075d03da84104093206fb02548031c044a0163017b8065402e6021100b6805bc0522018f012881c2c14360fff005c80fdc07da03f1035b8076618ea06a8805cc1b1c0d9a070104d682e7c0e260671032e819cc20620693036981a54083208ef089881c3403e202ad074980bb4017201d906cc4094606260e3280c7c0894028606cd038080604031e024785608390c0483110d03854063e0d520241000e843140c0600748063c19c40ce606d3034981a54135a0b9f03898307413b2065d0008840cc013a04a50380800940f1e1059019880d5c067607f503f981fbc1e82007903c881b3418e206c7082183e140f16078903b08129c0dbe1041024c81bec09521031038280604031e024703858322c15820a1b081d81adc0d520fff03bb8009c019e0c2d002e80306012e00c700604091e095204a50253812640df6009d0012800441f0a0671033981b4c0d26069504d682e7c0e260c1d04ec819742086070103c881b340f1e10330638801e420b2033107a080d5c0fde07f303fa80cec031e06df03c481e2c0d8e070500c081d840f6a104108188077c177a02370415820f4161a09cf0388826cc048e06a90834800741332046308858081c02de0a930128844c41efd0247836381b340da609ad05cf81c4c137e09bd04dc8306407d603e3035b82724004200cf004b80174018e0b5d006081ac41ffe0a36811bc12940e0201df0338819cc0da60693034a826b4173e0713060e827640cba0011081980274004a078f082c80cc406ae033b03f983d040f2206cd063881b1c094e06df08218050c0eb2075d03da84104093206fb0254844b4110211eb043d83b5c19ca0167037681aa4048e023700e38479403de0e9101f58421c038202ab015981adc0902090105d883a02031f06df038081e440f12078b036381c1403020143036681d840eb2075d03da819c40ce606d3034981a54135a0b9f03898307413b2065d0820841642062018f01c080944226202e9038582bb40e1a0ac5035880e2c225a088108f583b5c02ce06a900b98479407d60c2d035b8033c16b9038b836681c14158a06b1020d83ffc0ec2075903ae819c40ce606d3034981a54135a0b9f03898307413b2065d036f8410420b210310415842140eee0c2d01c58447c02c60fd300b8848ac16860e27029581aa409de093481c5c1ac40e0a06cd076a82b54225d02e983668106c1ffe07050363819c40ce606d3034981a54135a0b9f03898307413b2065d036f8410420620c8b0560840ec0d6e06a903bb8009c019e02e9061640e060e0a06c7036f8050c0d9a07b50338819cc0da60693034a826b4173e0713060e827640cba104108188076403be0c2d03858322c0afa0ac1050d81adc0d520fff00138033c05d3009700608031c02e60d0b00b38281c23d612308128c1b340e0206730749824840e1a01ef0376821ec03f70ae108424063e0e0a07610338819cc0da60693034a826b4173e0713060e827640cba06df082084164040e021109058059c140e005108f5824fc10560ea701d0843f40c0206a904cc81c2a030306cd0380826b4173e07130338819740ce61031034981b4c0d2a041904778108411c61131038683ffc0e1601f1015682f9403be02ed017e83a4a00f3058b025381b7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e80044208601430819812940e02002503c881b340f1e009d03da84104093206fb0198812a420b2069b01ee8218406ae07f301c98447c02c60211003c817040e0a0177020c823bc11c61131038681c2c03be0e9280bbc19c40ce606d3034981a54135a0b9f03898307413b2065d025381b7c20820011082183e14004a075d00a1812940e020791036681a6c10c2105901ee840cc013a078f019880d5c0fe60f73025481ed40726111f00b182794038e016f0108806540b760589019d816140fea05a501cb81fbc1e82059b02c78168c18e206c702cc8161c0b42078b03c481d840b4e058302dc816cc093206fb02d8840c40b8a024b050a82b041c8603a501d080fcc210e03a301cf806040b2e06b702e381c2c0b560593061f8488c0b3a077702de8164403f201fb089880c0414a60005028d847ac0b5a06ed0616816dc0b6a0ce500c78172c0836110f02e481c340b5e05bf00e082f7405be017702058167c090205c302d4816541fb1024b834a819cc20b2069b036680f7410c2039707b981aa422f60a750124c322c0e150181836681c040ce60695056080e840e16122300ef840140dd900798338819cc0da60693034a826b4173e0713060e827640cba04a7036f84104095204a5038081ed40022104300a181a6c004a0791036680f7410c210590819802740f1e033101ab81fcc0726111f00b180a4402de021100b980e5c06760c7107c281e2c0f12076103ae812640df6004d050a81adc00f203f101d081c2c187e03130292822fa00f306c7036681c040f6a06930338819740da6041904778108422620523038683ffc05060955014080ab41d260257011c802e403b20d008026c1b340d36086107b981c04135a0b9f0389819c40cba0673081881a4c0da606950354845ec04820a6b003c80fbc0f4e04190616832f42262003f80ec82482002304a50380800940f2206cd03c781d840eb2009d0338819cc0da60693034a826b4173e0713060e827640cba04a7036f84104093206fb0198812a420b20715038b8056422f2004d0382800fc049206c700088486c13ee09f104fa8089c044a108d007a81a6c0e1a06a901ee82184152a0f870477806041c790249824c80cc4094e04a5038080274004a076103c881e3c009a003f038281c540491) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9ad05cf81c4c03be1167057682b340e190079825281c04004a0791036681e3c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e8004420660c7103638129c0dbe104300a181d840eba009d03da84104093206fb0254801e4018e00b9018f80f7407b20ea5038281adc0042005d0102805b424160fdd050381bb414fa070d015581c2c0567) (ReplayFast.packedGroup 0 0x17306cd0382821940e02))))
def a9 : List (Nat × Nat) := [(8,0x3e01b20d504c81e009a007), (31,0xb0038010006102f016c0b004d), (38,0x2c012c07c03801700ac053028011008403c01c40b0057026810006002800f0070018005), (60,0x3e01b20d504c81e009a026), (92,0x2c012c07c03a01c00af03e81e00e005802b814009a04001a80c005c029), (96,0x12905b00f807603801b80d404c016), (99,0x7c03201820b103c01600a004401b80c0052005), (187,0x7c034c0f807883641aa0bd04c81e009a028), (192,0x3e01e20e005e02e01600a003c015c09a04902000dc03c01c), (199,0xa604b02500f807883801700b00500238110078038815c09a04902000dc06002900f0070018005), (236,0x12c07c02b00f007102680f006a029), (253,0x1fe0f1068033c18c0c105c02c0140092047022009c040), (283,0x7c03c41b20d506882f417009903e81e009a029), (288,0x14c07e03e0198078038818408800c), (291,0x5301f00f106082e015a0a004702200f0071030811008000c), (292,0x7c03c41820b504c81f00f0040), (293,0x2580f807882f41580a604c82100f004d02000c0050005), (296,0xb803c00fa071034018409a029), (345,0x16007001fc0fa06102c015c0a004d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x693034a826b4173e0713060e827640cba1041037d841640d62085704bb81c34178e0211014a83c6c05060e7306c383c0c1b1102398372821d4097e07df038081b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec81974208201f3011c807fc0422029504fc83ec41712028303a7825e408ca0c45035881124103e103904c6408e60ee606df03da819c40ce606d3034981a54135a0b9f03898307413b2065d0820844c4060e031d038682f14009a06b1078d808de0e9e09a880fcc1c040dbe07b50338819cc0da60693034a826b4173e0713060e827640cba10410376807bc15620143089880c1c063a01f8801bc00440dca009d024c81bec094e04a5025481a540ce61059088281aa4046600370376408ce0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c2086073d038081b7c0f6a10410558848e422620307018e8303403f3019f0386400de013a0011037281a540ce61059088281aa4095204a50253812640df60671036981a4c135a0b9f03898307413b2065d038b8410c02ee070b025f81c040dbe07b5082080cc4006e1131018380c740e1a0f11002683c6c087e01df041a811240aa201898266835440866047506408207c0312024508bf4077e207601a102018107a006f009d000881b940d2a0673082c844140d5204a902528129c093206fb033881b4c0d2609ad05cf81c4c183a09d9032e81c5c208601770385812fc0fbe0701036f81ed42082033108188077c03fe020b010880a5402c60fb1078d8414415260b890390839cc12f20465062280cd40892081f001b840ec20be0d7508ae812340a7e053b02a081adc1cf210e301cb81a6a03bf0011037280274094a0701025381b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420820499037d80cc40952103100f8807d4197a070d03ba83c440342044906b8811d41e3601bf8148833620343103b00c0c460c203d0177838081b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec819742082031307e381bb410ea1105035481cf4147e029500ff807f403e601e30063402e60ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860011037280274094e06df025281c04093206fb0254841640eba078903c5802e40e1600c70882821d40dda01530092c445c153500c7838080c4c0dbe07b50338819cc0da60693034a826b4173e0713060e827640cba1041081881aa4147e023f014a80a34052201630390801d401fa0cbd0768824820173009d034a819cc20b20331025281c040f1e0357019d81fd41e82078b03c481e440eb2001103728129c0dbe07b5024c81bec095209ad05cf81c4c0ce2065d081881a4c0da604bf005c807e422620307038682f140d620143006383ffc024a0fdf0616805ce0eee103a80a1c1b7c0dda015304ba848e2018f06b1036f81bec0d2a0673082c826b4173e0713033881974206206930369821d4009a110500a980974247206a900d4805c4038e01a10048807040f860d4e805cc1a540ce61059038081e3c06ae033b03fa83d040f16078903c881b7c0f6a06fb04d682e7c0e260671032e840c40d2606d3001b80bfc052a02910149848e40dda0875002681c3403e202ad053283a4c037e06b103de8215c185a0a1b0093801e61b3602ea8026c15d41ae2004c801bc19cc050600370358809641f520c79038681bb40aea08750548801362076041f04ae8409a006f0701037d8215c1436040b0386807c41182025b03768009610ea08f08008c0274094a0701025381b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420820499037d80cc409521059001281d740ec2079103c781e240f1606cd0008840cc1f0a104306388050c0d8e00790750802e406ae07ef03fa80cec02ee018100c78058c05ee017300e380a44032a070b0026800c4008200c7001b81ac41436040b07ff81c3403e20953015680c1c0472023300df80bb4017a07dd03e28373a009b0701036f81b340ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e840cc1d42018f082081ed42086014300b180a44032a070b00e3805bc042202f707c281bec0d36004d043080e5c07260899026e81f1c143603f107ff8106411de113103868255405020a2500f880ab404720e8300df82d3c05d901958189822fa031f02270112846140d350181838081e2c0f12079103b081d740dbe06950339841640ce206d30349826b4173e0713060e827640cba01810905808940ece069a80c0c1b3410ca018100a181c040d2a0673082c8065402da016f00c78091c049501778338819cc0da60693034a826b4173e0713060e827640cba0011081980274094a0701001281e3c20b20331024c812a4094e076103c88410c0d9a0c710363801e401720357019d81fd40fde0f410750816340f160789036f841040df605c103828219403020177001881ac4158a070d01568077c045a0ae30376821ec24460afd041e8219c227901df824c81bec094a0701001281e440d9a078f0338819cc0da60693034a826b4173e0713060e827640cba00110819831c40d8e009d02548129c0ec21043003c802e40e0a0ea102c6817040dbe078903c58219403020177001881ac4158a070d0156807c40f6a1031015581c2c03be0bbd011b80c0417ca0aed017280bf405c202ef012680ba62456052c8155c0274094a0701001281e440d9a049902548129c0ec20671033981b4c0d26069504d682e7c0e260c1d04ec8197400221033082181e3c18e206c7003c802e40e0a0ea102c6817040df606df03c481e2c10ca018100bb800c40d620ac503868050c1f0a075d0820841640afa0ac105b4847540d5207d30376830fc23ce0fdc805cc3a840dbe0143036681c040f6a0671033981b4c0d26069504d682e7c0e260c1d04ec81974208206fb082c80d14063e03dd01ec81c140d3606b70432800c40d62080d07398056c02ce021100b6805bc1dda0a07005c81c2c0afa11d50613813b4114608ca805cc02e40d61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfdb07d4811940e1a0a91040f80a4e0aea103b012dc409c0845024d800881b9410ea0695033984164095204a50253812640df6009d033881b4c0d2609ad05cf81c4c183a09d9032e81c5c20860177038581c040dbe07b5010880a4403fe0bc705c483ea403ea070d023a83c440aea105302248092e20760ac88123c1c040dbe07b50338819cc0da6) (ReplayFast.packedGroup 1 0x24b819a80aac052a01ff05e3836a403ea070d063b82bbc0aea105301228092a055706e5043a819cc1712))))
def a10 : List (Nat × Nat) := [(8,0x1f00d906a82640f004d), (18,0x3f81dc0e006b033c19a0c605f82380bc04e), (27,0x1f00f006c83541a00c105c029813208e04381e00e2068018008003c01c), (38,0x3fc1fa0dc067833418c0c105c028013c094049023809c040), (60,0x5f81fc0e006b034019e0c605f823810007f03b01c40bc03e), (92,0x7c03c01b20d506082e014c099047021c0f007103400dc060021), (99,0x7c03c01c00c805601f40f007103401600ae03000f0070018005), (146,0x3e01e00d1064030414c07d03c01c40d0058027812408c021), (161,0x1f00d9067032013208703c01c40d005e02c015c0a002f), (185,0x1fa0c105e827812405b), (187,0x1f00f007003341900c1050023811007d03c01c40d005802b80c0040005), (192,0xda06a83341780ba0500278128092), (196,0x5242000ff07e83e81f00f007303801b60d906a834019e0cd06503041700a204f027012408e04381f00f007102c015c09c04c02480c005a020), (199,0xf806082e014c08803c01c40d2049), (202,0xb803c00fa071034018409a030), (208,0x1fa0da06a83341820ba0500278128092), (223,0x14907f83c01de08003881a00a0030), (239,0x10007f83f41b40d506683041700a004f0250124040), (252,0x7c03801b20ce06403041700a004c821c0f007103401600ae020), (281,0xf807003641900c105c028013208703c01c40d005802b813c05a020), (283,0xa4814006002f010007c018008), (284,0xfd07c03c01c00d506783201820b8053028012808e04381e00e206802c015c09c04c018008003e00c), (291,0x7c03c01c00d6068033c1900c1053026411c08704001e00e206802c00c005c020), (293,0x37715f41fa0f807803801b80d5067833418c0c406082e01580a20500270132097049023810e08003e01e00e206803081600ae050027013008403a01800bc05a024011008003c00c), (294,0x5241f00f006c835419e0c104e026411c08704001e00e206802700c005e020), (301,0x2000ff06d03041780b80580280138092), (329,0x1fe0fd06d03041700b00500278138092), (372,0xf807883b01d00d005801e00e006f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d9032e848ac049a0215077381ac409fe0c27061a841740347033b00d181b1a049b00b903828082c0af2070d08988069c094a0701024c81bec0dda01ef025381b7c0f6a04a904d682e7c0e260671032e819cc20620693036981a542396111103ac81e240f160c71090682f940d8e024b817c83fe2041701a7024c812a4094a04a7004e800440dca00b9005881c1411020865038081bec0dda01ef0338819cc0da60693034a826b4173e0713060e827640cba0717082181b7c0f6a020b07778149c0a5206a90278848ac0e7a079b000e82f2c00ea01a5010382df40473075908e54082e034e0013024c812a4094a04a7004e800440dca00b9005881c1411020865038081bec0dda01ef0338819cc0da60693034a826b4173e0713060e827640cba0717082181b7c0f6a1059011680e34247201a90108805bc2396075d03ac81d840f22078f090681064187e122b05de820240a5606a90278826d2034f0013000881b9401720705044082194094e06df024c81bec0dda0153025281c0403de07b5025481a540ce610590385815f409d204bf087e83dfc0a5604d3026a848e4184e0c4f00d480844038e070d07738430c0d620c35077f80cec211a06c68009c1264095204a5025380274002206e5005c802c40e0a0881043281b7c0df606ed00a981c0403de0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104303da8410420b2069b000981aa41c860809027781d54101a080b061f81ac40f1e0795025983e9c239611310385835fc1dde052b06fb8437c113a11c48009c1a6c093204a902528129c013a00110372802e4016207050440821940dbe06fb03768054c0e0201ef0338819cc0da60693034a826b4173e0713060e827640cba0717082181ed420b2073d03cd80074002600410503843f40e1601a7005a807e40346057905e582fe40a52007500d28476a03f3033b0007824ea0387057904bd4069e002206e5005c81c14110204a90253812940e0206df03da81bb40d36079b0338819cc0da60693034a826b4173e0713060e827640cba0717082180074002600410503843f40e16073d024c8027401620865037d807bc208206c7063880cdc0f1e11cb0102827e41f7a005d03aa81ac41d5a0ebd02028499a0083069b0338819cc0da60693034a826b4173e0713060e827640cba06df082082ad424710013805c81c14008206c70009831c40e1600e500758033e191606b68020c19c40ce606d3034981a54135a0b9f03898307413b2065d038b8410c003a079b039e81264095204a5025380274002206e5005c802c40e0a0881043281b7c0df606ed00a981c0403de07b5019884164019e00d3006c801040d6e0357061f8322c0676080903858068c0af20ac5049782f2c0d620fff0572848ac15420f530116801d402de123880d1c1b7c0df601530380807bc0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420821031038680ab4211a0301057180bec042e0973010d8087c1242078903c58253c1da20189809380bb200270671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e1043039e81264095204a5025380274002206e5005c802c40e0a0701037d81bb403de06df03da841040d8e0c71019b81e3c01d6001308e582644042e0fbd038683a440d6202af0569402c60e0a0881043281b7c0df606ed00a981c0403de0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104303da8410420b203dd01e880f641d4a069b036381adc0042014304a08086c043e10fd03858062402ce071f038d802d4016206a8805ac1c141102086503768390c09de0eef040682334226206b1038680ab41af100b1835b8043c0d36079b0382821940e0206fb0376807bc0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec819742082103100d18472c040a02070105827e416da0075071f8473c16de00a903a882fec119a0ed1016f802d40162122b05e781c32034706b7008781a6c0f360705043281bec0dda01530380807bc0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec819742082075900e184834034601a500d382db400ea0e3f05b7802a4119a02df005a802c411ce070c80e1c1c040f160789035b81c1410ca06fb00a9807bc0d260671032e81b4c245605290296844c40af20e3f072481c34040e00af00e280a5c055a0e9301318473c129a07bd00e1406260e0a0881038081bb403de07b500d48084402de11cb03ae81d6416fa122b05d3814b41c7e06a880a1c1a6c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81b7c20821059091c805b412ce0981035883c040d5100b98376819c40ce606d3034981a54135a0b9f03898307413b2065d038b8410c094a0701025381b7c0f6a04a9005c80c7c07ba0ea5039081a6c130e022500b6848e20173009d024c81bec094e03310252812a4031200b900a140626094e06df024c81bec0dda0153025281c0403de0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e1043004e81ed4208204a9082c8089c044a018f034d81fcc20c2093b091281ac40f1e0ba1012e81d4c0e360fea80a1c1b7c0dda01530380807bc0f6a069503398416403f2123900a181d640f1e01a9035880d5c16fa10d303f98097c19fa070c805cc0274094a0701024c81bec094e04a9034a819cc20b2081b040c82054101e0c3f03c7807e2006f0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e1043000881b94013a04a503808129c0dbe07b50820812640df60331025484164017201770385812fc03f20875088281aa40e7a0233011c800dc0ee20247089880c1c063a070d07888013420a601df078d810fc089201888123c00440dca04a902528129c093206fb004e807e410ea0331034a819cc20b20671036981a4c135a0b9f03898307413b2065d038b8410c02ee070b088281aa40e7a0233011c800dc0ed60771025f81f7c0e0206df03da841042062024701268058c1f620f1b03908092c1ce5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24d088880d5c18e201a28126c0934017207050105815e40e1a0499025481294094e009d000881b94016206df037d81bb402a60701034a819cc20b20215010b849741ed206c700fc84232049b00b903828082c0af201a700098129c0dbe0499037d81bb402a604a50380807bc0e2e07b5025481a540ce61059033881b4c0d2609ad05cf81c4c183a) (ReplayFast.packedGroup 0 0xd1c44c40af2))))
def a11 : List (Nat × Nat) := [(9,0xf806c835419c0c1054026410e078), (27,0x3e01e00d906a83041700a604c823810e07803881a006e030), (32,0x1f00d906402a013208703c01a00b005002780e0060024), (88,0x3e01c00d906b033819a0c806082e414009904381e00e0058), (90,0x7c03a019c0cd06082b414008804381e00e005e02b814008c037), (92,0xf806c835419c0c104c821c0f0071), (103,0x7e83e01e20c104c81e0080034), (161,0xf8078836419a0c8054028013208703c01a00b005002780e006e035), (196,0x17e07f02000fe07a03b0178076037), (209,0x4041f00f107003641ac0d506703201820b8050026412808804381f40f006102c015c09e029), (211,0x1f00d906a833818209904381f00f0029), (225,0x3fc1e20e8068030415e070), (252,0xd505c0280132088043815c06e017), (261,0x2000f806c835419c0c104c821c0f0029), (284,0xb003800fa06102f01600a000f), (291,0x7c03c01b20d506082e014c099047021c10007803881a0060020), (293,0xa783f810007f03d01b80bc037)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e1043035481cf410ea105905038489c14fa10fd04fc81c340e16030105fa8021401ab0beb000e8021e19e6069a8042c1c34135a0b9f0389819c40cba0673081881a4c0da60695004381ac40e9e0085004182f9414f1008784328203c0a0a0087051c402c6040e02050338819cc0da60693034a826b4173e0713060e827640cba07170821800440dca0013043a8027420b2080f088281aa40e7a04a7036f84104016203dd01ec83a940d3606b7000e8261c13020b6d03828281c00620865087e81ac40e160e3f0722402c604220203000881b9400260875004e81a540ce610590407844140d520671036981a4c135a0b9f03898307413b2065d038b8410c094a0701025381b7c0f6a1041024c81bec066204a900fc802c40e0a079f00d183c4401aa1239078d82a4c006e07f3049d81e3c202a01770385804c6097e004c806ac0274002601a30788800440dca0875034a819cc20b2080f088281aa40162070503cf80a54041202070107819c40da6069304d682e7c0e260c1d04ec819740e2e1043039e81f7c094a0701025381b7c0f6a1041011380894031e069b054a828240fe607f7043080dcc222a093b04b181ac40f1e0fbd04fc835c4236a101f00d380c7401aa011b0142804c400df006f004a4069e10c206a903cf819cc242e102501f2828bc0e1501a3805881c1405fa04a7036f812940e020499037d819cc0d2a070d00f880c1c14ca06b100d18089c044a1061034d4068e0e1a04a50380802c40e0a0307024c81bec05fa01f1053281ac410ae04a7036f8085c09520695033984164013a01f908468056c002206e50009821d4101e1105035481e7c052a020503da819c40da6069304d682e7c0e260c1d04ec8197420820a3f0141800dc0e160d9b08f98286a01630211010280bf4002206e50009821d4101e0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e104303ef80274094a0701025381b7c0f6a1041024c81bec066204a9082c802c403460163078d81c84034e02e10386807c4060e0a650358809340fe60aa901b983b8c24c902e1843a81a540ce610590407844140d52079f04328258c24460671036981a4c135a0b9f03898307413b2065d038b8410c0fbe05790788814041ae2047708428407c204e045902f38108c23d2035701f08181c04bf07f308bd4069e094a0701025381b7c0f6a04a90338819cc0da60693034a826b4173e0713060e827640cba104101088068c1e3600b104328004c24461059024c81bec013a01f9000881b9410ea080f01988097c034e0579016fc1404055f0bed04cf4069e0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c208604a7036f84104095204a5038081ed4042201a300b181c841e3600b10102800440dca0013043a8027420b2080f088281aa40fbe049900d381ac4049a0373055481a6c0557079b002d4069e093206fb038680ab4094a070100f88129c0dbe04a903da819c40ce606d3034981a54135a0b9f03898307413b2065d038b8410c042201a30549841041e3600b100098203c20b2001103728027410ca096300fc8080c05fa0875088281aa40f2602ab049d81e3c034e1015000c81c2c01a200ce8155c1c3402520701037d807c410ca080f033980cdc066a0277028c8083406120297820d8247c21110277838681bec15220a1f051d4097e0d2a067304328488c05fa0875082c8203c220a06a9038081bec244e0a7d087e81c340e1601f1018080ab404bd01a3805881a540ce6086500098488c20b20499037d8027403f20217017e800440dca08750407844140d5204a7036f812940e02033102548281c244e01a3053e843f40e1a070b00f880c04211a02ad00ad8097e034e035703f980934041a0529012ec2fbc0a59024d838081bec0e1a01f107b881ac2034f070d018080844040a0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e1043036f81ed420821059081880d1c0f1e0bf507398069c0d621265000e80364180501a7817e8265417c60be480d1c00440dca0013043a802740d2a0673082c8203c220a06a905038489c10ca0207017e819c40da6069304d682e7c0e260c1d04ec819740e2e1043039e8129c0dbe04a50380812640df6022500c7809dc04f2069b054a841840fe611150358824ec00ea05e702f0823bc0173070d005ac07c414c900b1843281a540ce61059024c81bec013a01f9010b80844002607df025281c04094e06df03da812a402a6123908468281c0e1a0a7d02bc818ec0be20c4d00c74004e0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860011037280274094a0701025381b7c0f6a1041024c81bec095210590376807bc02a600b90382802c4002601a300d38084402ce0165038d8281c19e608df083081b1c0fe606b1005a824ec0ea606a903c78489c13f101a78253812640dbe00b90382812a4094a009d000881b9401620013034a819cc20b201a306638309c10ca0701037d81bb403de071703da819c40da6069304d682e7c0e260c1d04ec81974034e06c7063880cdc19e60377082e841e40f1e0e73091c81ac4239608150405806a40e160e0b08e284974187a070c80d3c004c093204a902528129c013a00110372802e4016207050440821940dda0671033981b4c0d26069504d682e7c0e260c1d04ec819740dbe1041038081bec20b201f900d381c2c0afa04e9025f843f40a560a07026a8313c15c6020b815681c32034f0695033984164093206fb004e812a4094a04a7000881b94017200b100fc81b7c0e0a001300d18331c184e0881043281c040dda01ef033881b4c0d2609ad05cf81c4c183a09d9032e81c5c208607b5082080cc42396075d03ac81d840f1e0357061f81fbc0fe6080903b383dcc0d5212390571806a402de02ad090681c342456057907a983f4203470499025481294094e009d000881b94017200b1038281bb40e0206fb019881a540ce6105900d38068c0415) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a9010280844016206c706388068c010a07050043c0894044e0dc7034d402160f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420821059004280894010d01a3819b81aa40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c208606df0820841641e360e73082e80e0c06ee0b39051481a6a010b078f01e88081c05fa) (ReplayFast.packedGroup 0 0x10b0695033984164101e1105025281c04094e06df03da812640df6))))
def a12 : List (Nat × Nat) := [(9,0x7c03641aa0ce060826410e078), (55,0x25c0ae03701b407c03d01800bc05a026), (66,0xb083e01b20d5068033c19a0c1050026410e078), (67,0x1f00c105b826411008703c01c40d2049), (90,0x17e07f02000fe071030815c06e02f), (92,0x2fc0fe07c02000f0071030815c06e02f), (106,0x9603e01e20b7056026411008703e81e00d203001680a8018005), (152,0x3fc1fa0d5067833418c0c105c028013c094049023809c040), (209,0x14809403e01900b7056026411c08703c01a00b0050), (261,0x1fc0f803c01dc0ae037), (294,0xfe07c03c41c00d6068033c18c0a604701e009c02e), (302,0x10107883b81d00d0067833418c0b004702340e004e), (303,0x2e01680b005602a412e0880438210050005), (315,0x7f03e01dc0e006b034019e0c604f02380f004e), (331,0x100078834019e0c606082e016c0b00500278138092047013808003e), (341,0x9402a00d002d0148098048008), (343,0x10007f83c41dc0d0067833418c0b004702340e004e), (367,0x8003fc1e20d0067833418c0b004702340e004e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d9032e81c5c208607df025281c04094e06df03da84104066204a9024c8219424460963000781e7c01fa0579078881404024e034501ee80f641d4a031f034d81adc0e42122d05ce808942136014300b683c6c1ce60d71023b8409c08ae045905ea8228419f20bbb044882254091a0e6f0313818f4240d0127828083c440af2080f04328258c10ea0127012684214204e101f03c880c740846093d0137c21ac0ad5024d8280821d4101e04490266811d408f605f106e54049e0a0208650407819140bea0651084280d5c0fea0a90807ec00440dca0013043a802740d2a0673082c8203c220a06a9000781e7c10ca0963002681b1c010a0671036981a4c135a0b9f03898307413b2065d038b8410c094a0701025381b7c0f6a1041024c81bec066204a90386807c4178e0307086180ab40f1e078903c58248401fa09650137807e406ae0f4103f981fd4031e0ae3013b809340a3e05050093409be0e1a02ad0183807c40d52079f039e81b940dbe07b50338819cc0da60693034a826b4173e0713060e827640cba1041081880f7407b20ea5018f81a6c0d6e071f0390848b4044a08c904bc80bc4015a04490532835ec0d620c2d076881f040e160ff902be809bc1a3210468007c1a540ce6086500098488c009a06c70042800440dca0875004e84164101e11050354819c40da6069304d682e7c0e260c1d04ec819740e2e104303ef812940e0204a7036f81ed420820499037d80cc409521031000781d640ec2078903c580bac0e1a01f1007e80bd40d36001d01798281c213600ad00b683ec420a21239054983c6c05da034501ec83a941ce606b708e782aa411420c2d073b82eec0a0a0891044a811dc22ba0457024640bb6093206fb0009800440dca0875002681b1c001e07590175812940e02070d00f8812a4094e0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e1043004e84164101e1105004281d840f12078b007e80bd40d3602f303c781e44066201f9017640bce0e1a086501798149a05eb04a902528129c093206fb000881b940ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860013043a8027420b2080f088280214009a06c7000781d840e02078903c580bac01fa070d00f881e3c0f220759043280cc407ba01f901ab81fcc05da052701c980bce0a5a0e450898848ac0d62020d0177c0bd41ee902ed834a819cc20b2035703fa81fcc1e8206fb036381c34055a08650407819c40da6069304d682e7c0e260c1d04ec819740dbe104103808281c15c602770126814140a3201278094802c6123e00b0807ec1c34055a070100f881aa40e7a06df03da819c40ce606d3034981a54135a0b9f03898307413b2065d082084164206204e9027881c2c15da030105f283b44024e00fd017680bcc05ee007503908007400560163034d8281c1a4902eb825281c04001e078f03c881d840d2a067304328004c2446004d0363800440dca0875004e84164101e11050354819c40da6069304d682e7c0e260c1d04ec819740e2e1043025381b7c0f6a04a902bc8140414fa099f05038139c08b202e5023d811dc099a12390842805b407ba10c5034d40b960fea043f049d80f741775000f834a819cc10ca0013091180214002206e5043a8203c094a0701025381b7c0f6a0499037d812a4001e10c30386815e40a0209b104cf81c2c08b2024788e58021e03de00868007c1a540ce6086500098488c010a00110372821d4101e009d025281c04094e06df03da812640df604a9082c8003c0af209b1053e8267c048e070b02738116407ba11cb05dd810fc1735000f825481294093206fb025381b7c013a0011037281f7c0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e81c5c20860013040780214009a086509118003c0d8e0875038081ed420820331082c81c3403e2109300ff8472c12ca1131038582da409d20a0702958352409fa04fb03588320402520b07005880d1407ba077b034d829bc05c3016d0068c3c6c1ce500b187a08105c0835000f843281b1c10ea0695033984164220a070103da819c40da6069304d682e7c0e260c1d04ec819742082034f0007802c4048e070d00f880ab41f4e11cb089881c2c09d20c8b0295835240d6e12330358803440002069b08bd8301c018b00c5000c4091e10ca08750380819cc0af2050104d88267c210a070b022c81334239601ef023a402c610ca08750380817942186070d02bc814041362099f0385811642396008780fa811d2009b00850009800440dca04a503808129c0dbe07b5024c81bec09520695063881e3c009a08650043802c42186070d02bc814041362099f03858139c09c211cb00fa83eea016304a90252812640df60085063880134010e0013040781a540ce61059000881b94013a086504b181c040f1e03d1033881b4c0d2609ad05cf81c4c183a09d9032e81c5c20860875088281aa40e7a07df025381b7c0f6a104104c881c3403e2109307d38472c12ca1131038582da4083604e906458281c206e06b702248009c12f2042f091b4021e0e02078f02f382f1c1322070c8026c12940e020c7103c780f44010a001103728004c10ea009d034a819cc20b2080f088281aa40ce206d30349826b4173e0713060e827640cba071708218129c0dbe07b50820812640df60331025481c140f3e0bc7038683c44010e023300bb81c2c097e00b1034d8091c0fee038300268466c14510247805881a6c010a0499037d812940e020c7103c7812a40e0a0bc7038681a540ce61059025380274002206e5033881b4c0d2609ad05cf81c4c183a09d9032e81c5c20860013043a8203c220a06a903cf81b7c010e01770385815d4080e03d1019b81ed420820e73012383c6c063a016d05318069e14c206b68058c129c0dbe0705004380214093206fb025281c0418e2078f025482f1c0e1a001103728004c10ea009d034a819cc20b2080f088281aa40f3e03d101bb84804048d0087834a819cc20b200868042c00440dca0013043a802740109) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69b035b81c84044a109b0020801f402da028b078d839cc1ae20aa9007e81c2c097e0575081d806840aa6118308378100c1592053b02988138c1ab6012700a1c0dfc18250127838281ac41cee0fdb0454815ba01fb023f05b24003e009a06c70042800440dca0013043a802740d2a0673082c8203c220a06a9033881b4c0d2609ad05cf81c4c183a) (ReplayFast.packedGroup 0 0x830701025381b7c0f6a10410198812a4068a03dd01ec83a94063e))))
def a13 : List (Nat × Nat) := [(7,0x7c03c41b20d5060826410e078), (32,0xad00ff07c03c01c00d906a833c19a0c105c82d81580a20500278132092047022010e08403c01c406e0300168030014005), (38,0x7c03641aa0c105b826410e078), (66,0xb083e01b20d5060826410e078), (67,0x77034019e0ca04701840be057), (88,0x4001fc0c105c02d81600ae0500264128088043810007c018), (98,0x9b816007002000c8058028008), (104,0xa4032014c096047022010e06802c0140092008), (126,0x9602b00fa07101a80b405200c), (161,0x3c81d40e4057829c144087), (211,0x12807c02d015007803400b4052019), (291,0x16007703801a00cf06502380fa06102c015c0a0020), (311,0x8003fc1dc0de05f02f417607e), (368,0x94832014c096047022010e06802c0140092008), (370,0xf807483901aa0cf064031c1820a004c822010e018), (375,0xbf82b80fe06e01b80bc05200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb025381b7c0ce206d30349826b4173e0713060e827640cba103300ac80274094a070103da8410409521031001b80de4009a0fb900b6805bc13ea00df035481e7c00ca014100f7832f40dda0a4d03ba82fdc1022003300318407c0342069b08c180fd40e1603670072c08fc128900df83728200c0d2a0673082c80d6c06d2036d00be81a6c0d6e09870363800cc01be00e5035884254131e03a3007dc2a3c210d0065800781a540ce610590198812640df6009d033881b4c0d2609ad05cf81c4c183a09d9032e840cc006e0379001c81d54094e06df082080564094a070103da812a4002206e5073682ff4009a0fb904fa80a44042201a9040c8200c00ca069b001a800cc0d8e06b1052681014179a112708b98286c08360201038681c2c0af20a3e8032c12940e020671033981b4c0d26069504d682e7c0e260c1d04ec81974094e06df082081ed400720755024c81bec001e1033082c812a4013a0011037280cc41cda0bfd001b80de4009a0fb903cf805040522016f0108806a41032081b00ac8419406b603670089801940d6e0bf70408803ea0283078b009ec1d04135100fb8380819cc0eea00fb00d081c2c201a11ca8089c1c040dda10d300488449c0e1a06b1020582b1424760a1b0040c28fc0e1500658007839b4002206e5019881a540ce6105905fe80d9c06ca035b024c81bec094e06df033881b4c0d2609ad05cf81c4c183a09d9032e840cc02b204a5038081ed40952009d001c800dc06f2004d07dc8071c038201bd03aa8410413ea029100b7805c4042201a9040c8200c20620065035882934179a123b00ce83f1c0f86007d83c4830b200cb06930369819c40cba0673081881a541a62111903cf81f6c0fa2081903728200c085a0701036f81ed4135a003b001981b1c072600910063801f400ca0081008940246127206ec803ec1b1c0d2606d30338819740ce61031034a834c40fb60755040c81b941006042d038081b7c0f6a08130063801f404b2070d09008308403fe0921015b81e240f7a0a04803ec1a540dca1065035b81e7c135a009107ff801f40227114d04e8808ec16a6011301444031e1e5a0a88803ec1e7c0dca0a67011a832440a460945070e81c2a009b07550372839b4085a06fb036f819c40ce606d3034981a54135a0b9f03898307413b2065d0819805640e2a070103da8410420620225010c8063c043a0227034d844641f0e035b01b3827d413d609ef04fb827c413d206b703548059c0f3e004d040981ac400fa0085065e8491401270065012a8024a010b079f007d8018c0126026d04a2401f60f16074104ff401360d520755040c81c040dda103d00f78449c03360421050d809c40222070b0020c403415b50039800881b94001e0e6d0401810b40662069503398416417fa0499037d8129c0dbe0671036981a4c135a0b9f03898307413b2065d0819805640e2a009d025281c040f6a10410254832340e0a003701bc800e4044a021900c7808740d36111901c28010410560167043a81bb403de074d05b5827dc04a60e9109218070200730e6d064681c140dbe0671033981b4c0d26069504d682e7c0e260c1d04ec819742066015903da8410420b20fb900d4805b405220041034d81e8c0071004180d4839b410060671033981b4c0d26069504d682e7c0e260c1d04ec81974206608610415821d40dda01ef03a68066c127209f5088b80dd40d610039864681c141006015903da819c40ce606d3034981a54135a0b9f03898307413b2065d0820841640d36004103548007c1dc6109b0392800e4006606c703588215c179a040503768340c11a100418338819cc0da60693034a826b4173e0713060e827640cba1041034d845dc191a0705082c8441406da11ef043a83b8c040206ed001c8445c050500378338819cc0da60693034a826b4173e0713060e827640cba000f08198129c0dbe1041025281c04093206fb01ee80f640282013d034d81adc0d52022503d182a3402da00f48007c00440dca009d025281c04094e06df03da819c40ce606d3034981a54135a0b9f03898307413b2065d0820812640df604a9082c840c41386071703ef8410c0026080f043a844140d52073d0042801340d8e000f038281e7c0082070d00f882f1c060e02ad03c481e2c12420965001b80d1407ba03d9075280c7c0d360bbf035b81c7c0e42122d00a48089421360e7d06c68031c05e200ad00b680a2c0d62070b06bd805941e36095505c4834c402ae0e7304bc830dc13a2037f022582b9c18250037825281c04010a0499037d8003c0e0a04a9002081c34178e078f000881b9400260875004e81a540ce610590407844140d52079f002681b1c094e06df0198800da0083001103728004c10ea009d034a819cc20b2080f088281aa4001e070503cf801340d8e04a7036f80cc40082007d001bc0d5c0fe6018f001b401f60026080f034a819cc20b200110372802740082007d04308258c1e220875088281aa4001e070503cf801340d8e0085033881b4c0d2609ad05cf81c4c183a09d9032e81c5c2086073d03ef812940e0204a7036f81ed4093206fb0254840c40f1e017700c781144155203730358808cc0e16031308e5844441f4201ed00f9835c403c6105e8119c0a4c1ae205e508b6844ca02ef0013040781a540ce61059000881b94013a0041003e8218412c60f11043a844140d52000f038281e7c009a06c7033881b4c0d2609ad05cf81c4c183a09d9032e81c5c20860499037d8129c094a04a9001b808cc02ee07f706b880a4c0e150127881d8108a00fb001103728004c10ea009d034a819cc20b2080f088281aa4001e070503cf801340d8e0671036981a4c135a0b9f03898307413b2065d038b8410c094a0701025381b7c0f6a1041024c81bec0952069b000e80894213600370030805b40fe60a930499824ea0083009d000983c44002206e5043a81a540ce610590407844140d52000f038281e7c009a06c7033881b4c0d2609ad05cf81c4c183a09d9032e81c5c2086073d03ef812940081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x105908188446400760033046f81b1c1f7201750108805bc0282004d08e581d740f22078905f4826441da200488026c1aa40f2606e504d682e7c0e260671032e819cc20620693036981a5403e201ef00fa832f40e1a06ed05f483c140af20501079681d74062a11f0801bc00e40eaa081b000881b94001e0e6d021680cc40d2a0673082c82ff40932) (ReplayFast.packedGroup 0 0x1dc1b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec819742082))))
def a14 : List (Nat × Nat) := [(7,0x3e01b20d5060826410e078), (27,0x3e01b20d506082640f0071), (28,0x3e01b20d5060826411c078), (29,0x3e01e20e407003201880c105c02b01520a004c82300fa07803081600ae04c01e00c005e02d013809001c007), (32,0x2c012c07002b010007d03881840b005702780f005a024), (62,0xddc57d05101840b404201d008804201c), (64,0x2e00fc07c03c010007803881a00a002d), (66,0x12e09602b815807103480ec06a02f016809804800e), (72,0x14e07c03380f007102f014008c02f), (73,0x12e05701c40d603001780b404c00e), (99,0x1f00eb074833c19a0c806202300d004c), (114,0x9602b00fa07101e00b4054024), (125,0x3b01a00cd062030417a0ad04f024811804c), (147,0x2000fd06d030417c0b8058028013c092), (158,0xa4814006002d010007401c008), (160,0xa481840a0030016807401c008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1d04ec8197420821059018e8449c1562020f010a80894044e0091034d81ac410aa003901c98418406ea103301bc8432a007306cd091f80f6c050d0037825381b7c093206fb03768054c094a070100f78003c0d9a0791000881b94013a07b50338819cc0da60693034a826b4173e0713060e827640cba1041025484164006e0705059b80c74224e0ab101078085404220225011384854012200f5034d81ac41a0e080d082a80dcc0d8e0345091f80e5415b20e7301ae81c34184e119d04498458a006f06df03768054c0e0201ef03c881ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e841041c860755001b80c7415620273047c400de0dbe06ed00a981c0403de079103da819c40ce606d3034981a54135a0b9f03898307413b2065d0820800dc06420ab1047c8281c24560ba6801bc13bc10be0881036f81bb402a60671033981b4c0d26069504d682e7c0e260c1d04ec8197420820eef02958281c2456016500d484832001f00110372812940e020499037d8129c066204a9034a819cc20b20671036981a4c135a0b9f03898307413b2065d0007840cc1cda0bfd02168200c0072081b040c81d54006e0705001d81a6c009206a901b5813bc1c760bf305478130c0982005b0033803fc02930eef0089c14ac021f089d05dd403fe0dda0701036f81ed422620579049081c34042a021105c183ee4128210be8033c1c140d5204ef03aa82064103606df03da819cc10260811023781ac4203e108705d3814ac0f2a003301d58281c0af2039907dc81c3402e20a48802dc019c0e090049801b81c1400720819000881b9406620695033984164001e0e6d05fe812940e020499037d8016c075200490033c07c403de070d0376801960af2099e8024c00440dca0039040d8003c1cda0331034a819cc20b20bfd002d80ea41c7604c3040182fcc0076069b001b81c140eaa0819033881b4c0d2609ad05cf81c4c183a09d9032e840cc094a0701025381b7c0f6a0499037d812a400920fb904a083dfc174e11310915811bc1242021509064016e002206e5019881a540ce610590007839b417fa003b034d8007c006e0705064881c2c00720755040c8206c085a0499037d8129c0dbe0671036981a4c135a0b9f03898307413b2065d081980564013a04a5038081ed4208204a9002d83ee402ce0941010f8019400ce010f007f815e403860529035883adc24560033042082dcc03c2093a807fc043c095204a50198812640df60671033981b4c0d26069504d682e7c0e260c1d04ec81974094e06df082081c040f6a009d00088003c206601590372839b4085a0039001b81c141922070b001d81a6c20b20bfd000f8016c02ce0fb904a08087c00ce0065010d81e6c0eaa0819040d81c542062070d008981ca400660035035881b1c0292124500e48085c038a0b8305228472c21860b5f0576848ac0f7e075d03c481e2c212a0e8505fd8280c01fe007480a4c0c0404c602d90691823e405f201a5010a81d740f120a79057682fac0f520ed08089c043c095204a50198812640df60671033981b4c0d26069504d682e7c0e260c1d04ec81974094e06df082081c040f6a009d00088003c206601590372839b4085a0039001b81c141922070b001d81a6c20b20bfd000f8016c02ce0fb904a08087c00ce0065010d81d540e2a01e101bc827dc16d6026309224043e095204a50198812640df60671033981b4c0d26069504d682e7c0e260c1d04ec81974094e06df082081c040f6a009d00088003c206601590372839b4085a0039001b81c141922070b001d81a6c20b20bfd000f8016c02ce0fb904a08087c00ce006503aa8206c10060813053e811c40d62070d0235800cc060204c300f080aa4124100678380801940f36070503aa819c40ce606d3034981a54135a0b9f03898307413b2065d081981c5420b206ed0526829f40066070d00f080aa416be0aed01bc8472c1d0a077900ed827c40eba078905f48280a00cb006503824016e0076069b03cd800440dca0331034a819cc20b2000f073682ff4003e00370382800e40ce206d30349826b4173e0713060e827640cba1033025381b7c208204a50380812640df6016d002d807c403de070d03768293414fa003307b14016e02de0211001d81a6c0f360011037280cc40d2a0673082c8003c1cda0bfd000f800dc0e0a0c910385800e41032009d025281c04094e06df03da812a4135a0b9f0389819c40cba1031034981b4c2396075d03c482fac009204e7012783b2400ea03d903d382f2c1da21131049040126094a0701025480844002206e50007839b4006e0705064881c2c094e06df03da8472c0f22016d001d81a6c0f360331034a819cc20b20bfd000f800e41032081b033881b4c0d2609ad05cf81c4c183a09d9032e840cc20820e3b0261824842262020107bf8016a0077001103728003c1cda00370382832440e16003903aa8206410060331034a819cc20b20bfd024c81bec094e06df033881b4c0d2609ad05cf81c4c183a09d9032e840cc02b2009d025281c040f6a10410254840c407ba106501ad80d9c06f206b703548043c007606b1052682f3403de004900d48084402de01c704fa8066c033a11cb00e084464245607c303ae81d840f1e078903c5801ec195e0c2d0033810141bad00498372839b41922070b035481a5420ca06b70087810b40df606df0338819cc0da6069304d682e7c0e260c1d04ec8197420660159038081ed420820fb900b38037c13d611cb03b0827c4009100df888c8012e009608de8024c1c5413d609f70024400ee002206e50007839b4006e0705064881c2c0662069503398416417fa035b0354841940d6e010f024c81bec013a0671036981a4c135a0b9f03898307413b2065d081980f7406f2036701b2800e40eaa080302168129c0dbe0159038a812940e0207b50820812a40f26003b04fa827ac13ee09f107dc8059c223e00490032c07c4009b01ef0121401260f9a01bd08e581f3c0eba0c730922400ee0d52079301ee800ec0e01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x713060e827640cba104105588281c15b60203010781e7402a61059034d8218c00720393002481c5c19e6106103f98410c0d8e06b1049d83c8403f210148024c1a540ce61059033881b4c0d2609ad05cf81c4c183a09d9032e840cc0e9a0379088c827aa007706df03768054c0e0201ef036681e440f6a0671033981b4c0d26069504d682e7c0e26) (ReplayFast.packedGroup 0 0x1260da60693034a826b4173e))))
def a15 : List (Nat × Nat) := [(7,0x1f00d906a8304132078), (27,0x3e01b20d506702b4132078), (28,0x2800f806002e415209904001e005a020), (29,0xf807003381900c0050026412807803881600ae02d), (36,0x3e01e20e006a83201800a004c825012408003c01840b0057028013c09204101680a0040012), (37,0x3c41700a905302200d2027), (38,0x1f00f107403040fc07803801840be057), (45,0xf8076030416007803801840be057), (50,0x3fc1e20ec0678304160070), (111,0xf807882e015208803c01a404e007), (135,0x1f00ef07483901900a8), (137,0x4001f00f107603a41c80d006402c0150070), (164,0x8003e01e20ec072034019a0c805802b4150070)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9f03898307413b2065d0820812640df604a9081881c34249e10c30091803dc0202010900838042c05fa09f9035b81c2c0e9e053f0274812fc185a055d016d829e404e60de30431828f201ab06d3033883e4c0e7a009d000881b940d2a0673082c8390c02fa016d05038003c0d9a0797001d800dc094a070103c88129c0dbe07b50349826b4173e0713060e827640cba1041024c81bec095201bd01078081c13f200d50385813a40ae611ad05418218c03830225034d403560da6067107c981cf40ce60695081081b340f2e105900848283c025e06c7004180352037b06cd03cb819c40ce606d3034981a54135a0b9f03898307413b2065d036f841040e02079103da81cf4186206e5043a840c403fe01fd0783807cc12ca0a3b00ad8059c085e072100d481c2c1da201b985f4804dc1e7501a98274815cc235a019d840f8119202fb000f036681e5c00760037025281c040f220011037280274094e06df03da819c40ce606d3034981a54135a0b9f03898307413b2065d0820812640df604a90818805d404220f3b0861807fc03fa0cbd0386807d403e60ed103b8837a402820501038581b1c0eaa0c9102b9846cc1a820dbf0829405b6001e06cd03cb800ec006e04a5038081e44002206e5004e8129c0dbe07b5024c81bec066204a9034a819cc20b20671036981a4c135a0b9f03898307413b2065d0818805b41c86080f0819839b41f720bfd08f78406202db000f036681e5c00760037025281c040f2204a7036f81ed4093206fb0254819c40ce606d3034981a54135a0b9f03898307413b2065d0818806a402da01a500be805d404220f3b0861807fc03fa0f07065e807cc0efe0ed103b8837a41e5e070b0363840cc0ae60d4107a48414a02fb04a902528129c093206fb000781b34006e003b00d4805b4034a0701036f81ed40f220671033981b4c0d26069504d682e7c0e260c1d04ec8197420820fc703cb800440dca087507dc831a402ca103307c28056c101e019d051d81c2c099e093d027483114040a107708d4805f2034b070103c881b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec819740e1a01f105e380964034901a9838081e440dbe07b50338819cc0da60693034a826b4173e0713060e827640cba122b028081c3403e210c300d2c048c1b4e0205010880ab41f7206c708198203c0345016d825281c04094e06df03da8003c0d9a0791001d812640df60671033981b4c0d26069504d682e7c0e260c1d04ec8197420820fc703cb800440dca0037043a812a42062016d027481c2c0212124f0386806741f0a0fb903a5805d404220141079d832f42395016d825281c04094e06df03da8003c0d9a0791001d812640df60671033981b4c0d26069504d682e7c0e260c1d04ec8197420820fc7000881b94006e08750254805b40e160109092781c34033a0f85071d83ee409860b1880cec1b3402120797038081e440dbe07b50338819cc0da60693034a826b4173e0713060e827640cba10410818840841f26080f039e806741e36017d051d808141279019d808481e5c0f2201750108826a41e76012f00fe8066e0f060ed080bec203c0d9a0791036f81ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e8410403460f1b036383f9c147501778107824f202db04a503808129c0dbe07b5000781b340f22003b024c81bec0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e841041f8e0797000881b94006e08750198812a420b20c9108108203c02da070d08618048c041e02050108804b403460f1b091f842cc1e82027680b6c19cc0d2a0011037283244204204bf001b821d4001e06cd025281c04094e06df03da819c40da6069304d682e7c0e260c1d04ec81974208204a904d8815cc103e086300dc811940093016d07d8400ee002206e5001b821d4001e06cd025281c04094e06df03da819c40ce606d3034981a54135a0b9f03898307413b2065d0820812a4063a0315018480c840e0a070b03868324409d204bf04d8814041bf61021040f8218c10be0a830358811940d520a0707d8805b403710037825281c04001e06cd03c8800440dca009d025381b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420820499037d80cc4095206ed00f78054c006e06a903ce800ec0e0a0881002480c5406120321038581c34192204e906fd83e4c0d62073d03a982e141ea2122b002ec281c15050049825481294066204a7024c81bec013a000f001b81aa400760705036681e740dbe06ed00a981c040f2207b50338819cc0da60693034a826b4173e0713060e827640cba1041056d801240966005d03a98055e10b206b08024c003c094a0701036681e44006e06a90376812640df604a9056d8083c009210a1035b8129c0dbe07b50338819cc0da60693034a826b4173e0713060e827640cba104105588086c1fc607cd000881b94085e0217010a8054c03de009d0198841642086071703a68348c033a0a9703ea81b1c248a006781e78377a00bb04a90253812940e020011000781b7c093206fb03768054c006e06a9019880274007606cd03c882b6c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420820ab1037283f8c085e0049003380814041e070503ce841640e2a04b30390840cc0eaa075303a880174247e00eb0069803fe1da60356802ec1ac40d9a079d037681e440dca06d304d682e7c0e2609bf04de826e418320671032e819cc20620693034a804ac00ba0f8d0096844ec020e0b0b06b783a7c0e160c2d01d980ebc09d204bf04588412c12f10067836681e44041e10a1035b81c14140e06e5044081e740dda06df03da819c40ce606d3034981a54135a0b9f03898307413b2065d0820826fc137a09b9060c840c410c600530832804ac1f1a113b07c98041c0e1604b30274812fc1196075104bc82c2c185a08af082540126095204a501988129c093206fb004e8003c006e06a9001d81c140e0206df03da81bb40d9a07910338819cc0091) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x499037d80cc4095210590818803540fbe0f8504018324402b2074b041581c2c10c6069b00198048c03fe01fd00f983b441e760139065f4048e0d9a0791010780aa4247e113a806ac00dc02460501006a4048e0da6067107c981cf40ce606950810805b4140e000f036681e5c007600110372800dc10ea04a5038081e44094e06df03da81a4c135a) (ReplayFast.packedGroup 0 0xce0e260c1d04ec819742082))))
def a16 : List (Nat × Nat) := [(25,0x70207c03c41c00d906a834019a0c0057028814009904902381000780308140098049021010406002f0168088040012), (27,0x1f00d906a8338132078), (29,0x1f00d906a8264102078), (36,0x2520d5064031410806802c0140092008), (46,0x2000f107703b00e0069), (51,0xb705a8280132094044015c02e007), (106,0x1f00f106c835413208e04201e005e02d), (127,0x1f00b8050026412808804381e006c018), (171,0xf807882c40f002e), (182,0xf807883641aa09903c01a005e02d), (187,0x14107f837c19e08003081600a0020), (190,0x14907c03c41b20d504c81e005e02d), (205,0x1bb8afa0a203e81840ba04201f80e804400f), (206,0x3b01b80d0066831016204c), (210,0x3f81f00e0067832015809904001e00e206802c015c08202f), (212,0x1fe0fd07883b81d00dc068033418804c), (220,0x6002b010007d02080ec06002f016809004000c), (224,0x1f00a803c01c40d2049)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb000781b3400760123001981c14013a01a5007581a6c0d5200f5059b800440dca0875038081b7c0f6a069503398416401f2017d0363846cc2225017d838081b340f220b37079d81c2c097e070504d682e7c0e260671032e819cc20620693036981a5422fa0a0f06f4832f40d6e010b00ff814fc052a011985c4823fa01f30791010780a3c01f100eb804e803d40e160123000781b3400660b370382800ec002206e5001b821d4094a0701025381b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420820499037d812a4044a00eb00d283ee402ca016308198410c02b60721040780424034606c70069c00c401a60d0a8084c1e44040a028b007cc07fc1e0e0d5c804ec00440dca00f50385812fc00660705001b821d4013a04a503808129c0dbe07b50338819cc0da60693034a826b4173e0713060e827640cba10410198812a420b2080900f8813d40d360c8f02328089401d60fb0807ac048c001e06cd001982cdc0e0a003b000881b94006e0875004e812940e0204a7036f81ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e84104093206fb0198812a420b21031008481a6c044a02010354803e4040a021107dc803d402c60f1b08218203c0e420ab2807cc20240f2207b500fe805f412ca0119007c804bc02ea028f010dc31a4042f0f89023240806166e0791087280a3c052a0f3b00be4042603e201090354407c61ca60e370736404260e0a023f036680424166e070103c8826b4173e07130338819740ce61031034981b4c0d2a01db039e845e417fa036700f1805f400c60f29079d4078e166e020f010380a54025e0d4304a24076e047e0109059b81e4408aa017d01078081c052a0fe480bec07fc03fa01e3065e4048e001e06cd001982cdc0e0a003b001b812940e020791000881b94013a04a7036f81ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e84104093206fb0254841640d62012300ed81d1c103e08030404840841f2606a90084808fc02fa01e1034d80dcc1ad20e9f0097804dc1f7e0075011383b1203c3022507154076e0e0a0875038081b340f2206df03da81a540ce6105905e6809d410aa06a9034d8089421ca0e1f01488034c24b206c68091c1ac4001e06cd001982cdc0e0a003b000881b94006e0875025281c040f2204a7036f81ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e84104093206fb025481c2c097e0123040f8215410a6069b03548089401d60fb9092c831a4208606c7023284314038b028b05c4403ae094e06df001981c14044a000f036682cdc007600110372800dc10ea04a5038081e44013a07b5024c81bec066204a9034a819cc20b209ad05cf81c4c0ce2065d081881a4c0da60291080c82e24247e00d300758323c0d8e01bd88d980d5a0247003703588204c001e06cd001982cdc0e0a003b000881b9410ea009d025281c04094e06df03da812640df604a9034a819cc20b2082b040182024204206a900de8048c066a01c5086181c3403930413068f407160e0206cd03c881b7c0f6a0671033981b4c0d26069504d682e7c0e260c1d04ec8197420821059010280844038a0225092c83c6c0d8e11f30739407160422020f034a819cc20b2069b001c84992037b08090354819cc0d2a080308108204c0d9a0b370382821d40e02079103da8091408b2017d0043807fc041e029501408089c044a069b001c8418202fb070503808144c0a1a02850386805b6052a10c28091c19cc0d2a0011037280274006e087503588204c20b2082b040184084101209630385812fc001e06cd001982cdc0e0a003b025281c040f2204a7036f81ed40ce206d30349826b4173e0713060e827640cba1041024c81bec09520123047f846a402da0513028681c342186020f014a8283c0506119503638089c132d016d8409821d40f6a016d02248021c12f201ff0217808441fba016700ad82a4202db101f068b82cd2024704bf04098121c12f2044902258407c1902050b075d400ce007600110372800dc10ea04a503808003c0d9a0791004e8129c0dbe07b50338819cc0da60693034a826b4173e0713060e827640cba1041024c81bec066204a9082c826fc137a09b9060c840c4024606a9001981e740d620813079c8141410b2074704018201c2042017d0385813a4097e01bd010780bf413f2016d007b80404020e010b035b832f40a7e055b02ae815cc038a01c7080f8112411160b0b03a8811d2038f0873043880ec2038b070d035881bec135a0b9f0389819c40cba0673081881a4c0da6069503b980cd4185a02db090781b1c06fa03cf02088499a037b070b027481ac410b205050409821d40e02079103398430c15b601ff03868064c03ea05730224828ec118607f505938407a02fb06b1042c81414102606cd03ce821d40e02079104d682e7c0e260671032e819cc20620693034a8042402da020f086182b6c03fe01fd03868064c03da01f500f98078c08920a3b082f81fd4164d016d835881b34141e012f036383a7c01ab037d057e400ce0d2a0673082c812a4094a033103808129c0dbe07b5004e80044001e0037001d8048c0d5206e500198204c1e720803006a4048e0dca0875038081b340f220e4302778203c1cda042d064882af41e560e3b038581a6c0d6e04c30474847620067000f036681e5c007600110372800dc10ea04a5038081e44013a04a7036f81ed40ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e84104093206fb0198812a420b2103100b68281c02fa0033040c81d54101e08110819839b402b20bfd064882fdc02ce070b00848493c0e1a050105fd8048c041e0217014a827e41e76113b03a0848fc197a037908668491c13d501238084832440f2e07910818807fc03fa01ed00f9825941da201e3082f838ec0eea0063079d8460c09de013701fe80dbc12890033800781b340f2e003b000881b94006e0875025281c040f22009d025381b7c0f6a0671033981b4c0d26069504d682e7c0065) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc1d04ec81974011a1033073683ee418fa0e3a8046c02740d520123000781b3400660b370382800ec094a070103c88129c0dbe07b50338819cc0da60693034a826b4173e0713060e827640cba1041024c81bec09521031038b8410c0e7a00f9078d805d40422029104d483cec0506074f0046836a4025d00f9801b8203c0fbe04a902528129c0932) (ReplayFast.packedGroup 1 0xf9879d832f2011b00110372803d40e1604bf000781b3400660b370382800ec006e0875025281c04094e06df03da812640df60671033981b4c0d26069504d682e7c0e26))))
def a17 : List (Nat × Nat) := [(25,0x1f00f106c8354132078), (70,0x1f00d906a82640f0068), (78,0x1f00d906a82b4132078), (105,0x128034010406e03001780a4048005), (106,0x3c419e0be05b82bc10e02e), (117,0x1f00d906a82640f0029), (122,0x1f00d906a82640fa078), (124,0x6ee2be85001800a204001840be057021010406002f016808804001c), (132,0x9483fc1e00e0068033c18c08e04001c40d006102c0140082030), (140,0xb803f41f00f407803801b80cd06002f010007c03881a00a0030), (145,0x1f00d906a82640f002e), (182,0xb883800fe06102c015c0a0041), (222,0xb805b828814009904a0220108018), (226,0x12907e83b419a08003881a00a0030), (227,0x3ec1dc0bb05802bc11c02e), (228,0x1fe0cf057828013e096), (237,0x37715f41e00e006002b014408003e81c40c205802b814008404101780b404400c), (240,0x7802b010007d038814009204101680a4018005), (241,0x2c20f006002b0100071036014008203c01780b4048020), (256,0x1bb8afa0f0070030014408003e81c40d006102c015c0a004202080bc05a022), (267,0x17006e034019a0c405682301000710340140098041), (269,0x1700a403701aa0d006682b411808003881a00b00500260124082008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x713060e8272c1cd200b2804dc1b140e0a066d032d819bc206206d1034781a4415ea0713060e8272c1cd20915004d80284061e07070059c439c015f0ced036e402860cda065b0337840c40da2068f034882bd40e260c1d04e580284094a0bd3042781c141cd2105900718245413b21035005780b2c026e00bf067681c1c053602c1015281be406720f55085180f7421f600b305c0402fe0e0a0e69034881b74110610e7038380a6c1f6e02c1077280a94017b1139037c402860e0a066d032d819bc206206d1034781a4415ea0713060e8272c1cd20915010380b2c11b206ff03c8802840dba10e70383824941f6e06e30772833da014306ff03c881c1411b2070903368196c0cde1031036881a3c0d220af503898307413960e69082c8038c122a09d9081a805bc040e02cb0820833b419d20707049280a6c1f6e06e3016083b94045202a5015381be40672049906248416c1de60aff05898468402ce03dd059b83932013706c50382819b40cb6066f081881b440d1e0691057a81c4c183a09cb07348416401c609150103803240596013701828047c05460bd1015f80a6c1dca0707087381b740452009b037f8463c23260791037c81bac0672080f021e8467c186a0a090357802fc0f2e090a804dc1b140d22066f03368196c206206d1034782bd40e260c1d04e584164122a00c904278026c094a03dd0430830ec06a61213037c4027e06120791008f803340259009b83368196c0cde1031036881a3c0d220af50389830741396084f036281b2c026e0159038381a64205609d90252812ec01360305018480c2c0e0a0a87066683bec07be06e3041481b7412a203510508841041cb61035048a80cb41a36073f07b98278a0137066d032d819bc206206d1034781a4415ea0713060e8272c094a084f036281b2c026e01590383803342056011f059b8351c025a094308af81d740ebe0791008081ddc0d4e009b01ef83e5c16fe015b01a98254410f20a4f02b4836e41229009b836280334023e00c9016581c1405460e6905e8802840136009f005f802f40e520c9e80adc474c1f39009f848a8196c0cda066f036881a3c0d220af503898307413b21035016581c1421ce0e69036e82f44203a009f04f140566023e0ed8809cc1d2c0e9a06af06b281baa025f09cb082c828aa02170c7104e54041e079a107a807ac2314139500eb8400835b2013b009d03578348404d20708804ec144c0a2206eb013381c220133057707654023603aa078f03da8020e218e0a93002bc295400ad007b82a480ac40e1900758003800140915006383db8095c04320282801cc15ec21e60033883f81342005706c70008c1a542499000f834a819cc20b20671036981a4c135a0b9f03898307413b2065d081881264095204a501988129c0df60701036f841040f6a001103728003c0d9a0791001b821d400760033038282cdc024600f5004e81aa401d6069b004680874044e0159038b8410c0e7a002b00ff8018c03e6017500b7826a41e76003906d4801b20057009d0354819c40ce606d3034981a54135a0b9f03898307413b2065d082c812a4094a03310253812640df60011000781b94006e0875001d800cc024600f5007581a6c0e0a06df00468087402b20717082181cf4044e070b025f81b34166e070103c881ed42082020f010380a5413f20039003680404021606b7029f823fc077e04f70015846d40509006d8354819c40ce606d3034981a54135a0b9f03898307413b2065d038b8410c0e7a069b03668283c025e06c7004180ddc228a007a8031c003c0d9a0033059b800ec0ce20673036981a4c0d2a09ad05cf81c4c183a09d9032e8129c0dbe10410091812a4094a070103c8812640df607b5004e81aa420b20331000881b94006e0875007a803ac0d36070500468087402b20717082181cf41862022708188430c03fe070d00fa801d4197a0063007b83cec026e007b038e81c8400d9007580be812940e020499037d8129c0dbe07b5000781b340f22003b0254807fc03ea10c30386807f400660b370338819cc0da60693034a826b4173e0713060e827640cba10410091802740d5210590198800440dca0037043a803d401d6069b038280234043a0159038b8410c0e7a0c31011381c2c020e077d003681c84013204f7003a804dc051a009587fa804ba00db0671033981b4c0d26069504d682e7c0e260c1d04ec819740e2e1043039e8203c0fbe069b036682cdc0e0a06df08208416402ce015b06b084744147606c701308046c141e013901478276c190a02850015801b40d6e009501ed8363a013306d3034a81dac0ce2065d0339840c40d26077107618305c136e09bb025281c04094e06df03da8003c0d9a0791001d812a403fa077d004e81aa4020e0f0f024c81bec03fe01f500f68430c0e1a0033059b826b4173e0713060e8276420820123082c80cc4002206e5001b821d401ea00eb034d81c14011a021d00ac81c5c2086073d06188203c044e02190385812fc1386042f03908119412f2081f02248112c1a0e09c5036382704141e0137009d831cc01320a3b02838320413aa09d3024682744112209d70054c06ac1cdd0099811381a6c0d2a0673082c8341c0d8e07df010c826b408a207f7021f848fc07b6039504e981adc1cf200a904488026413ad017d824c81bec094a0701025381b7c0f6a000f036681e44007604a900ff807cc013a06a90338819cc0da60693034a826b4173e0713060e827640cba10590198800440dca0037043a800cc024600f5007581a6c0e0a008d010e805640e2e1043039e8089c0e1604bf059b84104206209fd04d2827ec1e760cbd06d4837a4025e06c706a2835841a0e024500ad8207c18ce016680acc1aa40dca070b025f81b34166e0705038081e440dbe07b50338819cc0da60693034a826b4173e0713060e827640cba10410818840cc1cda071500ac81d2c17fa042d083280d9c1c7606b7027b8040403c601ff00fe807b401f2016700d783a1403d601e903a08269a01f3079100ba8050401f1) (ReplayFast.packedGroup 2 0x713060e8272c1cd200e3048a82764206a02cb00da81b14013606f3000280a7417a20709005081c1c061e0fb7016083b94054a02a7037c802fc028a01b3074583d3c03ce06ff03718213c0936087f085e402fe0df2070507348038c040e02cb036e802fc19e20d67037f81da4016707910624402860e0a066d032d819bc206206d1034781a4415ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x23072f840d20193066d033781b440d1e0691057a81c4c183a09d9032d84104086e0b13021e8059c017f07ad03754026e0e0a066d032d819bc206206d1034781a4415ea) (ReplayFast.packedGroup 0 0x66c058c0de60ac7072d4008e0042))))
def a18 : List (Nat × Nat) := [(7,0xf806c8354132078), (8,0x7c039017c0b805b82c014c09604701e006c02e), (17,0x56806a82b413204501a80a404a00a), (21,0x3e01c80be05c02c014c09604701e006c02e), (25,0x10007e83d01d80e106e03601a00a004f027012407c), (28,0xfd07a03c41d80e106e03601ae0d0050027012407c), (43,0x5402600d005801c00c00520240100064028008), (49,0xb803c010007f038819c092030), (54,0x14009603e01d00c005c02b011008704001e007803001780a004000f), (58,0x7a03701b00d506200d402a005), (61,0x1f00f706b81e00ee037), (65,0x5201900a804c01a00b005002480e00600290100064010005), (70,0x14806402a013006803081240700300148064010005), (74,0x2e01400780300100071036014008203c01800bc04000f), (76,0x7f83e41e80e807083601ae078), (77,0x25a0f807802d8152084038010406a018), (78,0x7803bc0e006f), (79,0xa003000fe06102080dc06a030), (80,0x7e83e01e008703f01c006a018), (84,0x1e40da06b034c0e6057), (87,0x1fa0f807803200fc079038016006a018), (89,0x16007f837c1ae08003081600a0041), (94,0x1e00e807083401920a204381c00ac048), (95,0xf006701c00a2049), (100,0x148078035c18e0870380160092044), (102,0x5201e00cc06402b415209904401c00d005802a0140092008), (117,0x34015e0ad0500238110085), (122,0x2c915f41b00b70500250110018), (124,0xddc57d0a48300144080030817c0ae050021010406002f016808801c008), (131,0x2000da06082dc16a0b00500278138092), (133,0x1648afa0d506082dc10e018), (151,0xb2457d06c035416e0a2050024810a018), (156,0x7f83c016e0b005481c001e007), (172,0x50018007f03e810406e035)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6dd0023820e4106a066d033781b440d1e0691057a81c4c183a09d9032d840fc20b2103104268218407ba0a1700d68289c15f206c5081984084067a00db001a80c94064607eb019381bcc0d6a0a1d014e81bac20920051084f82364171a0419020d81c1c1ffe03f107c58006c21e200cb0056802ec05760b708028c1bfc0d22066f082c81b74035a084d01ee8289c204207eb050e81bac0f5e0325037980c8c0d6a029d0193819b40da2068f057a81c4c183a09d9032d840cc142e06c5001a8036c20620af9019e839a4207e00f304ab82c5c00a20b9106978291c0dc609eb04f9807741e1e00a504908025c198100f3837f81ebc0d6a029d006d81a440cde1021033681b440d1e0af503898307413b2065b081982184109a06dd0734840fc20b21031016680b5c1c6a0f0f05238111c10fa06e300ee84544176e0921038483304154612168073c39a4008e069103378416402b600f30379805840d6a00e7048a80ce403d6084d00f6c0f7406a501eb87348056c19d20229037f819b40cde06d1034781a4415ea0713060e827640cb6103f082c81b2c0f2207a100f381c1c19da10e706d081b141e7e0b03078d81bac0422119280f3c1e84117602cf078a4039e008e0e6900ad803cc0de60161035a81a440cde1059019283c740d8a01ad0073846c40dc501ad842683f3201cf00e7011481bfc0d96079103d08358c19da070700d1c2d8c117501618674808a40dfe0e690336819bc0da2068f034882bd40e260c1d04ec8196c207e1059077a80f6c06520ef305bd81b2c234a033903d0803b42042106501af81b8c239a0175010882b5c1f1a012b05db807fc0f0a0dee8079c39a402b60ce9011481bfc0eee066d033781b440d1e0691057a81c4c183a09d9032d840fc20b21031007981b2c0f2200ed087b81c1c02c206b500be80af403460175010782edc035a01dd00b181b8c21ce0e0d08104068e045206cb007681ad41cd206ff087b81c1c19d2017d049681e840f22066d033781b440d1e0691057a81c4c183a09d9032d840fc025603fb06f8840d4122a014508738058c02e3021100b8405f60d9600ed037f80b3c05ae01718787807a202c300ed03d0808a412ae0ced01678047e24aa012a8079c39a402b60229037f8011c1072066d033781b440d1e0691057a81c4c183a09d9032d840fc20b2084d01ee8285c19320353036280cf4067200db081984084006a0325019184844064e06b5014e8255c02fa02d501648399c238e06eb035382d240d5e0ca300b083a2c0366070700ee842dc0dc500478336819bc0da2068f034882bd40e260c1d04ec8196c207e105902508128c0936049d024c80d040e0a06ff036e81bcc04520ce9008f8056c008e004f0073803b401e606b503658213410c2035706ff80cac206a014507d183d0c13ca06a7039f82e2c06b2008f863281b8a008f04a102518126c093a06dd008f8056c19d207050114812640de606ff01a081ddc0cda066f036881a3c0d220af503898307413b2065b081f8416402fa06b500d181c1c03ce1035048a805141f460175016880844057e092d0787807a407da01eb01eb80fb410c2084d00b88084405a20915032d819b40cde06d1034781a4415ea0713060e82764206a06ff0382840fc20b20d95050d823bc1ffe07090755836ac0d8a0ad3058181abc1c2606eb03a98099416ce008f03ae8011c13c901eb838381bfc0e0a0839041a819bc0f220bb70493841bc0e120b6707e181bac160606c480f4c1bfc15ea071303368196c0cde1031034781b440d2206cb03c881e8415ae0f8d0673807fa03cf06dd0674808a40dfe066d033781b440d1e0691057a81c4c183a09d9032d840fc20b20dff03b282074109a0e15036583c940f42016300ba8084415ae0f8d07878404403fd01a3836e81bfc0e0a06910337841640cda06d1034782bd40e260c1d04ec8196c220610f7081a81b2c109a0dfe80bec1b7402b60ce90382808a40dfe07770336819bc0da2068f034882bd40e260c1d04ec8196c207e103104ab80b9c059202d1016b8059402c6096107d183c3c028e06e30821840d40e2e109d03968200c229e06eb08e38326c151e06a70383813e41502093103c4845a202b706ff03828236406060b8d036581c240e0e084d043080f7411de0ced01f681ad2023f049b024e81b7419d204a10382808a4093206f3025181ddc0cda066f036881a3c0d220af503898307413b2065b081f80d2401e2034d01a78047c02fa05df046c82e340d9607070430823bc02b60bc502e980fc407da06c5035783e2c0d6a001b074a80a74015a0a4280bec1bfc0f1e0705007881b7419d202290336819bc0da2068f034882bd40e260c1d04ec8196c207e017d016380b4402ca016307d18461c2086001983958006202fb0705037f81b7419d20229009b81c1c01e2066d033781b440d1e0691057a81c4c183a09d9032d840fc146602bd035a8177413120f8b03cd805f41e1e0fa707d0806c4035a016300ba8068c036b103500d2c00741e8501a380d181ad202fb06dd0336819bc0da2068f034882bd40e260c1d04ec8196c207e105900da4047e069e04a10382803c40692049b024e81b7419d20229024c81bcc0dfe04a303bb819b40cde06d1034781a4415ea0713060e827640cb6103f082c81c24023e01370383805f416ea02bd06d581ad40bba06c504c483e2c0f3601a500dac08140422016304b083e8c0bae06e300d7c40d40357080308c5406960d6a06ff03c781b7419d206910337841641e1e0b6707d383e840dd601ad05818058c2042017500d1c0d7c14be101280bec1bfc0f1e06dd0674819b40cde06d1034781a4415ea0713060e827640cb6103f016880b5c02c6096107d182d9c0bae06e3081a81bac02df0803064e404de0f1e013680b3c10040b01015b837f81e3c0baa070501ee82184109a08ef054e810040bbe0707009bc2a0405ae0a308096c10d414e1011f83848177c1cc20303037f8126c14a10101824c811fc092d00cd8348819bc20b206e3072c825840199) (ReplayFast.packedGroup 2 0x9d9032d840fc014a0ea304ab8079c059e017d03838264c197210ad0056c13d40d4d00a583ef81bfc0d96031b03c881b741cd2083903bb820d40d22066f082c82bd40e26066d032d840c40d1e06d105a5834bc1bce06eb03718412403ba0c4705db81a9c041e09f9042d80d6c15ae0f8d03a18457c1a5206c5009080f4c0d5e037108174025e01ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa50379811fc064a0429052b8123c1c2e0b9507c580a7c0dc60f310383402960d9600ed03d081bfc06360791036e839a40eee066d033781b440d1e0691057a81c4c183a) (ReplayFast.packedGroup 0 0x2960e26))))
def a19 : List (Nat × Nat) := [(12,0x11802c011c07002000c8050010007), (35,0x78036c1b20d705482640e0029), (40,0x3e01e00e006c035c1820a904c82000f207002400a403000e), (71,0xfd07803041600ad05201c009802c), (75,0x7c03c01c00db06b830415209903c81c0052018), (82,0xe040f807803801b60d806b83241800a904c822010a08003c81c00c2058024010406a029), (86,0x1fa0f007683340e002c), (102,0xa403c01980c805682a41320700340160092008), (115,0x7c03c01c00db06b82a41320790380124052018), (128,0x7b036c1ae0d5063026412c056), (143,0x1bb8afa140060028810007f02d010808203801a80c0044020), (150,0x7b036c1b00d7067832412c056), (155,0x3e01c008003e81e40d006102a8140052019), (176,0x1e00e006c035c1aa0b505482641000790380124052018), (179,0x8083f81f00f0070030417a080), (183,0x3f41b60cf066831010a04c), (184,0x5242800f0070030010007903801840b405802a8140070029), (209,0x7c038010007d03c81a00c205802680d4052020), (210,0x32010806802c01540a004901680a4028005), (213,0x9403341880b504c822010a06801c00c0052008), (214,0x35c1820a904c8250110018), (215,0xad0128066831016a09904401a00700300148028010004), (218,0x2b4032010806802c01540a004901680a402800a), (243,0x3e018008003e81e40d005802080d4052020), (244,0x2c0140078038018008003c81c00b405802800e005201c), (246,0x6c03041520a004c8258110018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f50095c0004000e0e7e8053c08ac1d4606dc800fc1b8c0d960b37035a8040c01c6030f014d839a419860915057481b4415ea0713034881a3c183a066f03368196c2062001f0390834541cb6014d07ea8028c0dba108f037980b341106044103fa82ebc1d46054d015e4007e198606e3039f81b2c0d6a00e307128040c061e029b073482454109e0ae9055c838a4004e002d034c81a9c10b6001f0099804ec059e00a7009581fcc06ee06c5009a8429411ba0391080a808c4016f00b70162404d6122a0377036281fdc0fe606b503658038c061e029b015e80b0421d20ee5015280a9c0e120121037c8132c1809012b834c82c7c166202bc800fc1a640dc606cb059b8040c01c6030f073482ba40cde066d032d840c415ea0713034781b440d220f1504a181d640ec6078703c683a7c171e0a5d058f82cc40d8a0fb7071782c4402361161016981c240d5e0e23000f404861986073f036581ad401c60e25059b8040c061e029b048a81bcc000a01e508538468c1c52002d00db81a641286085b05c780e52023b09cb03c680004134501058574838b40d3100f3829383b5417f20aa48076c0f4c237500e7811080336047a06d48044c125400bf08b7073740116045a04db036e400761f16079b08b34006e19d20229037f839a40cda066f036881a3c0d220af503898307413b2065b081f81b2c01da001b010280844008a001d00b1843ac02c9001d811481b2c01da066d033781b440d1e0691057a81c4c183a09d9032d840fc0f420205002c82ea4063607910107804ac15ae0211073484164003a10330810830240e5a072508bb81abc180209f900a881d1c00e20a5b08c581a9c0de606b50429804fc23b2010503718241c0e0d001d836583a7c0422020f007681e8404520e690336819bc0da2068f034882bd40e260c1d04ec8196c207e1059038b835bc2086001d039081c640d4e016904fc8057c0eaa0089073982eb40d5e0ca7019b81be40d8a0153070182ca2008b06ff036580c6c01da079103d08006c041e012b010880b5c19d202290734801140c1e05ff015e8183400be0915087381c1c1e2a0299089d81ad40de606a701ed802ee0652098a802fc1b2c01da02290734819b40cde06d1034781a4415ea0713060e827640cb6103f002f8264c12ae06a7066d81bca00bf0df1035a401160dfe06cb018d803b40f2207a1000d8083c025602110102833a404520e690336819bc0da2068f034882bd40e260c1d04ec8196c207e105900b180594008a1033081081c9c0e5a0f2504fc8017c0e8e007108c581a9c0d6a00cd08ec804141f0207068022c19b40cde06d1034781a4415ea0713060e827640cb6103f01148006c04220e6906748058c0d9607a1007681bfc041e0ad7074f8081406360791082c81c5c0fbe1043005d81c84066e0339068581b140df20045070183f1c0d5e0709000fc36040dd5001b8365803b40f4206ff018d81e4419d202290734819b40cde06d1034781a4415ea0713060e827640cb6103f082c807fc01ce013500ba80b3c00361035048a81c5401e6011d00b1805941e8a0721038d8396c1a1609a501bd81d5403320e7305d681bac066e06f9043a83d2c0d8a09ab08c88007a023b06ff0734833a4176e1099007680c6c0f22022903078439c057a0707080480a6c124a04a7035a844fc0dc500f3832d819b40cde06d1034781a4415ea0713060e8276400361035038a8245402ea0135037f80c6c1cd207910674807fc01da07a10114840fc20b20ba9002c81c840e320d6f00b1805a4134a015f00cc81d541ce606eb05d680cdc10ee0f4b037c81b1413560b59000fc1c2423a206ae800dc05d4026a06ff0734833a4176e1099007681e840f2202290336819bc0da2068f034882bd40e260c1d04ec8196c207e1059064f8006c00b21177039681c9423120c0104d28465c02a2074700c280c940646100f0371840240d6a04f504c083e2a00370c9f0167805d4026a0e69067481bfc176e00ed03d081e440452066d033781b440d1e0691057a81c4c183a09d9032d840fc20b21031000d81b8c03ba06f3066d83e2c0e8a09a5039281c9c00be11c708c48007c0d6a05d901ed84632003706ff0734833a4176e1099018d81e440452069103378416401e60f5900ee81c1c0036060f07068255c0d69001b84018327c01da07a10114839a40cda066f036881a3c0d220af503898307413b2065b081f8416402c60165084e8051c0e5a06eb08c58017c10ea06b5000d802b408c900f384018327c01da031b0114839a40cda066f036881a3c0d220af503898307413b2065b081f841640de60325066d836d420ca0f8b035a8471c0e5a11890253832dc0c1e10a907074039e0d9606ff05db80c6c0f2201ff03dd803b40f42012b03c0807a2017706cb03c8824540cb6066d033781b440d1e0691057a81c4c183a09d9081a8083c04220ad707a28058c171e071b0052c39cc012f075504fc40086122a0339032d819b40cde06d1034781a4415ea0713060e82764206a0ce9011481bfc1cd2103f082c81ddc008e003501ef8183c06aa035303b2821340d96031b0076800840d6a0161037983e8c02ea01708010c1b2c01da07a1037f80c6c0b9e060f03bb820d40cb6066d033781b440d1e0691057a81c4c183a09d9081a833a40452103f02fe800841a260e11030b81c1c0a6e0a2300a583ec413ca0175010881cec03d10035837f839a4008e083903bb820d40cda066f036881a3c0d220af503898307413b2065b081f84164206200e7036e8025c0d960791018d81e8401da00a5035a80f6c01761033081080c8c06be0e0d070380d54231a06e3085681b14067a06f300ee800d4176e0e09010781c2415ae0f8d07cd804740d5e0c2d077c81d0c0197104904fc402ee1baa08170413837e41af900a5804b81b2c0f4206ff018d81e4401ce06dd0734820d41076066f00528245421ce0db3038381b141e2a10e9014d80b3c0e120b5508b7815241b1500a5837f81b2c063606dd07348011c0d22066f082c82bd40149) (ReplayFast.packedGroup 2 0x13b055c805140de604a5063d839740d8a01590384400b6198609150348819bc20560027001681a9c10b60809009ac2a2c072901338053839a419860ae9035a81b8c02660e590635804d4094a06f300908001403ca0ce10353404d6109e0cc3048a82ba40d6a001f00008001c14ba0b09058d404ce19860915057481ad40dba04ab04418110c003e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2cf07e583c540277079105994028e198606b5036582cdc01c60fd500818213c053609150336819bc0da20af5038981a440d1e0c1d04ec8196c20820e11005181d740f22) (ReplayFast.packedGroup 0 0x4fe0d8a02a501ef80b0421d2))))
def a20 : List (Nat × Nat) := [(13,0x78038018009903c81c0092029), (14,0x1bb82580ac03e813406a029), (15,0x7803841b00cc06002d013208403e81e40e0014), (16,0x7803801b60d705482641080790380124052018), (22,0x3c01d00d006682a414008403800d4050025), (26,0x3e01e00e006d835c15209903c81c0052018), (34,0x1f20f007481c00d2029), (47,0xf706d03581a6052), (68,0xf706d034c12e052), (75,0x58411e0500180080018008), (81,0x1e00e106683001680a904c82100fa0790380124048014), (82,0x58418c0a604b022010e0500180080018008), (83,0xf007481e40e0069), (91,0x2f008003c81d00d005801c00dc066017), (93,0xf406a82f01700b505682a4132034), (101,0x6ee0b0828813c09c04902180a004f02100c00440200090030014008), (102,0x1980c803e81c40da048), (115,0x33019007d03c81c40da069), (118,0x1d00e106c02dc1600a90510264108028), (121,0x10007883a01a00cc05801f40e006d), (130,0x3c01d00b505682640e0028), (142,0x5922be830013008002c010407803801a80c0010005), (144,0x1e00e806a03001680ad04402100fa079038016009a044), (149,0x38419209904b00d402a005), (153,0x1e00e1066030016809904201f40f207703801a4088008), (154,0x1d00d005802a41480a0046022010e028), (157,0x7e03e01e00e106e03601a00c00500200082021), (159,0xf007083701b00d006002e416c0a9050026410007d03c81d00e005802b812408203801a80c002a005)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51504568089c05720d97035f81bdc2212067f0373804a4168d022784328281c0afa11ad03f280f5c117a02230830809cc1d0e05150458822b411020221074b81fe41b9a022b078581114084e08df03f8834cc06c6090d047a8470c1b3a04e903ef80fb404620643031c83c8c12b6056307788131c0772082b01138233c2051023184328281c0afa11ad0457822b4084e041907ef82074045e04c7022f8089a045f088102748157c0c9e04668116c1b3c0cd6068d056f81b0c0de20681035281cf400060733006e82c520457049f0114c3de41be9022787ff809e404e60227033c81a040d0a097d033e4089e04f2027b0112807f421b206cf033581a3415be06c306f981c0c0e7a0003039983dba044b0fff013c809cc04fa02d70104808942006096d05cc82f640d790225835582f640d65021f83ef81aa422f20701034181ac41ece06ed038681cf40e660fce810ec0fb40772086d02b38083e096e1028802ac014c110a07f903f28219407ae08bd013d8281c0afa03ed046f840bc14fe060701118015406b2036108a38106419160fdf03b28212c107e11c500f78083c0a720533061581aa422f206f5038081a0c1866073d0001843bc0a5e0ecf000a813ec0d620219860581bb2041f061f02fd8158c07820daf0619822e415ee10f904ac81864095d01ef82e6839c200a7088503fc81f9410ca03d7045e809e404f60a0702be80fb4210608eb029f833fc1d2e07f7021d8181c0c3e0223002a8014c205e1147020c8322c1fbe0b61037d80d840e02084b041f81a0c0dda11c505428444403de05630363808540122051707b44074e140e022301108081c1f0e03d7013d809cc045e057d043280fb4204208d50469820b4105e099b03fe828241cea01d3029f80f040c561147020c8322c1fbe091103b28235c1ffe040b033a8367c05460b4703348401c0ccd01d381eb8088c04420a0707c38234c0ffa090d047a8266c110a10210419820bc105a020702be8219407da0903010782bdc21f2095f00e98245c183608130282846b40a5e0eb9026f83774234e0c2b042680f040c5a04ae8107c15f410ca03ed068e836bc235a0ecf01d6830ac1fbe062b01e04081e1f0e03d702be82194111e0947046982214133607fd04558229411d6044508d683472040b0f77034b407fe1f0e09470810407d61d5209230496407ce10ca064104704075e110204e902be8219407da06550321810641fbe081d0425820fc08ce107108138414c1112044f029e814cc18560c250591814ba036703d701f6814cc0a7206c700f980ccc1ef2092d016b80b540d7e054300eb815f40aea06c5036481ee421260f5b03c781b040cf20323019582354029a01b280ebc0f5c07da0533029c81b1c03e6092d016b8218403ae007305db81d94083101f3843081a2c0afe0317018d80c0c0d8a041903648209c1ca900738476824b200e3007100398261203e30f270799407ae13020b7104318010c205d00e9807480f7c13010017886883a320017000b009f8005a00ff071706b7801fc160101e9834e8217c1bb6069c80f2c1ccc0e5e01dd887683e4203af07b303da81ee40d7606b906f581b12036f081f0403806c620460aac80ccc1b14044a08c080b5c1cd42372016b00464053e0e6a0aae80a6c3dec028a014d00a781ae419f60185843e81aea02fb0e31024b405d60dda070d00b8c34340df5016983778439c1225016183ba81dbc14020555016e4057e0dfa10e7048b4057617c20e2c80adc1dd40fb207d70500403de01ee0d088077c1e4401de01d707be82b5a02a7081103ef80cfc1ab20f6d0504405460cc20663035081a1c0cb2068908218018413b2083103b981c3c17fe09cd03b681dac029709c700a3c43041365006187c180182027f074d039781c5c0016015d04f3404ce0e5e0017055b80036001a03c88035c01ac024308b3008dc21cc1d6101118406815d407da040b067e815b40ab6050902798236a00d307c9003483ac200c30661033181964206a0f8f04ec820d423550059807881ce400b2093700308040e036200148071c1a7c0f1a099c8051c03742291004f835183ebc0d49002d802783dca003f087f025c8213c094a04d105e082ba40cde069104308007c101208fd076d848f4151607ef02f58176c21b610b901cb84374111203a302334007e10c2087f025c8213c094a04d105e081c5c21ae07df0574819bc003e080d01b9847d4005a05f302ed8436c22f60397020d843740652103901dd8026e110e04908016c218415d2087f000f8203423ea084f000380dcc0d4e04b902528134417820717086b81f7c0da20af5038981a440d1e0c1d0337819b40cb6103105bd82be406a206b508bd80cd4005a0611030a8481421ba08870444804441342061d004d8124c0ab20978804dc11840912107e800fc218410fe04b904278129409a20717086b82ba40da20af5038981a440d1e0c1d0337819b40cb61031000f82dec18f60af9035a80cd4005a1205048f8106c09920f94800fc2184178207df02ed8007c06ee114b08bd400b610c20bc103ef821fc109e10db0302835cc22f500278127813dc0e0d001f85e08176c10fe04b904278129409a207df04a480f7421b6091f020d843741ffe0843020b81324205a1087012f842e2000f0855051a40016061a031105e040006198606b50348819bc18d6102b0114819b40da20af5038981a3c183a09d9032d84104212200a7036582cdc01c6000503718396c02660001037980484214e00270353400060dc606b503658040c01c6030f059b8213c05360cc3048a81a440cde102b084881b4415ea07130347830740cda065b081881294003e0f9f038e80004000e10a301e980f7c1612033503f781fcc0d8a02c108748026c0df20d37016780b440e12115904a18457c2036011b03bb836dc0d5d0005835a81b2c01c6030f059b8213c05360cc3048a81a440cde102b084881b4415ea07130347830740cda065b0818821fc005a0fd5005180014000e06f305848129418f604b9037c804fc1f3d) (ReplayFast.packedGroup 3 0x4e902be8219407da0223011083c2c121a0e87074b811140466081d0425808d4096e1029011d808fc10a212610094408fe0a6603b702b1818bc047b03c102e8839c20477053903298158a046b04e902b3808bc115e0c2a8119c1fe40fca07e701eb8220409d2057d043280fb40465012981eb82194117a07e50503815f4235a07f90111824341d0e02310110822041e1604450830813a404e603ed028a804a4115a07650119c106421160643022e8256a046304e902be80fb4184a0c1f02998158c0ace06430262812dc044f102707ef404a610ca03d7045e81f7c0fca022308e18281c0ff208f50440808841d2e0d3301b183c2c088a042706e6808ac045a0e87046f841840afa11ad013c809cc07da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81d011a812fc043a0539042881d940fca090d01188418411ea0ca10119809ec04f20129010f40876109607df03f2813a40afa03ed02b1818bc0c860fdf010e808f2046707f903ef81f940fce03d70274815f410ca03ed027e813ec1856056302b38190c0c3e04bf0262812dc0832090d0814808fc24c1012983fc81f7c0fca07e701eb814741102) (ReplayFast.packedGroup 0 0x94c0fb40afa086508d681f9c1d0e))))
def a21 : List (Nat × Nat) := [(0,0x3c01c20c005a026410807d03c81c00d2049), (2,0x3841aa0cd04c82040fa079), (3,0x34015e0a90500230110087), (5,0x13005802b813c0700260100064010007), (6,0xf605f02dc1640a601b006402e007), (11,0x35019007403401840b00550268124028008), (15,0x4001e00e106a83341820b8054826410e070), (19,0x1e00ed06681c00da02d), (22,0x5c02c01520a604400e404a005), (39,0xf406c03341880ac04a01800a802c), (41,0x7e83c41cc0d5064830416a0a904381c40d2048), (42,0xfd07883981920c105a82a414c08704201c40d2048), (44,0x1f00a804c02000f206802e81600aa0300148098040019), (48,0xac04f00b000c004), (52,0xba05602ac0d603b), (53,0xfb05782b015602f), (56,0xf006002000e20680280104070030016809404000d), (57,0xfd07a838016a08003c81a00c205c02c0140070020), (63,0x93021c0cc03601580a404e00f), (77,0x7a037c1b80db06c0354128054), (81,0x7f03e01ac09803e81e40d005802b80dc032014), (113,0x14006002b010007f01c00bc058019), (116,0x12807c82e413206801a80b4052008), (119,0x18009803c818408203e018006402c008), (123,0x4b82580ae056010407603001780b404c024), (129,0x23009803a81740b005501c0080032008), (136,0x3fc1fa0f607a03781b80cd06082d415e0a604381f80f802e), (141,0xfb07502b015602a), (144,0x7d82b015602a), (148,0x1fa0fa07883a019a0c906082e016a0a9052828413008804381c40d2028), (153,0x11807b02f816e0b205302600f205801c0080032007), (159,0x2320570278098032007), (163,0x5fb04f816808403a), (165,0x174415809f02d010807402c), (166,0x35c16c099043815408a036), (167,0x2a010806802200e00600290120050018005), (168,0x5600b000c004), (169,0x35c19e0c904f822010e027), (173,0x5040ea07301f00f007602a), (174,0x1d00b505682a4132028), (175,0x7c035819209904201f00f2056), (176,0x17a0a083fc1fa07e03e01c80d403e01e00ec06402a), (180,0x7c033819209904201f00f204e), (181,0x6402a013006803081240700300148064028005), (184,0xff07c03b819e0c904701e00ac04e), (186,0x7c03b819208e03f01e00ac04e), (190,0x6c035c1a40c604b01e40ee056), (194,0xd106482d8098036), (204,0x2e00f005b02000fe04f02480d8060029), (216,0x2000fb06f830416a0b00500270124040), (217,0xfd07a83801820b605a82a412a0680308170070036), (219,0x2000fb06f83341820b5050024811a040), (233,0x3f41e20c105b02d41520a204301e40e2069), (235,0xff07e83c41b80cd06082e016a0a204901f40e204c), (238,0x5b00d800c004), (242,0x5b00d8032009), (244,0x3f41e20b605a821406c02c), (245,0x12807883a01700a405102480d003801a80b4052008), (247,0xf106a02a413809804a82100e2029), (248,0xbf05c02d814009904a022010a018), (249,0x7e83c41c20c105e02e00e2061), (250,0x5e01fa0f507882e016a0a304001e40e2058), (255,0xe8073830416a0b00548288124028), (258,0x16c0a804c01e4072028), (259,0xfd07883a01ce0c105a82a4090028), (263,0x3f41ba0cd06082e8142092), (268,0x2320f806701e00a002f0148080018008), (270,0x1fa0fa07a03c41a80cd06082e016a0a5050826010e071), (271,0x7f03e01c00ce066832415c0ac04c022010e08003c0140060020), (274,0x2c20fe07c03c41de0eb067030417e0b605701e40e8071034816004c019), (275,0x10007f83681820bc05c0270124040), (276,0xe006b03500f2059), (277,0x1c00d906a03240f2059), (278,0xe006a02d81580a204c02100f206002c0110048020), (279,0x2000fd07d03c41b80cd06502f0118071), (280,0xff07e83c41de0e607203341820b805a8288124071), (281,0x7e83e81e20ef06783341820b5054826010e071), (282,0x10007e83e81e20ef073037019a0bc05a8288118071), (285,0x2000fd07d03e41e20ec05e02d40f2071), (286,0x1fa0f407883501780b805a82c813809804201f40e2034), (287,0x4001fa0fa07983c41d80d405e02ec1700b504e0260108071)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1448004c150c235e00d9069381bc40d0206c3038181c0417be06e9000480554039e02a308b240366065e03ed00b1803640cf206c70078806ca01b311af006d83e140d0606ed006c8455201b700db0118405160db606ad036f81ae40dc206d700b18088a008707e103f180f5c10ca051d0831843240c0e004307ef840dc15f500c380178131c097e04bd000a80f5c110204e902be8219409b2092903fe846b4018607e104018109420c610c903058184c114a0d2f022283a640c120c108061c0f5c1252057d01f684084105a082f0061804a60ac6062f01e04030e1222090301eb824a42042026b03fe813640afa086501f6814e40a7a053302a1839b424c20c2506e983de41226067500fb8248405ae02090061810640846060705e88266c1abe00dd850483b72018709110489807dc12420209010a80b5c04060e6d03dc84084178603d702be80fb40eca084d046b83b04157e0bd906f68199406b208f703cf8030c20fa0f0d039e83f3c1abd00c3846b8244c0f721001053483d5c1f320fde8017c005407ae08810274815f410ca03ed02b38157c0a7a0533029f8193c0c86061f05bb810641fbe081d041181194005e0c29026c81924235a0207011a400be0c3e062f03f581fb4072e092b01e2821b40c520eb4800ac220409d2057d01f681f7c005e00c3040e800540ace055f029e814fc0c9e0465032383052002b03ed01eb815f4005e0129006181d9410a2001507ef8212c0fbe07e503f3812fc096e103700e5842bc01ba06cf033581a3415be06f1036d81b0c028a10d500e781edc03a20ace806ec072c097e002f006e8073603aa01bb80e681b6201bb03ed02be813a40186084b03f280f5c005e012903b282144002a0fdf025b8409c02c607b903ef8072c215e10370263812fc03fa00dd010181b6419de0fd7035c4058e062e0307018983f040e1900dd80e881ee4005e07df00e5842bc0186084b03f280fb407ae057d009481d9410a2001507ef812dc204e10370263812fc10ca01fd010180b5c04220163064180374235a04d700f7805941f4a0a1305498331202cb0f9100a281afa01bb002f03ef8072c215e00c3042881d94098e07b900fe8084403a20c83078d8059402c602d7042581f9407da03d702be804a4002a0fdf025b8409c206e04bf042381fe409d20865028e808cc049e023b02568094c0a8602310161803c401ba0d850755806ec072606bd036481fcc143102538061804a40ff203d70274815f410ca03ed02b1808740c3e03908127c07bc047f053907fe408860962054e80f7c26b40ce20693037a81974173901d181f6815f409d203d703ef804a4097e00c3042581f94096e1029011f800bc0eca0851000a83f7c20720fff03fc81f9c110208650503808841efe115708d6823d40726090d010e849841412053901264072e07da03d702be800bc025200c303b282144002a0fdf03f2812dc2052086f04258409c207204c7025f8211c103a04e904328197c0cae0681062d819fc0cf606770342842c4206207b900e581cdc0f320307084981cf413960fc9010883c641f4602330503846b2002b04e902be80fb40c86095b02b182b24098e0539000a81a040cf6068303dc83de4062e0221006bc3d5c00e5001582a1814e4098e07df038b81f9c215e00d7018c83d5c002a06cf033581a3415be06f1036d807441dee022105bc40056063204c703d281ee41ef20c4301188080c17ce0221000a83c5c00070003036c4035e0fbe06d304d6845e40cba0671034981bd40e0206df000181ee421de031d05ce823ea01870129001781fe40fbe07e503f380f5c09d2057d043280fb40832042308eb8190c0c0e095b02b18246c1592090d0663812f4098a04c7029c840dc2072102706158030c06b2036300f78237c01ae024f0354845e40dea0701036f8000c0f7210ef07a14093e0f1a0dd307ab808c40d9e066b034682b7c0de206db03528000c03a20fb48118c1ee41ef20072806bc14e40cf2068103418035c0f72079107bc80896062e007280f7c0d8c06b20533029c8181c0f4a057d043282824070e11ad0930809341ba601ef033c81a040d0a0677033e8088e05460e4080f7c3d5c2202078d00f781b3c0cd6068d056f81bc40db606a500018074404420f4280f7c374c0a86053907bc807f4044a00728061c181c0ff2088104328030a0253002f03fc81f940fce03d70440813a40afa086501f68213421ba0d9102118190c0c0e095b02b18246c15920cc7025e814e420720c2b002a80ef40187039101cb814740fe20a8b047e8115c14da0621043783aca00ab05e704268321c0c7e03508017c1fe40fbe03d70274815f410ca03ed026c800bc109a10dd02f38108c0c86060702b180e4c152a03bd05a0400be10ca057d026c846b404d607f903ef81f940fce03d70440813a407da02330094817ec0c160607030f8184c228e041907ef8256c0ac6091b056481d94103a084b030d814e40a861037081c840a403de10270436824ac06b2002f01c48030c086e043b021c80154185608af02348109c04460dd306c2808a40fbe07e7011680b0c0f7208ec8111c1c340dda0701034181ac41ece030703d881d4c1a7900c382a1814e40c1604d903fc81f7c0fce088106e0811140c320427006181aa422f206f503418000c1dd500c381118374c0186022c8094c13640ff203d70440813a40afa086501f683c2c072607f100948106410560643031a8343c12b501298432815f409b211ad03f280f5c0fce1061013583a1c046607f90486808c40a2a08b1054a80d8c0fbe03930504823d41e1611c3044080fb40eca081d0428808d4097e04c7025b840a4043a053901dc8233c1ffe012901268374c049e00c383dc8030a049f06cf033581a3415be06c3038181bc40d0206a5039e8000c0e660db104ef80744142500c382a1814e41ef201fd003980b5c058600c3033c81a741f2206bf00f281cf400060db104f040936194206ed0354845e40e0206830358809160f62073d0899404a607ae07f9026c804a41529) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x63908148158c076a0bdb061580f0c116a07eb0234403660fc200db036181ae40d8e0f4d087681d94109a073107bc80c5c1e6a067900fe839d404060211081c82cac1eae0fde8018c0fb40afa004301af81f840fc603d7006c8036c2052003106158304c0ac603b70317829da01b70865020c8108c0bee10f48018c1f8401b20865040b8211c20520031073a840e407360fdf031180ec201b30631001ec40dc1fbd003183fd81f841a6a003d01ba838020013086502be80fb4002a002f0262812dc008611ad026b8134c140e035f03f081f8c018604c7025f812f407ae04e903d1817ec0c0e061f020c8322c1fbe056303b2840a4206e10390813830ac10da086f05368112c07860009035681ae40062) (ReplayFast.packedGroup 0 0x1b70fdf02118190c0c56))))
def a22 : List (Nat × Nat) := [(1,0x1a80c8024006402a005), (4,0x1fa0fa07883341820b505482140e2029), (10,0xfd07d03c419a0c105a82a410e071), (23,0xfd07d03c41b80cd06082d4152071), (24,0x7e83e81e20ec07303901b40c105a82a414e09c04302140e2037), (30,0x10006d03041780b805b8270124040), (33,0x8003c41de0da06082f016a0a904e021810a071), (42,0x7c03c41c00d4064030417009904a02200e2041), (97,0xfd07d03c419a0c906082d4152071), (107,0x1fa0f5078838016a08003c81a00c205c02c0140082020), (108,0x10007c03c41cc0e006d03501900c105e02e016c0a9053827010c08503881a00b8036), (109,0x2000fd07d03c41d80e606d034019a0c105f02f01700b705a82c01480a2049023010a071), (110,0x12e05f829c108071027810405e028), (148,0x8003f41f40f407883b01780b805a82c8128071), (177,0x2000fe07e83e81d80bc05a82040e2061), (178,0x1a80b6042012408a036), (221,0x1a80c80308164090019), (230,0xd406401840b2019), (247,0x3e01a808703c012408a042), (272,0x8003e41e80e807003581a80c805c02600f0058), (274,0xfd07a838016a07903881a00c205c02c0140070020), (280,0xfd07a83801a80b504001e40e20680308170070020), (287,0x8003f41f20e807003501900b805a82600f0058), (290,0x2b80e206102780f806002f0168098032005), (294,0x3e01c00ce05702b013008403c01c407c026)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x1307e1040180d7c0ff6004308d68281c09a604d7026a80024072e0031006c840dc01b5
def a23 : List (Nat × Nat) := [(4,0x4001fa0fa07883b01c00da06a034019a0c806082f01700b505802a414409c04302140e205c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2361 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2361 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2361 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2361 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2361 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 19, outRef (320+i.val) < 2361 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 339) : outRef (i) < 2361 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_3 : i < 192
  · by_cases hp0_1 : i < 64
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
  · by_cases hp3_4 : i < 256
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 339 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 339 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 339 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 339 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 339 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 339 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 339 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 339 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 339 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 339 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 339 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 339 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 339 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 339 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 339 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 339 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 339 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 339 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 339 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 339 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 339 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 339 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 339 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 339 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 339 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 339 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 339 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 339 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 339 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 339 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 339 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 339 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 339 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 339 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 339 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 339 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 57, newAt (2304+i.val) < 339 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2361) : newAt (i) < 339 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_18 : i < 1152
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
    · by_cases hp9_13 : i < 832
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
      · by_cases hp13_15 : i < 960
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
  · by_cases hp18_27 : i < 1728
    · by_cases hp18_22 : i < 1408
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
          · by_cases hp25_26 : i < 1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases hp27_32 : i < 2048
      · by_cases hp27_29 : i < 1856
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases hp30_31 : i < 1984
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hp32_34 : i < 2176
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases hp34_35 : i < 2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases hp35_36 : i < 2304
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 10210
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-10210 < 339 := by omega
    have rr := routeEq (i-10210) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 10210+(i-10210) by omega]
    change Replay.Sat f (wantedMask (i-10210))
    rw [ne]
    exact good _
